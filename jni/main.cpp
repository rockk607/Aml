// Dynamic Blood Physics - AML mod, GTA:SA Android 32-bit (armeabi-v7a)
#include <mod/amlmod.h>
#include <mod/logger.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>

MYMOD(net.dynblood.gtasa, DynamicBlood, 2.1, DynBlood)
NEEDGAME(com.rockstargames.gtasa)

// ===== PENGATURAN =====
static const float BLOOD_AMOUNT = 1.0f;
static const float GRAVITY      = 9.8f;
static const float SPRAY_SPEED  = 2.2f;
static const uint32_t STAIN_MS  = 30000;   // lama noda
static const uint32_t FOOT_MS   = 20000;   // lama jejak kaki
static const uint32_t BLEED_MS  = 12000;   // lama tetesan
static const uint32_t HOLE_MS   = 60000;   // lama bekas luka di badan
static const int FOOT_STEPS     = 10;      // jumlah jejak setelah injak darah
static const int MAX_DROPS = 80, MAX_DECALS = 320, MAX_WOUNDS = 24, MAX_HOLES = 40, MAX_WALK = 160;
static const uintptr_t OFF_HEALTH = 0x544; // CPed::m_fHealth (v2.00)

struct CVector { float x, y, z; };
static CVector operator+(CVector a, CVector b) { return {a.x+b.x, a.y+b.y, a.z+b.z}; }
static CVector operator-(CVector a, CVector b) { return {a.x-b.x, a.y-b.y, a.z-b.z}; }
static CVector operator*(CVector a, float s)   { return {a.x*s, a.y*s, a.z*s}; }
static float Len(CVector a) { return sqrtf(a.x*a.x + a.y*a.y + a.z*a.z); }
static CVector Norm(CVector a) { float l = Len(a); return l > 0.0001f ? a * (1.0f/l) : CVector{0,0,1}; }
static CVector Cross(CVector a, CVector b) { return {a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x}; }

struct DamageCalc { void* damager; float factor; int piece; int weapon; };
struct DamageResponse { float health; float armour; };
struct Vertex { CVector pos, normal; uint8_t r, g, b, a; float u, v; };
struct Pool { char* objects; uint8_t* flags; int size; };
struct Image { int flags, width, height, depth, stride; uint8_t* pixels; void* palette; };

// ===== FUNGSI GAME =====
static void* g_fx;
static Pool** pedPool;
static uint32_t* g_timeMs;
static uint8_t* g_hour;
static void  (*AddBlood)(void*, CVector&, CVector&, int, float);
static bool  (*LineOfSight)(const CVector&, const CVector&, void*, void**, bool, bool, bool, bool, bool, bool, bool, bool);
static int   (*GetPedRef)(void*);
static void* (*GetPed)(int);
static void  (*GetBonePos)(void*, CVector&, unsigned int, bool);
static int   (*RwRenderStateSet)(int, void*);
static int   (*RwRenderStateGet)(int, void*);
static void* (*RwIm3DTransform)(Vertex*, unsigned int, void*, unsigned int);
static int   (*RwIm3DRenderPrimitive)(int);
static int   (*RwIm3DEnd)();
static Image*(*RwImageCreate)(int, int, int);
static Image*(*RwImageAllocatePixels)(Image*);
static Image*(*RwImageFindRasterFormat)(Image*, int, int*, int*, int*, int*);
static void* (*RwRasterCreate)(int, int, int, int);
static void* (*RwRasterSetFromImage)(void*, Image*);
static void* (*RwTextureCreate)(void*);
static int   (*RwImageDestroy)(Image*);

enum { TEX_SPLAT1, TEX_SPLAT2, TEX_SPLAT3, TEX_FOOT, TEX_STREAK, TEX_HOLE, TEX_COUNT };
static void* textures[TEX_COUNT];

// up = arah atas tekstur, side = arah samping (panjangnya = setengah ukuran)
struct Decal { bool used, pool; CVector pos, side, up; int tex; uint32_t born, life; };
struct Drop  { bool used; CVector pos, vel; float life, trail; };
struct Wound { int ref; float height, power; uint32_t until, next, deadSince, nextPool; int poolStep; };
struct Hole  { int ref, chain, seg; float t, lx, ly; uint32_t born, nextDrip; };
struct Walk  { int ref, steps; bool left; CVector last; };
static Decal decals[MAX_DECALS];
static Drop  drops[MAX_DROPS];
static Wound wounds[MAX_WOUNDS];
static Hole  holes[MAX_HOLES];
static Walk  walkers[MAX_WALK];
static int decalNext, holeNext;
static uint32_t lastTime, nextWalk;

static float Rnd(float a, float b) { return a + (b - a) * (rand() / (float)RAND_MAX); }
static float Clamp(float v, float a, float b) { return v < a ? a : (v > b ? b : v); }

static CVector EntityPos(void* e)
{
    uintptr_t p = (uintptr_t)e;
    uintptr_t mat = *(uintptr_t*)(p + 0x14);
    return *(CVector*)(mat ? mat + 0x30 : p + 0x4);
}
static float PedHealth(void* ped) { return *(float*)((uintptr_t)ped + OFF_HEALTH); }

// ===== TEKSTUR DARAH (dibuat lewat kode) =====
static float Hash(int x, int y)
{
    uint32_t h = (uint32_t)x * 374761393u + (uint32_t)y * 668265263u;
    h = (h ^ (h >> 13)) * 1274126177u;
    return ((h ^ (h >> 16)) & 0xffff) / 65535.0f;
}
static float Noise(float x, float y)
{
    int ix = (int)floorf(x), iy = (int)floorf(y);
    float fx = x - ix, fy = y - iy;
    float a = Hash(ix, iy),   b = Hash(ix+1, iy);
    float c = Hash(ix, iy+1), d = Hash(ix+1, iy+1);
    return (a + (b-a)*fx) * (1-fy) + (c + (d-c)*fx) * fy;
}

static void* MakeTexture(int type)
{
    const int N = 64;
    Image* img = RwImageCreate(N, N, 32);
    if (!img || !RwImageAllocatePixels(img)) return nullptr;
    for (int y = 0; y < N; ++y)
    for (int x = 0; x < N; ++x)
    {
        float u = (x + 0.5f) / N * 2 - 1, v = (y + 0.5f) / N * 2 - 1;
        float r = sqrtf(u*u + v*v), n = Noise(x*0.16f + type*17, y*0.16f + type*31);
        float alpha = 0, shade = 0.6f + 0.5f * Noise(x*0.09f, y*0.09f + type*7);
        if (type <= TEX_SPLAT3)
        {
            float edge = 0.38f + 0.38f * n;
            alpha = Clamp((edge - r) * 9, 0, 1);
            if (r < 0.95f && Noise(x*0.3f + type*5, y*0.3f) > 0.76f) alpha = fmaxf(alpha, 0.85f); // percikan
            if (r > edge - 0.12f) shade *= 0.7f;                          // tepi lebih gelap
        }
        else if (type == TEX_FOOT)
        {
            float sole = 1 - sqrtf(u*u/0.16f + (v+0.28f)*(v+0.28f)/0.36f);
            float heel = 1 - sqrtf(u*u/0.10f + (v-0.62f)*(v-0.62f)/0.07f);
            alpha = Clamp(fmaxf(sole, heel) * 5, 0, 1) * Clamp(0.35f + n, 0, 1);
            if ((y / 5) % 2 == 0) alpha *= 0.75f;                          // alur sol
        }
        else if (type == TEX_STREAK)   // atas (v=-1) tipis, bawah ada tetesan
        {
            float w = 0.12f + 0.14f * n;
            float line = Clamp((w - fabsf(u + (n - 0.5f)*0.35f)) * 10, 0, 1) * Clamp((0.7f - v)*5, 0, 1);
            float tip = Clamp((0.26f - sqrtf(u*u + (v-0.7f)*(v-0.7f))) * 10, 0, 1);
            alpha = fmaxf(line, tip) * Clamp(v*2 + 2.2f, 0, 1);
        }
        else                           // luka tembak: lubang gelap + memar merah
        {
            alpha = Clamp((0.5f + 0.35f*n - r) * 6, 0, 1);
            if (r < 0.22f) shade = 0.12f;
        }
        float shine = Clamp(1 - sqrtf((u+0.18f)*(u+0.18f) + (v+0.2f)*(v+0.2f)) * 5, 0, 1);
        uint8_t* p = img->pixels + y * img->stride + x * 4;
        p[0] = (uint8_t)Clamp(112*shade + 90*shine, 0, 255);
        p[1] = (uint8_t)Clamp(4*shade + 55*shine, 0, 255);
        p[2] = (uint8_t)Clamp(5*shade + 55*shine, 0, 255);
        p[3] = (uint8_t)(alpha * 245);
    }
    int w, h, d, f;
    RwImageFindRasterFormat(img, 4, &w, &h, &d, &f);
    void* raster = RwRasterCreate(w, h, d, f);
    void* tex = nullptr;
    if (raster && RwRasterSetFromImage(raster, img)) tex = RwTextureCreate(raster);
    RwImageDestroy(img);
    return tex;
}

// ===== NODA =====
static void AddDecal(CVector pos, CVector normal, CVector upHint, float w, float h, int tex, uint32_t life, bool pool)
{
    normal = Norm(normal);
    CVector side = Cross(upHint, normal);
    if (Len(side) < 0.05f) side = Cross(CVector{1,0,0}, normal);
    side = Norm(side);
    CVector up = Norm(Cross(normal, side));
    Decal& d = decals[decalNext];       // yang paling lama tertimpa
    decalNext = (decalNext + 1) % MAX_DECALS;
    d = {true, pool, pos + normal * 0.015f, side * w, up * h, tex, *g_timeMs, life};
}

static bool Trace(CVector a, CVector b, CVector& hit, CVector& normal)
{
    alignas(4) uint8_t col[64] = {0};
    void* ent = nullptr;
    // hanya bangunan, supaya noda tidak melayang
    if (!LineOfSight(a, b, col, &ent, true, false, false, false, false, false, false, false)) return false;
    hit = *(CVector*)col;
    normal = *(CVector*)(col + 0x10);
    return true;
}

static void SpawnDrops(CVector from, CVector dir, int count, float speed)
{
    for (int i = 0; i < MAX_DROPS && count > 0; ++i)
    {
        Drop& d = drops[i];
        if (d.used) continue;
        --count;
        d.used = true;
        d.pos = from;
        d.vel = {dir.x * speed * Rnd(0.5f, 1.8f) + Rnd(-0.7f, 0.7f),
                 dir.y * speed * Rnd(0.5f, 1.8f) + Rnd(-0.7f, 0.7f),
                 Rnd(0.2f, 1.8f) * (speed / SPRAY_SPEED)};
        d.life = 2.5f;
        d.trail = 0.0f;
    }
}
static bool WeaponProfile(int w, int& count, float& speed, float& power)
{
    if (w == 4 || w == 8 || w == 9)   { count = 22; speed = 2.6f; power = 1.0f; return true; } // tajam
    if (w >= 0 && w <= 7)             { count = 4;  speed = 1.2f; power = 0.0f; return true; } // tumpul
    if (w >= 25 && w <= 27)           { count = 26; speed = 3.2f; power = 1.0f; return true; } // shotgun
    if (w == 33 || w == 34)           { count = 20; speed = 4.0f; power = 0.9f; return true; } // rifle
    if ((w >= 22 && w <= 32) || w == 38) { count = 10; speed = 2.4f; power = 0.6f; return true; }
    if (w == 16 || w == 35 || w == 36 || w == 51) { count = 30; speed = 3.5f; power = 1.0f; return true; }
    if (w == 49 || w == 50 || w == 54) { count = 14; speed = 1.6f; power = 0.7f; return true; }
    return false;
}

static void AddWound(void* ped, float height, float power)
{
    int ref = GetPedRef(ped);
    uint32_t now = *g_timeMs;
    int slot = 0;
    for (int i = 0; i < MAX_WOUNDS; ++i)
    {
        if (wounds[i].ref == ref && wounds[i].until) { slot = i; break; }
        if (wounds[i].until < wounds[slot].until) slot = i;
    }
    Wound& w = wounds[slot];
    if (w.ref != ref || !w.until) w = Wound{ref, height, 0.0f, 0, now, 0, 0, 0};
    w.height = height;
    w.power = fminf(w.power + power, 2.5f);
    w.until = now + BLEED_MS;
}

// badan dianggap rangkaian tabung antar tulang, dengan radius tiap sendi
struct Chain { int count; unsigned int bone[5]; float radius[5]; };
static const Chain chains[5] = {
    {5, {2, 3, 4, 5, 8},  {0.14f, 0.135f, 0.165f, 0.065f, 0.105f}},  // badan + kepala
    {3, {32, 33, 34},     {0.070f, 0.050f, 0.035f}},                 // lengan kiri
    {3, {22, 23, 24},     {0.070f, 0.050f, 0.035f}},                 // lengan kanan
    {3, {41, 42, 43},     {0.100f, 0.070f, 0.050f}},                 // kaki kiri
    {3, {51, 52, 53},     {0.100f, 0.070f, 0.050f}}};                // kaki kanan

struct Body { int count; CVector p[5]; float r[5]; CVector right, fwd; float wide, deep; };

static bool GetBody(int ref, int chain, Body& b)
{
    void* ped = GetPed(ref);
    if (!ped) return false;
    uintptr_t mat = *(uintptr_t*)((uintptr_t)ped + 0x14);
    if (!mat) return false;
    const Chain& c = chains[chain];
    b.count = c.count;
    b.right = *(CVector*)mat;
    b.fwd = *(CVector*)(mat + 0x10);
    b.wide = chain == 0 ? 1.15f : 1.0f;   // badan lebih lebar daripada tebal
    b.deep = chain == 0 ? 0.85f : 1.0f;
    for (int i = 0; i < c.count; ++i)
    {
        b.p[i] = {0, 0, 0};
        GetBonePos(ped, b.p[i], c.bone[i], false);
        b.r[i] = c.radius[i];
    }
    return true;
}

// titik di permukaan badan pada arah 'dir' dari sumbu tabung
static void Surface(const Body& b, int seg, float t, CVector dir, CVector& pos, CVector& normal)
{
    CVector a = b.p[seg], ab = b.p[seg+1] - a;
    CVector axis = Norm(ab);
    float along = dir.x*axis.x + dir.y*axis.y + dir.z*axis.z;
    CVector rad = dir - axis * along;
    if (Len(rad) < 0.01f) rad = b.fwd;
    rad = Norm(rad);
    float x = (rad.x*b.right.x + rad.y*b.right.y + rad.z*b.right.z) / b.wide;
    float y = (rad.x*b.fwd.x + rad.y*b.fwd.y + rad.z*b.fwd.z) / b.deep;
    float r = (b.r[seg] + (b.r[seg+1] - b.r[seg]) * t) / fmaxf(sqrtf(x*x + y*y), 0.5f);
    normal = rad;
    pos = a + ab * t + rad * (r + 0.012f);
}

// tempelkan kembali sebuah titik ke permukaan terdekat
static void Snap(const Body& b, CVector& pos, CVector& normal)
{
    int best = 0; float bestT = 0, bestD = 1e9f;
    for (int i = 0; i + 1 < b.count; ++i)
    {
        CVector a = b.p[i], ab = b.p[i+1] - a, ap = pos - a;
        float l2 = ab.x*ab.x + ab.y*ab.y + ab.z*ab.z;
        float t = l2 > 0.0001f ? Clamp((ap.x*ab.x + ap.y*ab.y + ap.z*ab.z) / l2, 0, 1) : 0;
        float d = Len(pos - (a + ab * t));
        if (d < bestD) { bestD = d; best = i; bestT = t; }
    }
    CVector dir = pos - (b.p[best] + (b.p[best+1] - b.p[best]) * bestT);
    Surface(b, best, bestT, dir, pos, normal);
}

static void AddHole(void* ped, int piece, CVector shotDir)
{
    uintptr_t mat = *(uintptr_t*)((uintptr_t)ped + 0x14);
    if (!mat) return;
    CVector right = *(CVector*)mat, fwd = *(CVector*)(mat + 0x10);

    int chain = 0, seg = rand() % 2;          // perut / dada
    float t = Rnd(0.2f, 0.9f);
    if (piece == 4)      { seg = 0; t = Rnd(0.0f, 0.3f); }
    else if (piece >= 5 && piece <= 8) { chain = piece - 4; seg = rand() % 2; }
    else if (piece == 9) { seg = 3; t = Rnd(0.5f, 1.0f); }

    CVector out = Len(shotDir) > 0.1f ? shotDir * -1.0f : fwd;
    float lx = out.x*right.x + out.y*right.y + Rnd(-0.4f, 0.4f);
    float ly = out.x*fwd.x + out.y*fwd.y;
    holes[holeNext] = {GetPedRef(ped), chain, seg, t, lx, ly, *g_timeMs, *g_timeMs + 300};
    holeNext = (holeNext + 1) % MAX_HOLES;
}

static bool HolePosition(const Hole& h, Body& b, CVector& pos, CVector& normal)
{
    if (!GetBody(h.ref, h.chain, b)) return false;
    Surface(b, h.seg, h.t, b.right * h.lx + b.fwd * h.ly, pos, normal);
    return true;
}

DECL_HOOKv(ComputeDamage, DamageCalc* self, void* ped, DamageResponse* resp, bool speak)
{
    ComputeDamage(self, ped, resp, speak);
    if (!ped || resp->health <= 0.0f) return;

    int count; float speed, power;
    int wp = self->weapon;
    if (!WeaponProfile(wp, count, speed, power)) return;

    float height = 0.2f;
    if (self->piece == 9) { height = 0.65f; count = count * 3 / 2; power *= 1.5f; }
    else if (self->piece == 7 || self->piece == 8) height = -0.4f;
    else if (self->piece == 4) height = 0.0f;

    CVector pos = EntityPos(ped);
    CVector dir = {0, 0, 0};
    if (self->damager && self->damager != ped)
    {
        CVector diff = pos - EntityPos(self->damager);
        diff.z = 0;
        if (Len(diff) > 0.01f) dir = Norm(diff);
    }
    pos.z += height;

    AddBlood(g_fx, pos, dir, count / 2, 0.5f);
    SpawnDrops(pos, dir, (int)(count * BLOOD_AMOUNT), speed);

    bool gun = (wp >= 22 && wp <= 34) || wp == 38;
    if (gun)
    {
        AddHole(ped, self->piece, dir);
        CVector hit, normal;   // semburan ke tembok di belakang korban
        CVector end = pos + dir * 3.5f + CVector{Rnd(-0.2f,0.2f), Rnd(-0.2f,0.2f), Rnd(-0.5f,0.1f)};
        if (Len(dir) > 0.1f && Trace(pos, end, hit, normal) && fabsf(normal.z) < 0.6f)
        {
            float s = Rnd(0.22f, 0.4f);
            AddDecal(hit, normal, {0,0,1}, s, s, rand() % 3, STAIN_MS, false);
            AddDecal(hit - CVector{0,0,s*1.1f}, normal, {0,0,1}, s*0.25f, s*0.9f, TEX_STREAK, STAIN_MS, false);
        }
    }
    if (power > 0.0f) AddWound(ped, height, power);
}

static void UpdateDrops(float dt)
{
    for (int i = 0; i < MAX_DROPS; ++i)
    {
        Drop& d = drops[i];
        if (!d.used) continue;
        CVector old = d.pos;
        d.vel.z -= GRAVITY * dt;
        d.vel.x *= 1.0f - 0.8f*dt; d.vel.y *= 1.0f - 0.8f*dt;
        d.pos = d.pos + d.vel * dt;
        d.life -= dt;
        d.trail -= dt;

        if (i % 3 == 0 && d.trail <= 0.0f) { AddBlood(g_fx, d.pos, d.vel, 1, 0.5f); d.trail = 0.08f; }

        CVector hit, n;
        if (Trace(old, d.pos, hit, n))
        {
            float s = Rnd(0.05f, 0.14f);
            if (n.z > 0.6f) AddDecal(hit, n, d.vel, s, s, rand() % 3, STAIN_MS, false);
            else {  // tembok: noda + lelehan ke bawah
                AddDecal(hit, n, {0,0,1}, s, s, rand() % 3, STAIN_MS, false);
                if (rand() % 3 == 0)
                    AddDecal(hit - CVector{0,0,s*2}, n, {0,0,1}, s*0.35f, s*2, TEX_STREAK, STAIN_MS, false);
            }
            d.used = false;
        }
        else if (d.life <= 0.0f) d.used = false;
    }
}

static void UpdateWounds(uint32_t now)
{
    for (Wound& w : wounds)
    {
        if (!w.until) continue;
        void* ped = GetPed(w.ref);
        if (!ped || now > w.until) { w.until = 0; continue; }
        CVector pos = EntityPos(ped);
        float health = PedHealth(ped);

        if (health <= 0.0f)
        {
            if (!w.deadSince) { w.deadSince = now; w.nextPool = now + 1500; }
            if (now >= w.nextPool && w.poolStep < 5)
            {
                CVector hit, n;
                if (Trace(pos + CVector{0,0,0.5f}, pos - CVector{0,0,2.0f}, hit, n))
                {
                    float s = 0.25f + 0.13f * w.poolStep;
                    hit.z += w.poolStep * 0.001f;
                    AddDecal(hit, n, {0,1,0}, s, s, TEX_SPLAT1, STAIN_MS, true);
                }
                ++w.poolStep;
                w.nextPool = now + 900;
            }
            if (w.poolStep >= 5) w.until = 0;
        }
        else if (now >= w.next)
        {
            SpawnDrops(pos + CVector{Rnd(-0.1f,0.1f), Rnd(-0.1f,0.1f), w.height}, {0,0,0}, 1, 0.2f);
            float rate = w.power * (health < 30.0f ? 2.0f : 1.0f);
            w.next = now + (uint32_t)(700.0f / fmaxf(rate, 0.3f));
        }
    }
    for (Hole& h : holes)
    {
        if (!h.born) continue;
        Body body; CVector pos, n;
        if (now - h.born > HOLE_MS || !HolePosition(h, body, pos, n)) { h.born = 0; continue; }
        if (now - h.born < BLEED_MS && now >= h.nextDrip)
        {
            SpawnDrops(pos + n * 0.03f, {0,0,0}, 1, 0.1f);
            h.nextDrip = now + (uint32_t)Rnd(500, 1100);
        }
    }
}

// jejak kaki: ped yang menginjak genangan meninggalkan cetakan sepatu
static void UpdateFootprints()
{
    Pool* pool = *pedPool;
    if (!pool) return;
    for (int i = 0; i < pool->size && i < MAX_WALK; ++i)
    {
        Walk& w = walkers[i];
        uint8_t flag = pool->flags[i];
        if (flag & 0x80) { w.ref = -1; continue; }
        int ref = (i << 8) | flag;
        void* ped = GetPed(ref);
        if (!ped) continue;
        CVector pos = EntityPos(ped);
        if (w.ref != ref) { w = {ref, 0, false, pos}; continue; }
        if (PedHealth(ped) <= 0.0f) continue;

        bool inBlood = false;
        for (const Decal& d : decals)
        {
            if (!d.used || !d.pool) continue;
            float dx = pos.x - d.pos.x, dy = pos.y - d.pos.y, r = Len(d.side);
            if (dx*dx + dy*dy < r*r && fabsf(pos.z - 1.0f - d.pos.z) < 0.6f) { inBlood = true; break; }
        }
        if (inBlood) { w.steps = FOOT_STEPS; w.last = pos; continue; }

        CVector move = pos - w.last;
        move.z = 0;
        float dist = Len(move);
        if (w.steps <= 0 || dist < 0.65f) continue;
        w.last = pos;
        if (dist > 3.0f) continue;   // teleport / naik kendaraan

        CVector fwd = Norm(move);
        CVector side = Norm(Cross(fwd, {0,0,1}));
        CVector foot = pos + side * (w.left ? -0.13f : 0.13f);
        w.left = !w.left;
        CVector hit, n;
        if (Trace(foot, foot - CVector{0,0,1.8f}, hit, n) && n.z > 0.6f)
            AddDecal(hit, n, fwd, 0.08f, 0.16f, TEX_FOOT, FOOT_MS * w.steps / FOOT_STEPS, false);
        --w.steps;
    }
}

DECL_HOOKv(GameProcess)
{
    GameProcess();
    uint32_t now = *g_timeMs;
    if (now < lastTime)
    {
        for (Drop& d : drops) d.used = false;
        for (Decal& d : decals) d.used = false;
        for (Wound& w : wounds) w.until = 0;
        for (Hole& h : holes) h.born = 0;
        for (Walk& w : walkers) w.ref = -1;
        nextWalk = 0;
    }
    float dt = (now - lastTime) * 0.001f;
    lastTime = now;
    if (dt <= 0.0f) return;
    if (dt > 0.05f) dt = 0.05f;
    UpdateDrops(dt);
    UpdateWounds(now);
    if (now >= nextWalk) { UpdateFootprints(); nextWalk = now + 100; }
}

// ===== RENDER =====
static void DrawQuad(CVector c, CVector side, CVector up, int tex, float alpha, float v0 = 0, float v1 = 1)
{
    if (!textures[tex]) return;
    float light = (*g_hour >= 7 && *g_hour < 18) ? 1.0f : 0.45f;  // redup saat malam
    uint8_t col = (uint8_t)(255 * light), a = (uint8_t)(255 * Clamp(alpha, 0, 1));
    CVector n = Norm(Cross(side, up));
    CVector p0 = c - side + up, p1 = c + side + up, p2 = c + side - up, p3 = c - side - up;
    Vertex v[6] = {
        {p0, n, col, col, col, a, 0, v0}, {p1, n, col, col, col, a, 1, v0}, {p2, n, col, col, col, a, 1, v1},
        {p0, n, col, col, col, a, 0, v0}, {p2, n, col, col, col, a, 1, v1}, {p3, n, col, col, col, a, 0, v1}};
    RwRenderStateSet(1, *(void**)textures[tex]);
    if (RwIm3DTransform(v, 6, nullptr, 1 | 8 | 16)) { RwIm3DRenderPrimitive(3); RwIm3DEnd(); }
}

DECL_HOOKv(RenderEffects)
{
    RenderEffects();
    static bool made = false;
    if (!made) { for (int i = 0; i < TEX_COUNT; ++i) textures[i] = MakeTexture(i); made = true; }

    // state: alamat, filter, ztest, zwrite, srcblend, dstblend, alpha, cull
    const int states[] = {2, 9, 6, 8, 10, 11, 12, 20};
    const int values[] = {3, 2, 1, 0, 5, 6, 1, 1};
    void* old[8] = {0};
    void* oldRaster = nullptr;
    RwRenderStateGet(1, &oldRaster);
    for (int i = 0; i < 8; ++i) { RwRenderStateGet(states[i], &old[i]); RwRenderStateSet(states[i], (void*)(intptr_t)values[i]); }

    uint32_t now = *g_timeMs;
    for (Decal& d : decals)
    {
        if (!d.used) continue;
        uint32_t age = now - d.born;
        if (age >= d.life) { d.used = false; continue; }
        DrawQuad(d.pos, d.side, d.up, d.tex, (d.life - age) / 4000.0f);
    }
    for (const Hole& h : holes)
    {
        Body body; CVector pos, n;
        if (!h.born || !HolePosition(h, body, pos, n)) continue;
        float alpha = (HOLE_MS - (now - h.born)) / 4000.0f;

        // lelehan: turun sedikit demi sedikit, tiap langkah ditempel ke badan
        const int STEPS = 10;
        float total = fminf((now - h.born) / 8000.0f, 1.0f) * 0.38f;
        CVector p = pos, pn = n;
        for (int k = 0; k < STEPS && total > 0.02f; ++k)
        {
            CVector q = p - CVector{0, 0, total / STEPS}, qn;
            Snap(body, q, qn);
            CVector d = p - q;
            if (Len(d) < 0.003f) break;
            CVector nn = Norm(pn + qn);
            CVector side = Norm(Cross(d, nn));
            DrawQuad((p + q) * 0.5f, side * 0.018f, d * 0.55f, TEX_STREAK, alpha,
                     (float)k / STEPS, (float)(k + 1) / STEPS);
            p = q; pn = qn;
        }
        CVector side = Norm(Cross({0,0,1}, n));
        CVector up = Norm(Cross(n, side));
        DrawQuad(pos + n * 0.004f, side * 0.04f, up * 0.04f, TEX_HOLE, alpha);
    }

    for (int i = 0; i < 8; ++i) RwRenderStateSet(states[i], old[i]);
    RwRenderStateSet(1, oldRaster);
}

ON_MOD_LOAD()
{
    logger->SetTag("DynBlood");
    void* h = aml->GetLibHandle("libGTASA.so");
    if (!h) { logger->Error("libGTASA.so tidak ditemukan"); return; }
    for (Walk& w : walkers) w.ref = -1;

    bool ok = true;
#define SYM(var, name) \
    *(void**)&var = (void*)aml->GetSym(h, name); \
    if (!var) { logger->Error("Simbol hilang: %s", name); ok = false; }

    SYM(g_fx,        "g_fx");
    SYM(pedPool,     "_ZN6CPools11ms_pPedPoolE");
    SYM(g_timeMs,    "_ZN6CTimer22m_snTimeInMillisecondsE");
    SYM(g_hour,      "_ZN6CClock18ms_nGameClockHoursE");
    SYM(AddBlood,    "_ZN4Fx_c8AddBloodER7CVectorS1_if");
    SYM(LineOfSight, "_ZN6CWorld18ProcessLineOfSightERK7CVectorS2_R9CColPointRP7CEntitybbbbbbbb");
    SYM(GetPedRef,   "_ZN6CPools9GetPedRefEP4CPed");
    SYM(GetPed,      "_ZN6CPools6GetPedEi");
    SYM(GetBonePos,  "_ZN4CPed15GetBonePositionER5RwV3djb");
    SYM(RwRenderStateSet,        "RwRenderStateSet");
    SYM(RwRenderStateGet,        "RwRenderStateGet");
    SYM(RwIm3DTransform,         "RwIm3DTransform");
    SYM(RwIm3DRenderPrimitive,   "RwIm3DRenderPrimitive");
    SYM(RwIm3DEnd,               "RwIm3DEnd");
    SYM(RwImageCreate,           "RwImageCreate");
    SYM(RwImageAllocatePixels,   "RwImageAllocatePixels");
    SYM(RwImageFindRasterFormat, "RwImageFindRasterFormat");
    SYM(RwRasterCreate,          "RwRasterCreate");
    SYM(RwRasterSetFromImage,    "RwRasterSetFromImage");
    SYM(RwTextureCreate,         "RwTextureCreate");
    SYM(RwImageDestroy,          "RwImageDestroy");

    void* dmg    = (void*)aml->GetSym(h, "_ZN28CPedDamageResponseCalculator21ComputeDamageResponseEP4CPedR18CPedDamageResponseb");
    void* proc   = (void*)aml->GetSym(h, "_ZN5CGame7ProcessEv");
    void* render = (void*)aml->GetSym(h, "_Z13RenderEffectsv");
    if (!ok || !dmg || !proc || !render) { logger->Error("Mod dibatalkan"); return; }

    HOOK(ComputeDamage, dmg);
    HOOK(GameProcess, proc);
    HOOK(RenderEffects, render);
    logger->Info("Mod v2 aktif");
}
