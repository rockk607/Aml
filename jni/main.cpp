// Dynamic Blood Physics - AML mod, GTA:SA Android 32-bit (armeabi-v7a)
#include <mod/amlmod.h>
#include <mod/logger.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>

MYMOD(net.dynblood.gtasa, DynamicBlood, 1.0, DynBlood)
NEEDGAME(com.rockstargames.gtasa)

// ===== PENGATURAN =====
static const float BLOOD_AMOUNT = 1.0f;     // pengali jumlah tetesan
static const float GRAVITY      = 9.8f;
static const float SPRAY_SPEED  = 2.2f;
static const uint32_t STAIN_MS  = 15000;    // lama noda di tanah
static const uint32_t BLEED_MS  = 12000;    // lama luka menetes
static const int MAX_DROPS = 96;
static const int MAX_WOUNDS = 24;
static const uintptr_t OFF_HEALTH = 0x544;  // CPed::m_fHealth (v2.00)

struct CVector { float x, y, z; };
struct DamageCalc { void* damager; float factor; int piece; int weapon; };
struct DamageResponse { float health; float armour; };

static void*      g_fx;
static void**     gpBloodPoolTex;
static uint32_t*  g_timeMs;
static void  (*AddBlood)(void*, CVector&, CVector&, int, float);
static void  (*AddPermanentShadow)(unsigned char, void*, CVector*, float, float, float, float,
                                   short, unsigned char, unsigned char, unsigned char,
                                   float, uint32_t, float);
static float (*FindGroundZ)(float, float, float, bool*, void**);
static int   (*GetPedRef)(void*);
static void* (*GetPed)(int);

struct Drop  { bool used, visible; CVector pos, vel; float groundZ, life, trail; };
struct Wound { int ref; float height, power; uint32_t until, next, deadSince, nextPool; int poolStep; };
static Drop  drops[MAX_DROPS];
static Wound wounds[MAX_WOUNDS];
static uint32_t lastTime, lastStain;

static float Rnd(float a, float b) { return a + (b - a) * (rand() / (float)RAND_MAX); }

static CVector EntityPos(void* e)
{
    uintptr_t p = (uintptr_t)e;
    uintptr_t mat = *(uintptr_t*)(p + 0x14);
    return *(CVector*)(mat ? mat + 0x30 : p + 0x4);
}

static void Stain(CVector pos, float size, uint32_t ms)
{
    if (!gpBloodPoolTex || !*gpBloodPoolTex) return;
    AddPermanentShadow(1, *gpBloodPoolTex, &pos, size, 0.0f, 0.0f, -size,
                       200, 120, 0, 0, 4.0f, ms, 1.0f);
}

static void SpawnDrops(const CVector& from, const CVector& dir, int count, float speed)
{
    bool found = false;
    float ground = FindGroundZ(from.x, from.y, from.z, &found, nullptr);
    if (!found) return;

    for (int i = 0; i < MAX_DROPS && count > 0; ++i)
    {
        Drop& d = drops[i];
        if (d.used) continue;
        --count;
        d.used = true;
        d.visible = (i % 3) == 0;   // hemat partikel
        d.pos = from;
        d.vel.x = dir.x * speed * Rnd(0.4f, 1.3f) + Rnd(-0.6f, 0.6f);
        d.vel.y = dir.y * speed * Rnd(0.4f, 1.3f) + Rnd(-0.6f, 0.6f);
        d.vel.z = Rnd(0.2f, 1.8f) * (speed / SPRAY_SPEED);
        d.groundZ = ground;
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

DECL_HOOKv(ComputeDamage, DamageCalc* self, void* ped, DamageResponse* resp, bool speak)
{
    ComputeDamage(self, ped, resp, speak);
    if (!ped || resp->health <= 0.0f) return;

    int count; float speed, power;
    if (!WeaponProfile(self->weapon, count, speed, power)) return;

    float height = 0.2f;                               // torso/lengan
    if (self->piece == 9) { height = 0.65f; count = count * 3 / 2; power *= 1.5f; }
    else if (self->piece == 7 || self->piece == 8) height = -0.4f;
    else if (self->piece == 4) height = 0.0f;

    CVector pos = EntityPos(ped);
    CVector dir = {0.0f, 0.0f, 0.0f};
    if (self->damager && self->damager != ped)
    {
        CVector a = EntityPos(self->damager);
        float dx = pos.x - a.x, dy = pos.y - a.y;
        float len = sqrtf(dx * dx + dy * dy);
        if (len > 0.01f) { dir.x = dx / len; dir.y = dy / len; }
    }
    pos.z += height;

    AddBlood(g_fx, pos, dir, count / 2, 0.6f);
    SpawnDrops(pos, dir, (int)(count * BLOOD_AMOUNT), speed);
    if (power > 0.0f) AddWound(ped, height, power);
}

static void UpdateDrops(float dt, uint32_t now)
{
    for (Drop& d : drops)
    {
        if (!d.used) continue;
        d.vel.z -= GRAVITY * dt;
        float drag = 1.0f - 0.8f * dt;
        d.vel.x *= drag; d.vel.y *= drag;
        d.pos.x += d.vel.x * dt; d.pos.y += d.vel.y * dt; d.pos.z += d.vel.z * dt;
        d.life -= dt;
        d.trail -= dt;

        if (d.visible && d.trail <= 0.0f)
        {
            AddBlood(g_fx, d.pos, d.vel, 1, 0.5f);
            d.trail = 0.08f;
        }
        if (d.pos.z <= d.groundZ)
        {
            // dibatasi karena slot shadow permanen game sedikit
            if (now - lastStain >= 90)
            {
                CVector g = {d.pos.x, d.pos.y, d.groundZ + 0.1f};
                Stain(g, Rnd(0.07f, 0.18f), STAIN_MS);
                lastStain = now;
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
        float health = *(float*)((uintptr_t)ped + OFF_HEALTH);

        if (health <= 0.0f)  // genangan melebar
        {
            if (!w.deadSince) { w.deadSince = now; w.nextPool = now + 1500; }
            if (now >= w.nextPool && w.poolStep < 4)
            {
                bool found = false;
                float gz = FindGroundZ(pos.x, pos.y, pos.z + 0.5f, &found, nullptr);
                if (found)
                {
                    CVector g = {pos.x, pos.y, gz + 0.1f};
                    Stain(g, 0.25f + 0.15f * w.poolStep, STAIN_MS + 5000);
                }
                ++w.poolStep;
                w.nextPool = now + 900;
            }
            if (w.poolStep >= 4) w.until = 0;
        }
        else if (now >= w.next)  // menetes, jejak saat berjalan
        {
            CVector from = {pos.x + Rnd(-0.1f, 0.1f), pos.y + Rnd(-0.1f, 0.1f), pos.z + w.height};
            CVector none = {0.0f, 0.0f, 0.0f};
            SpawnDrops(from, none, 1, 0.2f);
            float rate = w.power * (health < 30.0f ? 2.0f : 1.0f);
            w.next = now + (uint32_t)(700.0f / fmaxf(rate, 0.3f));
        }
    }
}

DECL_HOOKv(GameProcess)
{
    GameProcess();
    uint32_t now = *g_timeMs;
    if (now < lastTime)   // load game: reset
    {
        for (Drop& d : drops) d.used = false;
        for (Wound& w : wounds) w.until = 0;
        lastStain = 0;
    }
    float dt = (now - lastTime) * 0.001f;
    lastTime = now;
    if (dt <= 0.0f) return;   // pause
    if (dt > 0.05f) dt = 0.05f;
    UpdateDrops(dt, now);
    UpdateWounds(now);
}

ON_MOD_LOAD()
{
    logger->SetTag("DynBlood");
    void* h = aml->GetLibHandle("libGTASA.so");
    if (!h) { logger->Error("libGTASA.so tidak ditemukan"); return; }

    bool ok = true;
#define SYM(var, name) \
    *(void**)&var = (void*)aml->GetSym(h, name); \
    if (!var) { logger->Error("Simbol hilang: %s", name); ok = false; }

    SYM(g_fx,               "g_fx");
    SYM(gpBloodPoolTex,     "gpBloodPoolTex");
    SYM(g_timeMs,           "_ZN6CTimer22m_snTimeInMillisecondsE");
    SYM(AddBlood,           "_ZN4Fx_c8AddBloodER7CVectorS1_if");
    SYM(AddPermanentShadow, "_ZN8CShadows18AddPermanentShadowEhP9RwTextureP7CVectorffffshhhfjf");
    SYM(FindGroundZ,        "_ZN6CWorld21FindGroundZFor3DCoordEfffPbPP7CEntity");
    SYM(GetPedRef,          "_ZN6CPools9GetPedRefEP4CPed");
    SYM(GetPed,             "_ZN6CPools6GetPedEi");

    void* dmg  = (void*)aml->GetSym(h, "_ZN28CPedDamageResponseCalculator21ComputeDamageResponseEP4CPedR18CPedDamageResponseb");
    void* proc = (void*)aml->GetSym(h, "_ZN5CGame7ProcessEv");
    if (!ok || !dmg || !proc) { logger->Error("Mod dibatalkan"); return; }

    HOOK(ComputeDamage, dmg);
    HOOK(GameProcess, proc);
    logger->Info("Mod aktif");
}
