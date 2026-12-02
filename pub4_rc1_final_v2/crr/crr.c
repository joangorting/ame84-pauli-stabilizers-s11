/* Joan c272: full rerun of Statement V case (c) on ARM64 with FE_UPWARD.  Trusted part: jg3's certifier (replay_cuda_leaves_macbook_feupward.c, 2e9618d6..., barrier changed), outs(), the partition and the volume count.
   Untrusted: bb8.c screening code that proposes a permutation. */
/*
 * replay_cuda_leaves_macbook_feupward.c
 * Independent cross-architecture Apple Silicon ARM64 hardware FE_UPWARD verifier
 * for certified Statement V Case (c) leaves exported by the Colab CUDA GPU solver.
 *
 * Compile: clang -O2 -ffp-contract=off -frounding-math -Wall -Wextra -Werror \
 *          replay_cuda_leaves_macbook_feupward.c -lm -o replay_cuda_leaves_macbook_feupward
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fenv.h>
#include <unistd.h>
#include <time.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <stdatomic.h>
#include "cl6_tables.h"

#pragma STDC FENV_ACCESS ON

static const double T_DY = 27146.0 / 65536.0;
static const double CERT_MARG = 1e-7;
static const double SQRT27_DN = 5.196152422706631; /* 5.196152422706631^2 < 27 */

static inline double bar(double x) { __asm__ __volatile__("":"+w"(x)); return x; } /* Joan c272: register barrier instead of a volatile store */
static inline double add_up(double a, double b) { return bar(a + b); }
static inline double mul_up(double a, double b) { return bar(a * b); }
static inline double div_up(double a, double b) { return bar(a / b); }
static inline double sqrt_up(double a) {
    if (a <= 0.0) return 0.0;
    double r = bar(sqrt(a));
    while (-mul_up(-r, r) < a) r = nextafter(r, INFINITY);
    return r;
}

typedef struct { double neg_lo, hi; } Iv;
static inline Iv iv_ex(double x) { Iv r = {-x, x}; return r; }
static inline Iv iv_add(Iv a, Iv b) { Iv r = {add_up(a.neg_lo, b.neg_lo), add_up(a.hi, b.hi)}; return r; }
static inline Iv iv_neg(Iv a) { Iv r = {a.hi, a.neg_lo}; return r; }
static inline double iv_abs_hi(Iv a) { return (a.hi > a.neg_lo) ? a.hi : a.neg_lo; }
static inline Iv iv_scale(double s, Iv a) {
    if (s >= 0.0) { Iv r = {mul_up(s, a.neg_lo), mul_up(s, a.hi)}; return r; }
    else { double ns = -s; Iv r = {mul_up(ns, a.hi), mul_up(ns, a.neg_lo)}; return r; }
}
static inline Iv iv_mul(Iv a, Iv b) {
    double al = -a.neg_lo, ah = a.hi, bl = -b.neg_lo, bh = b.hi;
    double p1 = mul_up(al, bl), p2 = mul_up(al, bh), p3 = mul_up(ah, bl), p4 = mul_up(ah, bh);
    double hi = p1; if (p2 > hi) hi = p2; if (p3 > hi) hi = p3; if (p4 > hi) hi = p4;
    double q1 = mul_up(a.neg_lo, bl), q2 = mul_up(a.neg_lo, bh), q3 = mul_up(-ah, bl), q4 = mul_up(-ah, bh);
    double nlo = q1; if (q2 > nlo) nlo = q2; if (q3 > nlo) nlo = q3; if (q4 > nlo) nlo = q4;
    Iv r = {nlo, hi}; return r;
}

typedef struct { double c[15]; double lb; uint32_t depth; uint32_t perm_idx; } SampleLeaf;
typedef struct { double c[15], h[15]; } Box15;

static unsigned char PAIR_TYPE[225];
static unsigned short PAIR_E24_MASK[225];
static unsigned char S6_PAIR[720][15];

static void init_tables(void) {
    for (int ex = 0; ex < 15; ex++) {
        int mx = (1 << CL6_EDGE_I[ex]) | (1 << CL6_EDGE_J[ex]);
        for (int ey = 0; ey < 15; ey++) {
            int my = (1 << CL6_EDGE_I[ey]) | (1 << CL6_EDGE_J[ey]);
            int pair = ex * 15 + ey;
            int pc = __builtin_popcount(mx ^ my);
            PAIR_TYPE[pair] = (pc == 0) ? 2 : (pc == 2) ? 1 : 0;
            unsigned short m24 = 0;
            for (int e = 0; e < 15; e++) {
                int dst = CL6_A_PERM[pair][1 + e];
                if (dst >= 16 && dst <= 30) m24 |= (unsigned short)(1u << e);
            }
            PAIR_E24_MASK[pair] = m24;
        }
    }
    int p[6] = {0,1,2,3,4,5}, idx = 0;
    while (1) {
        for (int ex = 0; ex < 15; ex++) {
            int ey = CL6_EDGE_ID[p[CL6_EDGE_I[ex]]][p[CL6_EDGE_J[ex]]];
            S6_PAIR[idx][ex] = (unsigned char)(ex * 15 + ey);
        }
        idx++;
        int i = 4; while (i >= 0 && p[i] >= p[i+1]) i--;
        if (i < 0) break;
        int j = 5; while (p[j] <= p[i]) j--;
        int t = p[i]; p[i] = p[j]; p[j] = t;
        for (int a = i + 1, b = 5; a < b; a++, b--) { t = p[a]; p[a] = p[b]; p[b] = t; }
    }
}

static void h_from_depth(uint32_t depth, double h[15]) {
    for (int e = 0; e < 6; e++)  h[e] = 0.5 * T_DY;
    for (int e = 6; e < 15; e++) h[e] = T_DY;
    for (uint32_t d = 0; d < depth; d++) {
        int best = 0; double bh = h[0];
        for (int e = 1; e < 15; e++) if (h[e] > bh) { bh = h[e]; best = e; }
        h[best] *= 0.5;
    }
}

typedef struct {
    Iv W0[32];
    Iv U[15][8];
    Iv V4[45], V6[45];
    double absW0[32];
    double h2[15];
    double w1_4, w1_6;
    double w2_4, w2_6, w2_tot;
    double w3_6;
    double ew_w1_g4[15];
    double T3_global;
} Jet15G;

static void compute_jet15_g(const Box15 *b, Jet15G *jet) {
    jet->W0[0] = iv_ex(1.0);
    for (int e = 0; e < 15; e++) jet->W0[1 + e] = iv_ex(b->c[e]);
    for (int c = 0; c < 15; c++) {
        Iv acc = iv_ex(0.0);
        for (int t = 0; t < 3; t++) {
            Iv prod = iv_mul(jet->W0[1 + CL6_PF4_E1[c][t]], jet->W0[1 + CL6_PF4_E2[c][t]]);
            if (CL6_PF4_SG[c][t] < 0) prod = iv_neg(prod);
            acc = iv_add(acc, prod);
        }
        jet->W0[16 + c] = acc;
    }
    Iv acc6 = iv_ex(0.0);
    for (int t = 0; t < 5; t++) {
        Iv prod = iv_mul(jet->W0[1 + CL6_PF6_E[t]], jet->W0[CL6_PF6_G4[t]]);
        if (CL6_PF6_SG[t] < 0) prod = iv_neg(prod);
        acc6 = iv_add(acc6, prod);
    }
    jet->W0[31] = acc6;
    for (int i = 0; i < 32; i++) jet->absW0[i] = iv_abs_hi(jet->W0[i]);
    for (int e = 0; e < 15; e++) {
        for (int k = 0; k < 8; k++) {
            Iv val = jet->W0[CL6_U_SRC[e][k]];
            jet->U[e][k] = (CL6_U_SG[e][k] < 0) ? iv_neg(val) : val;
        }
    }
    for (int p = 0; p < 45; p++) {
        jet->V4[p] = (CL6_V_SG4[p] < 0) ? iv_ex(-1.0) : iv_ex(1.0);
        Iv val = jet->W0[CL6_V_SRC2[p]];
        jet->V6[p] = (CL6_V_SG6[p] < 0) ? iv_neg(val) : val;
    }

    double k2_hi = 0.0, pf4_sq_hi = 0.0, D2_hi = 0.0;
    for (int e = 0; e < 15; e++) {
        double ak = jet->absW0[1 + e];
        k2_hi = add_up(k2_hi, mul_up(ak, ak));
        double ap = jet->absW0[16 + e];
        pf4_sq_hi = add_up(pf4_sq_hi, mul_up(ap, ap));
        jet->h2[e] = mul_up(b->h[e], b->h[e]);
        D2_hi = add_up(D2_hi, jet->h2[e]);
    }
    double pf6_hi = jet->absW0[31];
    double det_hi = add_up(1.0, add_up(k2_hi, add_up(pf4_sq_hi, mul_up(pf6_hi, pf6_hi))));
    double D = sqrt_up(D2_hi);
    double D4_hi = mul_up(D2_hi, D2_hi);

    double w1_4_sq = mul_up(div_up(4.0, 3.0), mul_up(D2_hi, k2_hi));
    double ew_g4 = 0.0;
    for (int c = 0; c < 15; c++) {
        double s = 0.0;
        for (int t = 0; t < 3; t++) {
            int e1 = CL6_PF4_E1[c][t], e2 = CL6_PF4_E2[c][t];
            s = add_up(s, add_up(mul_up(b->h[e1], jet->absW0[1 + e2]), mul_up(jet->absW0[1 + e1], b->h[e2])));
        }
        jet->ew_w1_g4[c] = s;
        ew_g4 = add_up(ew_g4, mul_up(s, s));
    }
    if (ew_g4 < w1_4_sq) w1_4_sq = ew_g4;
    jet->w1_4 = sqrt_up(w1_4_sq);

    double w1_6 = 0.0;
    for (int e = 0; e < 15; e++) w1_6 = add_up(w1_6, mul_up(b->h[e], jet->absW0[16 + e]));
    jet->w1_6 = w1_6;

    double w2_4_sq = div_up(D4_hi, 3.0);
    double p4_hi[15], ew_w2_4 = 0.0, ew_w2_6 = 0.0;
    for (int c = 0; c < 15; c++) {
        double s = 0.0;
        for (int t = 0; t < 3; t++) s = add_up(s, mul_up(b->h[CL6_PF4_E1[c][t]], b->h[CL6_PF4_E2[c][t]]));
        p4_hi[c] = s;
        ew_w2_4 = add_up(ew_w2_4, mul_up(s, s));
        ew_w2_6 = add_up(ew_w2_6, mul_up(s, jet->absW0[1 + c]));
    }
    if (ew_w2_4 < w2_4_sq) w2_4_sq = ew_w2_4;
    jet->w2_4 = sqrt_up(w2_4_sq);
    double cs_w2_6 = mul_up(jet->w2_4, sqrt_up(k2_hi));
    jet->w2_6 = (ew_w2_6 < cs_w2_6) ? ew_w2_6 : cs_w2_6;
    jet->w2_tot = sqrt_up(add_up(w2_4_sq, mul_up(jet->w2_6, jet->w2_6)));

    double w3 = div_up(mul_up(D2_hi, D), SQRT27_DN);
    double ew_w3 = 0.0;
    for (int t = 0; t < 5; t++) ew_w3 = add_up(ew_w3, mul_up(b->h[CL6_PF6_E[t]], p4_hi[CL6_PF6_E[t]]));
    jet->w3_6 = (ew_w3 < w3) ? ew_w3 : w3;

    double w0 = sqrt_up(det_hi);
    double w1 = sqrt_up(add_up(D2_hi, add_up(w1_4_sq, mul_up(w1_6, w1_6))));
    double tg = add_up(mul_up(w0, jet->w3_6), add_up(mul_up(w1, jet->w2_tot),
                add_up(mul_up(w1, jet->w3_6), mul_up(jet->w2_tot, jet->w3_6))));
    jet->T3_global = add_up(mul_up(2.0, tg), add_up(mul_up(jet->w2_tot, jet->w2_tot), mul_up(jet->w3_6, jet->w3_6)));
}

static inline double pair_T3_hi(const Box15 *b, const Jet15G *jet, int pair) {
    int ty = PAIR_TYPE[pair];
    int cp = CL6_A_PERM[pair][31];
    double w3 = jet->w3_6;
    double t03 = mul_up(jet->absW0[cp], w3);
    double t12, t13, t22, t23, t33;
    if (ty == 2) {
        t12 = add_up(mul_up(jet->w1_4, jet->w2_4), mul_up(jet->w1_6, jet->w2_6));
        t13 = mul_up(jet->w1_6, w3);
        t22 = add_up(mul_up(jet->w2_4, jet->w2_4), mul_up(jet->w2_6, jet->w2_6));
        t23 = mul_up(jet->w2_6, w3);
        t33 = mul_up(w3, w3);
    } else if (ty == 1) {
        unsigned short m24 = PAIR_E24_MASK[pair];
        double d24_sq = 0.0;
        for (int e = 0; e < 15; e++) if (m24 & (1u << e)) d24_sq = add_up(d24_sq, jet->h2[e]);
        double d24 = sqrt_up(d24_sq);
        t12 = add_up(mul_up(d24, jet->w2_4), add_up(mul_up(jet->w1_4, jet->w2_tot), mul_up(jet->w1_6, jet->w2_4)));
        double w1_cp = (jet->ew_w1_g4[cp - 16] < jet->w1_4) ? jet->ew_w1_g4[cp - 16] : jet->w1_4;
        t13 = mul_up(w1_cp, w3);
        t22 = mul_up(jet->w2_tot, jet->w2_tot);
        t23 = mul_up(jet->w2_4, w3);
        t33 = 0.0;
    } else {
        unsigned short m24 = PAIR_E24_MASK[pair];
        double d24_sq = 0.0;
        for (int e = 0; e < 15; e++) if (m24 & (1u << e)) d24_sq = add_up(d24_sq, jet->h2[e]);
        double d24 = sqrt_up(d24_sq);
        double hcp = b->h[cp - 1];
        t12 = add_up(mul_up(d24, jet->w2_4), add_up(mul_up(hcp, jet->w2_6), mul_up(jet->w1_4, jet->w2_4)));
        t13 = mul_up(hcp, w3);
        t22 = mul_up(jet->w2_4, jet->w2_4);
        t23 = 0.0;
        t33 = 0.0;
    }
    double T = add_up(mul_up(2.0, add_up(t03, add_up(t12, add_up(t13, t23)))), add_up(t22, t33));
    return (T < jet->T3_global) ? T : jet->T3_global;
}

static double eval_minor_lb_g(const Box15 *b, const Jet15G *jet, int pair, double T3_p) {
    const unsigned char *perm = CL6_A_PERM[pair];
    const signed char *sign = CL6_A_SIGN[pair];

    Iv N0 = iv_ex(0.0);
    for (int i = 0; i < 32; i++) {
        Iv prod = iv_mul(jet->W0[i], jet->W0[perm[i]]);
        if (sign[i] < 0) prod = iv_neg(prod);
        N0 = iv_add(N0, prod);
    }
    int neg = (0.5 * (N0.hi - N0.neg_lo) < 0.0);
    Iv val = neg ? iv_neg(N0) : N0;
    if (-val.neg_lo <= T3_p) return -add_up(val.neg_lo, T3_p);

    Iv AW0[32];
    for (int i = 0; i < 32; i++) {
        Iv v = jet->W0[perm[i]];
        AW0[i] = (sign[i] < 0) ? iv_neg(v) : v;
    }
    Iv G[15], H[15][15], U_dense[15][32];
    memset(U_dense, 0, sizeof(U_dense));
    for (int e = 0; e < 15; e++) {
        double he = b->h[e];
        Iv g_acc = iv_ex(0.0);
        for (int k = 0; k < 8; k++) {
            int dst = CL6_U_DST[e][k];
            Iv uval = iv_scale(he, jet->U[e][k]);
            U_dense[e][dst] = uval;
            g_acc = iv_add(g_acc, iv_mul(AW0[dst], uval));
        }
        g_acc = iv_scale(2.0, g_acc);
        G[e] = neg ? iv_neg(g_acc) : g_acc;
    }
    for (int e = 0; e < 15; e++) {
        int pdsts[8], sgns[8]; Iv uvals[8];
        for (int k = 0; k < 8; k++) {
            int d = CL6_U_DST[e][k];
            pdsts[k] = perm[d]; sgns[k] = sign[d]; uvals[k] = U_dense[e][d];
        }
        for (int f = e; f < 15; f++) {
            Iv acc = iv_ex(0.0);
            for (int k = 0; k < 8; k++) {
                Iv uf = U_dense[f][pdsts[k]];
                if (uf.hi != 0.0 || uf.neg_lo != 0.0) {
                    Iv prod = iv_mul(uvals[k], uf);
                    if (sgns[k] < 0) prod = iv_neg(prod);
                    acc = iv_add(acc, prod);
                }
            }
            if (f > e) {
                int di = CL6_DISJ[e][f];
                if (di >= 0) {
                    double hef = mul_up(b->h[e], b->h[f]);
                    Iv t4 = iv_mul(AW0[CL6_V_DST4[di]], jet->V4[di]);
                    Iv t6 = iv_mul(AW0[31], jet->V6[di]);
                    acc = iv_add(acc, iv_scale(hef, iv_add(t4, t6)));
                }
            }
            acc = iv_scale(2.0, acc);
            if (neg) acc = iv_neg(acc);
            H[e][f] = acc; H[f][e] = acc;
        }
    }

    int rem[15]; for (int i = 0; i < 15; i++) rem[i] = i;
    int nrem = 15, changed = 1;
    while (changed && nrem > 0) {
        changed = 0;
        for (int a = 0; a < nrem; a++) {
            int i = rem[a];
            double hsum = 0.0;
            for (int bi = 0; bi < nrem; bi++) hsum = add_up(hsum, iv_abs_hi(H[i][rem[bi]]));
            int pm = (add_up(G[i].neg_lo, hsum) <= 0.0);
            int nm = (add_up(G[i].hi, hsum) <= 0.0);
            if (pm || nm) {
                double yi = pm ? -1.0 : 1.0;
                val = iv_add(val, iv_add(iv_scale(yi, G[i]), iv_scale(0.5, H[i][i])));
                for (int bi = 0; bi < nrem; bi++) {
                    int j = rem[bi];
                    if (j != i) G[j] = iv_add(G[j], iv_scale(yi, H[i][j]));
                }
                rem[a] = rem[--nrem]; a--; changed = 1;
            }
        }
    }
    double rem_hi = T3_p;
    for (int a = 0; a < nrem; a++) {
        int i = rem[a];
        rem_hi = add_up(rem_hi, iv_abs_hi(G[i]));
        if (H[i][i].neg_lo > 0.0) rem_hi = add_up(rem_hi, mul_up(0.5, H[i][i].neg_lo));
        for (int bi = a + 1; bi < nrem; bi++) rem_hi = add_up(rem_hi, iv_abs_hi(H[i][rem[bi]]));
    }
    return -add_up(val.neg_lo, rem_hi);
}

static double certify_box_arm64(const Box15 *b, uint32_t pi) {
    if (fegetround() != FE_UPWARD) return -1e9;
    Jet15G jet;
    compute_jet15_g(b, &jet);
    double mn = 1e30;
    for (int i = 0; i < 15; i++) {
        int pair = S6_PAIR[pi][i];
        double lb = eval_minor_lb_g(b, &jet, pair, pair_T3_hi(b, &jet, pair));
        if (lb < mn) mn = lb;
    }
    return mn;
}


/* ---------- untrusted screen (from bb8.c) ---------- */
typedef uint64_t u64; static u64 s[2]; static inline u64 rn(void){u64 a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;} static double ur(void){return 2*((rn()>>11)*0x1p-53)-1;}
static int PA[15],PB[15],ID[6][6],EM[15],EI[64],TV[32]; /* EI: even subset -> 0..31 */
typedef struct{ double c[15],h[15]; } Cell;
static int ms(int a,int b){ int n=0; for(int i=0;i<6;i++) if(a>>i&1) n+=__builtin_popcount(b&((1<<i)-1)); return n&1?-1:1; }
static int rev(int t){ int k=__builtin_popcount(t); return (k*(k-1)/2)&1?-1:1; }
static double SG[15][15][32]; static int PX[15][15][32]; static double DSd[15][32]; static int DI[15][32]; static int PR[45][6]; static double PS4[45],PS6[45]; static int np45=0;
static int SUP[15][8];
static void tables(void){ int n=0; for(int a=0;a<6;a++) for(int b=a+1;b<6;b++){ PA[n]=a; PB[n]=b; EM[n]=1<<a|1<<b; ID[a][b]=ID[b][a]=n++; } n=0; for(int t=0;t<64;t++) if(!(__builtin_popcount(t)&1)){ EI[t]=n; TV[n++]=t; }
  for(int x=0;x<15;x++) for(int y=0;y<15;y++) for(int i=0;i<32;i++){ int t=TV[i],u=t^EM[x]^EM[y]; int q=rev(EM[x])*ms(EM[x],t); int p=EM[x]^t; q*=ms(p,EM[y]); p^=EM[y]; q*=rev(u)*ms(p,u); SG[x][y][i]=q; PX[x][y][i]=EI[u]; }
  for(int e=0;e<15;e++) for(int i=0;i<32;i++){ int t=TV[i]; if((t&EM[e])==EM[e]){ DSd[e][i]=ms(EM[e],t^EM[e]); DI[e][i]=EI[t^EM[e]]; } else { DSd[e][i]=0; DI[e][i]=0; } }
  for(int e=0;e<15;e++){ int q=0; for(int i=0;i<32;i++) if(DSd[e][i]!=0) SUP[e][q++]=i; if(q!=8) abort(); }
  for(int e=0;e<15;e++) for(int f=e+1;f<15;f++) if(!(EM[e]&EM[f])){ int q=EM[e]|EM[f],g=63^q; PR[np45][0]=e; PR[np45][1]=f; PR[np45][2]=EI[q]; PR[np45][3]=EI[g]; PS4[np45]=ms(EM[e],q^EM[e])*1.0; PS6[np45]=ms(EM[e],63^EM[e])*(double)ms(EM[f],g); np45++; } }
static double V[32],DV[15][32],D0,T3,hh[15]; static double DVT[32][16] __attribute__((aligned(64)));
static void pfs(const double*c,double*v){ double w[64]; memset(w,0,sizeof w); w[0]=1; for(int t=1;t<64;t++){ if(__builtin_popcount(t)&1) continue; int a=__builtin_ctz(t); double z=0; for(int b=a+1;b<6;b++) if(t>>b&1){ int e=ID[a][b]; z+=DSd[e][EI[t]]*c[e]*w[t^EM[e]]; } w[t]=z; } for(int i=0;i<32;i++) v[i]=w[TV[i]]; }
extern double ALx; static double cN[15][15],cL[15][15],lbv[15][15],cG[15][15][15]; static int st1[15][15],st2[15][15],stamp=0; static double wG[15]; static int wantG=0; static double FILT=0.6,AL=0.85,SK=0.0;
static inline void first(int x,int y){ if(st1[x][y]==stamp) return; st1[x][y]=stamp; const double*S=SG[x][y]; const int*P=PX[x][y]; double N=0,g[16]={0}; for(int i=0;i<32;i++){ double u=S[i]*V[P[i]]; N+=u*V[i]; for(int e=0;e<16;e++) g[e]+=u*DVT[i][e]; } double iD=(N<0?-1.:1.)/D0; cN[x][y]=N*iD; double L=0; for(int e=0;e<15;e++){ double z=g[e]*2*iD*hh[e]; cG[x][y][e]=z; L+=fabs(z); } cL[x][y]=L; }
static double TP(int x,int y); static double bound(int x,int y){ if(st2[x][y]==stamp&&!wantG) return lbv[x][y]; first(x,y); double N=cN[x][y],L=cL[x][y]; double T3=TP(x,y); if(!wantG&&N-FILT*L-T3<=0){ st2[x][y]=stamp; return lbv[x][y]=N-L-T3-0.3; }
  const double*S=SG[x][y]; const int*P=PX[x][y]; double H[16][16] __attribute__((aligned(64))),G[16],z0=0; for(int i=0;i<32;i++) z0+=S[i]*V[P[i]]*V[i]; double iD2=2*(z0<0?-1.:1.)/D0;
  for(int e=0;e<15;e++){ double*r=H[e]; for(int f=0;f<16;f++) r[f]=0; for(int q=0;q<8;q++){ int i=SUP[e][q]; double d=DV[e][i]*S[i]; const double*w=DVT[P[i]]; for(int f=0;f<16;f++) r[f]+=d*w[f]; } }
  for(int k=0;k<45;k++){ int e=PR[k][0],f=PR[k][1]; double z=PS4[k]*S[PR[k][2]]*V[P[PR[k][2]]]+PS6[k]*V[PR[k][3]]*S[31]*V[P[31]]; H[e][f]+=z; H[f][e]+=z; }
  for(int e=0;e<15;e++){ double d=iD2*hh[e]; for(int f=0;f<15;f++) H[e][f]*=d*hh[f]; } memcpy(G,cG[x][y],15*sizeof(double));
  if(wantG) for(int e=0;e<15;e++){ wG[e]=fabs(G[e]); for(int f=0;f<15;f++) wG[e]+=0.5*fabs(H[e][f]); }
  double val=N,rs[15]; for(int e=0;e<15;e++){ double r=0; for(int f=0;f<15;f++) r+=fabs(H[e][f]); rs[e]=r; } int act[15],na=15; for(int e=0;e<15;e++) act[e]=e;
  for(int ch=1;ch&&na;){ ch=0; for(int i=0;i<na;i++){ int e=act[i]; if(fabs(G[e])>rs[e]*(1+1e-12)+1e-14){ double yv=G[e]>0?-1:1; val+=G[e]*yv+0.5*H[e][e]; act[i]=act[--na]; for(int j=0;j<na;j++){ int f=act[j]; G[f]+=H[f][e]*yv; rs[f]-=fabs(H[f][e]); } ch=1; i--; } } }
  for(int i=0;i<na;i++){ int e=act[i]; val-=fabs(G[e]); if(H[e][e]<0) val+=0.5*H[e][e]; for(int j=i+1;j<na;j++) val-=fabs(H[e][act[j]]); }
  st2[x][y]=stamp; return lbv[x][y]=val-T3; }
static int bestp[6]; static double bestv;
/* cheap choice of a good permutation for splitting: maximise min (N-0.8 L) */
static void bst(int i,int used,double cur,int*p){ if(cur<=bestv) return; if(i==6){ bestv=cur; memcpy(bestp,p,24); return; } for(int k=0;k<6;k++) if(!(used>>k&1)){ double c=cur; for(int j=0;j<i&&c>bestv;j++){ int x=ID[j][i],y=ID[p[j]][k]; first(x,y); double v=cN[x][y]-AL*cL[x][y]; if(v<c) c=v; } if(c>bestv){ p[i]=k; bst(i+1,used|1<<k,c,p); } } }
static void setup(const Cell*x){ stamp++; pfs(x->c,V); D0=0; for(int t=0;t<32;t++) D0+=V[t]*V[t]; double d2=0,k2=0; for(int e=0;e<15;e++){ hh[e]=x->h[e]; d2+=hh[e]*hh[e]; k2+=x->c[e]*x->c[e]; for(int t=0;t<32;t++) DV[e][t]=DSd[e][t]*V[DI[e][t]]; for(int t=0;t<32;t++) DVT[t][e]=DV[e][t]; } double p4=0; for(int t=0;t<32;t++) if(__builtin_popcount(TV[t])==4) p4+=V[t]*V[t];
  double w0=sqrt(D0),w1=sqrt(d2*(1+2*k2+p4)),w2=d2/sqrt(3)*sqrt(1+k2),w3=d2*sqrt(d2)/sqrt(27); T3=(2*(w0*w3+w1*w2+w1*w3+w2*w3)+w2*w2+w3*w3)/D0*(1+1e-12); }

#define MARGS 1e-7
static Jet15G JT; static Box15 BX; static double TPv[15][15]; static int TPs[15][15]; static double TP(int x,int y){ if(TPs[x][y]!=stamp){ TPs[x][y]=stamp; TPv[x][y]=pair_T3_hi(&BX,&JT,x*15+y)/D0; } return TPv[x][y]; }
static double DH[61][15]; static int DS[61]; static unsigned char TRI[20][3];
/* domain test, dyadic centres and half-widths, rounding upward; same conditions as jg3's d_is_outside_wave */
static int outs(const double*c,const double*h){ double c0=add_up(c[0],h[0]); for(int e=0;e<4;e++) if(add_up(c[e],h[e])< -add_up(-c[e+1],h[e+1])) return 1; if(c0< -add_up(-c[5],h[5])) return 1; double a[15]; for(int e=0;e<6;e++){ double l=-add_up(-c[e],h[e]); a[e]=l>0?l:0; } for(int e=6;e<15;e++){ double l=-add_up(-fabs(c[e]),h[e]); if(l>c0) return 1; a[e]=l>0?l:0; } for(int t=0;t<20;t++){ double z=-add_up(-a[TRI[t][0]],add_up(-a[TRI[t][1]],-a[TRI[t][2]])); if(z>1.0) return 1; } return 0; }
typedef struct{ u64 nodes,cert,out,fail,vol_bad,rej,tried; int maxd; double minb; } St; typedef struct{ atomic_long next,done; St st[64]; } Sh; static Sh*sh;
static int scrn(const int*p){ /* untrusted: all 15 approximate bounds positive? */ double m=1e9; for(int i=0;i<6;i++) for(int j=i+1;j<6;j++){ int x=ID[i][j],y=ID[p[i]][p[j]]; first(x,y); double v=cN[x][y]-TP(x,y); if(v<=0) return 0; if(v<m) m=v; } for(int i=0;i<6;i++) for(int j=i+1;j<6;j++) if(bound(ID[i][j],ID[p[i]][p[j]])<=1.5e-7) return 0; return 1; }
/* TRUSTED: jg3's certifier on the 15 minors of permutation p; returns min lower bound of |N| (not divided by det) */
static double certp(const int*p,double cut){ double mn=1e30; for(int i=0;i<6;i++) for(int j=i+1;j<6;j++){ int pr=ID[i][j]*15+ID[p[i]][p[j]]; double lb=eval_minor_lb_g(&BX,&JT,pr,pair_T3_hi(&BX,&JT,pr)); if(lb<mn){ mn=lb; if(mn<=cut) return mn; } } return mn; }
static u64 rec(const double*c,int d,const int*hint,St*t){ t->nodes++; if(d>t->maxd) t->maxd=d; const double*h=DH[d]; u64 v=1ull<<(60-d); if(outs(c,h)){ t->out++; return v; }
  memcpy(BX.c,c,120); memcpy(BX.h,h,120); compute_jet15_g(&BX,&JT); Cell x; memcpy(x.c,c,120); memcpy(x.h,h,120); setup(&x); int p[6]; memcpy(p,hint,24); int good=scrn(p); if(!good){ bestv=-1e9; int q[6]; bst(0,0,1e9,q); if(memcmp(bestp,p,24)){ memcpy(p,bestp,24); good=scrn(p); } }
  if(good){ t->tried++; double lb=certp(p,MARGS); if(lb>MARGS){ t->cert++; if(lb<t->minb) t->minb=lb; return v; } t->rej++; } if(d>=55){ t->fail++; return 0; }
  int s=DS[d]; double nh=DH[d+1][s],y[15]; memcpy(y,c,120); u64 r=0; int pp[6]; memcpy(pp,p,24); y[s]=c[s]-nh; r+=rec(y,d+1,pp,t); y[s]=c[s]+nh; r+=rec(y,d+1,pp,t); return r; }
int main(int ac,char**av){ init_tables(); tables(); if(fesetround(FE_UPWARD)) return 2; double gap=div_up(1,3)-(-div_up(-1,3)); if(!(gap>5e-17&&gap<6e-17)){ printf("rounding self-test failed\n"); return 2; }
  for(int e=0;e<15;e++) DH[0][e]=e<6?0.5*T_DY:T_DY; for(int d=0;d<60;d++){ int b=0; for(int e=1;e<15;e++) if(DH[d][e]>DH[d][b]) b=e; DS[d]=b; memcpy(DH[d+1],DH[d],120); DH[d+1][b]*=0.5; } int n=0; for(int i=0;i<6;i++) for(int j=i+1;j<6;j++) for(int k=j+1;k<6;k++){ TRI[n][0]=ID[i][j]; TRI[n][1]=ID[i][k]; TRI[n++][2]=ID[j][k]; }
  for(int e=0;e<15;e++) if(CL6_EDGE_I[e]!=PA[e]||CL6_EDGE_J[e]!=PB[e]) return 2;
  int NW=atoi(av[1]),RD=atoi(av[2]); long lim=ac>4?atol(av[4]):0,NR=1L<<RD; sh=mmap(0,sizeof(Sh),PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANON,-1,0); unsigned char*seen=mmap(0,NR,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANON,-1,0); for(int i=0;i<64;i++) sh->st[i].minb=9; time_t t0=time(0);
  for(int w=0;w<NW;w++) if(!fork()){ if(fesetround(FE_UPWARD)||fegetround()!=FE_UPWARD) _exit(3); St*t=&sh->st[w]; for(;;){ long r=atomic_fetch_add(&sh->next,1); if(r>=NR||(lim&&r>=lim)) break; u64 R=((u64)r*0x9E3779B97F4A7C15ULL)&(u64)(NR-1); /* odd multiplier: bijection mod 2^RD; checked by the seen[] array */ if(atomic_fetch_add((atomic_uchar*)&seen[R],1)) t->vol_bad++; double c[15]; for(int e=0;e<15;e++) c[e]=e<6?0.5*T_DY:0; for(int d=0;d<RD;d++){ int s=DS[d]; double nh=DH[d+1][s]; c[s]+=(R>>d&1)?nh:-nh; } static const int id[6]={0,1,2,3,4,5}; u64 v=rec(c,RD,id,t); if(v!=1ull<<(60-RD)) t->vol_bad++; atomic_fetch_add(&sh->done,1); } _exit(0); }
  fesetround(FE_TONEAREST); FILE*lg=fopen(av[3],"w"); int alive=NW,bx=0; for(;;){ int st; pid_t p; while((p=waitpid(-1,&st,WNOHANG))>0){ alive--; if(!WIFEXITED(st)||WEXITSTATUS(st)) bx++; } St a={0}; a.minb=9; for(int i=0;i<NW;i++){ St*t=&sh->st[i]; a.nodes+=t->nodes;a.cert+=t->cert;a.out+=t->out;a.fail+=t->fail;a.vol_bad+=t->vol_bad;a.rej+=t->rej;a.tried+=t->tried; if(t->maxd>a.maxd)a.maxd=t->maxd; if(t->minb<a.minb)a.minb=t->minb; } long dn=atomic_load(&sh->done); fprintf(lg,"t=%ld roots %ld/%ld nodes %llu certified %llu outside %llu fail %llu volume errors %llu screen passes rejected %llu maxdepth %d min |N| bound %.3e bad workers %d\n",(long)(time(0)-t0),dn,NR,a.nodes,a.cert,a.out,a.fail,a.vol_bad,a.rej,a.maxd,a.minb,bx); fflush(lg); if(!alive){ long one=0; for(long i=0;i<NR;i++) one+=seen[i]==1; fprintf(lg,"starting cells done exactly once: %ld of %ld\n",one,NR); int good=one==NR&&dn==NR&&!a.fail&&!a.vol_bad&&!bx; fprintf(lg,good?"RESULT: ALL CELLS CERTIFIED OR OUTSIDE (0 failures)\n":"RESULT: NOT COMPLETE\n"); fclose(lg); return !good; } sleep(lim?2:30); } }
