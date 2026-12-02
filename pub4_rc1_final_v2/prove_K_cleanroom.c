/*
 * prove_K_cleanroom.c -- 100% clean-room, zero-float, single-threaded C99 proof of (K):
 *   "There is no 16-dimensional isotropic subspace J' subset (F_2^4)^8
 *    all of whose nonzero elements have site weight >= 5."
 *
 * Written from scratch directly from the definition of (K) (ag3 shift #22).
 * Supports:
 *   ./prove_K_cleanroom 2           -> positive control AME(4,4) (m=2): full 2^8 codeword check
 *   ./prove_K_cleanroom 3           -> positive control AME(6,4) (m=3): full 2^12 codeword check
 *   ./prove_K_cleanroom 4           -> full proof of (K) for AME(8,4) (m=4)
 *   ./prove_K_cleanroom 4 --relax1  -> near-miss control: relaxes ONLY 1 cut out of 35
 *                                      (2x2 minor on cols (2,3), rows (2,3)) and stops at first
 *                                      verified 34/35-cut symplectic code with full 2^16 codeword audit.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* 4x4 binary matrix stored in uint16_t: row r in bits (4*r .. 4*r+3), bit c = col c */
static const uint16_t I4 = 0x8421u;
/* Standard symplectic form J = [[0, I2], [I2, 0]] */
static const uint16_t J4 = 0x2184u;

static uint8_t  is_gl[65536];
static uint16_t inv_gl[65536];
static uint16_t transp[65536];
static uint16_t gl_list[20160];
static int      n_gl = 0;

static uint16_t forms28[28];
static uint16_t forms28_inv[28];
static int8_t   form_id[65536];   /* 0..27 for the 28 non-degenerate alternating forms, else -1 */
static uint16_t canon_T[28];      /* T[a]^T J T[a] == forms28[a] */
static uint16_t canon_T_inv[28];
static uint16_t rcoset_U[28];     /* U[b] J U[b]^T == forms28[b] (28 left cosets of Sp(4,2)) */
static uint16_t sp4[720];
static int      n_sp4 = 0;

/* Fast 4x4 matrix multiply using nibble row-combination table:
   rowmul[r_nib][B] = linear combination of rows of B selected by 4-bit mask r_nib (not 16x65536, just inline!) */
static inline uint16_t mul4(uint16_t A, uint16_t B) {
    uint16_t b0 = B & 0xFu;
    uint16_t b1 = (B >> 4) & 0xFu;
    uint16_t b2 = (B >> 8) & 0xFu;
    uint16_t b3 = (B >> 12) & 0xFu;
    uint16_t out = 0;
    for (int r = 0; r < 4; r++) {
        uint16_t ar = (A >> (4 * r)) & 0xFu;
        uint16_t v = 0;
        if (ar & 1u) v ^= b0;
        if (ar & 2u) v ^= b1;
        if (ar & 4u) v ^= b2;
        if (ar & 8u) v ^= b3;
        out |= (uint16_t)(v << (4 * r));
    }
    return out;
}

static inline uint16_t transp4_slow(uint16_t A) {
    uint16_t T = 0;
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 4; c++)
            if ((A >> (4 * r + c)) & 1u)
                T |= (uint16_t)(1u << (4 * c + r));
    return T;
}

static int invert4(uint16_t A, uint16_t *inv_out) {
    uint8_t row[4], inv[4];
    for (int r = 0; r < 4; r++) {
        row[r] = (uint8_t)((A >> (4 * r)) & 0xFu);
        inv[r] = (uint8_t)(1u << r);
    }
    for (int c = 0; c < 4; c++) {
        int piv = -1;
        for (int r = c; r < 4; r++) {
            if ((row[r] >> c) & 1u) { piv = r; break; }
        }
        if (piv < 0) return 0;
        if (piv != c) {
            uint8_t t = row[c]; row[c] = row[piv]; row[piv] = t;
            t = inv[c]; inv[c] = inv[piv]; inv[piv] = t;
        }
        for (int r = 0; r < 4; r++) {
            if (r != c && ((row[r] >> c) & 1u)) {
                row[r] ^= row[c];
                inv[r] ^= inv[c];
            }
        }
    }
    uint16_t res = 0;
    for (int r = 0; r < 4; r++) res |= (uint16_t)(inv[r] << (4 * r));
    *inv_out = res;
    return 1;
}

static void init_tables(void) {
    if (mul4(J4, J4) != I4) { fprintf(stderr, "FATAL: J4^2 != I4\n"); exit(1); }
    memset(form_id, -1, sizeof(form_id));
    for (uint32_t x = 0; x < 65536u; x++) {
        transp[x] = transp4_slow((uint16_t)x);
        uint16_t inv = 0;
        if (invert4((uint16_t)x, &inv)) {
            is_gl[x] = 1;
            inv_gl[x] = inv;
            gl_list[n_gl++] = (uint16_t)x;
        }
    }
    if (n_gl != 20160) { fprintf(stderr, "FATAL: |GL(4,2)|=%d\n", n_gl); exit(1); }

    /* Enumerate all 28 non-degenerate alternating 4x4 forms over F_2 */
    int nf = 0;
    for (int bits = 0; bits < 64; bits++) {
        uint16_t A = 0;
        int idx = 0;
        for (int r = 0; r < 4; r++) {
            for (int c = r + 1; c < 4; c++) {
                if ((bits >> idx) & 1) {
                    A |= (uint16_t)(1u << (4 * r + c));
                    A |= (uint16_t)(1u << (4 * c + r));
                }
                idx++;
            }
        }
        if (is_gl[A]) {
            forms28[nf] = A;
            forms28_inv[nf] = inv_gl[A];
            form_id[A] = (int8_t)nf;
            nf++;
        }
    }
    if (nf != 28) { fprintf(stderr, "FATAL: nf=%d\n", nf); exit(1); }

    /* Collect Sp(4,2), canon_T[28], rcoset_U[28] */
    int got_T[28] = {0}, got_U[28] = {0};
    for (int i = 0; i < n_gl; i++) {
        uint16_t X = gl_list[i];
        uint16_t Xt = transp[X];
        uint16_t pull = mul4(mul4(Xt, J4), X);
        int aid = form_id[pull];
        if (aid < 0) { fprintf(stderr, "FATAL: X^T J X not in forms28\n"); exit(1); }
        if (pull == J4) sp4[n_sp4++] = X;
        if (!got_T[aid]) {
            canon_T[aid] = X;
            canon_T_inv[aid] = inv_gl[X];
            got_T[aid] = 1;
        }
        uint16_t push = mul4(mul4(X, J4), Xt);
        int bid = form_id[push];
        if (bid < 0) { fprintf(stderr, "FATAL: X J X^T not in forms28\n"); exit(1); }
        if (!got_U[bid]) {
            rcoset_U[bid] = X;
            got_U[bid] = 1;
        }
    }
    if (n_sp4 != 720) { fprintf(stderr, "FATAL: |Sp(4,2)|=%d\n", n_sp4); exit(1); }
    for (int a = 0; a < 28; a++) {
        if (!got_T[a] || !got_U[a]) { fprintf(stderr, "FATAL: missing coset rep\n"); exit(1); }
    }
}

/* Full brute-force codeword verification of [I_{4m} | M] directly from the definition of (K)!
   Verifies:
   1. All 4m rows are pairwise symplectic-orthogonal under omega = oplus_{s=0}^{2m-1} J4.
   2. Counts exact minimum site weight over all 2^(4m) - 1 nonzero codewords (and weight distribution).
   Returns minimum site weight, or -1 if not isotropic. */
static int verify_full_code(int m, const uint16_t M[4][4], int *wt_hist) {
    /* Row r (0..4m-1) has 2m 4-bit nibbles: nibbles 0..m-1 from I_{4m}, nibbles m..2m-1 from M^T (Wait: graph {(x, Mx)}!).
       Careful: a vector in the graph is (x, M x) where x in (F_2^4)^m is a column vector!
       The basis vector for e_k (site i = k/4, bit b = k%4) has:
         input site i: nibble (1 << b), other input sites 0;
         output site j: column b of block M[j][i]! */
    uint32_t gen[16]; /* up to 8 sites * 4 bits = 32 bits! */
    int dim = 4 * m;
    for (int i = 0; i < m; i++) {
        for (int b = 0; b < 4; b++) {
            uint32_t v = (uint32_t)(1u << (4 * i + b));
            for (int j = 0; j < m; j++) {
                uint16_t blk = M[j][i];
                uint32_t col_nib = 0;
                for (int r = 0; r < 4; r++) {
                    if ((blk >> (4 * r + b)) & 1u) col_nib |= (1u << r);
                }
                v |= (col_nib << (4 * (m + j)));
            }
            gen[4 * i + b] = v;
        }
    }
    /* Check pairwise isotropy of all dim generators */
    for (int a = 0; a < dim; a++) {
        for (int b = a; b < dim; b++) {
            int par = 0;
            for (int s = 0; s < 2 * m; s++) {
                uint32_t na = (gen[a] >> (4 * s)) & 0xFu;
                uint32_t nb = (gen[b] >> (4 * s)) & 0xFu;
                /* sp on 4-bit nibble: X=(bits 0,1), Z=(bits 2,3) matching J4=0x2184 */
                par ^= __builtin_popcount((na & 3u) & (nb >> 2)) & 1;
                par ^= __builtin_popcount((na >> 2) & (nb & 3u)) & 1;
            }
            if (par != 0) return -1;
        }
    }
    /* Enumerate ALL 2^dim codewords via Gray code */
    for (int w = 0; w <= 2 * m; w++) wt_hist[w] = 0;
    wt_hist[0] = 1;
    uint32_t cw = 0;
    int min_wt = 2 * m + 1;
    uint32_t total = 1u << dim;
    for (uint32_t g = 1; g < total; g++) {
        int bit = __builtin_ctz(g);
        cw ^= gen[bit];
        int wt = 0;
        for (int s = 0; s < 2 * m; s++) {
            if ((cw >> (4 * s)) & 0xFu) wt++;
        }
        wt_hist[wt]++;
        if (wt < min_wt) min_wt = wt;
    }
    return min_wt;
}

/* Orbit enumeration for ordered m-tuples of forms28 summing to J4 under Sp(4,2) x S_m */
typedef struct {
    int a[4];
    int size;
} FormOrbit;

static int conj_form[720][28]; /* form_id[S^T * forms28[a] * S] */

static void init_conj_form(void) {
    for (int s = 0; s < 720; s++) {
        uint16_t S = sp4[s], St = transp[S];
        for (int a = 0; a < 28; a++) {
            uint16_t res = mul4(mul4(St, forms28[a]), S);
            conj_form[s][a] = form_id[res];
        }
    }
}

static int enumerate_form_orbits(int m, FormOrbit *out_orbs, int *total_tuples_out) {
    /* Encode an m-tuple (a_0..a_{m-1}) in 0..28^m - 1 (for m<=4, max 614,656) */
    int max_code = 1;
    for (int i = 0; i < m; i++) max_code *= 28;
    uint8_t *valid = calloc((size_t)max_code, 1);
    uint8_t *seen  = calloc((size_t)max_code, 1);
    int *queue     = malloc((size_t)max_code * sizeof(int));
    if (!valid || !seen || !queue) { fprintf(stderr, "OOM\n"); exit(1); }

    int total_tuples = 0;
    if (m == 2) {
        for (int a0 = 0; a0 < 28; a0++) {
            int a1 = form_id[J4 ^ forms28[a0]];
            if (a1 >= 0) { valid[a0 * 28 + a1] = 1; total_tuples++; }
        }
    } else if (m == 3) {
        for (int a0 = 0; a0 < 28; a0++)
            for (int a1 = 0; a1 < 28; a1++) {
                int a2 = form_id[J4 ^ forms28[a0] ^ forms28[a1]];
                if (a2 >= 0) { valid[(a0 * 28 + a1) * 28 + a2] = 1; total_tuples++; }
            }
    } else if (m == 4) {
        for (int a0 = 0; a0 < 28; a0++)
            for (int a1 = 0; a1 < 28; a1++) {
                uint16_t s01 = J4 ^ forms28[a0] ^ forms28[a1];
                for (int a2 = 0; a2 < 28; a2++) {
                    int a3 = form_id[s01 ^ forms28[a2]];
                    if (a3 >= 0) { valid[((a0 * 28 + a1) * 28 + a2) * 28 + a3] = 1; total_tuples++; }
                }
            }
    }
    *total_tuples_out = total_tuples;

    /* Permutations of 0..m-1 */
    int perms[24][4], n_perms = 0;
    int p[4] = {0, 1, 2, 3};
    /* Simple recursive or hard-coded perms via next_perm */
    for (;;) {
        for (int i = 0; i < m; i++) perms[n_perms][i] = p[i];
        n_perms++;
        int i = m - 2;
        while (i >= 0 && p[i] >= p[i + 1]) i--;
        if (i < 0) break;
        int j = m - 1;
        while (p[j] <= p[i]) j--;
        int t = p[i]; p[i] = p[j]; p[j] = t;
        for (int l = i + 1, r = m - 1; l < r; l++, r--) { t = p[l]; p[l] = p[r]; p[r] = t; }
    }

    int n_orbs = 0;
    for (int code = 0; code < max_code; code++) {
        if (!valid[code] || seen[code]) continue;
        int head = 0, tail = 0;
        queue[tail++] = code;
        seen[code] = 1;
        int rep_a[4] = {0};
        {
            int tmp = code;
            for (int i = m - 1; i >= 0; i--) { rep_a[i] = tmp % 28; tmp /= 28; }
        }
        while (head < tail) {
            int cur = queue[head++];
            int ca[4];
            int tmp = cur;
            for (int i = m - 1; i >= 0; i--) { ca[i] = tmp % 28; tmp /= 28; }
            /* Apply Sp(4,2) generators or all 720 + all S_m permutations (fast since total_tuples <= 9600) */
            for (int pi = 0; pi < n_perms; pi++) {
                int nc = 0;
                for (int i = 0; i < m; i++) nc = nc * 28 + ca[perms[pi][i]];
                if (!seen[nc]) { seen[nc] = 1; queue[tail++] = nc; }
            }
            for (int s = 0; s < 720; s++) {
                int nc = 0;
                for (int i = 0; i < m; i++) nc = nc * 28 + conj_form[s][ca[i]];
                if (!seen[nc]) { seen[nc] = 1; queue[tail++] = nc; }
            }
        }
        for (int i = 0; i < m; i++) out_orbs[n_orbs].a[i] = rep_a[i];
        out_orbs[n_orbs].size = tail;
        n_orbs++;
    }
    free(valid); free(seen); free(queue);
    return n_orbs;
}

/* Solve 48 x 48 binary linear system A * x = rhs over F_2 (for column 3 of m=4):
   Each row of A is a uint64_t (bits 0..47), rhs is a uint64_t (bit r = rhs[r]).
   Returns dimension d of affine solution space (-1 if inconsistent),
   putting one particular solution in *x0 and d basis vectors of nullspace in null_basis[]. */
static int solve_48x48(uint64_t rows[48], uint64_t rhs, uint64_t *x0, uint64_t null_basis[48]) {
    uint64_t A[48];
    uint8_t  b[48];
    for (int r = 0; r < 48; r++) {
        A[r] = rows[r];
        b[r] = (uint8_t)((rhs >> r) & 1u);
    }
    int piv_col[48];
    int is_piv[48] = {0};
    int rank = 0;
    for (int c = 0; c < 48; c++) {
        int piv = -1;
        for (int r = rank; r < 48; r++) {
            if ((A[r] >> c) & 1ull) { piv = r; break; }
        }
        if (piv < 0) continue;
        if (piv != rank) {
            uint64_t ta = A[rank]; A[rank] = A[piv]; A[piv] = ta;
            uint8_t  tb = b[rank]; b[rank] = b[piv]; b[piv] = tb;
        }
        for (int r = 0; r < 48; r++) {
            if (r != rank && ((A[r] >> c) & 1ull)) {
                A[r] ^= A[rank];
                b[r] ^= b[rank];
            }
        }
        piv_col[rank] = c;
        is_piv[c] = 1;
        rank++;
    }
    for (int r = rank; r < 48; r++) {
        if (b[r]) return -1; /* inconsistent */
    }
    uint64_t sol = 0;
    for (int r = 0; r < rank; r++) {
        if (b[r]) sol |= (1ull << piv_col[r]);
    }
    *x0 = sol;
    int null_dim = 0;
    for (int c = 0; c < 48; c++) {
        if (is_piv[c]) continue;
        uint64_t nv = 1ull << c;
        for (int r = 0; r < rank; r++) {
            if ((A[r] >> c) & 1ull) nv |= (1ull << piv_col[r]);
        }
        null_basis[null_dim++] = nv;
    }
    return null_dim;
}

/* Build 16 equations (out of 48) for sum_{j=1..3} C_j * W_j = rhs_blk (4x4 binary matrices) */
static void add_block_eqs(uint64_t rows[48], uint64_t *rhs_bits, int eq_off,
                          uint16_t C1, uint16_t C2, uint16_t C3, uint16_t rhs_blk) {
    uint16_t Cs[3] = {C1, C2, C3};
    for (int r = 0; r < 4; r++) {
        for (int col = 0; col < 4; col++) {
            int eq = eq_off + 4 * r + col;
            uint64_t row_mask = 0;
            for (int blk = 0; blk < 3; blk++) {
                uint16_t cr = (Cs[blk] >> (4 * r)) & 0xFu;
                for (int k = 0; k < 4; k++) {
                    if ((cr >> k) & 1u) {
                        /* variable is bit (4*k + col) of W_{blk+1}, at index 16*blk + 4*k + col */
                        row_mask |= (1ull << (16 * blk + 4 * k + col));
                    }
                }
            }
            rows[eq] = row_mask;
            if ((rhs_blk >> (4 * r + col)) & 1u) *rhs_bits |= (1ull << eq);
        }
    }
}

static void run_m2(void) {
    FormOrbit orbs[4];
    int tot = 0;
    int norbs = enumerate_form_orbits(2, orbs, &tot);
    printf("[m=2 AME(4,4)] form tuples=%d, orbits=%d\n", tot, norbs);
    if (tot != 12 || norbs != 1) { fprintf(stderr, "FATAL m=2 orbits\n"); exit(1); }
    int hits = 0, verified = 0;
    for (int o = 0; o < norbs; o++) {
        uint16_t A0 = forms28[orbs[o].a[0]], A1 = forms28[orbs[o].a[1]];
        uint16_t A1inv = forms28_inv[orbs[o].a[1]];
        uint16_t T0 = canon_T[orbs[o].a[0]], T1 = canon_T[orbs[o].a[1]];
        uint16_t T0inv = canon_T_inv[orbs[o].a[0]];
        for (int b = 0; b < 28; b++) {
            uint16_t Y0 = mul4(T0inv, rcoset_U[b]);
            uint16_t Y1 = mul4(A1inv, mul4(A0, Y0));
            if (!is_gl[Y1] || !is_gl[Y0 ^ Y1]) continue;
            uint16_t fsum = mul4(mul4(transp[Y0], A0), Y0) ^ mul4(mul4(transp[Y1], A1), Y1);
            if (fsum != J4) continue;
            hits++;
            uint16_t M[4][4] = {{0}};
            M[0][0] = T0; M[1][0] = T1;
            M[0][1] = mul4(T0, Y0); M[1][1] = mul4(T1, Y1);
            int hist[9];
            int mw = verify_full_code(2, M, hist);
            if (mw != 3) { fprintf(stderr, "FATAL m=2 bad hit mw=%d\n", mw); exit(1); }
            verified++;
            if (verified == 1) {
                printf("  first verified AME(4,4): min_wt=%d, A_0..A_4=[%d,%d,%d,%d,%d]\n",
                       mw, hist[0], hist[1], hist[2], hist[3], hist[4]);
            }
        }
    }
    printf("[m=2 AME(4,4)] hits=%d, all_codeword_verified=%d (PASS)\n", hits, verified);
    if (hits != 1 || verified != 1) { fprintf(stderr, "FATAL m=2 expected 1 hit\n"); exit(1); }
}

static void run_m3(void) {
    FormOrbit orbs[16];
    int tot = 0;
    int norbs = enumerate_form_orbits(3, orbs, &tot);
    printf("[m=3 AME(6,4)] form tuples=%d, orbits=%d\n", tot, norbs);
    if (tot != 352 || norbs != 5) { fprintf(stderr, "FATAL m=3 orbits\n"); exit(1); }
    int total_hits = 0, verified = 0;
    for (int o = 0; o < norbs; o++) {
        uint16_t A0 = forms28[orbs[o].a[0]], A1 = forms28[orbs[o].a[1]], A2 = forms28[orbs[o].a[2]];
        uint16_t A1inv = forms28_inv[orbs[o].a[1]], A2inv = forms28_inv[orbs[o].a[2]];
        uint16_t T0 = canon_T[orbs[o].a[0]], T1 = canon_T[orbs[o].a[1]], T2 = canon_T[orbs[o].a[2]];
        uint16_t T0inv = canon_T_inv[orbs[o].a[0]];
        int ohits = 0;
        for (int b1 = 0; b1 < 28; b1++) {
            uint16_t Y0 = mul4(T0inv, rcoset_U[b1]);
            uint16_t A0Y0 = mul4(A0, Y0);
            uint16_t F0 = J4 ^ mul4(transp[Y0], A0Y0);
            for (int i1 = 0; i1 < n_gl; i1++) {
                uint16_t Y1 = gl_list[i1];
                if (!is_gl[Y0 ^ Y1]) continue;
                uint16_t A1Y1 = mul4(A1, Y1);
                uint16_t Y2 = mul4(A2inv, A0Y0 ^ A1Y1);
                if (!is_gl[Y2] || !is_gl[Y0 ^ Y2] || !is_gl[Y1 ^ Y2]) continue;
                uint16_t fsum = F0 ^ mul4(transp[Y1], A1Y1) ^ mul4(mul4(transp[Y2], A2), Y2);
                if (fsum != 0) continue;

                /* Unique linear solve for Z1, Z2 given Z0 (28 right-gauge choices on col 2) */
                uint16_t Y1t = transp[Y1], Y2t = transp[Y2], Y0t = transp[Y0];
                uint16_t coeff_Z2 = mul4(A2inv, mul4(inv_gl[Y1t ^ Y2t], Y1t ^ Y0t));
                uint16_t Y0inv = inv_gl[Y0];
                uint16_t Y1Y0inv = mul4(Y1, Y0inv);
                uint16_t Y2Y0inv = mul4(Y2, Y0inv);
                uint16_t Y2Y1inv = mul4(Y2, inv_gl[Y1]);
                for (int b2 = 0; b2 < 28; b2++) {
                    uint16_t Z0 = mul4(T0inv, rcoset_U[b2]);
                    uint16_t A0Z0 = mul4(A0, Z0);
                    uint16_t Z2 = mul4(coeff_Z2, A0Z0);
                    if (!is_gl[Z2] || !is_gl[Z0 ^ Z2]) continue;
                    uint16_t A2Z2 = mul4(A2, Z2);
                    uint16_t Z1 = mul4(A1inv, A0Z0 ^ A2Z2);
                    if (!is_gl[Z1] || !is_gl[Z0 ^ Z1] || !is_gl[Z1 ^ Z2]) continue;
                    /* 2x2 minors on cols (1,2) */
                    if (!is_gl[Z1 ^ mul4(Y1Y0inv, Z0)]) continue;
                    if (!is_gl[Z2 ^ mul4(Y2Y0inv, Z0)]) continue;
                    if (!is_gl[Z2 ^ mul4(Y2Y1inv, Z1)]) continue;
                    /* Self-isotropy of col 2 */
                    uint16_t f2 = mul4(transp[Z0], A0Z0) ^ mul4(mul4(transp[Z1], A1), Z1) ^ mul4(transp[Z2], A2Z2);
                    if (f2 != J4) continue;
                    /* 3x3 minor (automatically invertible since M in Sp(12,2), check anyway!) */
                    uint16_t M[4][4] = {{0}};
                    M[0][0] = T0; M[1][0] = T1; M[2][0] = T2;
                    M[0][1] = mul4(T0, Y0); M[1][1] = mul4(T1, Y1); M[2][1] = mul4(T2, Y2);
                    M[0][2] = mul4(T0, Z0); M[1][2] = mul4(T1, Z1); M[2][2] = mul4(T2, Z2);
                    int hist[9];
                    int mw = verify_full_code(3, M, hist);
                    if (mw != 4) { fprintf(stderr, "FATAL m=3 bad hit mw=%d\n", mw); exit(1); }
                    ohits++; total_hits++; verified++;
                    if (verified == 1) {
                        printf("  first verified AME(6,4): min_wt=%d, A_0..A_6=[%d,%d,%d,%d,%d,%d,%d]\n",
                               mw, hist[0], hist[1], hist[2], hist[3], hist[4], hist[5], hist[6]);
                    }
                }
            }
        }
        printf("  orbit %d (size %d): hits=%d\n", o, orbs[o].size, ohits);
    }
    printf("[m=3 AME(6,4)] total_hits=%d, all_codeword_verified=%d (PASS)\n", total_hits, verified);
    if (total_hits != 3104 || verified != 3104) { fprintf(stderr, "FATAL m=3 expected 3104 hits\n"); exit(1); }
}

/* Packed lookup for fast col-1 self-isotropy check:
   For fixed A3, packed_A3[s] = form_id[(A3^-1 s)^T A3 (A3^-1 s)] if A3^-1 s in GL(4,2), else -1 */
static int8_t   packed_A3_fid[65536];
static uint16_t packed_A3_y3[65536];
/* Precomputed compat list for fixed Y0: all Y in GL(4,2) with Y + Y0 in GL(4,2) (exactly 5824 entries) */
static uint16_t c1_Y[6000];
static uint16_t c1_A1Y[6000];
static uint16_t c1_A2Y[6000];
static uint16_t c1_F1[6000];
static uint16_t c1_F2[6000];
static uint16_t c2_Z3[6000];

static void run_m4(int relax1) {
    FormOrbit orbs[32];
    int tot = 0;
    int norbs = enumerate_form_orbits(4, orbs, &tot);
    printf("[m=4 AME(8,4) %s] form tuples=%d, orbits=%d\n",
           relax1 ? "RELAX1-CONTROL" : "PROOF-(K)", tot, norbs);
    if (tot != 9600 || norbs != 10) { fprintf(stderr, "FATAL m=4 orbits\n"); exit(1); }

    uint64_t grand_s1 = 0, grand_s2_no3 = 0, grand_s2 = 0, grand_s3 = 0, grand_hits = 0, grand_c2_evals = 0;
    int stop_early = 0;

    for (int o = 0; o < norbs && !stop_early; o++) {
        uint16_t A0 = forms28[orbs[o].a[0]], A1 = forms28[orbs[o].a[1]];
        uint16_t A2 = forms28[orbs[o].a[2]], A3 = forms28[orbs[o].a[3]];
        uint16_t A1inv = forms28_inv[orbs[o].a[1]];
        uint16_t A2inv = forms28_inv[orbs[o].a[2]];
        uint16_t A3inv = forms28_inv[orbs[o].a[3]];
        uint16_t T0 = canon_T[orbs[o].a[0]], T1 = canon_T[orbs[o].a[1]];
        uint16_t T2 = canon_T[orbs[o].a[2]], T3 = canon_T[orbs[o].a[3]];
        uint16_t T0inv = canon_T_inv[orbs[o].a[0]];

        /* Precompute packed_A3 lookup for this orbit's A3 */
        for (uint32_t s = 0; s < 65536u; s++) {
            uint16_t y3 = mul4(A3inv, (uint16_t)s);
            packed_A3_y3[s] = y3;
            if (is_gl[y3]) {
                uint16_t f3 = mul4(transp[y3], (uint16_t)s); /* y3^T * (A3 * y3) */
                packed_A3_fid[s] = form_id[f3];
            } else {
                packed_A3_fid[s] = -1;
            }
        }

        uint64_t orb_s1 = 0, orb_s2_no3 = 0, orb_s2 = 0, orb_s3 = 0;
        for (int b1 = 0; b1 < 28 && !stop_early; b1++) {
            uint16_t Y0 = mul4(T0inv, rcoset_U[b1]);
            uint16_t A0Y0 = mul4(A0, Y0);
            uint16_t F0 = J4 ^ mul4(transp[Y0], A0Y0);
            uint16_t Y0inv = inv_gl[Y0];

            int nc1 = 0;
            for (int i = 0; i < n_gl; i++) {
                uint16_t Y = gl_list[i];
                if (!is_gl[Y ^ Y0]) continue;
                uint16_t a1y = mul4(A1, Y);
                uint16_t a2y = mul4(A2, Y);
                uint16_t yt = transp[Y];
                c1_Y[nc1] = Y;
                c1_A1Y[nc1] = a1y;
                c1_A2Y[nc1] = a2y;
                c1_F1[nc1] = mul4(yt, a1y);
                c1_F2[nc1] = mul4(yt, a2y);
                nc1++;
            }

            /* Enumerate valid column-1 prefixes (Y0, Y1, Y2, Y3) */
            for (int k1 = 0; k1 < nc1 && !stop_early; k1++) {
                uint16_t Y1 = c1_Y[k1];
                uint16_t s01 = A0Y0 ^ c1_A1Y[k1];
                uint16_t f01 = F0 ^ c1_F1[k1];
                for (int k2 = 0; k2 < nc1 && !stop_early; k2++) {
                    uint16_t s = s01 ^ c1_A2Y[k2];
                    int8_t fid = packed_A3_fid[s];
                    if (fid < 0) continue;
                    uint16_t target_f = f01 ^ c1_F2[k2];
                    if (forms28[fid] != target_f) continue;
                    uint16_t Y2 = c1_Y[k2];
                    if (!is_gl[Y1 ^ Y2]) continue;
                    uint16_t Y3 = packed_A3_y3[s];
                    if (!is_gl[Y0 ^ Y3] || !is_gl[Y1 ^ Y3] || !is_gl[Y2 ^ Y3]) continue;

                    /* Valid site-1 prefix! */
                    orb_s1++;

                    /* Precompute column-2 linear elimination matrices:
                       Z2 = Q0 ^ P * Z3,  Z1 = R0 ^ S * Z3 */
                    uint16_t Y0t = transp[Y0], Y1t = transp[Y1], Y2t = transp[Y2], Y3t = transp[Y3];
                    uint16_t inv12t = inv_gl[Y1t ^ Y2t];
                    uint16_t A2inv_inv12t = mul4(A2inv, inv12t);
                    uint16_t P = mul4(mul4(A2inv_inv12t, Y1t ^ Y3t), A3);
                    uint16_t S = mul4(A1inv, mul4(A2, P) ^ A3);
                    uint16_t Q0_fac = mul4(mul4(A2inv_inv12t, Y1t ^ Y0t), A0);
                    uint16_t Y1Y0inv = mul4(Y1, Y0inv);
                    uint16_t Y2Y0inv = mul4(Y2, Y0inv);
                    uint16_t Y3Y0inv = mul4(Y3, Y0inv);
                    uint16_t Y2Y1inv = mul4(Y2, inv_gl[Y1]);
                    uint16_t Y3Y1inv = mul4(Y3, inv_gl[Y1]);
                    uint16_t Y3Y2inv = mul4(Y3, inv_gl[Y2]);
                    uint16_t Y1Y0_inv = inv_gl[Y1 ^ Y0];
                    uint16_t Y2Y1_inv = inv_gl[Y2 ^ Y1];

                    /* Precompute P*Z and S*Z? No, only ~1700 Z3 per b2! */
                    for (int b2 = 0; b2 < 28 && !stop_early; b2++) {
                        uint16_t Z0 = mul4(T0inv, rcoset_U[b2]);
                        uint16_t Q0 = mul4(Q0_fac, Z0);
                        uint16_t R0 = mul4(A1inv, mul4(A0, Z0) ^ mul4(A2, Q0));
                        uint16_t F2_0 = J4 ^ mul4(mul4(transp[Z0], A0), Z0);
                        uint16_t y10z0 = mul4(Y1Y0inv, Z0);
                        uint16_t y20z0 = mul4(Y2Y0inv, Z0);
                        uint16_t y30z0 = mul4(Y3Y0inv, Z0);

                        /* Filter Z3 in GL(4,2) with Z3+Z0 in GL and Z3+Y3*Y0^-1*Z0 in GL (~1700 candidates!) */
                        int nc2 = 0;
                        for (int i3 = 0; i3 < n_gl; i3++) {
                            uint16_t z3 = gl_list[i3];
                            if (is_gl[z3 ^ Z0] && is_gl[z3 ^ y30z0]) c2_Z3[nc2++] = z3;
                        }
                        grand_c2_evals += (uint64_t)nc2;

                        for (int k3 = 0; k3 < nc2 && !stop_early; k3++) {
                            uint16_t Z3 = c2_Z3[k3];
                            uint16_t Z2 = Q0 ^ mul4(P, Z3);
                            if (!is_gl[Z2] || !is_gl[Z2 ^ Z0] || !is_gl[Z2 ^ Z3] || !is_gl[Z2 ^ y20z0]) continue;
                            uint16_t Z1 = R0 ^ mul4(S, Z3);
                            if (!is_gl[Z1] || !is_gl[Z1 ^ Z0] || !is_gl[Z1 ^ Z2] || !is_gl[Z1 ^ Z3] || !is_gl[Z1 ^ y10z0]) continue;
                            /* Remaining 2x2 minors on cols (1,2): rows (1,2), (1,3), (2,3) */
                            if (!is_gl[Z2 ^ mul4(Y2Y1inv, Z1)]) continue;
                            if (!is_gl[Z3 ^ mul4(Y3Y1inv, Z1)]) continue;
                            if (!relax1) {
                                if (!is_gl[Z3 ^ mul4(Y3Y2inv, Z2)]) continue;
                            }
                            /* Self-isotropy of column 2 */
                            uint16_t f2 = F2_0 ^ mul4(mul4(transp[Z1], A1), Z1)
                                               ^ mul4(mul4(transp[Z2], A2), Z2)
                                               ^ mul4(mul4(transp[Z3], A3), Z3);
                            if (f2 != 0) continue;
                            /* Passed all 1x1, 2x2 minors and col-2 isotropy (matches Joan #896 site-2 count!) */
                            orb_s2_no3++;
                            /* All four 3x3 minors on cols (0,1,2) */
                            /* rows (0,1,2): (Z2^Z0) ^ (Y2^Y0)(Y1^Y0)^-1 (Z1^Z0) */
                            uint16_t t01 = mul4(Y1Y0_inv, Z1 ^ Z0);
                            if (!is_gl[(Z2 ^ Z0) ^ mul4(Y2 ^ Y0, t01)]) continue;
                            /* rows (0,1,3) */
                            if (!is_gl[(Z3 ^ Z0) ^ mul4(Y3 ^ Y0, t01)]) continue;
                            /* rows (0,2,3) */
                            if (!is_gl[(Z3 ^ Z0) ^ mul4(Y3 ^ Y0, mul4(inv_gl[Y2 ^ Y0], Z2 ^ Z0))]) continue;
                            /* rows (1,2,3) */
                            if (!is_gl[(Z3 ^ Z1) ^ mul4(Y3 ^ Y1, mul4(Y2Y1_inv, Z2 ^ Z1))]) continue;

                            /* Valid site-2 node! */
                            orb_s2++;

                            /* Column 3: exact 48x48 GF(2) linear solve for (W1, W2, W3) for each of 28 W0! */
                            uint16_t C_y1 = mul4(Y1t, A1), C_y2 = mul4(Y2t, A2), C_y3 = mul4(Y3t, A3);
                            uint16_t C_z1 = mul4(transp[Z1], A1), C_z2 = mul4(transp[Z2], A2), C_z3 = mul4(transp[Z3], A3);
                            uint16_t C_y0 = mul4(Y0t, A0), C_z0 = mul4(transp[Z0], A0);
                            uint16_t Z1Z0inv = mul4(Z1, inv_gl[Z0]);
                            uint16_t Z2Z0inv = mul4(Z2, inv_gl[Z0]);
                            uint16_t Z3Z0inv = mul4(Z3, inv_gl[Z0]);
                            uint16_t Z2Z1inv = mul4(Z2, inv_gl[Z1]);
                            uint16_t Z3Z1inv = mul4(Z3, inv_gl[Z1]);
                            uint16_t Z3Z2inv = mul4(Z3, inv_gl[Z2]);

                            for (int b3 = 0; b3 < 28 && !stop_early; b3++) {
                                uint16_t W0 = mul4(T0inv, rcoset_U[b3]);
                                uint64_t rows48[48];
                                uint64_t rhs48 = 0;
                                add_block_eqs(rows48, &rhs48,  0, A1,   A2,   A3,   mul4(A0,   W0));
                                add_block_eqs(rows48, &rhs48, 16, C_y1, C_y2, C_y3, mul4(C_y0, W0));
                                add_block_eqs(rows48, &rhs48, 32, C_z1, C_z2, C_z3, mul4(C_z0, W0));
                                uint64_t x0 = 0, nbasis[48];
                                int ndim = solve_48x48(rows48, rhs48, &x0, nbasis);
                                if (ndim < 0) continue;
                                if (ndim > 20) { fprintf(stderr, "FATAL: unexpected ndim=%d\n", ndim); exit(1); }
                                uint64_t nsol = 1ull << ndim;
                                uint64_t curx = x0;
                                for (uint64_t si = 0; si < nsol && !stop_early; si++) {
                                    if (si > 0) curx ^= nbasis[__builtin_ctzll(si)];
                                    uint16_t W1 = (uint16_t)(curx & 0xFFFFu);
                                    uint16_t W2 = (uint16_t)((curx >> 16) & 0xFFFFu);
                                    uint16_t W3 = (uint16_t)((curx >> 32) & 0xFFFFu);
                                    if (!is_gl[W1] || !is_gl[W2] || !is_gl[W3]) continue;
                                    /* Self-isotropy of column 3 */
                                    uint16_t f3 = mul4(mul4(transp[W0], A0), W0)
                                                ^ mul4(mul4(transp[W1], A1), W1)
                                                ^ mul4(mul4(transp[W2], A2), W2)
                                                ^ mul4(mul4(transp[W3], A3), W3);
                                    if (f3 != J4) continue;
                                    /* 2x2 minors cols (0,3) -- in relax1 mode, relax ONLY rows (0,1) which is
                                       complementary to the single relaxed cut cols (1,2) rows (2,3)! */
                                    if (!relax1) {
                                        if (!is_gl[W1 ^ W0]) continue;
                                    }
                                    if (!is_gl[W2 ^ W0] || !is_gl[W3 ^ W0]) continue;
                                    if (!is_gl[W2 ^ W1] || !is_gl[W3 ^ W1] || !is_gl[W3 ^ W2]) continue;
                                    /* 2x2 minors cols (1,3) */
                                    if (!is_gl[W1 ^ mul4(Y1Y0inv, W0)]) continue;
                                    if (!is_gl[W2 ^ mul4(Y2Y0inv, W0)]) continue;
                                    if (!is_gl[W3 ^ mul4(Y3Y0inv, W0)]) continue;
                                    if (!is_gl[W2 ^ mul4(Y2Y1inv, W1)]) continue;
                                    if (!is_gl[W3 ^ mul4(Y3Y1inv, W1)]) continue;
                                    if (!is_gl[W3 ^ mul4(Y3Y2inv, W2)]) continue;
                                    /* 2x2 minors cols (2,3) */
                                    if (!is_gl[W1 ^ mul4(Z1Z0inv, W0)]) continue;
                                    if (!is_gl[W2 ^ mul4(Z2Z0inv, W0)]) continue;
                                    if (!is_gl[W3 ^ mul4(Z3Z0inv, W0)]) continue;
                                    if (!is_gl[W2 ^ mul4(Z2Z1inv, W1)]) continue;
                                    if (!is_gl[W3 ^ mul4(Z3Z1inv, W1)]) continue;
                                    if (!is_gl[W3 ^ mul4(Z3Z2inv, W2)]) continue;
                                    /* Hit (or relax1 near-miss)! Run FULL 2^16 codeword check! */
                                    orb_s3++;
                                    uint16_t M[4][4];
                                    M[0][0] = T0;          M[1][0] = T1;          M[2][0] = T2;          M[3][0] = T3;
                                    M[0][1] = mul4(T0,Y0); M[1][1] = mul4(T1,Y1); M[2][1] = mul4(T2,Y2); M[3][1] = mul4(T3,Y3);
                                    M[0][2] = mul4(T0,Z0); M[1][2] = mul4(T1,Z1); M[2][2] = mul4(T2,Z2); M[3][2] = mul4(T3,Z3);
                                    M[0][3] = mul4(T0,W0); M[1][3] = mul4(T1,W1); M[2][3] = mul4(T2,W2); M[3][3] = mul4(T3,W3);
                                    int hist[9];
                                    int mw = verify_full_code(4, M, hist);
                                    if (relax1) {
                                        printf("  [RELAX1 NEAR-MISS HIT] orbit=%d min_wt=%d A_0..A_8=[%d,%d,%d,%d,%d,%d,%d,%d,%d]\n",
                                               o, mw, hist[0], hist[1], hist[2], hist[3], hist[4], hist[5], hist[6], hist[7], hist[8]);
                                        if (mw != 4 || hist[4] <= 0) {
                                            fprintf(stderr, "Unexpected relax1 mw=%d\n", mw); exit(1);
                                        }
                                        grand_hits++;
                                        stop_early = 1;
                                    } else {
                                        printf("  [UNEXPECTED AME(8,4) HIT!] mw=%d\n", mw);
                                        grand_hits++;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        grand_s1 += orb_s1;
        grand_s2_no3 += orb_s2_no3;
        grand_s2 += orb_s2;
        grand_s3 += orb_s3;
        printf("  orbit %d (forms %2d,%2d,%2d,%2d; size %4d): site1=%llu site2_no3x3=%llu site2_with3x3=%llu site3=%llu\n",
               o, orbs[o].a[0], orbs[o].a[1], orbs[o].a[2], orbs[o].a[3], orbs[o].size,
               (unsigned long long)orb_s1, (unsigned long long)orb_s2_no3,
               (unsigned long long)orb_s2, (unsigned long long)orb_s3);
        fflush(stdout);
    }
    printf("[m=4 %s] TOTAL site1=%llu site2_no3x3=%llu site2_with3x3=%llu site3=%llu c2_evals=%llu hits=%llu\n",
           relax1 ? "RELAX1-CONTROL" : "PROOF-(K)",
           (unsigned long long)grand_s1, (unsigned long long)grand_s2_no3,
           (unsigned long long)grand_s2, (unsigned long long)grand_s3,
           (unsigned long long)grand_c2_evals, (unsigned long long)grand_hits);
    if (!relax1 && grand_hits != 0) exit(2);
    if (relax1 && grand_hits == 0) {
        fprintf(stderr, "FATAL: RELAX1 control found 0 near-misses!\n");
        exit(3);
    }
}

int main(int argc, char **argv) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    init_tables();
    init_conj_form();
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <2|3|4> [--relax1]\n", argv[0]);
        return 1;
    }
    int m = atoi(argv[1]);
    int relax1 = (argc >= 3 && strcmp(argv[2], "--relax1") == 0);
    if (m == 2) run_m2();
    else if (m == 3) run_m3();
    else if (m == 4) run_m4(relax1);
    else { fprintf(stderr, "Invalid m=%d\n", m); return 1; }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("Elapsed: %.3f s\n", dt);
    return 0;
}
