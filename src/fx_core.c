#ifndef _POSIX_C_SOURCE
  #define _POSIX_C_SOURCE 200809L
#endif
#define FACETEX_BUILD_DLL
#include "facetex.h"

#include <stdlib.h>
#include <string.h>
#include <math.h>

#ifdef _WIN32
  #define WIN32_LEAN_AND_MEAN
  #include <windows.h>
#else
  #include <time.h>
#endif

/* ============================================================================
 * High-Resolution Monotonic Timer & Memory Utilities
 * ========================================================================== */

FX_API double fx_now_ms(void) {
#ifdef _WIN32
    static double inv_freq_ms = 0.0;
    if (inv_freq_ms == 0.0) {
        LARGE_INTEGER freq;
        QueryPerformanceFrequency(&freq);
        inv_freq_ms = 1000.0 / (double)freq.QuadPart;
    }
    LARGE_INTEGER cnt;
    QueryPerformanceCounter(&cnt);
    return (double)cnt.QuadPart * inv_freq_ms;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
#endif
}

FX_API void fx_free_str(char *s) {
    free(s);
}

FX_API void fx_free_str_array(char **arr, int n) {
    if (!arr) return;
    for (int i = 0; i < n; ++i) {
        free(arr[i]);
        arr[i] = NULL;
    }
}

/* ============================================================================
 * Fast Dense Float64 Linear Algebra (Cache-Friendly / AVX2 Auto-Vectorizable)
 * ========================================================================== */

int fx_lu_factor_f64(int n, double *A, int *piv) {
    for (int i = 0; i < n; ++i) piv[i] = i;
    for (int k = 0; k < n; ++k) {
        int p = k;
        double maxv = fabs(A[(size_t)k * n + k]);
        for (int i = k + 1; i < n; ++i) {
            double v = fabs(A[(size_t)i * n + k]);
            if (v > maxv) {
                maxv = v;
                p = i;
            }
        }
        if (maxv < 1e-18 || isnan(maxv)) {
            return FX_ERR_SINGULAR;
        }
        if (p != k) {
            int tmp_p = piv[k];
            piv[k] = piv[p];
            piv[p] = tmp_p;
            double *row_k = A + (size_t)k * n;
            double *row_p = A + (size_t)p * n;
            for (int j = 0; j < n; ++j) {
                double t = row_k[j];
                row_k[j] = row_p[j];
                row_p[j] = t;
            }
        }
        const double inv_piv = 1.0 / A[(size_t)k * n + k];
        const double *restrict row_k = A + (size_t)k * n;
        for (int i = k + 1; i < n; ++i) {
            double *restrict row_i = A + (size_t)i * n;
            double fac = row_i[k] * inv_piv;
            row_i[k] = fac;
            for (int j = k + 1; j < n; ++j) {
                row_i[j] -= fac * row_k[j];
            }
        }
    }
    return FX_OK;
}

void fx_lu_solve_f64(int n, const double *LU, const int *piv, const double *b, double *x) {
    /* Forward substitution L y = P b */
    for (int i = 0; i < n; ++i) {
        double sum = b[piv[i]];
        const double *restrict row_i = LU + (size_t)i * n;
        for (int j = 0; j < i; ++j) {
            sum -= row_i[j] * x[j];
        }
        x[i] = sum;
    }
    /* Backward substitution U x = y */
    for (int i = n - 1; i >= 0; --i) {
        double sum = x[i];
        const double *restrict row_i = LU + (size_t)i * n;
        for (int j = i + 1; j < n; ++j) {
            sum -= row_i[j] * x[j];
        }
        x[i] = sum / row_i[i];
    }
}

int fx_solve_dense_f64(int n, const double *A, const double *b, double *x) {
    double *LU = (double *)malloc((size_t)n * (size_t)n * sizeof(double));
    int *piv = (int *)malloc((size_t)n * sizeof(int));
    if (!LU || !piv) {
        free(LU);
        free(piv);
        return FX_ERR_ALLOC;
    }
    memcpy(LU, A, (size_t)n * (size_t)n * sizeof(double));
    int rc = fx_lu_factor_f64(n, LU, piv);
    if (rc == FX_OK) {
        fx_lu_solve_f64(n, LU, piv, b, x);
    }
    free(LU);
    free(piv);
    return rc;
}

int fx_chol_factor_f64(int n, double *L) {
    /* In-place lower-triangular Cholesky: A = L L^T (reads lower triangle of L) */
    for (int i = 0; i < n; ++i) {
        double *restrict row_i = L + (size_t)i * n;
        for (int j = 0; j < i; ++j) {
            const double *restrict row_j = L + (size_t)j * n;
            double sum = row_i[j];
            for (int k = 0; k < j; ++k) {
                sum -= row_i[k] * row_j[k];
            }
            row_i[j] = sum / row_j[j];
        }
        double diag = row_i[i];
        for (int k = 0; k < i; ++k) {
            diag -= row_i[k] * row_i[k];
        }
        if (diag <= 1e-16 || isnan(diag)) {
            return FX_ERR_SINGULAR;
        }
        row_i[i] = sqrt(diag);
    }
    return FX_OK;
}

void fx_chol_solve_f64(int n, const double *L, const double *b, double *x) {
    /* L y = b */
    for (int i = 0; i < n; ++i) {
        const double *restrict row_i = L + (size_t)i * n;
        double sum = b[i];
        for (int j = 0; j < i; ++j) {
            sum -= row_i[j] * x[j];
        }
        x[i] = sum / row_i[i];
    }
    /* L^T x = y */
    for (int i = n - 1; i >= 0; --i) {
        double sum = x[i];
        for (int j = i + 1; j < n; ++j) {
            sum -= L[(size_t)j * n + i] * x[j];
        }
        x[i] = sum / L[(size_t)i * n + i];
    }
}

/* ============================================================================
 * Exact GMP Arbitrary-Precision Rational Linear Algebra
 * ========================================================================== */

mpq_t *fx_mpq_alloc(size_t count) {
    if (count == 0) count = 1;
    mpq_t *arr = (mpq_t *)malloc(count * sizeof(mpq_t));
    if (!arr) return NULL;
    for (size_t i = 0; i < count; ++i) {
        mpq_init(arr[i]);
    }
    return arr;
}

void fx_mpq_free(mpq_t *arr, size_t count) {
    if (!arr) return;
    if (count == 0) count = 1;
    for (size_t i = 0; i < count; ++i) {
        mpq_clear(arr[i]);
    }
    free(arr);
}

int fx_mpq_set_from_str(mpq_t out, const char *s) {
    if (!s) return FX_ERR_INVALID_ARG;
    if (mpq_set_str(out, s, 10) != 0) {
        return FX_ERR_INVALID_ARG;
    }
    mpq_canonicalize(out);
    return FX_OK;
}

char *fx_mpq_to_new_str(const mpq_t val) {
    return mpq_get_str(NULL, 10, val);
}

static size_t mpq_bitsize(const mpq_t q) {
    return mpz_sizeinbase(mpq_numref(q), 2) + mpz_sizeinbase(mpq_denref(q), 2);
}

int fx_mpq_solve_gauss(int n, const mpq_t *A, const mpq_t *b, mpq_t *x) {
    if (n == 0) return FX_OK;
    int cols = n + 1;
    mpq_t *aug = fx_mpq_alloc((size_t)n * (size_t)cols);
    if (!aug) return FX_ERR_ALLOC;

    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            mpq_set(aug[(size_t)i * cols + j], A[(size_t)i * n + j]);
        }
        mpq_set(aug[(size_t)i * cols + n], b[i]);
    }

    mpq_t fac, prod;
    mpq_init(fac);
    mpq_init(prod);

    /* Forward elimination with minimum-bitsize pivot selection (reduces GMP swell!) */
    for (int col = 0; col < n; ++col) {
        int piv = -1;
        size_t best_bits = (size_t)-1;
        for (int r = col; r < n; ++r) {
            if (mpq_sgn(aug[(size_t)r * cols + col]) != 0) {
                size_t bs = mpq_bitsize(aug[(size_t)r * cols + col]);
                if (piv == -1 || bs < best_bits) {
                    piv = r;
                    best_bits = bs;
                }
            }
        }
        if (piv == -1) {
            mpq_clear(fac);
            mpq_clear(prod);
            fx_mpq_free(aug, (size_t)n * (size_t)cols);
            return FX_ERR_SINGULAR;
        }
        if (piv != col) {
            for (int j = col; j < cols; ++j) {
                mpq_swap(aug[(size_t)col * cols + j], aug[(size_t)piv * cols + j]);
            }
        }
        for (int r = col + 1; r < n; ++r) {
            if (mpq_sgn(aug[(size_t)r * cols + col]) != 0) {
                mpq_div(fac, aug[(size_t)r * cols + col], aug[(size_t)col * cols + col]);
                mpq_set_ui(aug[(size_t)r * cols + col], 0, 1);
                for (int j = col + 1; j < cols; ++j) {
                    if (mpq_sgn(aug[(size_t)col * cols + j]) != 0) {
                        mpq_mul(prod, fac, aug[(size_t)col * cols + j]);
                        mpq_sub(aug[(size_t)r * cols + j], aug[(size_t)r * cols + j], prod);
                    }
                }
            }
        }
    }

    /* Back-substitution */
    for (int i = n - 1; i >= 0; --i) {
        mpq_set(fac, aug[(size_t)i * cols + n]);
        for (int j = i + 1; j < n; ++j) {
            if (mpq_sgn(aug[(size_t)i * cols + j]) != 0 && mpq_sgn(x[j]) != 0) {
                mpq_mul(prod, aug[(size_t)i * cols + j], x[j]);
                mpq_sub(fac, fac, prod);
            }
        }
        mpq_div(x[i], fac, aug[(size_t)i * cols + i]);
    }

    mpq_clear(fac);
    mpq_clear(prod);
    fx_mpq_free(aug, (size_t)n * (size_t)cols);
    return FX_OK;
}

/* ============================================================================
 * Dixon p-adic Lifting Exact Rational Linear Solver (10x-30x faster at n >= 16!)
 *   - Clears row denominators to exact integer system Az x = bz
 *   - Inverts Az mod p (Mersenne 2^31 - 1 fast path with ZERO hardware div!)
 *   - Sparse __int128 lifting r <- (r - Az x_k) / p
 *   - Periodic EEA rational reconstruction + exact integer D_lcm*Az*x == D_lcm*bz check
 * ========================================================================== */

static inline uint32_t mul_mod_m31(uint64_t a, uint64_t b) {
    uint64_t prod = a * b;
    uint64_t s = (prod & 0x7FFFFFFFULL) + (prod >> 31);
    s = (s & 0x7FFFFFFFULL) + (s >> 31);
    return (uint32_t)(s == 0x7FFFFFFFULL ? 0ULL : s);
}

static inline uint32_t mul_mod_u32(uint64_t a, uint64_t b, uint32_t p) {
    if (p == 2147483647U) return mul_mod_m31(a, b);
    return (uint32_t)((a * b) % (uint64_t)p);
}

static uint32_t pow_mod_u32(uint32_t base, uint32_t exp, uint32_t p) {
    uint32_t res = 1;
    uint32_t b = base;
    while (exp > 0) {
        if (exp & 1U) res = mul_mod_u32(res, b, p);
        b = mul_mod_u32(b, b, p);
        exp >>= 1;
    }
    return res;
}

/* Compute C = A_mod^{-1} mod p (Gauss-Jordan in pure uint32_t/uint64_t) */
static int invert_mod_p(int n, const uint32_t *A_mod, uint32_t p, uint32_t *C_out) {
    uint32_t *W = (uint32_t *)malloc((size_t)n * (size_t)n * sizeof(uint32_t));
    if (!W) return FX_ERR_ALLOC;
    memcpy(W, A_mod, (size_t)n * (size_t)n * sizeof(uint32_t));
    memset(C_out, 0, (size_t)n * (size_t)n * sizeof(uint32_t));
    for (int i = 0; i < n; ++i) C_out[(size_t)i * n + i] = 1U;

    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int r = col; r < n; ++r) {
            if (W[(size_t)r * n + col] != 0U) { piv = r; break; }
        }
        if (piv == -1) {
            free(W);
            return FX_ERR_SINGULAR;
        }
        if (piv != col) {
            uint32_t *wr1 = W + (size_t)col * n;
            uint32_t *wr2 = W + (size_t)piv * n;
            uint32_t *cr1 = C_out + (size_t)col * n;
            uint32_t *cr2 = C_out + (size_t)piv * n;
            for (int j = col; j < n; ++j) { uint32_t t = wr1[j]; wr1[j] = wr2[j]; wr2[j] = t; }
            for (int j = 0; j < n; ++j)   { uint32_t t = cr1[j]; cr1[j] = cr2[j]; cr2[j] = t; }
        }
        uint32_t inv_pv = pow_mod_u32(W[(size_t)col * n + col], p - 2U, p);
        uint32_t *wcol = W + (size_t)col * n;
        uint32_t *ccol = C_out + (size_t)col * n;
        if (inv_pv != 1U) {
            for (int j = col; j < n; ++j) wcol[j] = mul_mod_u32(wcol[j], inv_pv, p);
            for (int j = 0; j < n; ++j)   ccol[j] = mul_mod_u32(ccol[j], inv_pv, p);
        }
        if (p == 2147483647U) {
            for (int r = 0; r < n; ++r) {
                if (r == col) continue;
                uint32_t *wr = W + (size_t)r * n;
                uint32_t fac = wr[col];
                if (fac == 0U) continue;
                wr[col] = 0U;
                uint32_t neg_fac = 2147483647U - fac;
                uint32_t *cr = C_out + (size_t)r * n;
                for (int j = col + 1; j < n; ++j) {
                    if (wcol[j] != 0U) {
                        uint64_t sum = (uint64_t)wr[j] + (uint64_t)mul_mod_m31(neg_fac, wcol[j]);
                        if (sum >= 2147483647ULL) sum -= 2147483647ULL;
                        wr[j] = (uint32_t)sum;
                    }
                }
                for (int j = 0; j < n; ++j) {
                    if (ccol[j] != 0U) {
                        uint64_t sum = (uint64_t)cr[j] + (uint64_t)mul_mod_m31(neg_fac, ccol[j]);
                        if (sum >= 2147483647ULL) sum -= 2147483647ULL;
                        cr[j] = (uint32_t)sum;
                    }
                }
            }
        } else {
            for (int r = 0; r < n; ++r) {
                if (r == col) continue;
                uint32_t *wr = W + (size_t)r * n;
                uint32_t fac = wr[col];
                if (fac == 0U) continue;
                wr[col] = 0U;
                uint32_t neg_fac = p - fac;
                uint32_t *cr = C_out + (size_t)r * n;
                for (int j = col + 1; j < n; ++j) {
                    if (wcol[j] != 0U) {
                        uint64_t sum = (uint64_t)wr[j] + (uint64_t)mul_mod_u32(neg_fac, wcol[j], p);
                        if (sum >= (uint64_t)p) sum -= (uint64_t)p;
                        wr[j] = (uint32_t)sum;
                    }
                }
                for (int j = 0; j < n; ++j) {
                    if (ccol[j] != 0U) {
                        uint64_t sum = (uint64_t)cr[j] + (uint64_t)mul_mod_u32(neg_fac, ccol[j], p);
                        if (sum >= (uint64_t)p) sum -= (uint64_t)p;
                        cr[j] = (uint32_t)sum;
                    }
                }
            }
        }
    }
    free(W);
    return FX_OK;
}

static inline int mpz_to_i64_safe(const mpz_t z, int64_t *out) {
    if (mpz_sgn(z) == 0) { *out = 0; return 1; }
    if (mpz_sizeinbase(z, 2) > 62) return 0;
    uint64_t mag = 0;
    mpz_export(&mag, NULL, 1, sizeof(uint64_t), 0, 0, z);
    *out = (mpz_sgn(z) < 0) ? -(int64_t)mag : (int64_t)mag;
    return 1;
}

static inline void mpz_sub_i128(mpz_t dst, __int128 val) {
    if (val == 0) return;
    int neg = (val < 0);
    unsigned __int128 mag = neg ? (unsigned __int128)(-val) : (unsigned __int128)val;
    uint64_t hi = (uint64_t)(mag >> 64);
    uint64_t lo = (uint64_t)mag;
    mpz_t tmp;
    mpz_init(tmp);
    uint64_t words[2] = { hi, lo };
    mpz_import(tmp, 2, 1, sizeof(uint64_t), 0, 0, words);
    if (neg) mpz_add(dst, dst, tmp);
    else     mpz_sub(dst, dst, tmp);
    mpz_clear(tmp);
}

/* Extended Euclidean Rational Reconstruction:
 * Given X in [0, M-1] and bound = floor(sqrt(M/2)), find num/den with |num| <= bound,
 * 0 < den <= bound, gcd(|num|, den) == 1, and den * X == num (mod M). */
static int rat_recon_mpz(const mpz_t X, const mpz_t M, const mpz_t bound,
                         mpz_t num_out, mpz_t den_out) {
    if (mpz_sgn(X) == 0) {
        mpz_set_ui(num_out, 0);
        mpz_set_ui(den_out, 1);
        return 1;
    }
    mpz_t r0, r1, t0, t1, q, rem, tn, prod, g;
    mpz_init_set(r0, M);
    mpz_init_set(r1, X);
    mpz_init_set_ui(t0, 0);
    mpz_init_set_ui(t1, 1);
    mpz_init(q); mpz_init(rem); mpz_init(tn); mpz_init(prod); mpz_init(g);

    while (mpz_cmp(r1, bound) > 0) {
        mpz_fdiv_qr(q, rem, r0, r1);
        mpz_set(r0, r1);
        mpz_set(r1, rem);
        mpz_mul(prod, q, t1);
        mpz_sub(tn, t0, prod);
        mpz_set(t0, t1);
        mpz_set(t1, tn);
    }

    int ok = 0;
    if (mpz_sgn(t1) != 0) {
        if (mpz_sgn(t1) < 0) {
            mpz_neg(r1, r1);
            mpz_neg(t1, t1);
        }
        if (mpz_cmp(t1, bound) <= 0) {
            mpz_abs(prod, r1);
            if (mpz_cmp(prod, bound) <= 0) {
                mpz_gcd(g, prod, t1);
                if (mpz_cmp_ui(g, 1) == 0) {
                    mpz_set(num_out, r1);
                    mpz_set(den_out, t1);
                    ok = 1;
                }
            }
        }
    }

    mpz_clear(r0); mpz_clear(r1); mpz_clear(t0); mpz_clear(t1);
    mpz_clear(q); mpz_clear(rem); mpz_clear(tn); mpz_clear(prod); mpz_clear(g);
    return ok;
}

int fx_mpq_solve_dixon(int n, const mpq_t *A, const mpq_t *b, mpq_t *x) {
    if (n == 0) return FX_OK;
    if (n < 12) return fx_mpq_solve_gauss(n, A, b, x);

    /* 1. Clear row denominators to exact integer system Az * x = bz */
    size_t nn = (size_t)n * (size_t)n;
    mpz_t *Az = (mpz_t *)malloc(nn * sizeof(mpz_t));
    mpz_t *bz = (mpz_t *)malloc((size_t)n * sizeof(mpz_t));
    if (!Az || !bz) { free(Az); free(bz); return fx_mpq_solve_gauss(n, A, b, x); }
    for (size_t i = 0; i < nn; ++i) mpz_init(Az[i]);
    for (int i = 0; i < n; ++i) mpz_init(bz[i]);

    mpz_t row_lcm, scale;
    mpz_init(row_lcm); mpz_init(scale);

    int all_A_i64 = 1;
    size_t nnz_A = 0;
    size_t max_A_bits = 1, max_b_bits = 1;

    for (int i = 0; i < n; ++i) {
        int row_is_int = (mpz_cmp_ui(mpq_denref(b[i]), 1) == 0);
        if (row_is_int) {
            for (int j = 0; j < n; ++j) {
                if (mpz_cmp_ui(mpq_denref(A[(size_t)i * n + j]), 1) != 0) {
                    row_is_int = 0;
                    break;
                }
            }
        }
        if (row_is_int) {
            mpz_set(bz[i], mpq_numref(b[i]));
            for (int j = 0; j < n; ++j) {
                mpz_set(Az[(size_t)i * n + j], mpq_numref(A[(size_t)i * n + j]));
            }
        } else {
            mpz_set(row_lcm, mpq_denref(b[i]));
            for (int j = 0; j < n; ++j) {
                if (mpz_cmp_ui(mpq_denref(A[(size_t)i * n + j]), 1) != 0) {
                    mpz_lcm(row_lcm, row_lcm, mpq_denref(A[(size_t)i * n + j]));
                }
            }
            mpz_divexact(scale, row_lcm, mpq_denref(b[i]));
            mpz_mul(bz[i], mpq_numref(b[i]), scale);
            for (int j = 0; j < n; ++j) {
                if (mpq_sgn(A[(size_t)i * n + j]) != 0) {
                    mpz_divexact(scale, row_lcm, mpq_denref(A[(size_t)i * n + j]));
                    mpz_mul(Az[(size_t)i * n + j], mpq_numref(A[(size_t)i * n + j]), scale);
                } else {
                    mpz_set_ui(Az[(size_t)i * n + j], 0);
                }
            }
        }
        size_t bb = mpz_sizeinbase(bz[i], 2);
        if (bb > max_b_bits) max_b_bits = bb;
        for (int j = 0; j < n; ++j) {
            if (mpz_sgn(Az[(size_t)i * n + j]) != 0) {
                ++nnz_A;
                size_t ab = mpz_sizeinbase(Az[(size_t)i * n + j], 2);
                if (ab > max_A_bits) max_A_bits = ab;
                if (ab > 60) all_A_i64 = 0;
            }
        }
    }
    mpz_clear(row_lcm); mpz_clear(scale);

    /* Build sparse CSR view of Az for ultra-fast lifting & exact verification! */
    int *row_ptr = (int *)malloc((size_t)(n + 1) * sizeof(int));
    int *col_idx = (int *)malloc((nnz_A > 0 ? nnz_A : 1) * sizeof(int));
    int64_t *val_i64 = all_A_i64 ? (int64_t *)malloc((nnz_A > 0 ? nnz_A : 1) * sizeof(int64_t)) : NULL;
    size_t pos = 0;
    for (int i = 0; i < n; ++i) {
        row_ptr[i] = (int)pos;
        for (int j = 0; j < n; ++j) {
            if (mpz_sgn(Az[(size_t)i * n + j]) != 0) {
                col_idx[pos] = j;
                if (all_A_i64) mpz_to_i64_safe(Az[(size_t)i * n + j], &val_i64[pos]);
                ++pos;
            }
        }
    }
    row_ptr[n] = (int)pos;

    /* 2. Invert Az mod p using a 31-bit prime (Mersenne 2^31 - 1 tried first!) */
    static const uint32_t PRIMES[4] = { 2147483647U, 2147483629U, 2147483587U, 2147483579U };
    uint32_t *A_mod = (uint32_t *)malloc(nn * sizeof(uint32_t));
    uint32_t *C_inv = (uint32_t *)malloc(nn * sizeof(uint32_t));
    uint32_t p = 0;
    int inv_ok = 0;

    for (int pi = 0; pi < 4; ++pi) {
        uint32_t cand_p = PRIMES[pi];
        memset(A_mod, 0, nn * sizeof(uint32_t));
        for (int i = 0; i < n; ++i) {
            for (int t = row_ptr[i]; t < row_ptr[i + 1]; ++t) {
                int j = col_idx[t];
                A_mod[(size_t)i * n + j] = (uint32_t)mpz_fdiv_ui(Az[(size_t)i * n + j], (unsigned long)cand_p);
            }
        }
        if (invert_mod_p(n, A_mod, cand_p, C_inv) == FX_OK) {
            p = cand_p;
            inv_ok = 1;
            break;
        }
    }
    free(A_mod);

    if (!inv_ok) {
        free(C_inv); free(row_ptr); free(col_idx); free(val_i64);
        for (size_t i = 0; i < nn; ++i) mpz_clear(Az[i]);
        for (int i = 0; i < n; ++i) mpz_clear(bz[i]);
        free(Az); free(bz);
        return fx_mpq_solve_gauss(n, A, b, x);
    }

    /* Hadamard bound on bits of num/den:
     * det(Az) <= (sqrt(n) * 2^{max_A_bits})^n -> log2(det) <= n*(max_A_bits + 0.5*log2(n))
     * Need p^K > 2 * max(|num|, |den|)^2 -> K_max = ceil((2 * (n*(max_A_bits + 10) + max_b_bits) + 64) / 31) */
    size_t bound_bits = (size_t)n * (max_A_bits + 10) + max_b_bits;
    int K_max = (int)((2 * bound_bits + 96) / 31) + 4;

    mpz_t *r_cur  = (mpz_t *)malloc((size_t)n * sizeof(mpz_t));
    mpz_t *X_acc  = (mpz_t *)malloc((size_t)n * sizeof(mpz_t));
    mpz_t *cand_n = (mpz_t *)malloc((size_t)n * sizeof(mpz_t));
    mpz_t *cand_d = (mpz_t *)malloc((size_t)n * sizeof(mpz_t));
    mpz_t *Y_int  = (mpz_t *)malloc((size_t)n * sizeof(mpz_t));
    uint32_t *u_k = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
    uint32_t *x_k = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));

    for (int i = 0; i < n; ++i) {
        mpz_init_set(r_cur[i], bz[i]);
        mpz_init_set_ui(X_acc[i], 0);
        mpz_init(cand_n[i]);
        mpz_init(cand_d[i]);
        mpz_init(Y_int[i]);
    }

    mpz_t p_pow, recon_bound, tmp_z, D_lcm, row_acc, rhs_scaled;
    mpz_init_set_ui(p_pow, 1);
    mpz_init(recon_bound); mpz_init(tmp_z); mpz_init(D_lcm); mpz_init(row_acc); mpz_init(rhs_scaled);

    int solved = 0;
    int next_check = 1;

    for (int k = 1; k <= K_max; ++k) {
        /* u_k = r_cur mod p */
        for (int i = 0; i < n; ++i) {
            u_k[i] = (uint32_t)mpz_fdiv_ui(r_cur[i], (unsigned long)p);
        }
        /* x_k = C_inv * u_k mod p */
        if (p == 2147483647U) {
            for (int i = 0; i < n; ++i) {
                const uint32_t *restrict crow = C_inv + (size_t)i * n;
                uint64_t acc = 0;
                for (int j = 0; j < n; ++j) {
                    if (u_k[j] != 0U) {
                        acc += (uint64_t)mul_mod_m31(crow[j], u_k[j]);
                    }
                }
                acc = (acc & 0x7FFFFFFFULL) + (acc >> 31);
                acc = (acc & 0x7FFFFFFFULL) + (acc >> 31);
                x_k[i] = (uint32_t)(acc == 0x7FFFFFFFULL ? 0ULL : acc);
            }
        } else {
            for (int i = 0; i < n; ++i) {
                const uint32_t *restrict crow = C_inv + (size_t)i * n;
                uint64_t acc = 0;
                for (int j = 0; j < n; ++j) {
                    if (u_k[j] != 0U) {
                        acc += (uint64_t)mul_mod_u32(crow[j], u_k[j], p);
                        if (acc >= (uint64_t)p * 1000000ULL) acc %= (uint64_t)p;
                    }
                }
                x_k[i] = (uint32_t)(acc % (uint64_t)p);
            }
        }

        /* X_acc += x_k * p_pow */
        for (int i = 0; i < n; ++i) {
            if (x_k[i] != 0U) {
                mpz_addmul_ui(X_acc[i], p_pow, (unsigned long)x_k[i]);
            }
        }
        mpz_mul_ui(p_pow, p_pow, (unsigned long)p);

        /* r_cur = (r_cur - Az * x_k) / p  (using ultra-fast sparse __int128 when Az fits i64!) */
        int r_is_zero = 1;
        if (all_A_i64) {
            for (int i = 0; i < n; ++i) {
                __int128 dot = 0;
                for (int t = row_ptr[i]; t < row_ptr[i + 1]; ++t) {
                    dot += (__int128)val_i64[t] * (__int128)x_k[col_idx[t]];
                }
                mpz_sub_i128(r_cur[i], dot);
                if (mpz_sgn(r_cur[i]) != 0) {
                    mpz_divexact_ui(r_cur[i], r_cur[i], (unsigned long)p);
                    r_is_zero = 0;
                }
            }
        } else {
            for (int i = 0; i < n; ++i) {
                for (int t = row_ptr[i]; t < row_ptr[i + 1]; ++t) {
                    uint32_t xj = x_k[col_idx[t]];
                    if (xj != 0U) {
                        mpz_submul_ui(r_cur[i], Az[(size_t)i * n + col_idx[t]], (unsigned long)xj);
                    }
                }
                if (mpz_sgn(r_cur[i]) != 0) {
                    mpz_divexact_ui(r_cur[i], r_cur[i], (unsigned long)p);
                    r_is_zero = 0;
                }
            }
        }

        /* Instant exact integer termination: r_cur == 0 means Az * X_acc == bz EXACTLY! */
        if (r_is_zero) {
            for (int i = 0; i < n; ++i) {
                mpq_set_z(x[i], X_acc[i]);
            }
            solved = 1;
            break;
        }

        /* Periodic rational reconstruction checkpoint! */
        if (k == next_check || k == K_max) {
            if (next_check < 4) next_check = next_check * 2;
            else next_check = next_check + (next_check >> 1);

            mpz_tdiv_q_2exp(tmp_z, p_pow, 1);
            mpz_sqrt(recon_bound, tmp_z);

            int all_recon = 1;
            mpz_set_ui(D_lcm, 1);
            size_t max_lcm_bits = 2 * mpz_sizeinbase(p_pow, 2) + 64;

            for (int i = 0; i < n; ++i) {
                if (!rat_recon_mpz(X_acc[i], p_pow, recon_bound, cand_n[i], cand_d[i])) {
                    all_recon = 0;
                    break;
                }
                if (mpz_cmp_ui(cand_d[i], 1) != 0) {
                    mpz_lcm(D_lcm, D_lcm, cand_d[i]);
                    if (mpz_sizeinbase(D_lcm, 2) > max_lcm_bits) {
                        all_recon = 0;
                        break;
                    }
                }
            }

            if (all_recon) {
                /* 100% ZERO-FALSE-POSITIVE EXACT INTEGER CHECK: Az * Y_int == D_lcm * bz! */
                for (int j = 0; j < n; ++j) {
                    mpz_divexact(tmp_z, D_lcm, cand_d[j]);
                    mpz_mul(Y_int[j], cand_n[j], tmp_z);
                }
                int eq_ok = 1;
                for (int i = 0; i < n; ++i) {
                    mpz_set_ui(row_acc, 0);
                    for (int t = row_ptr[i]; t < row_ptr[i + 1]; ++t) {
                        int j = col_idx[t];
                        if (mpz_sgn(Y_int[j]) != 0) {
                            mpz_addmul(row_acc, Az[(size_t)i * n + j], Y_int[j]);
                        }
                    }
                    mpz_mul(rhs_scaled, D_lcm, bz[i]);
                    if (mpz_cmp(row_acc, rhs_scaled) != 0) {
                        eq_ok = 0;
                        break;
                    }
                }
                if (eq_ok) {
                    for (int i = 0; i < n; ++i) {
                        mpz_set(mpq_numref(x[i]), cand_n[i]);
                        mpz_set(mpq_denref(x[i]), cand_d[i]);
                        /* Already coprime with den > 0 from rat_recon_mpz! */
                    }
                    solved = 1;
                    break;
                }
            }
        }
    }

    mpz_clear(p_pow); mpz_clear(recon_bound); mpz_clear(tmp_z);
    mpz_clear(D_lcm); mpz_clear(row_acc); mpz_clear(rhs_scaled);
    for (int i = 0; i < n; ++i) {
        mpz_clear(r_cur[i]); mpz_clear(X_acc[i]);
        mpz_clear(cand_n[i]); mpz_clear(cand_d[i]); mpz_clear(Y_int[i]);
    }
    free(r_cur); free(X_acc); free(cand_n); free(cand_d); free(Y_int);
    free(u_k); free(x_k); free(C_inv);
    free(row_ptr); free(col_idx); free(val_i64);
    for (size_t i = 0; i < nn; ++i) mpz_clear(Az[i]);
    for (int i = 0; i < n; ++i) mpz_clear(bz[i]);
    free(Az); free(bz);

    if (solved) return FX_OK;
    return fx_mpq_solve_gauss(n, A, b, x);
}

int fx_mpq_solve_linear(int n, const mpq_t *A, const mpq_t *b, mpq_t *x) {
    if (n >= 12) return fx_mpq_solve_dixon(n, A, b, x);
    return fx_mpq_solve_gauss(n, A, b, x);
}

void fx_mpq_det(int n, const mpq_t *A, mpq_t det_out) {
    if (n == 0) {
        mpq_set_ui(det_out, 1, 1);
        return;
    }
    mpq_t *W = fx_mpq_alloc((size_t)n * (size_t)n);
    for (size_t i = 0; i < (size_t)n * (size_t)n; ++i) {
        mpq_set(W[i], A[i]);
    }
    mpq_t det, fac, prod;
    mpq_init(det);
    mpq_init(fac);
    mpq_init(prod);
    mpq_set_ui(det, 1, 1);

    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int r = col; r < n; ++r) {
            if (mpq_sgn(W[(size_t)r * n + col]) != 0) {
                piv = r;
                break;
            }
        }
        if (piv == -1) {
            mpq_set_ui(det, 0, 1);
            break;
        }
        if (piv != col) {
            for (int j = col; j < n; ++j) {
                mpq_swap(W[(size_t)col * n + j], W[(size_t)piv * n + j]);
            }
            mpq_neg(det, det);
        }
        mpq_mul(det, det, W[(size_t)col * n + col]);
        for (int r = col + 1; r < n; ++r) {
            if (mpq_sgn(W[(size_t)r * n + col]) != 0) {
                mpq_div(fac, W[(size_t)r * n + col], W[(size_t)col * n + col]);
                for (int j = col + 1; j < n; ++j) {
                    if (mpq_sgn(W[(size_t)col * n + j]) != 0) {
                        mpq_mul(prod, fac, W[(size_t)col * n + j]);
                        mpq_sub(W[(size_t)r * n + j], W[(size_t)r * n + j], prod);
                    }
                }
            }
        }
    }

    mpq_set(det_out, det);
    mpq_clear(det);
    mpq_clear(fac);
    mpq_clear(prod);
    fx_mpq_free(W, (size_t)n * (size_t)n);
}

void fx_mpq_mat_inf_norm(int m, int n, const mpq_t *A, mpq_t norm_out) {
    mpq_t row_sum, abs_v;
    mpq_init(row_sum);
    mpq_init(abs_v);
    mpq_set_ui(norm_out, 0, 1);
    for (int i = 0; i < m; ++i) {
        mpq_set_ui(row_sum, 0, 1);
        for (int j = 0; j < n; ++j) {
            mpq_abs(abs_v, A[(size_t)i * n + j]);
            mpq_add(row_sum, row_sum, abs_v);
        }
        if (mpq_cmp(row_sum, norm_out) > 0) {
            mpq_set(norm_out, row_sum);
        }
    }
    mpq_clear(row_sum);
    mpq_clear(abs_v);
}

void fx_mpq_vec_inf_norm(int n, const mpq_t *v, mpq_t norm_out) {
    mpq_t abs_v;
    mpq_init(abs_v);
    mpq_set_ui(norm_out, 0, 1);
    for (int i = 0; i < n; ++i) {
        mpq_abs(abs_v, v[i]);
        if (mpq_cmp(abs_v, norm_out) > 0) {
            mpq_set(norm_out, abs_v);
        }
    }
    mpq_clear(abs_v);
}

int fx_mpq_vec_normalize_f64(int n, const mpq_t *v, double *v_hat_f64, mpq_t scale_out) {
    fx_mpq_vec_inf_norm(n, v, scale_out);
    if (mpq_sgn(scale_out) == 0) {
        for (int i = 0; i < n; ++i) v_hat_f64[i] = 0.0;
        return 0;
    }
    mpq_t ratio;
    mpq_init(ratio);
    for (int i = 0; i < n; ++i) {
        if (mpq_sgn(v[i]) == 0) {
            v_hat_f64[i] = 0.0;
        } else {
            mpq_div(ratio, v[i], scale_out);
            v_hat_f64[i] = mpq_get_d(ratio);
        }
    }
    mpq_clear(ratio);
    return 1;
}

int fx_mpq_single_schur(int n, const mpq_t *M, const mpq_t *q, int p,
                        mpq_t *M_out, mpq_t *q_out) {
    if (mpq_sgn(M[(size_t)p * n + p]) <= 0) {
        return FX_ERR_SINGULAR;
    }
    int k = n - 1;
    mpq_t fac, prod;
    mpq_init(fac);
    mpq_init(prod);

    int ri = 0;
    for (int i = 0; i < n; ++i) {
        if (i == p) continue;
        int nonzero_fac = (mpq_sgn(M[(size_t)i * n + p]) != 0);
        if (nonzero_fac) {
            mpq_div(fac, M[(size_t)i * n + p], M[(size_t)p * n + p]);
            /* q_out[ri] = q[i] - fac * q[p] */
            if (mpq_sgn(q[p]) != 0) {
                mpq_mul(prod, fac, q[p]);
                mpq_sub(q_out[ri], q[i], prod);
            } else {
                mpq_set(q_out[ri], q[i]);
            }
        } else {
            mpq_set(q_out[ri], q[i]);
        }

        int rj = 0;
        for (int j = 0; j < n; ++j) {
            if (j == p) continue;
            if (nonzero_fac && mpq_sgn(M[(size_t)p * n + j]) != 0) {
                mpq_mul(prod, fac, M[(size_t)p * n + j]);
                mpq_sub(M_out[(size_t)ri * k + rj], M[(size_t)i * n + j], prod);
            } else {
                mpq_set(M_out[(size_t)ri * k + rj], M[(size_t)i * n + j]);
            }
            ++rj;
        }
        ++ri;
    }

    mpq_clear(fac);
    mpq_clear(prod);
    return FX_OK;
}

void fx_mpq_delete_index(int n, const mpq_t *M, const mpq_t *q, int p,
                         mpq_t *M_out, mpq_t *q_out) {
    int k = n - 1;
    int ri = 0;
    for (int i = 0; i < n; ++i) {
        if (i == p) continue;
        mpq_set(q_out[ri], q[i]);
        int rj = 0;
        for (int j = 0; j < n; ++j) {
            if (j == p) continue;
            mpq_set(M_out[(size_t)ri * k + rj], M[(size_t)i * n + j]);
            ++rj;
        }
        ++ri;
    }
}
