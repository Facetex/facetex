#define FACETEX_BUILD_DLL
#include "facetex.h"

#include <stdlib.h>
#include <string.h>
#include <math.h>

/* ============================================================================
 * 1. Exact GMP Basis Evaluation & Zero-False-Positive Certificate
 * ========================================================================== */

int fx_plcp_eval_basis_mpq(int n, const mpq_t *M, const mpq_t *q,
                           const uint8_t *in_B, mpq_t *w_out, mpq_t *z_out,
                           int *is_certified_out) {
    int b_cnt = 0;
    int *B_idx = (int *)malloc((size_t)n * sizeof(int));
    int *N_idx = (int *)malloc((size_t)n * sizeof(int));
    if (!B_idx || !N_idx) {
        free(B_idx);
        free(N_idx);
        return FX_ERR_ALLOC;
    }
    int n_cnt = 0;
    for (int i = 0; i < n; ++i) {
        mpq_set_ui(w_out[i], 0, 1);
        mpq_set_ui(z_out[i], 0, 1);
        if (in_B[i]) B_idx[b_cnt++] = i;
        else         N_idx[n_cnt++] = i;
    }

    int rc = FX_OK;
    if (b_cnt > 0) {
        mpq_t *MBB = fx_mpq_alloc((size_t)b_cnt * (size_t)b_cnt);
        mpq_t *rhs = fx_mpq_alloc((size_t)b_cnt);
        mpq_t *zB  = fx_mpq_alloc((size_t)b_cnt);
        if (!MBB || !rhs || !zB) {
            fx_mpq_free(MBB, (size_t)b_cnt * (size_t)b_cnt);
            fx_mpq_free(rhs, (size_t)b_cnt);
            fx_mpq_free(zB, (size_t)b_cnt);
            free(B_idx);
            free(N_idx);
            return FX_ERR_ALLOC;
        }
        for (int r = 0; r < b_cnt; ++r) {
            int gi = B_idx[r];
            mpq_neg(rhs[r], q[gi]);
            for (int c = 0; c < b_cnt; ++c) {
                mpq_set(MBB[(size_t)r * b_cnt + c], M[(size_t)gi * n + B_idx[c]]);
            }
        }
        rc = fx_mpq_solve_linear(b_cnt, MBB, rhs, zB);
        if (rc == FX_OK) {
            for (int r = 0; r < b_cnt; ++r) {
                mpq_set(z_out[B_idx[r]], zB[r]);
            }
        }
        fx_mpq_free(MBB, (size_t)b_cnt * (size_t)b_cnt);
        fx_mpq_free(rhs, (size_t)b_cnt);
        fx_mpq_free(zB, (size_t)b_cnt);
    }

    if (rc != FX_OK) {
        *is_certified_out = 0;
        free(B_idx);
        free(N_idx);
        return rc;
    }

    mpq_t prod;
    mpq_init(prod);
    for (int r = 0; r < n_cnt; ++r) {
        int gi = N_idx[r];
        mpq_set(w_out[gi], q[gi]);
        for (int c = 0; c < b_cnt; ++c) {
            int gj = B_idx[c];
            if (mpq_sgn(M[(size_t)gi * n + gj]) != 0 && mpq_sgn(z_out[gj]) != 0) {
                mpq_mul(prod, M[(size_t)gi * n + gj], z_out[gj]);
                mpq_add(w_out[gi], w_out[gi], prod);
            }
        }
    }
    mpq_clear(prod);

    int ok = 1;
    for (int i = 0; i < n; ++i) {
        if (mpq_sgn(w_out[i]) < 0 || mpq_sgn(z_out[i]) < 0) {
            ok = 0;
            break;
        }
    }
    *is_certified_out = ok;
    free(B_idx);
    free(N_idx);
    return FX_OK;
}

/* ============================================================================
 * 2. Fast AVX2-Friendly Float64 Mehrotra Infeasible P_*(kappa)-IPM Probe
 *    (Single LU factorization per Newton step reused across predictor+corrector!)
 * ========================================================================== */

static int plcp_ipm_probe_f64(int n, const double *M_f, const double *q_hat,
                              double eps_c, double eps_r, int max_iters,
                              double *w, double *z, int *iters_out) {
    double m_norm = 0.0;
    for (int i = 0; i < n; ++i) {
        double rs = 0.0;
        const double *row = M_f + (size_t)i * n;
        for (int j = 0; j < n; ++j) rs += fabs(row[j]);
        if (rs > m_norm) m_norm = rs;
    }
    double rho = fmax(2.0, 2.0 * m_norm);
    for (int i = 0; i < n; ++i) {
        w[i] = rho;
        z[i] = rho;
    }

    double *A_sys  = (double *)malloc((size_t)n * (size_t)n * sizeof(double));
    double *r      = (double *)malloc((size_t)n * sizeof(double));
    double *rhs    = (double *)malloc((size_t)n * sizeof(double));
    double *dz_aff = (double *)malloc((size_t)n * sizeof(double));
    double *dw_aff = (double *)malloc((size_t)n * sizeof(double));
    double *dz     = (double *)malloc((size_t)n * sizeof(double));
    double *dw     = (double *)malloc((size_t)n * sizeof(double));
    int    *piv    = (int *)malloc((size_t)n * sizeof(int));

    if (!A_sys || !r || !rhs || !dz_aff || !dw_aff || !dz || !dw || !piv) {
        free(A_sys); free(r); free(rhs); free(dz_aff); free(dw_aff); free(dz); free(dw); free(piv);
        return FX_ERR_ALLOC;
    }

    int it_done = 0;
    for (int it = 1; it <= max_iters; ++it) {
        it_done = it;
        double comp = 0.0;
        double res_inf = 0.0;
        for (int i = 0; i < n; ++i) {
            const double *restrict row = M_f + (size_t)i * n;
            double Mz = 0.0;
            for (int j = 0; j < n; ++j) Mz += row[j] * z[j];
            r[i] = w[i] - Mz - q_hat[i];
            double ar = fabs(r[i]);
            if (ar > res_inf) res_inf = ar;
            comp += w[i] * z[i];
        }
        if (comp <= eps_c && res_inf <= eps_r) {
            break;
        }
        if (isnan(comp) || isnan(res_inf) || isinf(comp)) {
            break;
        }

        double mu = comp / (double)n;

        /* Assemble A_sys = W + Z M and factor ONCE for predictor + corrector! */
        for (int i = 0; i < n; ++i) {
            const double *restrict mrow = M_f + (size_t)i * n;
            double *restrict arow = A_sys + (size_t)i * n;
            const double zi = z[i];
            for (int j = 0; j < n; ++j) {
                arow[j] = zi * mrow[j];
            }
            arow[i] += w[i];
        }
        if (fx_lu_factor_f64(n, A_sys, piv) != FX_OK) {
            break;
        }

        /* Step 1: Affine-scaling predictor */
        for (int i = 0; i < n; ++i) {
            rhs[i] = -w[i] * z[i] + z[i] * r[i];
        }
        fx_lu_solve_f64(n, A_sys, piv, rhs, dz_aff);
        for (int i = 0; i < n; ++i) {
            const double *restrict mrow = M_f + (size_t)i * n;
            double sum = -r[i];
            for (int j = 0; j < n; ++j) sum += mrow[j] * dz_aff[j];
            dw_aff[i] = sum;
        }

        double alpha_aff = 1.0;
        for (int i = 0; i < n; ++i) {
            if (dw_aff[i] < 0.0) {
                double a = -w[i] / dw_aff[i];
                if (a < alpha_aff) alpha_aff = a;
            }
            if (dz_aff[i] < 0.0) {
                double a = -z[i] / dz_aff[i];
                if (a < alpha_aff) alpha_aff = a;
            }
        }
        double mu_aff = 0.0;
        for (int i = 0; i < n; ++i) {
            mu_aff += (w[i] + alpha_aff * dw_aff[i]) * (z[i] + alpha_aff * dz_aff[i]);
        }
        mu_aff /= (double)n;
        double ratio = mu_aff / fmax(mu, 1e-30);
        double sigma = ratio * ratio * ratio;
        if (sigma < 0.05) sigma = 0.05;
        if (sigma > 0.5)  sigma = 0.5;

        /* Step 2: Mehrotra corrector (reusing LU factors!) */
        for (int i = 0; i < n; ++i) {
            rhs[i] = sigma * mu - w[i] * z[i] - dw_aff[i] * dz_aff[i] + z[i] * r[i];
        }
        fx_lu_solve_f64(n, A_sys, piv, rhs, dz);
        for (int i = 0; i < n; ++i) {
            const double *restrict mrow = M_f + (size_t)i * n;
            double sum = -r[i];
            for (int j = 0; j < n; ++j) sum += mrow[j] * dz[j];
            dw[i] = sum;
        }

        double alpha = 1.0;
        for (int i = 0; i < n; ++i) {
            if (dw[i] < 0.0) {
                double a = 0.95 * (-w[i] / dw[i]);
                if (a < alpha) alpha = a;
            }
            if (dz[i] < 0.0) {
                double a = 0.95 * (-z[i] / dz[i]);
                if (a < alpha) alpha = a;
            }
        }

        /* Safeguard fallback: if Mehrotra step is cramped (< 0.05) on strongly non-PSD M,
         * try a pure Potra-Sheng damped centering step reusing the exact same LU factors! */
        if (alpha < 0.05) {
            double *dz_safe = dz_aff; /* reuse already-consumed buffer */
            double *dw_safe = dw_aff;
            for (int i = 0; i < n; ++i) {
                rhs[i] = 0.3 * mu - w[i] * z[i] + z[i] * r[i];
            }
            fx_lu_solve_f64(n, A_sys, piv, rhs, dz_safe);
            for (int i = 0; i < n; ++i) {
                const double *restrict mrow = M_f + (size_t)i * n;
                double sum = -r[i];
                for (int j = 0; j < n; ++j) sum += mrow[j] * dz_safe[j];
                dw_safe[i] = sum;
            }
            double alpha_safe = 1.0;
            for (int i = 0; i < n; ++i) {
                if (dw_safe[i] < 0.0) {
                    double a = 0.95 * (-w[i] / dw_safe[i]);
                    if (a < alpha_safe) alpha_safe = a;
                }
                if (dz_safe[i] < 0.0) {
                    double a = 0.95 * (-z[i] / dz_safe[i]);
                    if (a < alpha_safe) alpha_safe = a;
                }
            }
            if (alpha_safe > alpha) {
                memcpy(dz, dz_safe, (size_t)n * sizeof(double));
                memcpy(dw, dw_safe, (size_t)n * sizeof(double));
                alpha = alpha_safe;
            }
        }

        for (int i = 0; i < n; ++i) {
            w[i] += alpha * dw[i];
            z[i] += alpha * dz[i];
        }
    }

    *iters_out = it_done;
    free(A_sys); free(r); free(rhs); free(dz_aff); free(dw_aff); free(dz); free(dw); free(piv);
    return FX_OK;
}

/* ============================================================================
 * 3. Algorithm 1 (Paper 4): Exact q-Independent Iterative Principal Facial Reduction
 * ========================================================================== */

int fx_solve_plcp_mpq(int n, const mpq_t *M, const mpq_t *q,
                      double chi_ub, int max_probe_iters,
                      uint8_t *B_out, mpq_t *w_out, mpq_t *z_out,
                      fx_plcp_stats_t *stats) {
    double t_start = fx_now_ms();
    memset(stats, 0, sizeof(*stats));
    if (n <= 0) return FX_ERR_INVALID_ARG;
    if (chi_ub < 1.0) chi_ub = 1.0;

    /* Lazy-GMP optimization: compute M_norm and run Round 1 directly from M, q
     * WITHOUT copying/dividing all n^2 mpq_t entries unless multi-scale peeling is needed! */
    double t0 = fx_now_ms();
    mpq_t M_norm;
    mpq_init(M_norm);
    fx_mpq_mat_inf_norm(n, n, M, M_norm);
    if (mpq_sgn(M_norm) <= 0) {
        mpq_clear(M_norm);
        stats->status = FX_ERR_INVALID_ARG;
        return FX_ERR_INVALID_ARG;
    }

    int k = n;
    int lazy_round1 = 1; /* 1 while (M_cur, q_cur) has not been materialized yet */
    mpq_t *M_cur = NULL;
    mpq_t *q_cur = NULL;
    int   *active = (int *)malloc((size_t)n * sizeof(int));
    uint8_t *B_set = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));
    for (int i = 0; i < n; ++i) active[i] = i;
    stats->exact_ms += (fx_now_ms() - t0);

    double *M_f   = (double *)malloc((size_t)n * (size_t)n * sizeof(double));
    double *q_hat = (double *)malloc((size_t)n * sizeof(double));
    double *w_p   = (double *)malloc((size_t)n * sizeof(double));
    double *z_p   = (double *)malloc((size_t)n * sizeof(double));
    int    *lock_gid  = (int *)malloc((size_t)n * sizeof(int));
    uint8_t *lock_kind = (uint8_t *)malloc((size_t)n * sizeof(uint8_t));

    mpq_t s_scale, tmp_div;
    mpq_init(s_scale);
    mpq_init(tmp_div);

    while (k > 0) {
        const mpq_t *q_ref = lazy_round1 ? q : q_cur;
        /* Exact zero / nonnegative termination check (handles all degenerate q_cur == 0!) */
        int all_nonneg = 1;
        for (int i = 0; i < k; ++i) {
            if (mpq_sgn(q_ref[i]) < 0) {
                all_nonneg = 0;
                break;
            }
        }
        if (all_nonneg) {
            break;
        }

        stats->rounds++;

        /* Exact rational scale normalization q_hat = q_cur / ||q_cur||_inf */
        double te0 = fx_now_ms();
        fx_mpq_vec_normalize_f64(k, q_ref, q_hat, s_scale);
        double mu_t = 0.0;
        if (lazy_round1) {
            double inv_mn = 1.0 / mpq_get_d(M_norm);
            int use_fast_d = (inv_mn > 1e-250 && inv_mn < 1e250 && !isnan(inv_mn) && !isinf(inv_mn));
            for (int i = 0; i < k; ++i) {
                double rs = 0.0;
                for (int j = 0; j < k; ++j) {
                    double v = 0.0;
                    if (mpq_sgn(M[(size_t)i * k + j]) != 0) {
                        if (use_fast_d) {
                            v = mpq_get_d(M[(size_t)i * k + j]) * inv_mn;
                        } else {
                            mpq_div(tmp_div, M[(size_t)i * k + j], M_norm);
                            v = mpq_get_d(tmp_div);
                        }
                    }
                    M_f[(size_t)i * k + j] = v;
                    rs += fabs(v);
                }
                if (rs > mu_t) mu_t = rs;
            }
        } else {
            for (int i = 0; i < k; ++i) {
                double rs = 0.0;
                for (int j = 0; j < k; ++j) {
                    double v = mpq_get_d(M_cur[(size_t)i * k + j]);
                    M_f[(size_t)i * k + j] = v;
                    rs += fabs(v);
                }
                if (rs > mu_t) mu_t = rs;
            }
        }
        stats->exact_ms += (fx_now_ms() - te0);

        double omp = 1.0 + mu_t;
        double eps_c = 1.0 / (64.0 * chi_ub * omp * omp * omp * omp);
        double eps_r = 1.0 / (16.0 * chi_ub * omp * omp);
        if (eps_c < 1e-13) eps_c = 1e-13;
        if (eps_r < 1e-11) eps_r = 1e-11;
        double tau_t = 1.0 / (2.0 * omp);

        /* Fast AVX2 float64 Mehrotra IPM probe */
        double ti0 = fx_now_ms();
        int iters = 0;
        plcp_ipm_probe_f64(k, M_f, q_hat, eps_c, eps_r, max_probe_iters, w_p, z_p, &iters);
        stats->ipm_ms += (fx_now_ms() - ti0);
        stats->total_ipm_iters += iters;
        if (iters > stats->max_ipm_per_rd) stats->max_ipm_per_rd = iters;

        /* FAST-PATH ZERO-FALSE-POSITIVE CERTIFICATION:
         * Before paying for sequential GMP Schur eliminations, test the tentative full
         * complement partition (B_set U {active[p] : z_p[p] > w_p[p]}) via ONE Dixon solve!
         * By Samelson-Thrall-Wesler uniqueness, certification on original (M,q) is 100% exact! */
        {
            uint8_t *B_tent = (uint8_t *)malloc((size_t)n * sizeof(uint8_t));
            if (B_tent) {
                memcpy(B_tent, B_set, (size_t)n);
                for (int p = 0; p < k; ++p) {
                    if (z_p[p] > w_p[p]) B_tent[active[p]] = 1;
                }
                double tv0 = fx_now_ms();
                int cert = 0;
                int rc_t = fx_plcp_eval_basis_mpq(n, M, q, B_tent, w_out, z_out, &cert);
                stats->exact_ms += (fx_now_ms() - tv0);
                if (rc_t == FX_OK && cert) {
                    memcpy(B_out, B_tent, (size_t)n);
                    free(B_tent);
                    stats->status = FX_OK;
                    goto cleanup_done;
                }
                free(B_tent);
            }
        }

        /* Identify safely locked coordinates for multi-scale peeling */
        int n_locks = 0;
        int best_p = 0;
        double best_val = -1.0;
        for (int p = 0; p < k; ++p) {
            double mv = fmax(w_p[p], z_p[p]);
            if (mv > best_val) {
                best_val = mv;
                best_p = p;
            }
            if (w_p[p] >= tau_t && z_p[p] < tau_t) {
                lock_gid[n_locks] = active[p];
                lock_kind[n_locks] = 0; /* N: z*_p = 0 */
                ++n_locks;
            } else if (z_p[p] >= tau_t && w_p[p] < tau_t) {
                lock_gid[n_locks] = active[p];
                lock_kind[n_locks] = 1; /* B: w*_p = 0 */
                ++n_locks;
            }
        }
        if (n_locks == 0) {
            lock_gid[0] = active[best_p];
            lock_kind[0] = (z_p[best_p] > w_p[best_p]) ? 1 : 0;
            n_locks = 1;
        }

        /* FAST-PATH SKIP: if ALL k remaining coordinates locked, skip all GMP Schur work! */
        if (n_locks == k) {
            for (int l = 0; l < n_locks; ++l) {
                if (lock_kind[l] == 1) {
                    B_set[lock_gid[l]] = 1;
                    stats->pivots_done++;
                } else {
                    stats->deletions_done++;
                }
            }
            k = 0;
            break;
        }

        /* Materialize exact GMP (M_cur, q_cur) now that multi-scale peeling is required! */
        double ts0 = fx_now_ms();
        if (lazy_round1) {
            M_cur = fx_mpq_alloc((size_t)n * (size_t)n);
            q_cur = fx_mpq_alloc((size_t)n);
            for (int i = 0; i < n; ++i) {
                mpq_set(q_cur[i], q[i]);
                for (int j = 0; j < n; ++j) {
                    if (mpq_sgn(M[(size_t)i * n + j]) != 0) {
                        mpq_div(M_cur[(size_t)i * n + j], M[(size_t)i * n + j], M_norm);
                    }
                }
            }
            lazy_round1 = 0;
        }

        /* Apply locked deletions and exact GMP single-index Schur eliminations */
        for (int l = 0; l < n_locks; ++l) {
            int gid = lock_gid[l];
            int pos = -1;
            for (int p = 0; p < k; ++p) {
                if (active[p] == gid) { pos = p; break; }
            }
            if (pos < 0) continue;
            int kn = k - 1;
            mpq_t *M_next = (kn > 0) ? fx_mpq_alloc((size_t)kn * (size_t)kn) : NULL;
            mpq_t *q_next = (kn > 0) ? fx_mpq_alloc((size_t)kn) : NULL;

            if (lock_kind[l] == 0) {
                stats->deletions_done++;
                if (kn > 0) fx_mpq_delete_index(k, M_cur, q_cur, pos, M_next, q_next);
            } else {
                B_set[gid] = 1;
                stats->pivots_done++;
                if (kn > 0) {
                    int rc = fx_mpq_single_schur(k, M_cur, q_cur, pos, M_next, q_next);
                    if (rc != FX_OK) {
                        fx_mpq_free(M_next, (size_t)kn * (size_t)kn);
                        fx_mpq_free(q_next, (size_t)kn);
                        goto cleanup_fail;
                    }
                }
            }
            fx_mpq_free(M_cur, (size_t)k * (size_t)k);
            fx_mpq_free(q_cur, (size_t)k);
            M_cur = M_next;
            q_cur = q_next;
            for (int p = pos; p < kn; ++p) active[p] = active[p + 1];
            k = kn;
        }
        stats->exact_ms += (fx_now_ms() - ts0);
    }

    /* Final exact linear-algebra recovery & zero-false-positive certification on ORIGINAL (M, q)! */
    {
        double tr0 = fx_now_ms();
        int certified = 0;
        int rc = fx_plcp_eval_basis_mpq(n, M, q, B_set, w_out, z_out, &certified);
        stats->exact_ms += (fx_now_ms() - tr0);
        memcpy(B_out, B_set, (size_t)n);
        stats->status = (rc == FX_OK && certified) ? FX_OK : FX_ERR_NO_CONVERGE;
    }

    goto cleanup_done;

cleanup_fail:
    stats->status = FX_ERR_SINGULAR;

cleanup_done:
    mpq_clear(M_norm);
    mpq_clear(s_scale);
    mpq_clear(tmp_div);
    if (M_cur) fx_mpq_free(M_cur, (size_t)k * (size_t)k);
    if (q_cur) fx_mpq_free(q_cur, (size_t)k);
    free(active);
    free(B_set);
    free(M_f);
    free(q_hat);
    free(w_p);
    free(z_p);
    free(lock_gid);
    free(lock_kind);
    stats->elapsed_ms = fx_now_ms() - t_start;
    return stats->status;
}

int fx_solve_plcp_auto_mpq(int n, const mpq_t *M, const mpq_t *q,
                           uint8_t *B_out, mpq_t *w_out, mpq_t *z_out,
                           fx_plcp_stats_t *stats) {
    double t_start = fx_now_ms();
    double chi_hat = 4.0;
    int cap_iters = 60;
    int total_ipm = 0;
    double total_ipm_ms = 0.0;
    double total_exact_ms = 0.0;

    for (int g = 1; g <= 8; ++g) {
        fx_plcp_stats_t st;
        int rc = fx_solve_plcp_mpq(n, M, q, chi_hat, cap_iters, B_out, w_out, z_out, &st);
        total_ipm += st.total_ipm_iters;
        total_ipm_ms += st.ipm_ms;
        total_exact_ms += st.exact_ms;
        if (rc == FX_OK) {
            *stats = st;
            stats->total_ipm_iters = total_ipm;
            stats->ipm_ms = total_ipm_ms;
            stats->exact_ms = total_exact_ms;
            stats->squaring_guesses = g;
            stats->elapsed_ms = fx_now_ms() - t_start;
            return FX_OK;
        }
        chi_hat = chi_hat * chi_hat;
        cap_iters = (cap_iters * 2 > 1200) ? 1200 : cap_iters * 2;
    }

    memset(stats, 0, sizeof(*stats));
    stats->status = FX_ERR_NO_CONVERGE;
    stats->total_ipm_iters = total_ipm;
    stats->squaring_guesses = 8;
    stats->elapsed_ms = fx_now_ms() - t_start;
    return FX_ERR_NO_CONVERGE;
}

/* Helper: parse string arrays to MPQ */
static int parse_plcp_inputs(int n, const char *const *M_str, const char *const *q_str,
                             mpq_t **M_out, mpq_t **q_out) {
    mpq_t *M = fx_mpq_alloc((size_t)n * (size_t)n);
    mpq_t *q = fx_mpq_alloc((size_t)n);
    if (!M || !q) {
        fx_mpq_free(M, (size_t)n * (size_t)n);
        fx_mpq_free(q, (size_t)n);
        return FX_ERR_ALLOC;
    }
    for (size_t i = 0; i < (size_t)n * (size_t)n; ++i) {
        if (fx_mpq_set_from_str(M[i], M_str[i]) != FX_OK) {
            fx_mpq_free(M, (size_t)n * (size_t)n);
            fx_mpq_free(q, (size_t)n);
            return FX_ERR_INVALID_ARG;
        }
    }
    for (int i = 0; i < n; ++i) {
        if (fx_mpq_set_from_str(q[i], q_str[i]) != FX_OK) {
            fx_mpq_free(M, (size_t)n * (size_t)n);
            fx_mpq_free(q, (size_t)n);
            return FX_ERR_INVALID_ARG;
        }
    }
    *M_out = M;
    *q_out = q;
    return FX_OK;
}

FX_API int fx_solve_plcp_str(int n, const char *const *M_str, const char *const *q_str,
                             double chi_ub, int auto_condition,
                             uint8_t *B_out, char **w_str_out, char **z_str_out,
                             fx_plcp_stats_t *stats) {
    mpq_t *M = NULL, *q = NULL;
    int rc = parse_plcp_inputs(n, M_str, q_str, &M, &q);
    if (rc != FX_OK) return rc;

    mpq_t *w = fx_mpq_alloc((size_t)n);
    mpq_t *z = fx_mpq_alloc((size_t)n);
    if (auto_condition) {
        rc = fx_solve_plcp_auto_mpq(n, M, q, B_out, w, z, stats);
    } else {
        rc = fx_solve_plcp_mpq(n, M, q, chi_ub, 400, B_out, w, z, stats);
    }

    if (rc == FX_OK && w_str_out && z_str_out) {
        for (int i = 0; i < n; ++i) {
            w_str_out[i] = fx_mpq_to_new_str(w[i]);
            z_str_out[i] = fx_mpq_to_new_str(z[i]);
        }
    }

    fx_mpq_free(M, (size_t)n * (size_t)n);
    fx_mpq_free(q, (size_t)n);
    fx_mpq_free(w, (size_t)n);
    fx_mpq_free(z, (size_t)n);
    return rc;
}

/* ============================================================================
 * 4. Compiled C Reference Baselines for P-LCP:
 *    - Direct Float64 Mehrotra IPM (no facial reduction)
 *    - Murty's Principal Pivoting Algorithm (1978)
 *    - Lemke's Complementary Pivoting Algorithm (1965)
 * ========================================================================== */

FX_API int fx_baseline_plcp_direct_ipm_str(int n, const char *const *M_str,
                                           const char *const *q_str,
                                           int max_iters, uint8_t *B_out,
                                           fx_plcp_base_stats_t *stats) {
    memset(stats, 0, sizeof(*stats));
    if (n <= 0) return FX_ERR_INVALID_ARG;
    mpq_t *M = NULL, *q = NULL;
    int rc = parse_plcp_inputs(n, M_str, q_str, &M, &q);
    if (rc != FX_OK) return rc;

    double t_start = fx_now_ms();
    mpq_t M_norm, q_scale;
    mpq_init(M_norm);
    mpq_init(q_scale);
    fx_mpq_mat_inf_norm(n, n, M, M_norm);

    double *M_f = (double *)malloc((size_t)n * (size_t)n * sizeof(double));
    double *q_f = (double *)malloc((size_t)n * sizeof(double));
    double *w_f = (double *)malloc((size_t)n * sizeof(double));
    double *z_f = (double *)malloc((size_t)n * sizeof(double));

    mpq_t tmp;
    mpq_init(tmp);
    for (size_t i = 0; i < (size_t)n * (size_t)n; ++i) {
        mpq_div(tmp, M[i], M_norm);
        M_f[i] = mpq_get_d(tmp);
    }
    mpq_clear(tmp);
    fx_mpq_vec_normalize_f64(n, q, q_f, q_scale);

    int iters = 0;
    plcp_ipm_probe_f64(n, M_f, q_f, 1e-13, 1e-12, max_iters, w_f, z_f, &iters);
    stats->elapsed_ms = fx_now_ms() - t_start;
    stats->iters_or_pivots = iters;

    for (int i = 0; i < n; ++i) {
        B_out[i] = (z_f[i] > w_f[i]) ? 1 : 0;
    }

    /* Check exact GMP certificate of returned basis (excluded from solver elapsed_ms!) */
    mpq_t *w_ex = fx_mpq_alloc((size_t)n);
    mpq_t *z_ex = fx_mpq_alloc((size_t)n);
    int cert = 0;
    fx_plcp_eval_basis_mpq(n, M, q, B_out, w_ex, z_ex, &cert);
    stats->certified_exact = cert;
    stats->status = cert ? FX_OK : FX_ERR_NO_CONVERGE;

    mpq_clear(M_norm);
    mpq_clear(q_scale);
    fx_mpq_free(M, (size_t)n * (size_t)n);
    fx_mpq_free(q, (size_t)n);
    fx_mpq_free(w_ex, (size_t)n);
    fx_mpq_free(z_ex, (size_t)n);
    free(M_f); free(q_f); free(w_f); free(z_f);
    return stats->status;
}

FX_API int fx_baseline_plcp_murty_str(int n, const char *const *M_str,
                                      const char *const *q_str,
                                      int max_pivots, uint8_t *B_out,
                                      fx_plcp_base_stats_t *stats) {
    memset(stats, 0, sizeof(*stats));
    if (n <= 0) return FX_ERR_INVALID_ARG;
    mpq_t *M = NULL, *q = NULL;
    int rc = parse_plcp_inputs(n, M_str, q_str, &M, &q);
    if (rc != FX_OK) return rc;

    double *T = (double *)malloc((size_t)n * (size_t)n * sizeof(double));
    double *rhs = (double *)malloc((size_t)n * sizeof(double));
    uint8_t *in_B = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));

    /* Convert M and normalized q into float64 tableau */
    mpq_t q_scale;
    mpq_init(q_scale);
    fx_mpq_vec_normalize_f64(n, q, rhs, q_scale);
    for (size_t i = 0; i < (size_t)n * (size_t)n; ++i) T[i] = mpq_get_d(M[i]);
    mpq_clear(q_scale);

    double t_start = fx_now_ms();
    int pivots = 0;
    int status = FX_ERR_STEP_LIMIT;

    /* Murty's Principal Pivoting Algorithm (smallest-index rule on w_cur = rhs + T z_cur):
     * Basic value at row i is rhs[i]; while min_i rhs[i] < -1e-11, pick smallest i with rhs[i] < -1e-11
     * and perform exact O(n^2) principal pivot on diagonal T[i,i]! */
    while (pivots < max_pivots) {
        int p = -1;
        for (int i = 0; i < n; ++i) {
            if (rhs[i] < -1e-11) { p = i; break; }
        }
        if (p == -1) {
            status = FX_OK;
            break;
        }
        double piv = T[(size_t)p * n + p];
        if (fabs(piv) < 1e-15 || isnan(piv)) {
            status = FX_ERR_SINGULAR;
            break;
        }
        double inv_p = 1.0 / piv;
        double rp = rhs[p];

        /* Update all rows i != p */
        for (int i = 0; i < n; ++i) {
            if (i == p) continue;
            double *restrict row_i = T + (size_t)i * n;
            const double *restrict row_p = T + (size_t)p * n;
            double fac = row_i[p] * inv_p;
            rhs[i] -= fac * rp;
            for (int j = 0; j < n; ++j) {
                if (j != p) row_i[j] -= fac * row_p[j];
            }
            row_i[p] = fac;
        }
        /* Update pivot row p */
        rhs[p] = -rp * inv_p;
        double *row_p = T + (size_t)p * n;
        for (int j = 0; j < n; ++j) {
            if (j != p) row_p[j] = -row_p[j] * inv_p;
        }
        row_p[p] = inv_p;

        in_B[p] ^= 1;
        ++pivots;
    }

    stats->elapsed_ms = fx_now_ms() - t_start;
    stats->iters_or_pivots = pivots;
    memcpy(B_out, in_B, (size_t)n);

    /* Exact GMP certification of returned basis */
    mpq_t *w_ex = fx_mpq_alloc((size_t)n);
    mpq_t *z_ex = fx_mpq_alloc((size_t)n);
    int cert = 0;
    if (status == FX_OK) {
        fx_plcp_eval_basis_mpq(n, M, q, B_out, w_ex, z_ex, &cert);
    }
    stats->certified_exact = cert;
    stats->status = (status == FX_OK && cert) ? FX_OK : status;

    fx_mpq_free(M, (size_t)n * (size_t)n);
    fx_mpq_free(q, (size_t)n);
    fx_mpq_free(w_ex, (size_t)n);
    fx_mpq_free(z_ex, (size_t)n);
    free(T); free(rhs); free(in_B);
    return stats->status;
}

FX_API int fx_baseline_plcp_lemke_str(int n, const char *const *M_str,
                                      const char *const *q_str,
                                      int max_pivots, uint8_t *B_out,
                                      fx_plcp_base_stats_t *stats) {
    memset(stats, 0, sizeof(*stats));
    if (n <= 0) return FX_ERR_INVALID_ARG;
    mpq_t *M = NULL, *q = NULL;
    int rc = parse_plcp_inputs(n, M_str, q_str, &M, &q);
    if (rc != FX_OK) return rc;

    /* Tableau for w - M z - 1*z0 = q:
     * Columns: 0..n-1 = w_0..w_{n-1}, n..2n-1 = z_0..z_{n-1}, 2n = z0, 2n+1 = rhs */
    int ncols = 2 * n + 2;
    double *tab = (double *)calloc((size_t)n * (size_t)ncols, sizeof(double));
    int *basis = (int *)malloc((size_t)n * sizeof(int));
    double *q_f = (double *)malloc((size_t)n * sizeof(double));

    mpq_t q_scale;
    mpq_init(q_scale);
    fx_mpq_vec_normalize_f64(n, q, q_f, q_scale);
    mpq_clear(q_scale);

    for (int i = 0; i < n; ++i) {
        basis[i] = i; /* w_i */
        tab[(size_t)i * ncols + i] = 1.0;
        for (int j = 0; j < n; ++j) {
            tab[(size_t)i * ncols + (n + j)] = -mpq_get_d(M[(size_t)i * n + j]);
        }
        tab[(size_t)i * ncols + (2 * n)] = -1.0; /* covering vector d = 1 */
        tab[(size_t)i * ncols + (2 * n + 1)] = q_f[i];
    }

    double t_start = fx_now_ms();
    int pivots = 0;
    int status = FX_ERR_STEP_LIMIT;

    /* Find most negative rhs */
    int r0 = -1;
    double min_q = -1e-12;
    for (int i = 0; i < n; ++i) {
        if (tab[(size_t)i * ncols + (2 * n + 1)] < min_q) {
            min_q = tab[(size_t)i * ncols + (2 * n + 1)];
            r0 = i;
        }
    }

    if (r0 == -1) {
        status = FX_OK;
    } else {
        /* Initial pivot: z0 (col 2n) enters row r0, w_{r0} leaves -> next entering is z_{r0} */
        int enter = 2 * n;
        int row = r0;
        while (pivots < max_pivots) {
            double piv = tab[(size_t)row * ncols + enter];
            if (fabs(piv) < 1e-15 || isnan(piv)) {
                status = FX_ERR_SINGULAR;
                break;
            }
            double inv_p = 1.0 / piv;
            double *restrict prow = tab + (size_t)row * ncols;
            for (int j = 0; j < ncols; ++j) prow[j] *= inv_p;
            for (int i = 0; i < n; ++i) {
                if (i == row) continue;
                double *restrict irow = tab + (size_t)i * ncols;
                double fac = irow[enter];
                if (fac != 0.0) {
                    for (int j = 0; j < ncols; ++j) irow[j] -= fac * prow[j];
                }
            }
            int leaving = basis[row];
            basis[row] = enter;
            ++pivots;

            if (leaving == 2 * n) {
                status = FX_OK; /* z0 left basis -> complementary solution reached! */
                break;
            }
            /* Next entering variable is complement of leaving */
            enter = (leaving < n) ? (leaving + n) : (leaving - n);

            /* Minimum ratio test on entering column (entries > 1e-12) */
            int best_r = -1;
            double best_ratio = 1e300;
            for (int i = 0; i < n; ++i) {
                double a = tab[(size_t)i * ncols + enter];
                if (a > 1e-12) {
                    double bval = tab[(size_t)i * ncols + (2 * n + 1)];
                    if (bval < 0.0 && bval > -1e-12) bval = 0.0;
                    double rat = bval / a;
                    /* Prefer z0 leaving on ties */
                    if (best_r == -1 || rat < best_ratio - 1e-13 ||
                        (fabs(rat - best_ratio) <= 1e-13 && basis[i] == 2 * n)) {
                        best_ratio = rat;
                        best_r = i;
                    }
                }
            }
            if (best_r == -1) {
                status = FX_ERR_NO_CONVERGE; /* Secondary ray */
                break;
            }
            row = best_r;
        }
    }

    stats->elapsed_ms = fx_now_ms() - t_start;
    stats->iters_or_pivots = pivots;

    memset(B_out, 0, (size_t)n);
    for (int i = 0; i < n; ++i) {
        if (basis[i] >= n && basis[i] < 2 * n) {
            B_out[basis[i] - n] = 1;
        }
    }

    /* Exact GMP certification of returned basis */
    mpq_t *w_ex = fx_mpq_alloc((size_t)n);
    mpq_t *z_ex = fx_mpq_alloc((size_t)n);
    int cert = 0;
    if (status == FX_OK) {
        fx_plcp_eval_basis_mpq(n, M, q, B_out, w_ex, z_ex, &cert);
    }
    stats->certified_exact = cert;
    stats->status = (status == FX_OK && cert) ? FX_OK : status;

    fx_mpq_free(M, (size_t)n * (size_t)n);
    fx_mpq_free(q, (size_t)n);
    fx_mpq_free(w_ex, (size_t)n);
    fx_mpq_free(z_ex, (size_t)n);
    free(tab); free(basis); free(q_f);
    return stats->status;
}
