#define FACETEX_BUILD_DLL
#include "facetex.h"

#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * 1. Exact GMP Integer Smith Normal Form: U * A_B * V = S = diag(s_0..s_{m-1})
 *    Only tracks U in GL_m(Z) and S (all we need for phi(y) = (U y) mod S!).
 * ========================================================================== */

static mpz_t *fx_mpz_alloc(size_t cnt) {
    if (cnt == 0) cnt = 1;
    mpz_t *a = (mpz_t *)malloc(cnt * sizeof(mpz_t));
    if (!a) return NULL;
    for (size_t i = 0; i < cnt; ++i) mpz_init(a[i]);
    return a;
}

static void fx_mpz_free(mpz_t *a, size_t cnt) {
    if (!a) return;
    if (cnt == 0) cnt = 1;
    for (size_t i = 0; i < cnt; ++i) mpz_clear(a[i]);
    free(a);
}

static int fx_mpz_snf(int m, const mpz_t *AB_in, mpz_t *U_out, mpz_t *S_diag_out) {
    mpz_t *S = fx_mpz_alloc((size_t)m * (size_t)m);
    if (!S) return FX_ERR_ALLOC;

    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            mpz_set(S[(size_t)i * m + j], AB_in[(size_t)i * m + j]);
            mpz_set_ui(U_out[(size_t)i * m + j], (i == j) ? 1UL : 0UL);
        }
    }

    mpz_t q, rem, prod, abs_cur, abs_best;
    mpz_init(q); mpz_init(rem); mpz_init(prod); mpz_init(abs_cur); mpz_init(abs_best);

    for (int k = 0; k < m; ++k) {
        for (;;) {
            /* 1. Find smallest nonzero |S[i,j]| in submatrix [k..m-1, k..m-1] */
            int pi = -1, pj = -1;
            for (int i = k; i < m; ++i) {
                for (int j = k; j < m; ++j) {
                    if (mpz_sgn(S[(size_t)i * m + j]) != 0) {
                        mpz_abs(abs_cur, S[(size_t)i * m + j]);
                        if (pi == -1 || mpz_cmp(abs_cur, abs_best) < 0) {
                            mpz_set(abs_best, abs_cur);
                            pi = i; pj = j;
                        }
                    }
                }
            }
            if (pi == -1) {
                mpz_clear(q); mpz_clear(rem); mpz_clear(prod); mpz_clear(abs_cur); mpz_clear(abs_best);
                fx_mpz_free(S, (size_t)m * (size_t)m);
                return FX_ERR_SINGULAR;
            }
            /* Swap row pi <-> k in S and U */
            if (pi != k) {
                for (int j = 0; j < m; ++j) {
                    mpz_swap(S[(size_t)k * m + j], S[(size_t)pi * m + j]);
                    mpz_swap(U_out[(size_t)k * m + j], U_out[(size_t)pi * m + j]);
                }
            }
            /* Swap col pj <-> k in S */
            if (pj != k) {
                for (int i = 0; i < m; ++i) {
                    mpz_swap(S[(size_t)i * m + k], S[(size_t)i * m + pj]);
                }
            }
            /* Ensure S[k,k] > 0 */
            if (mpz_sgn(S[(size_t)k * m + k]) < 0) {
                for (int j = 0; j < m; ++j) {
                    mpz_neg(S[(size_t)k * m + j], S[(size_t)k * m + j]);
                    mpz_neg(U_out[(size_t)k * m + j], U_out[(size_t)k * m + j]);
                }
            }

            /* 2. Eliminate column k below k (row ops -> update S and U) */
            int changed = 0;
            for (int i = k + 1; i < m; ++i) {
                if (mpz_sgn(S[(size_t)i * m + k]) != 0) {
                    mpz_fdiv_q(q, S[(size_t)i * m + k], S[(size_t)k * m + k]);
                    if (mpz_sgn(q) != 0) {
                        for (int j = k; j < m; ++j) {
                            mpz_mul(prod, q, S[(size_t)k * m + j]);
                            mpz_sub(S[(size_t)i * m + j], S[(size_t)i * m + j], prod);
                        }
                        for (int j = 0; j < m; ++j) {
                            mpz_mul(prod, q, U_out[(size_t)k * m + j]);
                            mpz_sub(U_out[(size_t)i * m + j], U_out[(size_t)i * m + j], prod);
                        }
                    }
                    if (mpz_sgn(S[(size_t)i * m + k]) != 0) changed = 1;
                }
            }
            if (changed) continue;

            /* 3. Eliminate row k right of k (col ops -> update S only) */
            for (int j = k + 1; j < m; ++j) {
                if (mpz_sgn(S[(size_t)k * m + j]) != 0) {
                    mpz_fdiv_q(q, S[(size_t)k * m + j], S[(size_t)k * m + k]);
                    if (mpz_sgn(q) != 0) {
                        for (int i = k; i < m; ++i) {
                            mpz_mul(prod, q, S[(size_t)i * m + k]);
                            mpz_sub(S[(size_t)i * m + j], S[(size_t)i * m + j], prod);
                        }
                    }
                    if (mpz_sgn(S[(size_t)k * m + j]) != 0) changed = 1;
                }
            }
            if (changed) continue;

            /* 4. Check divisibility of trailing submatrix by S[k,k] */
            int bad_i = -1;
            for (int i = k + 1; i < m && bad_i == -1; ++i) {
                for (int j = k + 1; j < m; ++j) {
                    if (mpz_sgn(S[(size_t)i * m + j]) != 0) {
                        mpz_fdiv_r(rem, S[(size_t)i * m + j], S[(size_t)k * m + k]);
                        if (mpz_sgn(rem) != 0) {
                            bad_i = i;
                            break;
                        }
                    }
                }
            }
            if (bad_i != -1) {
                /* Add row bad_i to row k in BOTH S and U, then loop */
                for (int j = k; j < m; ++j) {
                    mpz_add(S[(size_t)k * m + j], S[(size_t)k * m + j], S[(size_t)bad_i * m + j]);
                }
                for (int j = 0; j < m; ++j) {
                    mpz_add(U_out[(size_t)k * m + j], U_out[(size_t)k * m + j], U_out[(size_t)bad_i * m + j]);
                }
                continue;
            }

            /* Pivot S[k,k] is final! */
            mpz_set(S_diag_out[k], S[(size_t)k * m + k]);
            break;
        }
    }

    mpz_clear(q); mpz_clear(rem); mpz_clear(prod); mpz_clear(abs_cur); mpz_clear(abs_best);
    fx_mpz_free(S, (size_t)m * (size_t)m);
    return FX_OK;
}

/* ============================================================================
 * 2. Exact-Weight C Binary-Heap Gomory Group Dijkstra over Z^m / A_B Z^m
 * ========================================================================== */

typedef struct {
    int   node;
    mpq_t dist;
} fx_heap_item_t;

static void heap_push(fx_heap_item_t *heap, int *hsize, int node, const mpq_t d) {
    int i = (*hsize)++;
    heap[i].node = node;
    mpq_set(heap[i].dist, d);
    while (i > 0) {
        int par = (i - 1) >> 1;
        if (mpq_cmp(heap[i].dist, heap[par].dist) < 0) {
            int tn = heap[i].node;
            heap[i].node = heap[par].node;
            heap[par].node = tn;
            mpq_swap(heap[i].dist, heap[par].dist);
            i = par;
        } else {
            break;
        }
    }
}

static void heap_pop(fx_heap_item_t *heap, int *hsize, int *node_out, mpq_t dist_out) {
    *node_out = heap[0].node;
    mpq_set(dist_out, heap[0].dist);
    int n = --(*hsize);
    if (n > 0) {
        heap[0].node = heap[n].node;
        mpq_set(heap[0].dist, heap[n].dist);
        int i = 0;
        for (;;) {
            int l = (i << 1) + 1;
            int r = l + 1;
            int sm = i;
            if (l < n && mpq_cmp(heap[l].dist, heap[sm].dist) < 0) sm = l;
            if (r < n && mpq_cmp(heap[r].dist, heap[sm].dist) < 0) sm = r;
            if (sm != i) {
                int tn = heap[i].node;
                heap[i].node = heap[sm].node;
                heap[sm].node = tn;
                mpq_swap(heap[i].dist, heap[sm].dist);
                i = sm;
            } else {
                break;
            }
        }
    }
}

/* Group addition in mixed-radix representation of Z_{m_0} x ... x Z_{m_{r-1}} */
static inline int group_add(int u, const int *g_coords, int r, const int *moduli) {
    int res = 0;
    int stride = 1;
    for (int t = 0; t < r; ++t) {
        int mt = moduli[t];
        int ut = u % mt;
        u /= mt;
        int s = ut + g_coords[t];
        if (s >= mt) s -= mt;
        res += s * stride;
        stride *= mt;
    }
    return res;
}

/* Compute exact group element phi(y) = (U y) mod S_diag (for arbitrary-size mpz_t y!) */
static int map_mpz_to_group(int m, const mpz_t *U, const mpz_t *y,
                            int r, const int *active_rows, const int *moduli,
                            int *coords_out) {
    mpz_t sum, prod;
    mpz_init(sum); mpz_init(prod);
    int code = 0;
    int stride = 1;
    for (int t = 0; t < r; ++t) {
        int row = active_rows[t];
        int mt = moduli[t];
        mpz_set_ui(sum, 0);
        for (int j = 0; j < m; ++j) {
            if (mpz_sgn(U[(size_t)row * m + j]) != 0 && mpz_sgn(y[j]) != 0) {
                mpz_mul(prod, U[(size_t)row * m + j], y[j]);
                mpz_add(sum, sum, prod);
            }
        }
        int c = (int)mpz_fdiv_ui(sum, (unsigned long)mt);
        if (coords_out) coords_out[t] = c;
        code += c * stride;
        stride *= mt;
    }
    mpz_clear(sum); mpz_clear(prod);
    return code;
}

/* ============================================================================
 * 3. Engine 3 Main Entry: Exact Large-RHS Delta-Modular ILP Solver
 * ========================================================================== */

FX_API int fx_solve_ilp_delta_str(int m, int n,
                                  const char *const *A_str,
                                  const char *const *b_str,
                                  const char *const *c_str,
                                  char **x_str_out, char **obj_str_out,
                                  fx_ilp_stats_t *stats) {
    double t_start = fx_now_ms();
    memset(stats, 0, sizeof(*stats));
    if (m <= 0 || n < m) return FX_ERR_INVALID_ARG;

    mpq_t *A = fx_mpq_alloc((size_t)m * (size_t)n);
    mpq_t *b = fx_mpq_alloc((size_t)m);
    mpq_t *c = fx_mpq_alloc((size_t)n);
    mpq_t *x_lp = fx_mpq_alloc((size_t)n);
    mpq_t *y_lp = fx_mpq_alloc((size_t)m);
    mpq_t *s_lp = fx_mpq_alloc((size_t)n);
    int   *B_idx = (int *)malloc((size_t)m * sizeof(int));

    for (size_t i = 0; i < (size_t)m * (size_t)n; ++i) {
        if (fx_mpq_set_from_str(A[i], A_str[i]) != FX_OK) goto fail_args;
    }
    for (int i = 0; i < m; ++i) {
        if (fx_mpq_set_from_str(b[i], b_str[i]) != FX_OK) goto fail_args;
    }
    for (int j = 0; j < n; ++j) {
        if (fx_mpq_set_from_str(c[j], c_str[j]) != FX_OK) goto fail_args;
    }

    /* Step 1: Solve continuous LP relaxation to 100% certified exact rational optimality */
    fx_lp_stats_t lp_st;
    int rc = fx_solve_lp_mpq(m, n, A, b, c, B_idx, x_lp, y_lp, s_lp, &lp_st);
    stats->lp_ms = lp_st.elapsed_ms;
    stats->lp_rounds = lp_st.rounds;
    if (rc != FX_OK || !lp_st.certified_exact) {
        stats->status = rc;
        goto cleanup;
    }

    /* Extract integer A_B and compute exact |det(A_B)| via SNF */
    double tg0 = fx_now_ms();
    mpz_t *AB_z = fx_mpz_alloc((size_t)m * (size_t)m);
    mpz_t *U_z  = fx_mpz_alloc((size_t)m * (size_t)m);
    mpz_t *S_d  = fx_mpz_alloc((size_t)m);
    uint8_t *in_B = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));

    for (int j = 0; j < m; ++j) {
        in_B[B_idx[j]] = 1;
        for (int i = 0; i < m; ++i) {
            if (mpz_cmp_ui(mpq_denref(A[(size_t)i * n + B_idx[j]]), 1) != 0) {
                /* Non-integer constraint matrix A */
                fx_mpz_free(AB_z, (size_t)m * (size_t)m);
                fx_mpz_free(U_z, (size_t)m * (size_t)m);
                fx_mpz_free(S_d, (size_t)m);
                free(in_B);
                stats->status = FX_ERR_INVALID_ARG;
                goto cleanup;
            }
            mpz_set(AB_z[(size_t)i * m + j], mpq_numref(A[(size_t)i * n + B_idx[j]]));
        }
    }

    /* Check if LP optimum is ALREADY integral! */
    int already_int = 1;
    for (int j = 0; j < m; ++j) {
        if (mpz_cmp_ui(mpq_denref(x_lp[B_idx[j]]), 1) != 0) {
            already_int = 0;
            break;
        }
    }

    rc = fx_mpz_snf(m, AB_z, U_z, S_d);
    if (rc != FX_OK) {
        fx_mpz_free(AB_z, (size_t)m * (size_t)m);
        fx_mpz_free(U_z, (size_t)m * (size_t)m);
        fx_mpz_free(S_d, (size_t)m);
        free(in_B);
        stats->status = rc;
        goto cleanup;
    }

    int64_t D = 1;
    int *active_rows = (int *)malloc((size_t)m * sizeof(int));
    int *moduli      = (int *)malloc((size_t)m * sizeof(int));
    int r_mod = 0;
    for (int i = 0; i < m; ++i) {
        if (!mpz_fits_slong_p(S_d[i])) { D = -1; break; }
        int64_t si = (int64_t)mpz_get_si(S_d[i]);
        if (si > 1) {
            if (D > 2000000 / si) { D = -1; break; }
            D *= si;
            active_rows[r_mod] = i;
            moduli[r_mod] = (int)si;
            ++r_mod;
        }
    }
    stats->basis_det = D;

    mpq_t *x_sol = fx_mpq_alloc((size_t)n);
    int certified_ilp = 0;

    if (already_int) {
        for (int j = 0; j < n; ++j) mpq_set(x_sol[j], x_lp[j]);
        stats->used_gomory_collapse = 1;
        stats->dijkstra_pops = 0;
        certified_ilp = 1;
    } else if (D > 0 && D <= 500000) {
        /* Step 2: Exact O(d * D * log D) C Binary-Heap Gomory Group Dijkstra! */
        int d_nonbasic = n - m;
        int *N_idx = (int *)malloc((size_t)(d_nonbasic > 0 ? d_nonbasic : 1) * sizeof(int));
        int pos = 0;
        for (int j = 0; j < n; ++j) if (!in_B[j]) N_idx[pos++] = j;

        mpz_t *col_z = fx_mpz_alloc((size_t)m);
        for (int i = 0; i < m; ++i) mpz_set(col_z[i], mpq_numref(b[i]));
        int target_g = map_mpz_to_group(m, U_z, col_z, r_mod, active_rows, moduli, NULL);

        int *g_coords = (int *)malloc((size_t)(d_nonbasic > 0 ? d_nonbasic : 1) * (size_t)(r_mod > 0 ? r_mod : 1) * sizeof(int));
        int *g_code   = (int *)malloc((size_t)(d_nonbasic > 0 ? d_nonbasic : 1) * sizeof(int));
        for (int k = 0; k < d_nonbasic; ++k) {
            int gj = N_idx[k];
            for (int i = 0; i < m; ++i) mpz_set(col_z[i], mpq_numref(A[(size_t)i * n + gj]));
            g_code[k] = map_mpz_to_group(m, U_z, col_z, r_mod, active_rows, moduli,
                                         g_coords + (size_t)k * r_mod);
        }
        fx_mpz_free(col_z, (size_t)m);

        /* Run exact-weight binary-heap Dijkstra over G = {0..D-1} */
        int D_int = (int)D;
        mpq_t *dist = fx_mpq_alloc((size_t)D_int);
        uint8_t *has_dist = (uint8_t *)calloc((size_t)D_int, sizeof(uint8_t));
        uint8_t *settled  = (uint8_t *)calloc((size_t)D_int, sizeof(uint8_t));
        int *par_node = (int *)malloc((size_t)D_int * sizeof(int));
        int *par_col  = (int *)malloc((size_t)D_int * sizeof(int));
        for (int i = 0; i < D_int; ++i) { par_node[i] = -1; par_col[i] = -1; }

        int heap_cap = D_int * (d_nonbasic > 0 ? (d_nonbasic + 1) : 2) + 16;
        if (heap_cap > 4000000) heap_cap = 4000000;
        fx_heap_item_t *heap = (fx_heap_item_t *)malloc((size_t)heap_cap * sizeof(fx_heap_item_t));
        for (int i = 0; i < heap_cap; ++i) mpq_init(heap[i].dist);
        int hsize = 0;

        mpq_set_ui(dist[0], 0, 1);
        has_dist[0] = 1;
        heap_push(heap, &hsize, 0, dist[0]);

        mpq_t cur_d, cand_d;
        mpq_init(cur_d); mpq_init(cand_d);
        int pops = 0;

        while (hsize > 0) {
            int u = 0;
            heap_pop(heap, &hsize, &u, cur_d);
            if (settled[u]) continue;
            settled[u] = 1;
            ++pops;
            if (u == target_g) break;

            for (int k = 0; k < d_nonbasic; ++k) {
                if (g_code[k] == 0) continue; /* zero group element cannot help reach target */
                int v = group_add(u, g_coords + (size_t)k * r_mod, r_mod, moduli);
                if (settled[v]) continue;
                mpq_add(cand_d, cur_d, s_lp[N_idx[k]]);
                if (!has_dist[v] || mpq_cmp(cand_d, dist[v]) < 0) {
                    mpq_set(dist[v], cand_d);
                    has_dist[v] = 1;
                    par_node[v] = u;
                    par_col[v]  = N_idx[k];
                    if (hsize < heap_cap) {
                        heap_push(heap, &hsize, v, cand_d);
                    }
                }
            }
        }
        stats->dijkstra_pops = pops;

        if (settled[target_g]) {
            /* Reconstruct optimal nonbasic counts x_N in Z_+^{n-m} */
            int64_t *xN_cnt = (int64_t *)calloc((size_t)n, sizeof(int64_t));
            int cur = target_g;
            while (cur != 0) {
                int col = par_col[cur];
                xN_cnt[col]++;
                cur = par_node[cur];
            }

            /* Compute b_rem = b - A_N x_N and solve exact A_B x_B = b_rem in GMP! */
            mpq_t *b_rem = fx_mpq_alloc((size_t)m);
            mpq_t *AB_q  = fx_mpq_alloc((size_t)m * (size_t)m);
            mpq_t *xB_q  = fx_mpq_alloc((size_t)m);
            mpq_t prod, cnt_q;
            mpq_init(prod); mpq_init(cnt_q);

            for (int i = 0; i < m; ++i) {
                mpq_set(b_rem[i], b[i]);
                for (int k = 0; k < d_nonbasic; ++k) {
                    int col = N_idx[k];
                    if (xN_cnt[col] > 0 && mpq_sgn(A[(size_t)i * n + col]) != 0) {
                        mpq_set_si(cnt_q, (long)xN_cnt[col], 1);
                        mpq_mul(prod, A[(size_t)i * n + col], cnt_q);
                        mpq_sub(b_rem[i], b_rem[i], prod);
                    }
                }
                for (int j = 0; j < m; ++j) {
                    mpq_set(AB_q[(size_t)i * m + j], A[(size_t)i * n + B_idx[j]]);
                }
            }

            if (fx_mpq_solve_linear(m, AB_q, b_rem, xB_q) == FX_OK) {
                int ok_int_nonneg = 1;
                for (int j = 0; j < m; ++j) {
                    if (mpq_sgn(xB_q[j]) < 0 || mpz_cmp_ui(mpq_denref(xB_q[j]), 1) != 0) {
                        ok_int_nonneg = 0;
                        break;
                    }
                }
                if (ok_int_nonneg) {
                    for (int j = 0; j < n; ++j) mpq_set_si(x_sol[j], (long)xN_cnt[j], 1);
                    for (int j = 0; j < m; ++j) mpq_set(x_sol[B_idx[j]], xB_q[j]);
                    stats->used_gomory_collapse = 1;
                    certified_ilp = 1;
                }
            }

            mpq_clear(prod); mpq_clear(cnt_q);
            fx_mpq_free(b_rem, (size_t)m);
            fx_mpq_free(AB_q, (size_t)m * (size_t)m);
            fx_mpq_free(xB_q, (size_t)m);
            free(xN_cnt);
        }

        mpq_clear(cur_d); mpq_clear(cand_d);
        for (int i = 0; i < heap_cap; ++i) mpq_clear(heap[i].dist);
        free(heap);
        fx_mpq_free(dist, (size_t)D_int);
        free(has_dist); free(settled); free(par_node); free(par_col);
        free(N_idx); free(g_coords); free(g_code);
    }

    stats->group_ms = fx_now_ms() - tg0;
    stats->certified_exact = certified_ilp;
    stats->status = certified_ilp ? FX_OK : FX_ERR_NO_CONVERGE;

    if (certified_ilp) {
        if (x_str_out) {
            for (int j = 0; j < n; ++j) x_str_out[j] = fx_mpq_to_new_str(x_sol[j]);
        }
        if (obj_str_out) {
            mpq_t obj, prod;
            mpq_init(obj); mpq_init(prod);
            mpq_set_ui(obj, 0, 1);
            for (int j = 0; j < n; ++j) {
                if (mpq_sgn(c[j]) != 0 && mpq_sgn(x_sol[j]) != 0) {
                    mpq_mul(prod, c[j], x_sol[j]);
                    mpq_add(obj, obj, prod);
                }
            }
            *obj_str_out = fx_mpq_to_new_str(obj);
            mpq_clear(obj); mpq_clear(prod);
        }
    }

    fx_mpq_free(x_sol, (size_t)n);
    fx_mpz_free(AB_z, (size_t)m * (size_t)m);
    fx_mpz_free(U_z, (size_t)m * (size_t)m);
    fx_mpz_free(S_d, (size_t)m);
    free(in_B);
    free(active_rows);
    free(moduli);

cleanup:
    fx_mpq_free(A, (size_t)m * (size_t)n);
    fx_mpq_free(b, (size_t)m);
    fx_mpq_free(c, (size_t)n);
    fx_mpq_free(x_lp, (size_t)n);
    fx_mpq_free(y_lp, (size_t)m);
    fx_mpq_free(s_lp, (size_t)n);
    free(B_idx);
    stats->elapsed_ms = fx_now_ms() - t_start;
    return stats->status;

fail_args:
    stats->status = FX_ERR_INVALID_ARG;
    goto cleanup;
}
