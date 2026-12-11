#ifndef FACETEX_SPARSE_INTERNAL_H
#define FACETEX_SPARSE_INTERNAL_H

#include "facetex.h"

typedef struct {
    int     m;
    int    *row_perm;
    int    *col_perm;
    int    *row_inv;
    int    *col_inv;
    double *U_inv_diag;
    int    *L_ptr;
    int    *L_idx;
    double *L_val;
    int    *U_ptr;
    int    *U_idx;
    double *U_val;
} fx_slu_f64_t;

typedef struct {
    int     p;
    double  inv_dp;
    int     len;
    int    *idx;
    double *val;
} fx_eta_f64_t;

void fx_slu_f64_free(fx_slu_f64_t *lu);
int  fx_slu_f64_factor_basis(int m, const int *A_cptr, const int *A_ridx, const double *A_val,
                             const int *B_idx, fx_slu_f64_t *lu);
void fx_slu_f64_solve(const fx_slu_f64_t *lu, const double *rhs, double *x, double *w);
void fx_slu_f64_solve_T(const fx_slu_f64_t *lu, const double *rhs, double *y, double *w);
void fx_eta_ftran(const fx_slu_f64_t *lu, const fx_eta_f64_t *etas, int n_eta,
                  const double *rhs, double *out, double *w);
void fx_eta_btran(const fx_slu_f64_t *lu, const fx_eta_f64_t *etas, int n_eta,
                  const double *rhs, double *out, double *w, double *tmp);
int  fx_select_independent_basis_sparse_f64(int m, int n,
                                            const int *cptr, const int *crow, const double *cval,
                                            const int *order, int *B_out);

#endif /* FACETEX_SPARSE_INTERNAL_H */
