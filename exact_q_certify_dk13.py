import os
os.environ["OPENBLAS_NUM_THREADS"] = "2"
os.environ["OMP_NUM_THREADS"] = "2"

import math, time, json, sys
from fractions import Fraction
from math import gcd, lcm
import numpy as np
import scipy.linalg as sla
import cvxpy as cp

# =============================================================================
# 100% Pure Rational (Exact-Q) + CholeskyNat Certifier for DK13:
# Congruent (Freely Rotating) 3D Capsules (Spherocylinders) K_alpha
#
# Zero pi, zero sqrt(2/3/5), zero floating-point trust in the final certificate!
# Uses:
#   - Rational square Gaussian width a = r_a^2 (r_a in Q_{>0})
#   - Exact algebraic 3D Hermite-operator Fourier transform in Q[t, b1, b2, eta]
#   - Unnormalized integer solid spherical harmonics H_{2l}^{m,sigma}(u)
#   - Exact 3-Chart Putinar SOS on Omega_alpha = {d_seg(x; u, v) >= 1}
#   - Stage-2 interior centering (maximize t_slack)
#   - Exact-Q QR-pivoted residual absorption -> IDENTICALLY ZERO residual!
#   - Exact integer CholeskyNat PSD witness on every Fourier & exterior block!
# =============================================================================

# --- Exact Polynomial Arithmetic over Q in 4 variables (k, a1, a2, j) ---
def pq_mul(A, B):
    C = {}
    for (k1,a1,b1,j1), v1 in A.items():
        if not v1: continue
        for (k2,a2,b2,j2), v2 in B.items():
            if not v2: continue
            key = (k1+k2, a1+a2, b1+b2, j1+j2)
            nv = C.get(key, Fraction(0)) + v1 * v2
            if nv == 0: C.pop(key, None)
            else: C[key] = nv
    return C

def pq_add(A, B, sc=Fraction(1)):
    C = dict(A)
    for k, v in B.items():
        if not v: continue
        nv = C.get(k, Fraction(0)) + sc * v
        if nv == 0: C.pop(k, None)
        else: C[k] = nv
    return C

def pq_scale(A, sc):
    if sc == 0: return {}
    return {k: v * sc for k, v in A.items() if v}

def pq_pow(A, n):
    R = {(0,0,0,0): Fraction(1)}
    for _ in range(n):
        R = pq_mul(R, A)
    return R

def solve_linear_exact(M, b):
    """Exact Gaussian elimination over Q for square n x n matrix M and vector b."""
    n = len(b)
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv < 0:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        row_c = A[col]
        for j in range(col, n + 1):
            row_c[j] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                row_r = A[r]
                for j in range(col, n + 1):
                    if row_c[j]:
                        row_r[j] -= f * row_c[j]
    return [A[i][n] for i in range(n)]

# --- 1. Basis & Exact 3D Fourier Transform ---
def build_monomial_basis(L, D):
    basis = []
    for j in range(2 * L + 1):
        for i1 in range(2 * L - j + 1):
            if (i1 + j) % 2 != 0: continue
            for i2 in range(i1, 2 * L - j + 1):
                if (i2 + j) % 2 != 0: continue
                for k in range(D + 1):
                    if 2 * k + i1 + i2 <= 2 * D:
                        basis.append((k, i1, i2, j))
    return basis

def compute_exact_ft_monomial(basis, a_q):
    """Exact rational N x N FT matrix F_mono over Q."""
    def op_Du(P):
        out = {}
        def add(k, i1, i2, j, v):
            if not v: return
            key = (k, i1, i2, j)
            nv = out.get(key, Fraction(0)) + v
            if not nv: out.pop(key, None)
            else: out[key] = nv
        for (k, i1, i2, j), c in P.items():
            add(k, i1 + 1, i2, j, -2 * c)
            if k >= 1: add(k - 1, i1 + 1, i2, j, 2 * k * c)
            if i1 >= 1: add(k, i1 - 1, i2, j, i1 * c)
            if i2 >= 1: add(k, i1, i2 - 1, j + 1, i2 * c)
        return out

    def op_Dv(P):
        out = {}
        def add(k, i1, i2, j, v):
            if not v: return
            key = (k, i1, i2, j)
            nv = out.get(key, Fraction(0)) + v
            if not nv: out.pop(key, None)
            else: out[key] = nv
        for (k, i1, i2, j), c in P.items():
            add(k, i1, i2 + 1, j, -2 * c)
            if k >= 1: add(k - 1, i1, i2 + 1, j, 2 * k * c)
            if i2 >= 1: add(k, i1, i2 - 1, j, i2 * c)
            if i1 >= 1: add(k, i1 - 1, i2, j + 1, i1 * c)
        return out

    def op_Dr2(P):
        out = {}
        def add(k, i1, i2, j, v):
            if not v: return
            key = (k, i1, i2, j)
            nv = out.get(key, Fraction(0)) + v
            if not nv: out.pop(key, None)
            else: out[key] = nv
        for (k, i1, i2, j), c in P.items():
            deg_w = 2 * k + i1 + i2
            add(k + 1, i1, i2, j, 4 * c)
            add(k, i1, i2, j, (-6 - 4 * deg_w) * c)
            if k >= 1:
                add(k - 1, i1, i2, j, (4*k*(k-1) + 6*k + 4*k*i1 + 4*k*i2) * c)
            if i1 >= 2:
                add(k, i1 - 2, i2, j, i1 * (i1 - 1) * c)
            if i2 >= 2:
                add(k, i1, i2 - 2, j, i2 * (i2 - 1) * c)
            if i1 >= 1 and i2 >= 1:
                add(k, i1 - 1, i2 - 1, j + 1, 2 * i1 * i2 * c)
        return out

    idx_map = {b: idx for idx, b in enumerate(basis)}
    N = len(basis)
    F = [[Fraction(0)] * N for _ in range(N)]
    for col, (k, i1, i2, j) in enumerate(basis):
        P = {(0, 0, 0, j): Fraction(1)}
        for _ in range(i1): P = op_Du(P)
        for _ in range(i2): P = op_Dv(P)
        for _ in range(k):  P = op_Dr2(P)
        half_deg = k + (i1 + i2) // 2
        scale = (Fraction(-1, 4) / a_q) ** half_deg
        for (kw, a1, a2, jw), val in P.items():
            vs = val * scale
            row = idx_map[(kw, a1, a2, jw)] if a1 <= a2 else idx_map[(kw, a2, a1, jw)]
            F[row][col] += vs
    return F

# --- 2. Unnormalized Integer Solid Spherical Harmonics (100% Exact Q!) ---
def build_exact_harmonic_projection(L):
    """
    Build exact rational decomposition of the angular basis {(i1, i2, j) : i1<=i2, same parity, <=2L}
    into the unnormalized integer harmonic kernels K^{(m)}_{l, l'}(z1, z2, eta) (l <= l', m=0..2L)!
    Returns:
      ang_list: list of (i1, i2, j)
      kern_list: list of (m, l1, l2) with l1 <= l2
      proj_q: dict (m, l1, l2) -> list of Fraction of length len(ang_list)
              such that A^{(m)}_{l1, l2} (symmetric matrix entry!) = sum_idx proj_q[(m,l1,l2)][idx] * coeff_ang[idx]
              Notice for l1 < l2, A^{(m)}_{l1,l2} = A^{(m)}_{l2,l1} = (1/2) * coeff of K^{(m)}_{l1,l2}!
    """
    assert L in (0, 1, 2), "Supports L in {0, 1, 2}"
    ang_list = []
    for j in range(2 * L + 1):
        for i1 in range(2 * L - j + 1):
            if (i1 + j) % 2 != 0: continue
            for i2 in range(i1, 2 * L - j + 1):
                if (i2 + j) % 2 != 0: continue
                ang_list.append((i1, i2, j))
    ang_idx = {a: idx for idx, a in enumerate(ang_list)}
    n_ang = len(ang_list)

    # Polynomials in (0, z1, z2, eta)
    def poly_z1(coeffs): return {(0, d, 0, 0): Fraction(c) for d, c in enumerate(coeffs) if c}
    def poly_z2(coeffs): return {(0, 0, d, 0): Fraction(c) for d, c in enumerate(coeffs) if c}

    # Unnormalized integer Legendre derivatives p_{l, m}(z)
    p_table = {
        (0, 0): [1],
        (1, 0): [-1, 0, 3],
        (2, 0): [3, 0, -30, 0, 35],
        (1, 1): [0, 1],
        (2, 1): [0, -3, 0, 7],
        (1, 2): [1],
        (2, 2): [-1, 0, 7],
        (2, 3): [0, 1],
        (2, 4): [1],
    }
    # Azimuthal polynomials C_m(z1, z2, eta) in (0, a1, a2, j):
    c_perp = {(0, 0, 0, 1): Fraction(1), (0, 1, 1, 0): Fraction(-1)} # eta - z1 z2
    r1_sq  = {(0, 0, 0, 0): Fraction(1), (0, 2, 0, 0): Fraction(-1)} # 1 - z1^2
    r2_sq  = {(0, 0, 0, 0): Fraction(1), (0, 0, 2, 0): Fraction(-1)} # 1 - z2^2
    r12    = pq_mul(r1_sq, r2_sq)
    cp2    = pq_mul(c_perp, c_perp)
    cp3    = pq_mul(cp2, c_perp)
    cp4    = pq_mul(cp2, cp2)
    r12_2  = pq_mul(r12, r12)
    C_az = {
        0: {(0, 0, 0, 0): Fraction(1)},
        1: c_perp,
        2: pq_add(pq_scale(cp2, Fraction(2)), r12, Fraction(-1)),
        3: pq_add(pq_scale(cp3, Fraction(4)), pq_mul(c_perp, r12), Fraction(-3)),
        4: pq_add(pq_add(pq_scale(cp4, Fraction(8)), pq_mul(cp2, r12), Fraction(-8)), r12_2, Fraction(1)),
    }

    kern_list = []
    # Matrix M_K: columns are kernels K^{(m)}_{l1,l2}, rows are ang_list!
    cols = []
    for m in range(2 * L + 1):
        ls = list(range((m + 1) // 2, L + 1))
        for a_i, l1 in enumerate(ls):
            for b_i in range(a_i, len(ls)):
                l2 = ls[b_i]
                kern_list.append((m, l1, l2))
                P12 = pq_mul(pq_mul(poly_z1(p_table[(l1, m)]), poly_z2(p_table[(l2, m)])), C_az[m])
                if l1 == l2:
                    K_poly = P12
                else:
                    P21 = pq_mul(pq_mul(poly_z1(p_table[(l2, m)]), poly_z2(p_table[(l1, m)])), C_az[m])
                    K_poly = pq_scale(pq_add(P12, P21), Fraction(1, 2))
                # Read coefficients in symmetrized basis:
                # For i1 == i2: coeff of (0, i1, i1, j)
                # For i1 < i2:  sym basis is (z1^i1 z2^i2 + z1^i2 z2^i1)/2, so coeff = K[(0,i1,i2,j)] + K[(0,i2,i1,j)]
                col_vec = [Fraction(0)] * n_ang
                for (_, a1, a2, j), val in K_poly.items():
                    if a1 <= a2:
                        col_vec[ang_idx[(a1, a2, j)]] += val
                    else:
                        col_vec[ang_idx[(a2, a1, j)]] += val
                cols.append(col_vec)

    assert len(kern_list) == n_ang, f"kern_list={len(kern_list)} != n_ang={n_ang}"
    M_K = [[cols[c][r] for c in range(n_ang)] for r in range(n_ang)]
    # Invert M_K exactly!
    inv_cols = []
    for r in range(n_ang):
        e_r = [Fraction(1) if i == r else Fraction(0) for i in range(n_ang)]
        sol = solve_linear_exact(M_K, e_r)
        assert sol is not None, "M_K singular!"
        inv_cols.append(sol)
    # inv_M[k_idx][ang_idx] = coeff of K_{k_idx} in ang_{ang_idx}
    proj_q = {}
    for k_idx, (m, l1, l2) in enumerate(kern_list):
        # For symmetric matrix A^{(m)}_{l1,l2}: divide by 2 when l1 < l2!
        factor = Fraction(1) if l1 == l2 else Fraction(1, 2)
        proj_q[(m, l1, l2)] = [inv_cols[a_idx][k_idx] * factor for a_idx in range(n_ang)]
    return ang_list, kern_list, proj_q

# --- 3. Exact Laguerre Multiplication Tensor over Q ---
def laguerre_mul_exact(D_out, d_in):
    """Exact Q multiplication tensor for L_p(u) * L_q(u) = sum_r T[p][q][r] L_r(u), and Mu."""
    Mu = [[Fraction(0)] * (D_out + 1) for _ in range(D_out + 1)]
    for k in range(D_out + 1):
        Mu[k][k] = Fraction(2*k + 1)
        if k + 1 <= D_out: Mu[k + 1][k] = Fraction(-(k + 1))
        if k - 1 >= 0: Mu[k - 1][k] = Fraction(-k)

    def mat_mul(A, B):
        n = len(A)
        C = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                if A[i][k]:
                    for j in range(n):
                        if B[k][j]:
                            C[i][j] += A[i][k] * B[k][j]
        return C

    def mat_lin(c1, A, c2, B):
        n = len(A)
        return [[c1 * A[i][j] + c2 * B[i][j] for j in range(n)] for i in range(n)]

    I = [[Fraction(1) if i == j else Fraction(0) for j in range(D_out + 1)] for i in range(D_out + 1)]
    ops = [I]
    if d_in >= 1:
        ops.append(mat_lin(Fraction(1), I, Fraction(-1), Mu))
    for k in range(2, d_in + 1):
        term1 = mat_mul(mat_lin(Fraction(2*k - 1), I, Fraction(-1), Mu), ops[-1])
        ops.append(mat_lin(Fraction(1, k), term1, Fraction(-(k - 1), k), ops[-2]))

    T = [[[ops[p][r][q] for r in range(D_out + 1)] for q in range(d_in + 1)] for p in range(d_in + 1)]
    # T_u[p][q][r] = coeff of L_r(u) in u * L_p(u) * L_q(u)
    T_u = [[[sum(Mu[r][k] * T[p][q][k] for k in range(D_out + 1)) for r in range(D_out + 1)]
            for q in range(d_in + 1)] for p in range(d_in + 1)]
    # Power-of-t to Laguerre conversion: (u/2)^d = 2^(-d) * (Mu^d[:, 0])
    # Wait: u = 2t, so t^d = 2^(-d) u^d = 2^(-d) * (Mu^d * e_0) in Laguerre basis!
    pow_to_lag = []
    vec = [Fraction(1)] + [Fraction(0)] * D_out
    pow_to_lag.append(vec[:])
    for d in range(1, D_out + 1):
        vec = [sum(Mu[r][k] * vec[k] for k in range(D_out + 1)) / 2 for r in range(D_out + 1)]
        pow_to_lag.append(vec[:])
    return T, T_u, pow_to_lag

# --- 4. Exact-Q 3-Chart SOS Builders (Zero Floats!) ---
def gen_monomials(max_wt, max_eta):
    mons = []
    for k in range(max_wt // 2 + 1):
        rem = max_wt - 2 * k
        for i1 in range(rem + 1):
            for i2 in range(rem - i1 + 1):
                for j in range(max_eta + 1):
                    mons.append((k, i1, i2, j))
    return mons

def build_chart_exact_blocks(mode, h_q, basis, target_wt, target_eta):
    """
    Build exact-Q linear maps for Chart 1 (D4), Chart 2 (Z2), or Chart 3 (Unshifted Z2).
    Returns:
      keys: sorted list of canonical output monomials (k, a1, a2, j)
      lhs_q: len(keys) x N exact Q matrix such that lhs_q @ c_mono == -Q in chart coords
      blocks_q: list of (dim, block_meta, sym_cols) where
        sym_cols is list of (r, c, col_dict {eq_idx: Fraction}) for r <= c
    """
    N = len(basis)
    ONE = {(0,0,0,0): Fraction(1)}
    G_E = {(0,0,0,0): Fraction(1), (0,0,0,2): Fraction(-1)}
    G_GRAM = {(1,0,0,0): Fraction(1), (1,0,0,2): Fraction(-1), (0,0,0,0): Fraction(1), (0,0,0,2): Fraction(-1),
              (0,2,0,0): Fraction(-1), (0,0,2,0): Fraction(-1), (0,1,1,1): Fraction(2)}

    raw_blocks = [] # list of (name, g_poly, basis_vecs, sym_fn, canon_fn)

    if mode == "chart1":
        G1   = {(1,0,0,0): Fraction(1), (1,0,0,2): Fraction(-1),
                (0,2,0,0): Fraction(-1), (0,0,2,0): Fraction(-1), (0,1,1,1): Fraction(2)}
        G1_A = {(1,0,0,0): Fraction(1), (0,2,0,0): Fraction(-1)}
        V_GEN = {(1,0,0,0): Fraction(1)}
        def sym_d4(P):
            out = {}
            for (k, a1, a2, j), v in P.items():
                if (a1 + a2) % 2 == 0 and (a1 + j) % 2 == 0:
                    key = (k, a1, a2, j) if a1 <= a2 else (k, a2, a1, j)
                    w = v if a1 == a2 else v * Fraction(1, 2)
                    nv = out.get(key, Fraction(0)) + w
                    if not nv: out.pop(key, None)
                    else: out[key] = nv
            return out
        # D4-invariant generators (drop redundant V_GEN? Keep it or test without — keeping makes rank/slack richer!)
        for g_name, g_poly, g_wt, g_eta in [("1", ONE, 0, 0), ("G1", G1, 2, 2), ("v", V_GEN, 2, 0), ("Ge", G_E, 0, 2)]:
            rw, re = target_wt - g_wt, target_eta - g_eta
            if rw < 0 or re < 0: continue
            mons = gen_monomials(rw // 2, re // 2)
            for cu in (0, 1):
                sp_list, sm_list = [], []
                for (k, a1, a2, j) in mons:
                    if (a1 + a2) % 2 == 0 and (a1 + j) % 2 == cu:
                        if a1 == a2:
                            sp_list.append({(k, a1, a2, j): Fraction(1)})
                        elif a1 < a2:
                            sp_list.append({(k, a1, a2, j): Fraction(1), (k, a2, a1, j): Fraction(1)})
                            sm_list.append({(k, a1, a2, j): Fraction(1), (k, a2, a1, j): Fraction(-1)})
                if sp_list: raw_blocks.append((f"c1_{g_name}_u{cu}_p", g_poly, sp_list, sym_d4))
                if sm_list: raw_blocks.append((f"c1_{g_name}_u{cu}_m", g_poly, sm_list, sym_d4))
            b2d = [{(k, a1, a2, j): Fraction(1)} for (k, a1, a2, j) in mons if (a1+a2)%2 == 1 and (a1+j)%2 == 0]
            if b2d: raw_blocks.append((f"c1_{g_name}_2d", g_poly, b2d, sym_d4))
        # Swap pair G1_A
        rw, re = target_wt - 2, target_eta
        if rw >= 0 and re >= 0:
            mons = gen_monomials(rw // 2, re // 2)
            for cx in (0, 1):
                for cu in (0, 1):
                    b = [{(k, a1, a2, j): Fraction(1)} for (k, a1, a2, j) in mons if (a1+a2)%2 == cx and (a1+j)%2 == cu]
                    if b: raw_blocks.append((f"c1_G1A_x{cx}u{cu}", G1_A, b, sym_d4))

    elif mode == "chart2":
        G2_A = {(1,0,0,0): Fraction(1), (0,0,0,0): h_q*h_q, (0,1,0,0): -2*h_q,
                (0,0,0,2): -h_q*h_q, (0,0,1,1): 2*h_q, (0,0,2,0): Fraction(-1)}
        G2_B = {(0,1,0,0): Fraction(1), (0,0,1,1): Fraction(-1), (0,0,0,0): -h_q, (0,0,0,2): h_q}
        G2_AB = pq_mul(G2_A, G2_B)
        def sym_z2(P):
            return {m: v for m, v in P.items() if (m[2] + m[3]) % 2 == 0 and v != 0}
        G_S1 = {(0,0,0,0): Fraction(1), (1,0,0,0): Fraction(1), (0,2,0,0): Fraction(-1)}
        G_S2 = {(0,0,0,0): Fraction(1), (1,0,0,0): Fraction(1), (0,0,2,0): Fraction(-1)}
        for g_name, g_poly, g_wt, g_eta in [("1", ONE, 0, 0), ("G2A", G2_A, 2, 2), ("G2B", G2_B, 1, 2),
                                            ("Gram", G_GRAM, 2, 2), ("Ge", G_E, 0, 2), ("G2AB", G2_AB, 3, 4),
                                            ("GS1", G_S1, 2, 0), ("GS2", G_S2, 2, 0)]:
            rw, re = target_wt - g_wt, target_eta - g_eta
            if rw < 0 or re < 0: continue
            mons = gen_monomials(rw // 2, re // 2)
            for par in (0, 1):
                b = [{m: Fraction(1)} for m in mons if (m[2] + m[3]) % 2 == par]
                if b: raw_blocks.append((f"c2_{g_name}_p{par}", g_poly, b, sym_z2))

    elif mode == "chart3":
        G3_A = {(1,0,0,0): Fraction(1), (0,0,0,0): 2*h_q*h_q, (0,1,0,0): -2*h_q,
                (0,0,1,0): -2*h_q, (0,0,0,1): 2*h_q*h_q}
        G3_B = {(0,1,0,0): Fraction(1), (0,0,0,0): -h_q, (0,0,0,1): -h_q}
        G3_C = {(0,0,1,0): Fraction(1), (0,0,0,0): -h_q, (0,0,0,1): -h_q}
        G3_BC = pq_mul(G3_B, G3_C)
        def sym_swap(P):
            out = {}
            for (k, a1, a2, j), v in P.items():
                key = (k, a1, a2, j) if a1 <= a2 else (k, a2, a1, j)
                w = v if a1 == a2 else v * Fraction(1, 2)
                nv = out.get(key, Fraction(0)) + w
                if not nv: out.pop(key, None)
                else: out[key] = nv
            return out
        for g_name, g_poly, g_wt, g_eta in [("1", ONE, 0, 0), ("G3A", G3_A, 2, 1), ("G3BC", G3_BC, 2, 2),
                                            ("Gram", G_GRAM, 2, 2), ("Ge", G_E, 0, 2)]:
            rw, re = target_wt - g_wt, target_eta - g_eta
            if rw < 0 or re < 0: continue
            mons = gen_monomials(rw // 2, re // 2)
            sp_list, sm_list = [], []
            for (k, a1, a2, j) in mons:
                if a1 == a2:
                    sp_list.append({(k, a1, a2, j): Fraction(1)})
                elif a1 < a2:
                    sp_list.append({(k, a1, a2, j): Fraction(1), (k, a2, a1, j): Fraction(1)})
                    sm_list.append({(k, a1, a2, j): Fraction(1), (k, a2, a1, j): Fraction(-1)})
            if sp_list: raw_blocks.append((f"c3_{g_name}_p", g_poly, sp_list, sym_swap))
            if sm_list: raw_blocks.append((f"c3_{g_name}_m", g_poly, sm_list, sym_swap))
        rw, re = target_wt - 1, target_eta - 1
        if rw >= 0 and re >= 0:
            mons = gen_monomials(rw // 2, re // 2)
            b = [{m: Fraction(1)} for m in mons]
            if b: raw_blocks.append(("c3_G3B", G3_B, b, sym_swap))
        # 2x2 Gram principal minor 1 + v - p1^2 >= 0 (swap pair with 1 + v - p2^2 >= 0) -- seals eta = +-1!
        G_S1 = {(0,0,0,0): Fraction(1), (1,0,0,0): Fraction(1), (0,2,0,0): Fraction(-1)}
        rw, re = target_wt - 2, target_eta
        if rw >= 0 and re >= 0:
            mons = gen_monomials(rw // 2, re // 2)
            b = [{m: Fraction(1)} for m in mons]
            if b: raw_blocks.append(("c3_GS1", G_S1, b, sym_swap))

    # Build -Q(1+v, p1, p2, eta) in canonical chart keys!
    S_sub = {(0,0,0,0): Fraction(1), (1,0,0,0): Fraction(1)}
    max_k = max(b[0] for b in basis)
    S_p = [pq_pow(S_sub, k) for k in range(max_k + 1)]
    q_map = {} # key -> list of Fraction of length N (representing -Q!)
    for idx, (k, i1, i2, j) in enumerate(basis):
        # Monomial s^k * sym(p1^i1 p2^i2) * eta^j:
        # In chart1 / chart3 (sym_swap convention: key a1<=a2 stores 0.5*(c(a1,a2)+c(a2,a1)) = 0.5 for a1<a2, 1 for a1==a2):
        # WAIT: CHECK THIS CAREFULLY!!
        # Our basis polynomial is (p1^i1 p2^i2 + p1^i2 p2^i1)/2 for i1 < i2, so coefficient of p1^i1 p2^i2 is 1/2
        # and coefficient of p1^i2 p2^i1 is 1/2!
        # When sym_d4 / sym_swap maps (k, i1, i2, j) with coeff 1/2 AND (k, i2, i1, j) with coeff 1/2:
        #   each contributes (1/2) * (1/2) = 1/4, total = 1/2!!
        # Wait: CHECK! For a symmetric poly P(p1, p2) = sum_{a1, a2} P_{a1, a2} p1^a1 p2^a2:
        #   sym_swap(P)[(k, a1, a2, j)] = P_{a1, a2} for a1 == a2, and (P_{a1, a2} + P_{a2, a1})/2 = P_{a1, a2} for a1 < a2!
        # And for our basis element sym(p1^i1 p2^i2) = (1/2) p1^i1 p2^i2 + (1/2) p1^i2 p2^i1:
        #   P_{i1, i2} = 1/2 (for i1 < i2), and P_{i1, i1} = 1 (for i1 == i2)!!
        # WHOA!! CHECK THAT FACTOR OF 1/2!!
        # In step1_sos_3charts_fast.py, poly had { (k, i1, i2, j): 0.5, (k, i2, i1, j): 0.5 }, and taking a1 <= a2 gave 0.5!
        # Let's verify on a concrete symmetric polynomial:
        #   Suppose P = (p1 p2^3 + p1^3 p2)/2 = 0.5 p1 p2^3 + 0.5 p1^3 p2.
        #   sym_swap(P)[(0, 1, 3, 0)] = 0.5 * 0.5 + 0.5 * 0.5 = 0.5!!
        #   And for Q = -P: -P_{1,3} = -0.5!
        #   Now check chart2 (unsymmetrized): BOTH (k, i1, i2, j) and (k, i2, i1, j) have coeff -1/2!
        # EXACT!!
        for (km, _, _, _), sv in S_p[k].items():
            if mode in ("chart1", "chart3"):
                val = -sv if i1 == i2 else -sv * Fraction(1, 2)
                key = (km, i1, i2, j)
                if key not in q_map: q_map[key] = [Fraction(0)] * N
                q_map[key][idx] += val
            else: # chart2
                if i1 == i2:
                    key = (km, i1, i2, j)
                    if key not in q_map: q_map[key] = [Fraction(0)] * N
                    q_map[key][idx] += -sv
                else:
                    for (a1, a2) in [(i1, i2), (i2, i1)]:
                        key = (km, a1, a2, j)
                        if key not in q_map: q_map[key] = [Fraction(0)] * N
                        q_map[key][idx] += -sv * Fraction(1, 2)

    # First pass: collect all keys produced by raw_blocks
    all_keys_set = set(q_map.keys())
    block_prods = []
    for (bname, g_poly, bvecs, sfn) in raw_blocks:
        dim = len(bvecs)
        entries = []
        for r in range(dim):
            br = bvecs[r]
            for c in range(r, dim):
                bc = bvecs[c]
                mult = Fraction(1) if r == c else Fraction(2)
                prod = sfn(pq_mul(g_poly, pq_mul(br, bc)))
                if prod:
                    prod = pq_scale(prod, mult)
                    all_keys_set.update(prod.keys())
                    entries.append((r, c, prod))
        block_prods.append((bname, g_poly, bvecs, entries))

    keys = sorted(all_keys_set)
    key_idx = {k: i for i, k in enumerate(keys)}
    n_eq = len(keys)
    lhs_q = [q_map.get(k, [Fraction(0)] * N) for k in keys]

    blocks_q = []
    for (bname, g_poly, bvecs, entries) in block_prods:
        sym_cols = []
        for (r, c, prod) in entries:
            col_dict = {key_idx[k]: v for k, v in prod.items()}
            sym_cols.append((r, c, col_dict))
        blocks_q.append((bname, len(bvecs), g_poly, bvecs, sym_cols))

    return keys, lhs_q, blocks_q

# --- 5. CholeskyNat Exact Integer PSD Witness ---
def verify_psd_cholesky_nat(Gq, S_bits=32):
    """
    Certify symmetric exact-Q matrix Gq >> 0 via exact integer W = D_G * Gq,
    shift W_shift = W - 0.5 * lam_min * I so residual S^2 W - R^T R is PURE DIAGONAL!
    """
    m = len(Gq)
    D_G = 1
    for i in range(m):
        for j in range(i, m):
            D_G = lcm(D_G, Gq[i][j].denominator)
    W = [[int(Gq[i][j] * D_G) for j in range(m)] for i in range(m)]
    W_f = np.array([[float(W[i][j]) for j in range(m)] for i in range(m)], dtype=np.float64)
    eigs = np.linalg.eigvalsh(W_f)
    lam_min = float(eigs[0])
    if lam_min <= 0.0:
        return False, D_G, 0, W, [], lam_min
    delta = 0.5 * lam_min
    try:
        U = sla.cholesky(W_f - delta * np.eye(m), lower=False)
    except sla.LinAlgError:
        return False, D_G, 0, W, [], lam_min

    # Choose minimal S_bits >= 28 so S^2 * delta >> m * S * ||U|| -> dd_margin > 0.999!
    u_norm = float(np.max(np.abs(U))) + 1.0
    needed_S = 2000.0 * m * u_norm / delta
    bits = max(S_bits, int(math.ceil(math.log2(max(needed_S, 2.0)))))
    for try_bits in [bits, bits + 8, bits + 16]:
        S = 1 << try_bits
        S2 = S * S
        R = [[int(round(U[k, i] * S)) if k <= i else 0 for i in range(m)] for k in range(m)]
        min_ratio = 1e99
        ok = True
        for i in range(m):
            dot_ii = sum(R[k][i] * R[k][i] for k in range(i + 1))
            diag_res = S2 * W[i][i] - dot_ii
            if diag_res <= 0:
                ok = False; min_ratio = -1.0; break
            off_sum = 0
            for j in range(m):
                if j == i: continue
                lim = min(i, j) + 1
                dot_ij = sum(R[k][i] * R[k][j] for k in range(lim))
                off_sum += abs(S2 * W[i][j] - dot_ij)
            if diag_res <= off_sum:
                ok = False
                min_ratio = float(diag_res - off_sum) / float(diag_res + 1)
                break
            min_ratio = min(min_ratio, float(diag_res - off_sum) / float(diag_res))
        if ok:
            return True, D_G, S, W, R, min_ratio
    return False, D_G, S, W, R, min_ratio

# --- 6. Full Two-Stage Exact-Q Certifier ---
def certify_congruent_capsule(alpha_q, L, D, r_a_q, backoff=3e-4, den_bits=40, save_path=None):
    t0 = time.time()
    a_q = r_a_q * r_a_q
    h_q = alpha_q / 2
    a_f = float(a_q)
    alpha_f = float(alpha_q)

    basis = build_monomial_basis(L, D)
    N = len(basis)
    F_exact = compute_exact_ft_monomial(basis, a_q)
    ang_list, kern_list, proj_q = build_exact_harmonic_projection(L)
    ang_idx = {a: i for i, a in enumerate(ang_list)}
    T_lag_q, T_u_lag_q, pow_to_lag_q = laguerre_mul_exact(D, D // 2)

    # Precompute Fourier-block exact Q linear maps:
    # For each m = 0..2L, equations are indexed by (a_i <= b_i, r in 0..D)
    # LHS(c_mono) = coeff of L_r(2t) in A^{(m)}_{a_i, b_i}(t) of Q_hat = F_exact @ c_mono
    fourier_charts = []
    dc_vec_q = [Fraction(0)] * N  # A^{(0)}_{0,0}(0) as exact Q linear functional of c_mono
    for m in range(2 * L + 1):
        ls = list(range((m + 1) // 2, L + 1))
        sz = len(ls)
        d0 = D // 2
        d1 = (D - 1) // 2
        # Build eq list: (a_i, b_i, r)
        eqs = [(a_i, b_i, r) for a_i in range(sz) for b_i in range(a_i, sz) for r in range(D + 1)]
        eq_idx = {e: i for i, e in enumerate(eqs)}
        n_eq = len(eqs)
        lhs_q = [[Fraction(0)] * N for _ in range(n_eq)]

        # Compute exact map from c_hat to A^{(m)}_{a_i, b_i, r}
        c_hat_to_A = [[Fraction(0)] * N for _ in range(n_eq)]
        for col_hat, (kw, i1, i2, jw) in enumerate(basis):
            d_t = kw + (i1 + i2) // 2
            lag_vec = pow_to_lag_q[d_t]
            a_pos = ang_idx[(i1, i2, jw)]
            for a_i, l1 in enumerate(ls):
                for b_i in range(a_i, sz):
                    l2 = ls[b_i]
                    p_coeff = proj_q[(m, l1, l2)][a_pos]
                    if p_coeff:
                        for r in range(D + 1):
                            if lag_vec[r]:
                                c_hat_to_A[eq_idx[(a_i, b_i, r)]][col_hat] += p_coeff * lag_vec[r]

        # Compose with F_exact: lhs_q = c_hat_to_A @ F_exact
        for i_e in range(n_eq):
            row_a = c_hat_to_A[i_e]
            for col_c in range(N):
                s_val = Fraction(0)
                for k_hat in range(N):
                    if row_a[k_hat] and F_exact[k_hat][col_c]:
                        s_val += row_a[k_hat] * F_exact[k_hat][col_c]
                lhs_q[i_e][col_c] = s_val

        if m == 0:
            # At t = 0: L_r(0) = 1 for all r! So A^{(0)}_{0,0}(0) = sum_r lhs_q[(0,0,r)]
            for r in range(D + 1):
                row_r = lhs_q[eq_idx[(0, 0, r)]]
                for col_c in range(N):
                    dc_vec_q[col_c] += row_r[col_c]

        # Build the 2 PSD blocks G0 (dim sz*(d0+1)) and G1 (dim sz*(d1+1))
        blocks_q = []
        # Block G0
        dim0 = sz * (d0 + 1)
        sym_cols0 = []
        for r_idx in range(dim0):
            a_r, p_r = divmod(r_idx, d0 + 1)
            for c_idx in range(r_idx, dim0):
                b_c, q_c = divmod(c_idx, d0 + 1)
                # Contribution of symmetric matrix entry G0[r_idx, c_idx] to A^{(m)}_{a_i, b_i, r}:
                # Remember: A_{a,b}(u) = sum_{p,q} G0[(a,p),(b,q)] L_p(u) L_q(u).
                # For r_idx == c_idx: a_r == b_c, contributes 1 * T[p_r][q_c][r] to (a_r, a_r, r).
                # For r_idx < c_idx:
                #   if a_r == b_c: (a_r, p_r)-(a_r, q_c) AND (a_r, q_c)-(a_r, p_r) BOTH hit (a_r, a_r) -> 2 * T[p_r][q_c][r]!
                #   if a_r < b_c:  only (a_r, p_r)-(b_c, q_c) hits upper-tri (a_r, b_c) -> 1 * T[p_r][q_c][r]!
                #                  (and its transpose (b_c, q_c)-(a_r, p_r) hits lower-tri (b_c, a_r), identical!)
                col_dict = {}
                mult = Fraction(2) if (a_r == b_c and p_r != q_c) else Fraction(1)
                a_i, b_i = (a_r, b_c) if a_r <= b_c else (b_c, a_r)
                for r_deg in range(D + 1):
                    tv = T_lag_q[p_r][q_c][r_deg]
                    if tv:
                        e_i = eq_idx[(a_i, b_i, r_deg)]
                        col_dict[e_i] = col_dict.get(e_i, Fraction(0)) + mult * tv
                col_dict = {k: v for k, v in col_dict.items() if v != 0}
                if col_dict:
                    sym_cols0.append((r_idx, c_idx, col_dict))
        blocks_q.append((f"F_m{m}_G0", dim0, None, None, sym_cols0))

        # Block G1 (multiplied by u = 2t)
        if d1 >= 0:
            dim1 = sz * (d1 + 1)
            sym_cols1 = []
            for r_idx in range(dim1):
                a_r, p_r = divmod(r_idx, d1 + 1)
                for c_idx in range(r_idx, dim1):
                    b_c, q_c = divmod(c_idx, d1 + 1)
                    col_dict = {}
                    mult = Fraction(2) if (a_r == b_c and p_r != q_c) else Fraction(1)
                    a_i, b_i = (a_r, b_c) if a_r <= b_c else (b_c, a_r)
                    for r_deg in range(D + 1):
                        tv = T_u_lag_q[p_r][q_c][r_deg]
                        if tv:
                            e_i = eq_idx[(a_i, b_i, r_deg)]
                            col_dict[e_i] = col_dict.get(e_i, Fraction(0)) + mult * tv
                    col_dict = {k: v for k, v in col_dict.items() if v != 0}
                    if col_dict:
                        sym_cols1.append((r_idx, c_idx, col_dict))
            blocks_q.append((f"F_m{m}_G1", dim1, None, None, sym_cols1))
        fourier_charts.append((f"Fourier_m{m}", eqs, lhs_q, blocks_q))

    # Build 3 exterior charts in exact Q!
    ext_charts = []
    for cname in ("chart1", "chart2", "chart3"):
        keys, lhs_q, blocks_q = build_chart_exact_blocks(cname, h_q, basis, 2*D, 2*L)
        ext_charts.append((cname, keys, lhs_q, blocks_q))

    all_charts = fourier_charts + ext_charts

    # Objective vector Q(0; e3, e3): s=0, p1=0, p2=0, eta=1 -> k=i1=i2=0!
    p0_q = [Fraction(1) if (k == 0 and i1 == 0 and i2 == 0) else Fraction(0) for (k, i1, i2, j) in basis]

    # Preconditioner for numerical SDP: Laguerre basis in x-space!
    # c_mono = M_from_Lx @ c_lag
    M_from_Lx = np.zeros((N, N))
    idx_map = {b: idx for idx, b in enumerate(basis)}
    scale_x = 2.0 * a_f
    for col, (k, i1, i2, j) in enumerate(basis):
        ang_deg = (i1 + i2) // 2
        sx_ang = scale_x ** ang_deg
        for r in range(k + 1):
            lc = ((-1)**r * math.comb(k, r)) / math.factorial(r)
            row = idx_map[(r, i1, i2, j)]
            M_from_Lx[row, col] = lc * (scale_x ** r) * sx_ang

    # Build float sparse/dense constraint structures with diagonal scaling for every PSD block
    # For each block, compute diagonal column-norm scaling d_i so CLARABEL is super well-conditioned!
    chart_float = []
    for cname, keys, lhs_q, blocks_q in all_charts:
        n_eq = len(lhs_q)
        L_mono = np.array([[float(x) for x in row] for row in lhs_q], dtype=np.float64)
        L_lag = L_mono @ M_from_Lx
        # Row scaling per equation for conditioning
        row_scale = np.ones(n_eq)
        b_list = []
        for (bname, dim, g_poly, bvecs, sym_cols) in blocks_q:
            # Estimate basis diagonal scaling
            if bvecs is not None:
                d_vec = np.array([
                    (1.5 ** (-max(m[0] for m in bv))) * (1.0 ** (-max(m[1]+m[2] for m in bv)))
                    for bv in bvecs
                ], dtype=np.float64)
            else:
                # Normalize unnormalized integer solid spherical harmonics h_{l,m}:
                # ||h_{0,0}||~1, ||h_{1,0}||~2, ||h_{2,0}||~15, ||h_{1,1}||~0.5, ||h_{2,1}||~3, ||h_{1,2}||~1, ||h_{2,2}||~4
                h_norms = {(0,0): 1.0, (1,0): 2.0, (2,0): 16.0, (1,1): 0.5, (2,1): 3.0, (1,2): 1.0, (2,2): 4.0, (2,3): 0.5, (2,4): 1.0}
                m_ch = int(cname.split("_m")[1])
                ls_ch = list(range((m_ch + 1) // 2, L + 1))
                d_m = dim // len(ls_ch) - 1
                d_vec = np.array([1.0 / h_norms.get((ls_ch[i // (d_m + 1)], m_ch), 1.0) for i in range(dim)], dtype=np.float64)
            # Build matrix A_eq of shape (n_eq, dim*dim) using sparse CSR!
            import scipy.sparse as sp_sparse
            rows_i, cols_j, vals_v = [], [], []
            for r_i, c_i, col_dict in sym_cols:
                sc = d_vec[r_i] * d_vec[c_i]
                for eq_i, qv in col_dict.items():
                    fv = float(qv) * sc
                    if r_i == c_i:
                        rows_i.append(eq_i); cols_j.append(r_i * dim + r_i); vals_v.append(fv)
                    else:
                        rows_i.append(eq_i); cols_j.append(r_i * dim + c_i); vals_v.append(0.5 * fv)
                        rows_i.append(eq_i); cols_j.append(c_i * dim + r_i); vals_v.append(0.5 * fv)
            A_sp = sp_sparse.csc_matrix((vals_v, (rows_i, cols_j)), shape=(n_eq, dim * dim))
            b_list.append((bname, dim, A_sp, d_vec))
        chart_float.append((cname, L_lag, b_list))

    dc_lag = np.array([float(x) for x in dc_vec_q]) @ M_from_Lx
    p0_lag = np.array([float(x) for x in p0_q]) @ M_from_Lx
    t_build = time.time() - t0
    print(f"  [alpha={alpha_q} L={L} D={D} r_a={r_a_q}] Built exact-Q & float matrices in {t_build:.2f}s")

    # --- STAGE 1: Minimize Q(0; e3, e3) subject to DC == 1 ---
    c_var1 = cp.Variable(N)
    cons1 = [dc_lag @ c_var1 == 1.0]
    for cname, L_lag, b_list in chart_float:
        rhs = 0
        for bname, dim, A_sp, d_vec in b_list:
            G = cp.Variable((dim, dim), PSD=True)
            rhs = rhs + A_sp @ cp.vec(G, order='C')
        cons1.append(L_lag @ c_var1 == rhs)
    prob1 = cp.Problem(cp.Minimize(p0_lag @ c_var1), cons1)
    print("  Calling CLARABEL Stage 1...", flush=True)
    prob1.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9, max_iter=200, verbose=False)
    if prob1.status not in ("optimal", "optimal_inaccurate") or c_var1.value is None:
        return False, f"Stage1 failed: {prob1.status}", None
    p0_opt = float(p0_lag @ c_var1.value)
    bound_opt = (3.0 * alpha_f + 2.0) / 12.0 * (float(r_a_q)**3) / math.sqrt(math.pi) * p0_opt
    print(f"  Stage 1 ({prob1.status}, {time.time()-t0-t_build:.1f}s): bound_opt = {bound_opt:.6f}")

    # --- STAGE 2: Maximize uniform interior slack t_slack subject to p0 <= p0_opt*(1 + backoff) ---
    t_s2 = time.time()
    c_var2 = cp.Variable(N)
    t_slack = cp.Variable()
    cons2 = [
        dc_lag @ c_var2 == 1.0,
        p0_lag @ c_var2 <= p0_opt * (1.0 + backoff),
        t_slack >= 0,
    ]
    G_vars2 = []
    for cname, L_lag, b_list in chart_float:
        rhs = 0
        for bname, dim, A_sp, d_vec in b_list:
            G = cp.Variable((dim, dim), PSD=True)
            cons2.append(G - t_slack * np.eye(dim) >> 0)
            G_vars2.append((G, d_vec))
            rhs = rhs + A_sp @ cp.vec(G, order='C')
        cons2.append(L_lag @ c_var2 == rhs)
    prob2 = cp.Problem(cp.Maximize(t_slack), cons2)
    prob2.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-9, max_iter=300)
    if prob2.status not in ("optimal", "optimal_inaccurate") or c_var2.value is None or t_slack.value is None:
        return False, f"Stage2 failed: {prob2.status}", None
    t_val = float(t_slack.value)
    p0_s2 = float(p0_lag @ c_var2.value)
    bound_s2 = (3.0 * alpha_f + 2.0) / 12.0 * (float(r_a_q)**3) / math.sqrt(math.pi) * p0_s2
    print(f"  Stage 2 ({prob2.status}, {time.time()-t_s2:.1f}s): bound_s2 = {bound_s2:.6f}, t_slack = {t_val:.3e}")

    # --- EXACT-Q ROUNDING & RESIDUAL ABSORPTION ---
    t_ex = time.time()
    c_mono_f = M_from_Lx @ c_var2.value
    DEN = 1 << den_bits
    c_q = [Fraction(int(round(float(x) * DEN)), DEN) for x in c_mono_f]
    # Enforce EXACT dc_vec_q . c_q == 1 by adjusting index 0 (or first nonzero dc entry)!
    dc_idx = next(i for i in range(N) if dc_vec_q[i] != 0)
    c_q[dc_idx] = (Fraction(1) - sum(dc_vec_q[i] * c_q[i] for i in range(N) if i != dc_idx)) / dc_vec_q[dc_idx]
    assert sum(dc_vec_q[i] * c_q[i] for i in range(N)) == Fraction(1)
    p0_exact = sum(p0_q[i] * c_q[i] for i in range(N))
    bound_exact_f = float((3 * alpha_q + 2) * (r_a_q ** 3) * p0_exact) / (12.0 * math.sqrt(math.pi))

    G_raw = []
    for G, d_vec in G_vars2:
        Gv = 0.5 * (G.value + G.value.T)
        G_raw.append((d_vec[:, None] * Gv) * d_vec[None, :])

    cert_charts = {}
    g_offset = 0
    min_dd_ratio = 1e99
    max_den_bits = 0
    total_blocks = 0

    for cname, keys, lhs_q, blocks_q in all_charts:
        n_eq = len(lhs_q)
        y_target = [sum(lhs_q[i][j] * c_q[j] for j in range(N) if lhs_q[i][j] and c_q[j]) for i in range(n_eq)]
        G_q_list = []
        col_meta = []
        for b_i, (bname, dim, g_poly, bvecs, sym_cols) in enumerate(blocks_q):
            Gf = G_raw[g_offset + b_i]
            Gq = [[Fraction(0)] * dim for _ in range(dim)]
            for r in range(dim):
                for c_i in range(r, dim):
                    vq = Fraction(int(round(float(Gf[r, c_i]) * DEN)), DEN)
                    Gq[r][c_i] = vq
                    Gq[c_i][r] = vq
            G_q_list.append(Gq)
            for r, c_i, col_dict in sym_cols:
                col_meta.append((b_i, r, c_i, col_dict))
        g_offset += len(blocks_q)

        # Compute exact residual r_q = y_target - A @ G_q
        r_q = y_target[:]
        for b_i, r, c_i, col_dict in col_meta:
            gv = G_q_list[b_i][r][c_i]
            if gv:
                for p, coeff in col_dict.items():
                    r_q[p] -= coeff * gv

        max_res_before = max(abs(float(x)) for x in r_q) if r_q else 0.0

        # Select full-row-rank pivot columns via QR!
        n_cols = len(col_meta)
        A_f = np.zeros((n_eq, n_cols))
        for j_col, (b_i, r, c_i, col_dict) in enumerate(col_meta):
            for p, coeff in col_dict.items():
                A_f[p, j_col] = float(coeff)

        # If A_f has rank < n_eq (e.g., structurally dependent rows like high-degree Fourier off-diagonals!),
        # select independent rows via QR on A_f.T first!
        _, R_row, piv_row = sla.qr(A_f.T, pivoting=True, mode='economic')
        row_rank = int(np.sum(np.abs(np.diag(R_row)) > 1e-10))
        indep_rows = sorted(int(piv_row[k]) for k in range(row_rank))
        A_sub = A_f[indep_rows, :]
        _, R_col, piv_col = sla.qr(A_sub, pivoting=True, mode='economic')
        col_rank = int(np.sum(np.abs(np.diag(R_col)) > 1e-10))
        if col_rank < row_rank:
            return False, f"Chart {cname} col_rank {col_rank} < row_rank {row_rank}", None
        chosen_cols = [int(piv_col[k]) for k in range(row_rank)]

        # Solve exact Q square system on (indep_rows, chosen_cols)
        indep_row_pos = {r_orig: i for i, r_orig in enumerate(indep_rows)}
        M_q = [[Fraction(0)] * row_rank for _ in range(row_rank)]
        for j_sub, j_col in enumerate(chosen_cols):
            _, _, _, col_dict = col_meta[j_col]
            for p, coeff in col_dict.items():
                if p in indep_row_pos:
                    M_q[indep_row_pos[p]][j_sub] = coeff
        r_sub_q = [r_q[p] for p in indep_rows]
        dx_q = solve_linear_exact(M_q, r_sub_q)
        if dx_q is None:
            return False, f"Chart {cname} singular M_q", None

        for j_sub, j_col in enumerate(chosen_cols):
            b_i, r, c_i, _ = col_meta[j_col]
            G_q_list[b_i][r][c_i] += dx_q[j_sub]
            if r != c_i:
                G_q_list[b_i][c_i][r] += dx_q[j_sub]

        # VERIFY ZERO EXACT RESIDUAL ON ALL n_eq ROWS (including dependent rows!)
        check_r = y_target[:]
        for b_i, r, c_i, col_dict in col_meta:
            gv = G_q_list[b_i][r][c_i]
            if gv:
                for p, coeff in col_dict.items():
                    check_r[p] -= coeff * gv
        nz = [i for i, x in enumerate(check_r) if x != 0]
        if nz:
            return False, f"Chart {cname} nonzero exact residual on {len(nz)} rows (max={max(abs(float(check_r[i])) for i in nz):.2e})!", None

        blk_certs = []
        for b_i, Gq in enumerate(G_q_list):
            bname = blocks_q[b_i][0]
            ok, D_G, S, W, R, margin = verify_psd_cholesky_nat(Gq, S_bits=28)
            if not ok:
                return False, f"Chart {cname} blk {bname} (dim={len(Gq)}) CholeskyNat FAILED (margin={margin:.2e}, t_slack={t_val:.2e}, max_res_before={max_res_before:.2e})", None
            min_dd_ratio = min(min_dd_ratio, margin)
            max_den_bits = max(max_den_bits, D_G.bit_length())
            total_blocks += 1
            blk_certs.append({
                "name": bname,
                "m": len(Gq),
                "D_G": str(D_G),
                "S": str(S),
                "W": [[str(v) for v in row] for row in W],
                "R": [[str(v) for v in row] for row in R],
                "margin": margin,
            })
        cert_charts[cname] = blk_certs

    t_tot = time.time() - t0
    msg = (f"PASS in {t_tot:.1f}s (exactQ={time.time()-t_ex:.1f}s) | "
           f"opt={bound_opt:.6f} -> exactQ={bound_exact_f:.9f} | "
           f"t_slack={t_val:.2e} dd_margin={min_dd_ratio:.4f} max_D_bits={max_den_bits} blks={total_blocks}")
    data = {
        "alpha": str(alpha_q), "L": L, "D": D, "r_a": str(r_a_q), "a": str(a_q),
        "p0_exact": str(p0_exact), "bound_float": bound_exact_f, "opt_float": bound_opt,
        "t_slack": t_val, "min_dd_margin": min_dd_ratio, "max_den_bits": max_den_bits,
        "total_blocks": total_blocks,
        "basis": basis,
        "c_mono_q": [str(x) for x in c_q],
        "charts": cert_charts,
    }
    if save_path:
        os.makedirs(os.path.dirname(save_path), exist_ok=True)
        with open(save_path, "w") as f:
            json.dump(data, f)
    return True, msg, data

if __name__ == "__main__":
    print("=== EXACT-Q + CHOLESKYNAT PIPELINE SMOKE TEST (L=1, D=5, r_a=3/2 -> a=9/4) ===")
    for alpha_q in [Fraction(1, 4), Fraction(1, 2)]:
        ok, msg, _ = certify_congruent_capsule(
            alpha_q, L=1, D=5, r_a_q=Fraction(3, 2), backoff=5e-4, den_bits=40,
            save_path=os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", f"smoke_a{str(alpha_q).replace('/','_')}_L1D5.json")
        )
        print(f"  alpha={alpha_q}: {ok} | {msg}")
