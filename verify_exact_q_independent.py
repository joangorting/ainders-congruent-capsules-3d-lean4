#!/usr/bin/env python3
"""
Independent Zero-Dependency Exact-Q Verifier for DK13:
Congruent (Freely Rotating) 3D Capsules (Spherocylinders) K_alpha.

Uses ONLY Python stdlib (json, math, fractions, sys, os, glob, copy).
NO `assert` statements (safe under `python3 -O`).
NO imports from exact_q_certify_dk13.py -- re-derives every identity from scratch.
"""
import json, math, os, sys, glob, copy
from fractions import Fraction

PI_LOWER_Q = Fraction(314159265358979323846, 10**20)  # strictly < pi

def fail(msg):
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")

def p_mul(A, B):
    C = {}
    for (k1,a1,b1,j1), v1 in A.items():
        if not v1: continue
        for (k2,a2,b2,j2), v2 in B.items():
            if not v2: continue
            key = (k1+k2, a1+a2, b1+b2, j1+j2)
            nv = C.get(key, Fraction(0)) + v1 * v2
            if not nv: C.pop(key, None)
            else: C[key] = nv
    return C

def p_add(A, B, sc=Fraction(1)):
    C = dict(A)
    for k, v in B.items():
        if not v: continue
        nv = C.get(k, Fraction(0)) + sc * v
        if not nv: C.pop(k, None)
        else: C[k] = nv
    return C

def p_scale(A, sc):
    if sc == 0: return {}
    return {k: v * sc for k, v in A.items() if v}

def p_pow(A, n):
    R = {(0,0,0,0): Fraction(1)}
    for _ in range(n): R = p_mul(R, A)
    return R

def solve_lin_q(M, b):
    n = len(b)
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r; break
        if piv < 0: return None
        if piv != col: A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        rc = A[col]
        for j in range(col, n + 1): rc[j] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]; rr = A[r]
                for j in range(col, n + 1):
                    if rc[j]: rr[j] -= f * rc[j]
    return [A[i][n] for i in range(n)]

def build_basis_indep(L, D):
    out = []
    for j in range(2 * L + 1):
        for i1 in range(2 * L - j + 1):
            if (i1 + j) % 2 != 0: continue
            for i2 in range(i1, 2 * L - j + 1):
                if (i2 + j) % 2 != 0: continue
                for k in range(D + 1):
                    if 2 * k + i1 + i2 <= 2 * D:
                        out.append((k, i1, i2, j))
    return out

def exact_ft_indep(basis, c_q, a_q):
    def op_u(P):
        o = {}
        def add(k,a1,a2,j,v):
            if not v: return
            nv = o.get((k,a1,a2,j), Fraction(0)) + v
            if not nv: o.pop((k,a1,a2,j), None)
            else: o[(k,a1,a2,j)] = nv
        for (k,a1,a2,j), c in P.items():
            add(k, a1+1, a2, j, -2*c)
            if k >= 1: add(k-1, a1+1, a2, j, 2*k*c)
            if a1 >= 1: add(k, a1-1, a2, j, a1*c)
            if a2 >= 1: add(k, a1, a2-1, j+1, a2*c)
        return o
    def op_v(P):
        o = {}
        def add(k,a1,a2,j,v):
            if not v: return
            nv = o.get((k,a1,a2,j), Fraction(0)) + v
            if not nv: o.pop((k,a1,a2,j), None)
            else: o[(k,a1,a2,j)] = nv
        for (k,a1,a2,j), c in P.items():
            add(k, a1, a2+1, j, -2*c)
            if k >= 1: add(k-1, a1, a2+1, j, 2*k*c)
            if a2 >= 1: add(k, a1, a2-1, j, a2*c)
            if a1 >= 1: add(k, a1-1, a2, j+1, a1*c)
        return o
    def op_r2(P):
        o = {}
        def add(k,a1,a2,j,v):
            if not v: return
            nv = o.get((k,a1,a2,j), Fraction(0)) + v
            if not nv: o.pop((k,a1,a2,j), None)
            else: o[(k,a1,a2,j)] = nv
        for (k,a1,a2,j), c in P.items():
            dw = 2*k + a1 + a2
            add(k+1, a1, a2, j, 4*c)
            add(k, a1, a2, j, (-6 - 4*dw)*c)
            if k >= 1: add(k-1, a1, a2, j, (4*k*(k-1) + 6*k + 4*k*(a1+a2))*c)
            if a1 >= 2: add(k, a1-2, a2, j, a1*(a1-1)*c)
            if a2 >= 2: add(k, a1, a2-2, j, a2*(a2-1)*c)
            if a1 >= 1 and a2 >= 1: add(k, a1-1, a2-1, j+1, 2*a1*a2*c)
        return o
    idx_map = {b: i for i, b in enumerate(basis)}
    c_hat = [Fraction(0)] * len(basis)
    for col, (k, i1, i2, j) in enumerate(basis):
        cc = c_q[col]
        if not cc: continue
        P = {(0, 0, 0, j): Fraction(1)}
        for _ in range(i1): P = op_u(P)
        for _ in range(i2): P = op_v(P)
        for _ in range(k):  P = op_r2(P)
        sc = (Fraction(-1, 4) / a_q) ** (k + (i1 + i2)//2)
        for (kw, a1, a2, jw), val in P.items():
            row = idx_map[(kw, a1, a2, jw)] if a1 <= a2 else idx_map[(kw, a2, a1, jw)]
            c_hat[row] += cc * val * sc
    return c_hat

def check_cholesky_nat_block(blk, label):
    m = blk["m"]
    D_G = int(blk["D_G"])
    S = int(blk["S"])
    W = [[int(x) for x in row] for row in blk["W"]]
    R = [[int(x) for x in row] for row in blk["R"]]
    if D_G <= 0: fail(f"{label}: D_G <= 0 ({D_G})")
    if S <= 0: fail(f"{label}: S <= 0 ({S})")
    if len(W) != m or len(R) != m: fail(f"{label}: shape mismatch")
    for i in range(m):
        if len(W[i]) != m or len(R[i]) != m: fail(f"{label}: row len mismatch")
        for j in range(m):
            if W[i][j] != W[j][i]: fail(f"{label}: W not symmetric at ({i},{j})")
    S2 = S * S
    min_ratio = 1e99
    for i in range(m):
        dot_ii = sum(R[k][i] * R[k][i] for k in range(m))
        diag_res = S2 * W[i][i] - dot_ii
        if diag_res <= 0:
            fail(f"{label}: non-positive diagonal residual at row {i}: {diag_res}")
        off_sum = 0
        for j in range(m):
            if j == i: continue
            dot_ij = sum(R[k][i] * R[k][j] for k in range(m))
            off_sum += abs(S2 * W[i][j] - dot_ij)
        if diag_res <= off_sum:
            fail(f"{label}: diagonal dominance failed at row {i}: diag={diag_res} <= off={off_sum}")
        min_ratio = min(min_ratio, float(diag_res - off_sum) / float(diag_res))
    Gq = [[Fraction(W[i][j], D_G) for j in range(m)] for i in range(m)]
    return Gq, min_ratio

def lag_ops_indep(D_out, d_in):
    Mu = [[Fraction(0)] * (D_out + 1) for _ in range(D_out + 1)]
    for k in range(D_out + 1):
        Mu[k][k] = Fraction(2*k + 1)
        if k + 1 <= D_out: Mu[k + 1][k] = Fraction(-(k + 1))
        if k - 1 >= 0: Mu[k - 1][k] = Fraction(-k)
    def mm(A, B):
        n = len(A)
        C = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                if A[i][k]:
                    for j in range(n):
                        if B[k][j]: C[i][j] += A[i][k] * B[k][j]
        return C
    def ml(c1, A, c2, B):
        n = len(A)
        return [[c1*A[i][j] + c2*B[i][j] for j in range(n)] for i in range(n)]
    I = [[Fraction(1) if i==j else Fraction(0) for j in range(D_out+1)] for i in range(D_out+1)]
    ops = [I]
    if d_in >= 1: ops.append(ml(Fraction(1), I, Fraction(-1), Mu))
    for k in range(2, d_in + 1):
        t1 = mm(ml(Fraction(2*k-1), I, Fraction(-1), Mu), ops[-1])
        ops.append(ml(Fraction(1, k), t1, Fraction(-(k-1), k), ops[-2]))
    T = [[[ops[p][r][q] for r in range(D_out+1)] for q in range(d_in+1)] for p in range(d_in+1)]
    T_u = [[[sum(Mu[r][k]*T[p][q][k] for k in range(D_out+1)) for r in range(D_out+1)] for q in range(d_in+1)] for p in range(d_in+1)]
    pow2lag = []
    v = [Fraction(1)] + [Fraction(0)] * D_out
    pow2lag.append(v[:])
    for _ in range(1, D_out + 1):
        v = [sum(Mu[r][k] * v[k] for k in range(D_out+1)) / 2 for r in range(D_out+1)]
        pow2lag.append(v[:])
    return T, T_u, pow2lag

def harmonic_proj_indep(L):
    ang_list = []
    for j in range(2*L + 1):
        for i1 in range(2*L - j + 1):
            if (i1 + j) % 2 != 0: continue
            for i2 in range(i1, 2*L - j + 1):
                if (i2 + j) % 2 != 0: continue
                ang_list.append((i1, i2, j))
    ang_idx = {a: i for i, a in enumerate(ang_list)}
    n_ang = len(ang_list)
    def pz1(cs): return {(0, d, 0, 0): Fraction(c) for d, c in enumerate(cs) if c}
    def pz2(cs): return {(0, 0, d, 0): Fraction(c) for d, c in enumerate(cs) if c}
    pt = {(0,0):[1], (1,0):[-1,0,3], (2,0):[3,0,-30,0,35],
          (1,1):[0,1], (2,1):[0,-3,0,7], (1,2):[1], (2,2):[-1,0,7], (2,3):[0,1], (2,4):[1]}
    cp = {(0,0,0,1): Fraction(1), (0,1,1,0): Fraction(-1)}
    r12 = p_mul({(0,0,0,0): Fraction(1), (0,2,0,0): Fraction(-1)},
                {(0,0,0,0): Fraction(1), (0,0,2,0): Fraction(-1)})
    cp2 = p_mul(cp, cp)
    Caz = {0: {(0,0,0,0): Fraction(1)}, 1: cp,
           2: p_add(p_scale(cp2, Fraction(2)), r12, Fraction(-1)),
           3: p_add(p_scale(p_mul(cp2, cp), Fraction(4)), p_mul(cp, r12), Fraction(-3)),
           4: p_add(p_add(p_scale(p_mul(cp2, cp2), Fraction(8)), p_mul(cp2, r12), Fraction(-8)), p_mul(r12, r12), Fraction(1))}
    klist, cols = [], []
    for m in range(2*L + 1):
        ls = list(range((m+1)//2, L+1))
        for ai, l1 in enumerate(ls):
            for bi in range(ai, len(ls)):
                l2 = ls[bi]; klist.append((m, l1, l2))
                P12 = p_mul(p_mul(pz1(pt[(l1,m)]), pz2(pt[(l2,m)])), Caz[m])
                if l1 == l2: K = P12
                else: K = p_scale(p_add(P12, p_mul(p_mul(pz1(pt[(l2,m)]), pz2(pt[(l1,m)])), Caz[m])), Fraction(1,2))
                cv = [Fraction(0)] * n_ang
                for (_, a1, a2, j), v in K.items():
                    cv[ang_idx[(a1,a2,j) if a1 <= a2 else (a2,a1,j)]] += v
                cols.append(cv)
    MK = [[cols[c][r] for c in range(n_ang)] for r in range(n_ang)]
    invs = [solve_lin_q(MK, [Fraction(1) if i==r else Fraction(0) for i in range(n_ang)]) for r in range(n_ang)]
    proj = {}
    for ki, (m, l1, l2) in enumerate(klist):
        fac = Fraction(1) if l1 == l2 else Fraction(1, 2)
        proj[(m, l1, l2)] = [invs[ai][ki] * fac for ai in range(n_ang)]
    return ang_list, proj

def gen_mons(mw, me):
    out = []
    for k in range(mw//2 + 1):
        rem = mw - 2*k
        for i1 in range(rem + 1):
            for i2 in range(rem - i1 + 1):
                for j in range(me + 1):
                    out.append((k, i1, i2, j))
    return out

def verify_cert(data, verbose=True):
    alpha_q = Fraction(data["alpha"])
    L = int(data["L"])
    D = int(data["D"])
    r_a_q = Fraction(data["r_a"])
    a_q = Fraction(data["a"])
    if a_q != r_a_q * r_a_q: fail(f"a != r_a^2: {a_q} vs {r_a_q}^2")
    if alpha_q <= 0 or r_a_q <= 0: fail("alpha and r_a must be positive")
    h_q = alpha_q / 2

    basis = build_basis_indep(L, D)
    if [list(b) for b in basis] != data["basis"]:
        fail("basis mismatch")
    c_q = [Fraction(x) for x in data["c_mono_q"]]
    if len(c_q) != len(basis): fail("c_mono_q length mismatch")

    c_hat_q = exact_ft_indep(basis, c_q, a_q)
    ang_list, proj_q = harmonic_proj_indep(L)
    ang_idx = {a: i for i, a in enumerate(ang_list)}
    T_lag, T_u_lag, pow2lag = lag_ops_indep(D, D // 2)

    min_margin_all = 1e99
    n_blks = 0

    for m in range(2*L + 1):
        cname = f"Fourier_m{m}"
        blks = data["charts"][cname]
        ls = list(range((m+1)//2, L+1))
        sz = len(ls)
        d0, d1 = D // 2, (D - 1) // 2
        if len(blks) != 2: fail(f"{cname}: expected 2 blocks")
        G0, m0 = check_cholesky_nat_block(blks[0], f"{cname}_G0")
        G1, m1 = check_cholesky_nat_block(blks[1], f"{cname}_G1")
        min_margin_all = min(min_margin_all, m0, m1)
        n_blks += 2
        if len(G0) != sz*(d0+1) or len(G1) != sz*(d1+1):
            fail(f"{cname}: block dim mismatch")

        A_lhs = {}
        for ai, l1 in enumerate(ls):
            for bi in range(ai, sz):
                l2 = ls[bi]
                vec = [Fraction(0)] * (D + 1)
                for idx, (kw, i1, i2, jw) in enumerate(basis):
                    ch = c_hat_q[idx]
                    if not ch: continue
                    pc = proj_q[(m, l1, l2)][ang_idx[(i1, i2, jw)]]
                    if not pc: continue
                    lv = pow2lag[kw + (i1 + i2)//2]
                    for r in range(D + 1):
                        if lv[r]: vec[r] += ch * pc * lv[r]
                A_lhs[(ai, bi)] = vec

        if m == 0:
            dc00 = sum(A_lhs[(0, 0)])
            if dc00 < Fraction(1):
                fail(f"DC dominance failed: A^(0)_(0,0)(0) = {dc00} < 1")
            for bi in range(1, sz):
                dc0b = sum(A_lhs[(0, bi)])
                if dc0b != 0:
                    fail(f"DC off-diagonal nonzero: A^(0)_(0,{bi})(0) = {dc0b}")

        for ai in range(sz):
            for bi in range(ai, sz):
                for r in range(D + 1):
                    rhs = Fraction(0)
                    for p in range(d0 + 1):
                        for q in range(d0 + 1):
                            if T_lag[p][q][r]:
                                rhs += G0[ai*(d0+1)+p][bi*(d0+1)+q] * T_lag[p][q][r]
                    for p in range(d1 + 1):
                        for q in range(d1 + 1):
                            if T_u_lag[p][q][r]:
                                rhs += G1[ai*(d1+1)+p][bi*(d1+1)+q] * T_u_lag[p][q][r]
                    if A_lhs[(ai, bi)][r] != rhs:
                        fail(f"{cname} poly mismatch at ({ai},{bi},r={r}): {A_lhs[(ai,bi)][r]} != {rhs}")

    S_sub = {(0,0,0,0): Fraction(1), (1,0,0,0): Fraction(1)}
    max_k = max(b[0] for b in basis)
    S_p = [p_pow(S_sub, k) for k in range(max_k + 1)]
    negQ_full = {}
    for idx, (k, i1, i2, j) in enumerate(basis):
        cc = c_q[idx]
        if not cc: continue
        for (km, _, _, _), sv in S_p[k].items():
            if i1 == i2:
                negQ_full = p_add(negQ_full, {(km, i1, i2, j): -cc * sv})
            else:
                negQ_full = p_add(negQ_full, {(km, i1, i2, j): -cc * sv * Fraction(1, 2),
                                              (km, i2, i1, j): -cc * sv * Fraction(1, 2)})

    ONE = {(0,0,0,0): Fraction(1)}
    G_E = {(0,0,0,0): Fraction(1), (0,0,0,2): Fraction(-1)}
    G_GRAM = {(1,0,0,0): Fraction(1), (1,0,0,2): Fraction(-1), (0,0,0,0): Fraction(1), (0,0,0,2): Fraction(-1),
              (0,2,0,0): Fraction(-1), (0,0,2,0): Fraction(-1), (0,1,1,1): Fraction(2)}
    G_S1 = {(0,0,0,0): Fraction(1), (1,0,0,0): Fraction(1), (0,2,0,0): Fraction(-1)}
    G_S2 = {(0,0,0,0): Fraction(1), (1,0,0,0): Fraction(1), (0,0,2,0): Fraction(-1)}

    def avg_d4(P):
        out = {}
        for (k, a1, a2, j), v in P.items():
            for sx in (1, -1):
                for su in (1, -1):
                    sgn = (sx ** (a1 + a2)) * (su ** (a1 + j))
                    for (b1, b2) in ((a1, a2), (a2, a1)):
                        key = (k, b1, b2, j)
                        nv = out.get(key, Fraction(0)) + Fraction(sgn, 8) * v
                        if not nv: out.pop(key, None)
                        else: out[key] = nv
        return out

    def avg_swap(P):
        out = {}
        for (k, a1, a2, j), v in P.items():
            for (b1, b2) in ((a1, a2), (a2, a1)):
                key = (k, b1, b2, j)
                nv = out.get(key, Fraction(0)) + Fraction(1, 2) * v
                if not nv: out.pop(key, None)
                else: out[key] = nv
        return out

    def eval_sos_poly(g_poly, bvecs, Gq):
        dim = len(bvecs)
        if len(Gq) != dim: fail(f"SOS dim mismatch: {len(Gq)} != {dim}")
        quad = {}
        for r in range(dim):
            for c in range(r, dim):
                gv = Gq[r][c]
                if not gv: continue
                mult = Fraction(1) if r == c else Fraction(2)
                quad = p_add(quad, p_mul(bvecs[r], bvecs[c]), mult * gv)
        return p_mul(g_poly, quad)

    tw, te = 2 * D, 2 * L

    G1 = {(1,0,0,0): Fraction(1), (1,0,0,2): Fraction(-1),
          (0,2,0,0): Fraction(-1), (0,0,2,0): Fraction(-1), (0,1,1,1): Fraction(2)}
    G1_A = {(1,0,0,0): Fraction(1), (0,2,0,0): Fraction(-1)}
    V_GEN = {(1,0,0,0): Fraction(1)}
    c1_specs = []
    for g_name, g_poly, gw, ge in [("1", ONE, 0, 0), ("G1", G1, 2, 2), ("v", V_GEN, 2, 0), ("Ge", G_E, 0, 2)]:
        if tw - gw < 0 or te - ge < 0: continue
        mons = gen_mons((tw - gw)//2, (te - ge)//2)
        for cu in (0, 1):
            sp, sm = [], []
            for (k, a1, a2, j) in mons:
                if (a1+a2)%2 == 0 and (a1+j)%2 == cu:
                    if a1 == a2: sp.append({(k,a1,a2,j): Fraction(1)})
                    elif a1 < a2:
                        sp.append({(k,a1,a2,j): Fraction(1), (k,a2,a1,j): Fraction(1)})
                        sm.append({(k,a1,a2,j): Fraction(1), (k,a2,a1,j): Fraction(-1)})
            if sp: c1_specs.append((f"c1_{g_name}_u{cu}_p", g_poly, sp, avg_d4))
            if sm: c1_specs.append((f"c1_{g_name}_u{cu}_m", g_poly, sm, avg_d4))
        b2d = [{(k,a1,a2,j): Fraction(1)} for (k,a1,a2,j) in mons if (a1+a2)%2 == 1 and (a1+j)%2 == 0]
        if b2d: c1_specs.append((f"c1_{g_name}_2d", g_poly, b2d, avg_d4))
    mons = gen_mons((tw - 2)//2, te//2)
    for cx in (0, 1):
        for cu in (0, 1):
            b = [{(k,a1,a2,j): Fraction(1)} for (k,a1,a2,j) in mons if (a1+a2)%2 == cx and (a1+j)%2 == cu]
            if b: c1_specs.append((f"c1_G1A_x{cx}u{cu}", G1_A, b, avg_d4))

    G2_A = {(1,0,0,0): Fraction(1), (0,0,0,0): h_q*h_q, (0,1,0,0): -2*h_q,
            (0,0,0,2): -h_q*h_q, (0,0,1,1): 2*h_q, (0,0,2,0): Fraction(-1)}
    G2_B = {(0,1,0,0): Fraction(1), (0,0,1,1): Fraction(-1), (0,0,0,0): -h_q, (0,0,0,2): h_q}
    G2_AB = p_mul(G2_A, G2_B)
    c2_specs = []
    for g_name, g_poly, gw, ge in [("1", ONE, 0, 0), ("G2A", G2_A, 2, 2), ("G2B", G2_B, 1, 2),
                                   ("Gram", G_GRAM, 2, 2), ("Ge", G_E, 0, 2), ("G2AB", G2_AB, 3, 4),
                                   ("GS1", G_S1, 2, 0), ("GS2", G_S2, 2, 0)]:
        if tw - gw < 0 or te - ge < 0: continue
        mons = gen_mons((tw - gw)//2, (te - ge)//2)
        for par in (0, 1):
            b = [{m: Fraction(1)} for m in mons if (m[2]+m[3])%2 == par]
            if b: c2_specs.append((f"c2_{g_name}_p{par}", g_poly, b, None))

    G3_A = {(1,0,0,0): Fraction(1), (0,0,0,0): 2*h_q*h_q, (0,1,0,0): -2*h_q,
            (0,0,1,0): -2*h_q, (0,0,0,1): 2*h_q*h_q}
    G3_B = {(0,1,0,0): Fraction(1), (0,0,0,0): -h_q, (0,0,0,1): -h_q}
    G3_C = {(0,0,1,0): Fraction(1), (0,0,0,0): -h_q, (0,0,0,1): -h_q}
    G3_BC = p_mul(G3_B, G3_C)
    c3_specs = []
    for g_name, g_poly, gw, ge in [("1", ONE, 0, 0), ("G3A", G3_A, 2, 1), ("G3BC", G3_BC, 2, 2),
                                   ("Gram", G_GRAM, 2, 2), ("Ge", G_E, 0, 2)]:
        if tw - gw < 0 or te - ge < 0: continue
        mons = gen_mons((tw - gw)//2, (te - ge)//2)
        sp, sm = [], []
        for (k,a1,a2,j) in mons:
            if a1 == a2: sp.append({(k,a1,a2,j): Fraction(1)})
            elif a1 < a2:
                sp.append({(k,a1,a2,j): Fraction(1), (k,a2,a1,j): Fraction(1)})
                sm.append({(k,a1,a2,j): Fraction(1), (k,a2,a1,j): Fraction(-1)})
        if sp: c3_specs.append((f"c3_{g_name}_p", g_poly, sp, avg_swap))
        if sm: c3_specs.append((f"c3_{g_name}_m", g_poly, sm, avg_swap))
    c3_specs.append(("c3_G3B", G3_B, [{m: Fraction(1)} for m in gen_mons((tw-1)//2, (te-1)//2)], avg_swap))
    c3_specs.append(("c3_GS1", G_S1, [{m: Fraction(1)} for m in gen_mons((tw-2)//2, te//2)], avg_swap))

    for cname, specs in [("chart1", c1_specs), ("chart2", c2_specs), ("chart3", c3_specs)]:
        blks = data["charts"][cname]
        if len(blks) != len(specs): fail(f"{cname}: block count {len(blks)} != {len(specs)}")
        rhs_full = {}
        for blk, (sname, g_poly, bvecs, sfn) in zip(blks, specs):
            if blk["name"] != sname: fail(f"{cname}: block name {blk['name']} != {sname}")
            Gq, margin = check_cholesky_nat_block(blk, f"{cname}/{sname}")
            min_margin_all = min(min_margin_all, margin)
            n_blks += 1
            poly_b = eval_sos_poly(g_poly, bvecs, Gq)
            if sfn is not None: poly_b = sfn(poly_b)
            rhs_full = p_add(rhs_full, poly_b)
        diff = p_add(negQ_full, rhs_full, Fraction(-1))
        if diff:
            fail(f"{cname}: EXACT POLYNOMIAL RESIDUAL NONZERO ({len(diff)} terms, first={next(iter(diff.items()))})")

    p0_q = sum(c_q[i] for i, (k, i1, i2, j) in enumerate(basis) if k == 0 and i1 == 0 and i2 == 0)
    if p0_q <= 0: fail(f"p0_q <= 0: {p0_q}")
    num_q = (3 * alpha_q + 2) * (r_a_q ** 3) * p0_q / 12
    bound_float = float(num_q) / math.sqrt(math.pi)
    b9_int = math.ceil(bound_float * 10**9)
    B9_q = Fraction(b9_int, 10**9)
    while num_q * num_q >= B9_q * B9_q * PI_LOWER_Q:
        b9_int += 1
        B9_q = Fraction(b9_int, 10**9)
    if num_q * num_q >= B9_q * B9_q * PI_LOWER_Q:
        fail("Exact rational square bound check failed!")

    if verbose:
        print(f"  PASS: alpha={alpha_q} L={L} D={D} r_a={r_a_q} | B9={b9_int}/10^9 ({b9_int/1e9:.9f}) | blks={n_blks} | min_dd={min_margin_all:.6f} | resid=0 (EXACT)")
    return b9_int, n_blks, min_margin_all

def run_negative_controls(data):
    attacks = []
    d1 = copy.deepcopy(data); d1["c_mono_q"][0] = str(Fraction(d1["c_mono_q"][0]) + Fraction(1, 10**12))
    attacks.append(("corrupt_c0", d1))
    d2 = copy.deepcopy(data); d2["charts"]["Fourier_m0"][0]["W"][0][0] = str(int(d2["charts"]["Fourier_m0"][0]["W"][0][0]) - 1)
    attacks.append(("corrupt_W_fourier", d2))
    d3 = copy.deepcopy(data); d3["charts"]["chart3"][0]["W"][0][0] = str(int(d3["charts"]["chart3"][0]["W"][0][0]) - 1)
    attacks.append(("corrupt_W_chart3", d3))
    d4 = copy.deepcopy(data); d4["charts"]["chart1"][0]["D_G"] = "0"
    attacks.append(("zero_DG", d4))
    d5 = copy.deepcopy(data); d5["charts"]["chart2"][0]["R"][0][0] = str(int(d5["charts"]["chart2"][0]["R"][0][0]) * 3 + 1)
    attacks.append(("corrupt_R", d5))
    d6 = copy.deepcopy(data); d6["c_mono_q"] = [str(Fraction(x) / 2) for x in d6["c_mono_q"]]
    attacks.append(("break_DC", d6))

    for name, bad in attacks:
        rejected = False
        try:
            verify_cert(bad, verbose=False)
        except RuntimeError:
            rejected = True
        if not rejected:
            fail(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")
    print(f"  NEGATIVE CONTROLS: {len(attacks)}/{len(attacks)} attacks REJECTED!")

if __name__ == "__main__":
    paths = sys.argv[1:] if len(sys.argv) > 1 else sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "cert_*.json")))
    if not paths:
        fail("No certificate JSON files found!")
    print(f"=== INDEPENDENT ZERO-DEPENDENCY EXACT-Q VERIFIER ({len(paths)} certs) ===")
    first_data = None
    for p in paths:
        with open(p) as f:
            data = json.load(f)
        if first_data is None: first_data = data
        print(f"File: {os.path.basename(p)}")
        verify_cert(data, verbose=True)
    run_negative_controls(first_data)
    print("=== ALL INDEPENDENT EXACT-Q CHECKS PASSED ===")
