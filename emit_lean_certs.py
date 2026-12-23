#!/usr/bin/env python3
"""Emit a Lean certificate module from an exact rational DK13 certificate (JSON).

usage: emit_lean_certs.py CERT.json LeanModuleName [OUTPUT_DIR]

Supports L in {1, 2} and any radial degree D. Nothing emitted here is trusted: the Lean kernel
rechecks every identity. Standard library only.
"""
import json
import math
import operator
import os
import sys
from fractions import Fraction as F

HEADER = """/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import CongruentCapsules.CertVerify
"""
PI_LOWER = F(314159265358979323846, 10**20)
# Associated Legendre factors P_{2l}^{(m)}(z), up to scale, keyed by (l, m).
PT = {(0, 0): [1], (1, 0): [-1, 0, 3], (2, 0): [3, 0, -30, 0, 35], (1, 1): [0, 1],
      (2, 1): [0, -3, 0, 7], (1, 2): [1], (2, 2): [-1, 0, 7], (2, 3): [0, 1], (2, 4): [1]}
MUL1 = {"1": 0, "G1": 1, "v": 2, "Ge": 3, "G1A": 4}
MUL2 = {"1": 0, "G2A": 1, "G2B": 2, "Gram": 3, "Ge": 4, "G2AB": 5, "GS1": 6, "GS2": 7}
MUL3 = {"1": 0, "G3A": 1, "G3BC": 2, "Gram": 3, "Ge": 4, "G3B": 5, "GS1": 6}


def need(cond, msg):
    if not cond:
        raise SystemExit("emit_lean_certs: " + msg)


def gen_mons(mw, me):
    return [(k, a, b, j) for k in range(mw // 2 + 1) for a in range(mw - 2 * k + 1)
            for b in range(mw - 2 * k - a + 1) for j in range(me + 1)]


def split_swap(mons):
    """Symmetric and antisymmetric bases under exchange of the two axes."""
    sp, sm = [], []
    for (k, a, b, j) in mons:
        if a == b:
            sp.append({(k, a, b, j): 1})
        elif a < b:
            sp.append({(k, a, b, j): 1, (k, b, a, j): 1})
            sm.append({(k, a, b, j): 1, (k, b, a, j): -1})
    return sp, sm


def single(mons):
    return [{m: 1} for m in mons]


def chart_bases(L, D):
    """Monomial bases, keyed by block name, as fixed by the certificate format."""
    tw, te = 2 * D, 2 * L
    c1, c2, c3 = {}, {}, {}
    for g, gw, ge in [("1", 0, 0), ("G1", 2, 2), ("v", 2, 0), ("Ge", 0, 2)]:
        if te < ge or tw < gw:
            continue
        mons = gen_mons((tw - gw) // 2, (te - ge) // 2)
        for cu in (0, 1):
            sp, sm = split_swap([x for x in mons if (x[1] + x[2]) % 2 == 0
                                 and (x[1] + x[3]) % 2 == cu])
            c1[f"c1_{g}_u{cu}_p"] = (g, sp)
            c1[f"c1_{g}_u{cu}_m"] = (g, sm)
        c1[f"c1_{g}_2d"] = (g, single([x for x in mons if (x[1] + x[2]) % 2 == 1
                                       and (x[1] + x[3]) % 2 == 0]))
    mons = gen_mons((tw - 2) // 2, te // 2)
    for cx in (0, 1):
        for cu in (0, 1):
            c1[f"c1_G1A_x{cx}u{cu}"] = ("G1A", single(
                [x for x in mons if (x[1] + x[2]) % 2 == cx and (x[1] + x[3]) % 2 == cu]))
    for g, gw, ge in [("1", 0, 0), ("G2A", 2, 2), ("G2B", 1, 2), ("Gram", 2, 2), ("Ge", 0, 2),
                      ("G2AB", 3, 4), ("GS1", 2, 0), ("GS2", 2, 0)]:
        if te < ge or tw < gw:
            continue
        mons = gen_mons((tw - gw) // 2, (te - ge) // 2)
        for par in (0, 1):
            c2[f"c2_{g}_p{par}"] = (g, single([x for x in mons if (x[2] + x[3]) % 2 == par]))
    for g, gw, ge in [("1", 0, 0), ("G3A", 2, 1), ("G3BC", 2, 2), ("Gram", 2, 2), ("Ge", 0, 2)]:
        if te < ge or tw < gw:
            continue
        sp, sm = split_swap(gen_mons((tw - gw) // 2, (te - ge) // 2))
        c3[f"c3_{g}_p"] = (g, sp)
        c3[f"c3_{g}_m"] = (g, sm)
    c3["c3_G3B"] = ("G3B", single(gen_mons((tw - 1) // 2, (te - 1) // 2)))
    c3["c3_GS1"] = ("GS1", single(gen_mons((tw - 2) // 2, te // 2)))
    return c1, c2, c3


def laguerre2(p):
    """Coefficients of L_p(2t) in powers of t."""
    return [F((-1) ** i * math.comb(p, i) * 2**i, math.factorial(i)) for i in range(p + 1)]


def fourier_basis(L, m, d):
    """(d! L_p(2t)) * PT_{l,m}(z), as polynomials in (t, z); integer coefficients."""
    out = []
    for l in range((m + 1) // 2, L + 1):
        for p in range(d + 1):
            poly = {}
            for i, x in enumerate(laguerre2(p)):
                for e, y in enumerate(PT[(l, m)]):
                    if y:
                        c = x * math.factorial(d) * y
                        need(c.denominator == 1, "non-integral Laguerre basis")
                        poly[(i, e, 0, 0)] = int(c)
            out.append(poly)
    return out


def legendre(n):
    p = [F(0)] * (n + 1)
    for k in range(n // 2 + 1):
        p[n - 2 * k] = F((-1) ** k * math.comb(n, k) * math.comb(2 * n - 2 * k, n), 2**n)
    return p


def fourier_dc(Q, a):
    """Transform at frequency zero, normalised, as coefficients in eta.

    Averages (r^2)^k p1^i1 p2^i2 against the density proportional to exp(-a r^2)."""
    out = {}

    def moments(k, i1, i2):
        # Isserlis recursion on <x,u>^i1 <x,v>^i2 (r^2)^k, returned as {eta power: value}.
        if i1 == 0 and i2 == 0:
            r = F(1)
            for q in range(k):
                r *= F(3 + 2 * q) / (2 * a)
            return {0: r}
        if i1 == 0:
            return moments(k, i2, 0)
        # Integration by parts in direction u: <p1 f> = <d_u f> / (2a).
        acc = {}

        def add(src, c, sh):
            for e, v in src.items():
                acc[e + sh] = acc.get(e + sh, F(0)) + c * v / (2 * a)
        if i1 >= 2:
            add(moments(k, i1 - 2, i2), i1 - 1, 0)
        if i2 >= 1:
            add(moments(k, i1 - 1, i2 - 1), i2, 1)
        if k >= 1:
            add(moments(k - 1, i1, i2), 2 * k, 0)
        return acc
    for (k, i1, i2, j), c in Q.items():
        for e, v in moments(k, i1, i2).items():
            out[e + j] = out.get(e + j, F(0)) + c * v
    return out


def dc_blocks(q, L):
    """Decompose q(eta) - 1 into Legendre polynomials, then by the addition theorem into 1x1 blocks."""
    rem = [q.get(j, F(0)) for j in range(2 * L + 1)]
    need(all(v == 0 for j, v in q.items() if j > 2 * L), "unexpected degree in eta")
    rem[0] -= 1
    blocks = []
    for l in range(L, -1, -1):
        P = legendre(2 * l)
        c = rem[2 * l] / P[2 * l]
        for j, x in enumerate(P):
            rem[j] -= c * x
        need(c >= 0, f"frequency-zero dominance fails in degree {2 * l}")
        if c == 0:
            continue
        for m in range(2 * l + 1):
            lead = P[2 * l] * math.perm(2 * l, m)       # leading coefficient of P^(m)
            k = lead / PT[(l, m)][-1]                    # P^(m) = k * PT
            f = F((1 if m == 0 else 2) * math.factorial(2 * l - m), math.factorial(2 * l + m))
            basis = [{(0, e, 0, 0): y for e, y in enumerate(PT[(l, m)]) if y}]
            blocks.append((c * f * k * k, 2 * m, basis, 1, 1, [[1]], [[0]]))
    need(all(x == 0 for x in rem), "frequency-zero part is not even in eta")
    return blocks


def integral(blocks):
    """Common multiplier clearing the rational block weights."""
    m = math.lcm(*[b[0].denominator for b in blocks])
    return m, [(int(b[0] * m),) + b[1:] for b in blocks]


def strip_zeros(row):
    """Drop trailing zeros (the factor is lower triangular; the checker pads implicitly)."""
    k = len(row)
    while k and row[k - 1] == 0:
        k -= 1
    return row[:k]


def dominant(W, R, S2, C):
    """Exact test that S2 W - C R R^T is diagonally dominant, with a factor 2 to spare."""
    for i, (w, r) in enumerate(zip(W, R)):
        e = [S2 * x - C * sum(map(operator.mul, r, q)) for x, q in zip(w, R)]
        if 2 * sum(abs(x) for j, x in enumerate(e) if j != i) > e[i]:
            return False
    return True


def rescale(W, R, S):
    """Round the factor R / S to a coarse grid; returns (S2, C, R') certifying S2 W - C R' R'^T.

    The grid is 2^-t (so S2 / C = 4^t) with the least t that keeps the residual dominant. Besides
    shortening the integers, this removes the large common powers of two of the stored factor: the
    kernel hashes a literal by its low 64 bits, so such entries would all collide in its caches."""
    top = max(abs(x) for r in R for x in r).bit_length()
    for t in range(S.bit_length() - top, S.bit_length() + 1):
        num, den = 2 ** max(t, 0), S * 2 ** max(-t, 0)
        Q = [[(2 * x * num + den) // (2 * den) for x in r] for r in R]
        S2, C = 4 ** max(t, 0), 4 ** max(-t, 0)
        if dominant(W, Q, S2, C):
            return S2, C, [strip_zeros(r) for r in Q]
    need(dominant(W, R, S * S, 1), "Gram matrix not certified by its factor")
    return S * S, 1, [strip_zeros(r) for r in R]


def convert(blk, basis, sel, weight):
    W = [[int(x) for x in r] for r in blk["W"]]
    R = [[int(x) for x in r] for r in blk["R"]]
    n = len(basis)
    need(len(W) == n and len(R) == n, f"block size mismatch in {blk.get('name', 'Fourier')}")
    # The certificate stores W ~ R^T R / S^2; the Lean checker uses rows of R^T.
    S2, C, R = rescale(W, [list(c) for c in zip(*R)], int(blk["S"]))
    return (weight / int(blk["D_G"]), sel, basis, S2, C, W, R)


def sn(x):
    return f".p {x}" if x >= 0 else f".m {-x}"


def lean_mat(M):
    return "[" + ",\n    ".join("[" + ", ".join(map(sn, r)) + "]" for r in M) + "]"


def lean_basis(B):
    return "[" + ",\n    ".join(
        "[" + ", ".join(f"({sn(c)}, {k}, {a}, {b}, {j})" for (k, a, b, j), c in sorted(P.items()))
        + "]" for P in B) + "]"


def lean_p4(Q):
    def lvl(items, depth):
        if depth == 4:
            return sn(items.get((), 0))
        if not items:
            return "[]"
        top = max(k[0] for k in items)
        return "[" + ", ".join(lvl({k[1:]: v for k, v in items.items() if k[0] == i}, depth + 1)
                               for i in range(top + 1)) + "]"
    return lvl({k: v for k, v in Q.items() if v}, 0)


def wrap(s, width=98):
    """Break at spaces so that no emitted line is overlong (unless a single token is)."""
    out = []
    for line in s.split("\n"):
        ind = " " * (len(line) - len(line.lstrip()))
        cur = ""
        for tok in line.split(" "):
            if cur.strip() and len(cur) + 1 + len(tok) > width:
                out.append(cur)
                cur = ind + "  " + tok
            else:
                cur = cur + " " + tok if cur else tok
        out.append(cur)
    return "\n".join(out)


def main():
    need(len(sys.argv) in (3, 4), __doc__)
    path, module = sys.argv[1:3]
    outdir = sys.argv[3] if len(sys.argv) == 4 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "lean_repo", "CongruentCapsules")
    need(module.isidentifier(), "bad module name")
    with open(path) as fh:
        d = json.load(fh)
    L, D = int(d["L"]), int(d["D"])
    alpha, ra, a = F(d["alpha"]), F(d["r_a"]), F(d["a"])
    need(L in (1, 2) and D >= 1, "need L in {1, 2} and D >= 1")
    need(alpha > 0 and ra > 0 and a == ra * ra, "bad parameters")
    # Kernel, symmetrised under exchange of the axes.
    Q = {}
    for (k, i1, i2, j), c in zip(d["basis"], map(F, d["c_mono_q"]), strict=True):
        for key in ((k, i1, i2, j), (k, i2, i1, j)):
            Q[key] = Q.get(key, F(0)) + c / 2
    Dc = math.lcm(*[c.denominator for c in Q.values()])
    Qi = {k: int(c * Dc) for k, c in Q.items()}
    p0 = sum(c for (k, i1, i2, j), c in Qi.items() if k == i1 == i2 == 0)
    need(p0 > 0, "kernel is not positive at the origin")
    hat_scale = Dc * (4 * ra.numerator**2) ** D
    ch = d["charts"]
    # Fourier blocks: t^eps C_m phi phi, with 2t the Laguerre variable.
    fb = []
    for m in range(2 * L + 1):
        blks = ch[f"Fourier_m{m}"]
        need(len(blks) == 2, "expected two radial blocks per azimuthal order")
        for eps, blk in enumerate(blks):
            deg = (D - eps) // 2
            fb.append(convert(blk, fourier_basis(L, m, deg), 2 * m + eps,
                              F(hat_scale * (2 if eps else 1), math.factorial(deg) ** 2)))
    db = [(w * hat_scale,) + rest for (w, *rest) in
          ((b[0], *b[1:]) for b in dc_blocks(fourier_dc(Q, a), L))
          for rest in [tuple(rest)]]
    hd = 2 * alpha.denominator
    clear = {"G2A": hd**2, "G2B": hd, "G2AB": hd**3, "G3A": hd**2, "G3BC": hd**2, "G3B": hd}
    charts = []
    for name, bases, sel, order in zip(("chart1", "chart2", "chart3"), chart_bases(L, D),
                                       (MUL1, MUL2, MUL3), (8, 1, 2)):
        need(sorted(b["name"] for b in ch[name]) == sorted(n for n, (_, B) in bases.items() if B),
             f"{name}: unexpected block names")
        charts.append([convert(b, bases[b["name"]][1], sel[bases[b["name"]][0]],
                               F(Dc, order * clear.get(bases[b["name"]][0], 1))) for b in ch[name]])
    # Least integer U with (value)^2 <= (U / 10^9)^2 * (lower bound for pi).
    num = (3 * alpha + 2) * ra**3 * F(p0, Dc) / 12
    U = math.isqrt(math.floor(num * num * 10**18 / PI_LOWER))
    while num * num * 10**18 > U * U * PI_LOWER:
        U += 1

    ns = module
    out = [HEADER, f"""/-!
# Certificate for `α = {alpha}` (harmonic degree `L = {L}`, radial degree `D = {D}`, `√a = {ra}`)

Generated by `emit_lean_certs.py`. The data are untrusted; every check is replayed by the kernel.
-/

@[expose] public section

namespace CongruentCapsules.{ns}

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
"""]
    lists, mults, total = {}, {}, 0
    for fam, blocks in (("F", fb), ("D", db), ("C1", charts[0]), ("C2", charts[1]),
                        ("C3", charts[2])):
        mults[fam], blocks = integral(blocks) if blocks else (1, [])
        names = []
        for i, (s, g, B, S2, C, W, R) in enumerate(blocks):
            n = f"b{fam}_{i}"
            names.append(n)
            total += 1
            out.append(wrap(f"noncomputable def {n} : Blk where\n  s := {s}\n  g := {g}\n  B := {lean_basis(B)}\n"
                            f"  S2 := {S2}\n  C := {C}\n  W := {lean_mat(W)}\n  R := {lean_mat(R)}\n"))
            out.append(f"lemma {n}_ok : {n}.ok = true := by decide +kernel\n")
        lists[fam] = names
        out.append(wrap(f"noncomputable def l{fam} : List Blk :=\n  [{', '.join(names)}]\n"))
        lem = "".join(f"    {n}_ok,\n" for n in names)
        out.append(f"lemma l{fam}_ok : blksOK l{fam} = true := by\n  simp only [l{fam}, blksOK,\n"
                   + lem + "    ite_true]\n")
    out.append(wrap(f"""/-- The assembled certificate. -/
noncomputable def cert : Cert where
  αn := {alpha.numerator}
  αd := {alpha.denominator}
  rn := {ra.numerator}
  rd := {ra.denominator}
  Dc := {Dc}
  M := {D}
  p0 := {p0}
  Q := {lean_p4(Qi)}
  mF := {mults['F']}
  F := lF
  mD := {mults['D']}
  D := lD
  m1 := {mults['C1']}
  C1 := lC1
  m2 := {mults['C2']}
  C2 := lC2
  m3 := {mults['C3']}
  C3 := lC3
"""))
    for c in ("P", "F", "D", "1", "2", "3"):
        out.append(f"lemma ok{c} : cert.ok{c} = true := by decide +kernel\n")
    if alpha.denominator == 1:
        real_alpha, div_one = f"({alpha.numerator} : ℝ)", ", div_one"
    else:
        real_alpha, div_one = f"(({alpha.numerator} : ℝ) / {alpha.denominator})", ""
    out.append(f"""lemma okU : cert.okU {U} = true := by decide +kernel

/-- `deltaCong ({alpha}) ≤ {U} / 10⁹`. -/
theorem bound : deltaCong {real_alpha} ≤
    ({U} : ENNReal) / 1000000000 := by
  have h := deltaCong_le_of_cert cert {U} okP lF_ok lD_ok lC1_ok lC2_ok lC3_ok
    okF okD ok1 ok2 ok3 okU
  simpa only [cert, Nat.cast_ofNat, Nat.cast_one{div_one}] using h

end CongruentCapsules.{ns}
""")
    target = os.path.join(outdir, module + ".lean")
    with open(target, "w") as fh:
        fh.write("\n".join(out))
    print(f"{target}: alpha={alpha} L={L} D={D} blocks={total} U={U}/10^9 "
          f"size={os.path.getsize(target)}")


if __name__ == "__main__":
    main()
