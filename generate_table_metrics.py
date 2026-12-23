# Symbolic Table 1 metric generator (requires SymPy; pure exact arithmetic).
import glob, json, os
import sympy as sp

r = sp.Symbol("r", positive=True)
r0 = 2 - sp.sqrt(2)
C_ball = sp.simplify(3 * (
    sp.integrate(r**2, (r, 0, r0)) +
    sp.integrate(((2 - r)**2 / 2) * r**2, (r, r0, 1)) +
    sp.integrate((1 - r**2 / 2) * r**2, (r, 1, sp.sqrt(2)))
))
C_disk = sp.simplify(2 * (
    sp.integrate(r, (r, 0, r0)) +
    sp.integrate(((2 - r)**2 / 2) * r, (r, r0, 1)) +
    sp.integrate((1 - r**2 / 2) * r, (r, 1, sp.sqrt(2)))
))
B_ball = sp.Rational(4, 5) * sp.sqrt(2)
B_disk = sp.Integer(1)

certs = {}
min_slack_all = 1.0
min_slack_non1 = 1.0
min_dd_all = 1.0
for p in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", "cert_*.json"))):
    d = json.load(open(p))
    key = (d["alpha"], d["L"], d["D"])
    # Compute exact ceiling-to-1e-9 bound using math/sympy
    a = sp.Rational(d["alpha"])
    ra = sp.Rational(d["r_a"])
    p0 = sp.Rational(d["p0_exact"])
    val = (3 * a + 2) * ra**3 * p0 / (12 * sp.sqrt(sp.pi))
    U9 = int(sp.ceiling(val * 10**9))
    max_blk = max(len(b["W"]) for v in d["charts"].values() for b in v)
    certs[key] = {
        "file": os.path.basename(p),
        "r_a": d["r_a"],
        "N": len(d["basis"]),
        "blks": d["total_blocks"],
        "max_blk": max_blk,
        "U9": U9,
        "bound": U9 / 1e9,
        "t_slack": d["t_slack"],
        "min_dd": d["min_dd_margin"],
    }
    min_slack_all = min(min_slack_all, d["t_slack"])
    if d["alpha"] != "1":
        min_slack_non1 = min(min_slack_non1, d["t_slack"])
    min_dd_all = min(min_dd_all, d["min_dd_margin"])

print(f"C_ball = {C_ball} = {float(C_ball):.12f}")
print(f"C_disk = {C_disk} = {float(C_disk):.12f}")
print(f"pi/sqrt(12) = {float(sp.pi/sp.sqrt(12)):.12f}")
print(f"min_t_slack(all) = {min_slack_all:.3e} | min_t_slack(alpha!=1) = {min_slack_non1:.3e} | min_dd = {min_dd_all:.10f}")
print()
for k in sorted(certs, key=lambda x: (float(sp.Rational(x[0])), x[1], x[2])):
    c = certs[k]
    print(f"CERT alpha={k[0]:4s} L={k[1]} D={k[2]} r_a={c["r_a"]} | N={c["N"]:2d} blks={c["blks"]:2d} max_blk={c["max_blk"]:2d} | U9={c["U9"]} ({c["bound"]:.9f}) | slack={c["t_slack"]:.3e} | dd={c["min_dd"]:.9f}")

print("\n=== TABLE 1 EXACT METRICS ===")
for alpha_s in ["1/10", "1/5", "1/4", "1/2", "3/4", "1"]:
    a = sp.Rational(alpha_s)
    hcp = float((sp.pi / sp.sqrt(12)) * (3 * a + 2) / (3 * a + sp.sqrt(6)))
    k = int(a) + 1
    kball = float((sp.pi / sp.sqrt(18)) * (1 + sp.Rational(3, 2) * a) / k)
    blich = float((1 + sp.Rational(3, 2) * a) / (B_ball + sp.Rational(3, 2) * B_disk * a))
    ftk = float((1 + sp.Rational(3, 2) * a) / (C_ball + sp.Rational(3, 2) * C_disk * a))
    best_prior = min(ftk, kball, blich)
    b1 = certs.get((alpha_s, 1, 5), {}).get("bound")
    b2 = certs.get((alpha_s, 2, 5), {}).get("bound")
    best_ours = b2 if b2 is not None else b1
    gap_ftk = 100.0 * (best_prior - best_ours) / (best_prior - hcp) if best_ours else 0.0
    gap_blich = 100.0 * (blich - best_ours) / (blich - hcp) if best_ours else 0.0
    b1s = f"{b1:.6f}" if b1 else "---"
    b2s = f"{b2:.6f}" if b2 else "---"
    kbs = f"{kball:.6f} (k={k})" if kball < 1.0 else ">1"
    print(f"a={alpha_s:4s} | HCP={hcp:.6f} | kball={kbs:14s} | Blich={blich:.6f} | FTK={ftk:.6f} | BestPrior={best_prior:.6f} | L1={b1s} | L2={b2s} | GapBestPrior={gap_ftk:+.2f}% | GapBlich={gap_blich:+.2f}%")
