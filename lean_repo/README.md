# Certified 3D Spherocylinder (Capsule) Congruent Packing Upper Bounds (Lean 4)

Formally verified Cohn–Elkies / de Oliveira Filho–Vallentin $\mathbb{R}P^2$ harmonic–SDP upper bounds on the three-dimensional **congruent** (freely rotating) packing density $\delta_{\mathrm{cong}}(K_\alpha)$ of unit-diameter spherocylinders $K_\alpha = B^3(1/2) + [-\frac{\alpha}{2}u, \frac{\alpha}{2}u]$ ($u \in S^2$) at $\alpha \in \{1/10, 1/4, 1/2, 3/4, 1\}$ (harmonic degree $L = 2$, radial degree $D = 5$, $\sqrt{a} = 3/2$):

- `CongruentCapsules.upper_bound_tenth`:          $\delta_{\mathrm{cong}}(K_{1/10}) \le 815041565 / 10^9$ (`0.815041565`, beats all prior bounds including 1-ball Kepler `0.851553` and FTK `0.854633`)
- `CongruentCapsules.upper_bound_quarter`:        $\delta_{\mathrm{cong}}(K_{1/4})  \le 827274722 / 10^9$ (`0.827274722`, beats all prior bounds including FTK `0.867739`)
- `CongruentCapsules.upper_bound_half`:           $\delta_{\mathrm{cong}}(K_{1/2})  \le 857407338 / 10^9$ (`0.857407338`, beats all prior bounds including FTK `0.882562`)
- `CongruentCapsules.upper_bound_three_quarters`: $\delta_{\mathrm{cong}}(K_{3/4})  \le 886740869 / 10^9$ (`0.886740869`, beats all prior bounds including FTK `0.892426`)
- `CongruentCapsules.upper_bound_one`:            $\delta_{\mathrm{cong}}(K_{1})    \le 906782621 / 10^9$ (`0.906782621`, crossover benchmark: beats Blichfeldt `0.950075`, 2-ball Kepler `0.925601`, and $\pi/\sqrt{12} \approx 0.906900$; FTK 1993 gives `0.899463`)

## Verification Commands

```bash
LEAN_NUM_THREADS=3 lake --wfail build CongruentCapsules Solution
lake env leanchecker --fresh Solution
lake env lean AxiomAudit.lean
python3 -O audit_lean_gates.py
python3 -O test_lean_tamper.py
```

All five theorems depend exclusively on the standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `native_decide`, zero custom axioms, and zero floating-point arithmetic.

## Independent Exact-Rational Verifiers

From the parent workspace directory:

```bash
python3 -O verify_exact_q_independent.py certs/cert_*.json
clang++ -O2 -std=c++17 -Wall -Wextra -Werror verify_congruent_capsules_cpp.cpp -o verify_cpp && ./verify_cpp certs/cert_*.json
```

## Deterministic Paper Build

```bash
cd ../paper
TZ=UTC SOURCE_DATE_EPOCH=1798000000 tectonic -X compile dk13_congruent_capsules.tex
```
