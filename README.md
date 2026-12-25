# Certified $\mathbb{R}P^2$ Harmonic–SDP Upper Bounds for Freely Rotating (Congruent) 3D Spherocylinder Packings (Lean 4)

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen ([ORCID: 0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957))  
**Release:** `v1.0.0` (23 December 2026)  
**Paper:** [`paper/dk13_congruent_capsules.pdf`](paper/dk13_congruent_capsules.pdf)  
**Companion Works:**
- **Translative 3D Spherocylinders (`DK4c`, $v1.0.0$):** Zenodo [`10.5281/zenodo.25542732`](https://doi.org/10.5281/zenodo.25542732) · aiXiv [`2612.08539`](https://aixiv.online/abs/2612.08539) · GitHub [`joangorting/ainders-capsules-3d-packing-lean4`](https://github.com/joangorting/ainders-capsules-3d-packing-lean4)
- **General 3D Polytope $SE(3)$ Packing Methods (`C2`, $v1.0.0$):** Zenodo [`10.5281/zenodo.25523450`](https://doi.org/10.5281/zenodo.25523450)

This repository contains the complete, formally verified **Pure Lean 4 (`v4.36.0` + Mathlib)** proof, nine exact-rational ($\mathbb{Q}$) certificates (`534` PSD blocks total), standalone zero-dependency C++17 and Python exact-arithmetic verifiers, deterministic LaTeX/Tectonic manuscript, and cryptographic SHA-256 manifest (`SHA256SUMS.txt`) establishing the **first rigorous Fourier–semidefinite (Cohn–Elkies and de Oliveira Filho–Vallentin) upper bounds** on the three-dimensional **congruent** (freely rotating) packing density $\delta_{\mathrm{cong}}(K_\alpha)$ of unit-diameter spherocylinders (capsules)
$$K_\alpha(x, u) = B^3(1/2) + \bigl[-\tfrac{\alpha}{2} u,\, \tfrac{\alpha}{2} u\bigr], \qquad u \in S^2,$$
at finite aspect ratio $\alpha = L/D > 0$.

---

## Main Formally Verified Results (Theorem 1.1)

| $\alpha$ | $\delta_{\mathrm{HCP}}$ (lower) | $\delta_{\mathrm{ball}}$ (Kepler) | $\delta_{\mathrm{Blich}}$ (1929) | $\delta_{\mathrm{FTK}}$ (1993) | $L=1, D=5$ (Exact $\mathbb{Q}$) | **$L=2, D=5$ (Pure Lean 4)** | Gap Closed vs. Best Prior | Lean 4 Theorem |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`1/10`** | `0.758639` | `0.851553` ($k=1$) | `0.897476` | `0.854633` | `0.820719242` | **`815041565 / 10^9` (`0.815041565`)** | **`39.30%`** | `CongruentCapsules.upper_bound_tenth` |
| **`1/5`** | `0.773224` | `0.962625` ($k=1$) | `0.908220` | `0.863833` | **`839023188 / 10^9` (`0.839023188`)** | — | **`27.38%`** | *(Python + C++17 exact $\mathbb{Q}$)* |
| **`1/4`** | `0.779491` | $>1$ | `0.912790` | `0.867739` | `0.840771996` | **`827274722 / 10^9` (`0.827274722`)** | **`45.85%`** | `CongruentCapsules.upper_bound_quarter` |
| **`1/2`** | `0.803686` | $>1$ | `0.930173` | `0.882562` | `0.865557670` | **`857407338 / 10^9` (`0.857407338`)** | **`31.89%`** | `CongruentCapsules.upper_bound_half` |
| **`3/4`** | `0.820158` | $>1$ | `0.941778` | `0.892426` | — | **`886740869 / 10^9` (`0.886740869`)** | **`7.87%`** | `CongruentCapsules.upper_bound_three_quarters` |
| **`1`** | `0.832096` | `0.925601` ($k=2$) | `0.950075` | `0.899463` | — | **`906782621 / 10^9` (`0.906782621`)** | *crossover* ($+0.0073$ vs FTK; beats Blichfeldt `36.70%`, 2-ball `20.13%`, $\pi/\sqrt{12}$) | `CongruentCapsules.upper_bound_one` |

Across all five aspect ratios $\alpha \in \{1/10, 1/5, 1/4, 1/2, 3/4\}$, these certified bounds strictly beat every prior rigorous congruent upper bound — including Fejes Tóth–Kuperberg (1993), inscribed $k$-ball Kepler, and Blichfeldt (1929) (while Kusner's high-aspect-ratio bound is nontrivial only for $\alpha > 48.33$) — closing **`7.87%` to `45.85%`** of the open gap to aligned HCP.

### Mathematical & Formalization Highlights
- **$\mathbb{R}P^2$ Even-Harmonic Reduction & Exact $\mathbb{Q}$ 3D Fourier Transform:** Exploiting $O(2) \times C_2$ axial symmetry, orientations descend from $SO(3)$ to $\mathbb{R}P^2 = S^2 / \{\pm 1\}$; rational square Gaussian widths $a = r_a^2 \in \mathbb{Q}_{>0}$ and exact algebraic differential operators $\mathcal{D}_u, \mathcal{D}_v, \mathcal{D}_{r^2}$ with signed scaling $(-1/(4a))^{k+(i_1+i_2)/2}$ give a purely rational transform in $\mathbb{Q}[t, b_1, b_2, \eta]$ with unnormalized integer solid spherical harmonics and Laguerre matrix sum-of-squares (zero $\pi$, zero $\sqrt{\cdot}$, zero floating-point arithmetic).
- **Exact Three-Chart KKT Semi-Algebraic Decomposition:** The non-overlapping exterior $\{d_{\mathrm{seg}}(x; u, v) \ge 1\}$ decomposes with zero relaxation loss, zero degree blowup, zero branch-and-bound, and zero interval arithmetic directly in the four scalar invariants $(v_s = \|x\|^2 - 1, p_1, p_2, \eta)$ into Interior–Interior (Chart 1), Endpoint–Interior (Chart 2, denominator-free), and Endpoint–Endpoint (Chart 3), with $2\times 2$ Gram minors sealing $\eta = \pm 1$.
- **Pure Lean 4 (`v4.36.0` + Mathlib) Two-Sided Upper-Triangular `CholeskyNat` Engine:** All five $L = 2, D = 5$ flagship theorems depend exclusively on the standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `native_decide`, zero custom axioms, zero floating-point arithmetic, verbatim `Challenge == Defs == Main`, and full `leanchecker --fresh Solution` replay.

---

## Independent Verification & Replay Instructions

### 1. Cryptographic Manifest Check
```bash
shasum -a 256 -c SHA256SUMS.txt
```
Verifies all `53` frozen artifact files (Lean sources, JSON certificates, C++17 & Python verifiers, scripts, logs, and deterministic PDF).

### 2. Zero-Dependency Python Exact-$\mathbb{Q}$ Replay (`9/9` Certificates + `6/6` Negative Controls)
```bash
python3 -O verify_exact_q_independent.py certs/cert_*.json
```
Expected: `9/9` PASS (`534/534` PSD blocks, `resid=0 (EXACT)`, `min_dd >= 0.999999`), `6/6` adversarial attacks rejected.

### 3. Standalone Zero-Dependency C++17 Exact Verifier (`9/9` Certificates + `23/23` Negative Controls)
```bash
clang++ -O2 -std=c++17 -Wall -Wextra -Werror verify_congruent_capsules_cpp.cpp -o verify_cpp_clang
./verify_cpp_clang certs/cert_*.json

# Optional sanitizer build (ASan/UBSan) and GCC cross-check:
clang++ -O2 -std=c++17 -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror verify_congruent_capsules_cpp.cpp -o verify_cpp_asan
./verify_cpp_asan certs/cert_*.json
g++ -O2 -std=c++17 -Wall -Wextra -Werror verify_congruent_capsules_cpp.cpp -o verify_cpp_gcc
./verify_cpp_gcc certs/cert_*.json
```
Expected (bit-exact across Apple Clang, Clang ASan/UBSan, and GNU GCC 15.2.0): `ALL 9 CERTIFICATES VERIFIED; 23/23 NEGATIVE CONTROLS REJECTED; combined_digest=0xa67a29f97018db2f`.

### 4. Pure Lean 4 (`v4.36.0` + Mathlib) Full Build, Axiom Audit, Tamper Suite & Fresh Kernel Replay
Requires Lean `v4.36.0` (`elan`, pinned in `lean_repo/lean-toolchain` and `lean_repo/lake-manifest.json`):
```bash
cd lean_repo
lake exe cache get   # optional: fetch prebuilt Mathlib oleans
LEAN_NUM_THREADS=3 lake --wfail build CongruentCapsules Solution
lake env lean AxiomAudit.lean
python3 -O audit_lean_gates.py
python3 -O test_lean_tamper.py
lake env leanchecker --fresh Solution
```
Expected: `0` warnings, `[propext, Classical.choice, Quot.sound]` only, `STATIC_AND_AXIOM_LEAN_GATES=PASS`, `LEAN_TAMPER_TESTS=PASS (2/2 positive, 12/12 negative rejected)`, and `leanchecker --fresh Solution` exit `0`.

### 5. Deterministic Manuscript Build
```bash
cd paper
TZ=UTC SOURCE_DATE_EPOCH=1798000000 tectonic -X compile dk13_congruent_capsules.tex
```
Produces bit-exact `dk13_congruent_capsules.pdf` (`SHA-256: d30148bd4ba74136e540b0a4bd4f5c19313c98c08ccc5d52a62ce06653fd4d76`, 9 pages, `0` warnings).

---

## Repository Layout

- `lean_repo/` — Pure Lean 4 (`v4.36.0` + Mathlib) project (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, `CongruentCapsules/*.lean`, `audit_lean_gates.py`, `test_lean_tamper.py`, `lean_verification_receipt.log`)
- `certs/` — Nine exact-rational JSON certificates (`4` at $L=1, D=5$; `5` flagship at $L=2, D=5$; `534` PSD blocks total)
- `verify_congruent_capsules_cpp.cpp` — Standalone zero-dependency C++17 arbitrary-precision exact verifier
- `verify_exact_q_independent.py` — Standalone zero-dependency Python `fractions.Fraction` verifier
- `exact_q_certify_dk13.py`, `certify_suite.py`, `certify_L2_scaled.py`, `emit_lean_certs.py`, `generate_table_metrics.py` — Certificate generation, Lean emitter, and Table 1 symbolic metric scripts
- `paper/` — Deterministic LaTeX source (`dk13_congruent_capsules.tex`) and compiled PDF (`dk13_congruent_capsules.pdf`)
- `PRIOR_ART_AUDIT.md`, `verify_*.log` — Prior-art literature audit and multi-verifier execution receipts
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest covering all `53` frozen RC1 files

---

## License

The `v1.0.0` release software, exact-rational witness data, verification scripts, and Lean 4 formalization are released under the **MIT License** (see root [`LICENSE`](LICENSE)); the companion manuscript text and tables (`paper/dk13_congruent_capsules.pdf` / `.tex`) are licensed under **CC BY 4.0**. *(The historical `lean_repo/LICENSE` and `lean_repo/CITATION.cff` files are preserved unmodified solely to maintain 53/53 bit-exact SHA-256 parity with the frozen RC1 manifest `SHA256SUMS.txt`; the root MIT `LICENSE` and `CITATION.cff` govern the `v1.0.0` release.)*

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
