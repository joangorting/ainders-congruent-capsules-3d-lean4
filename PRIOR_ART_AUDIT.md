# Prior-Art Audit — Congruent (Freely Rotating) 3D Spherocylinders (Capsules)

## 1. Problem Definition
A unit-diameter ($D = 1$, radius $1/2$) three-dimensional spherocylinder (capsule) of aspect ratio $\alpha = L/D \ge 0$, centered at $x \in \mathbb{R}^3$ with unit axis direction $u \in S^2$, is
$$K_\alpha(x, u) = B^3(0, 1/2) + \bigl[x - \tfrac{\alpha}{2} u,\, x + \tfrac{\alpha}{2} u\bigr], \qquad \operatorname{Vol}(K_\alpha) = \frac{\pi(3\alpha + 2)}{12}.$$
Because $K_\alpha(x, -u) = K_\alpha(x, u)$, orientations descend from $SO(3)$ to the real projective plane $\mathbb{R}P^2 = S^2 / \{\pm 1\}$. The supremum packing density over all congruent (freely rotating) packings is denoted $\delta_{\mathrm{cong}}(K_\alpha)$.

## 2. Best Known Lower Bounds
Close-packed parallel crystals (HCP/FCC; Bolhuis–Frenkel 1997) achieve
$$\delta_{\mathrm{HCP}}(\alpha) = \frac{\pi}{\sqrt{12}} \cdot \frac{3\alpha + 2}{3\alpha + \sqrt{6}},$$
interpolating from $\pi/\sqrt{18} \approx 0.740480$ ($\alpha = 0$) to $\pi/\sqrt{12} \approx 0.906900$ ($\alpha \to \infty$). Exact values (computed symbolically via `generate_table_metrics.py`):
- $\alpha = 1/10$: `0.758639`
- $\alpha = 1/5$:  `0.773224`
- $\alpha = 1/4$:  `0.779491`
- $\alpha = 1/2$:  `0.803686`
- $\alpha = 3/4$:  `0.820158`
- $\alpha = 1$:    `0.832096`

## 3. Prior Rigorous Upper Bounds for Congruent 3D Spherocylinders
1. **Inscribed $k$-equal-balls Kepler bound (Hales 2005 / 2017):** Packing $k = \lfloor \alpha \rfloor + 1$ disjoint unit-diameter balls along the axis gives $\delta_{\mathrm{cong}}(K_\alpha) \le \frac{\pi}{\sqrt{18}} \cdot \frac{1 + \frac{3}{2}\alpha}{k}$:
   - $\alpha = 1/10$ ($k=1$): `0.851553`
   - $\alpha = 1/5$ ($k=1$):  `0.962625`
   - $\alpha = 1/4, 1/2, 3/4$: $> 1$ (trivial)
   - $\alpha = 1$ ($k=2$):    `0.925601`
2. **Classical Blichfeldt outer-parallel bound (Blichfeldt 1929):** Using $w(r) = \max(1 - 2r^2, 0)$ in diameter-$1$ scaling yields
   $$\delta_{\mathrm{Blich}}(\alpha) = \frac{1 + \frac{3}{2}\alpha}{\frac{4\sqrt{2}}{5} + \frac{3}{2}\alpha},$$
   giving `0.897476` ($\alpha=1/10$), `0.908220` ($1/5$), `0.912790` ($1/4$), `0.930173` ($1/2$), `0.941778` ($3/4$), and `0.950075` ($1$).
3. **Fejes Tóth–Kuperberg (1993) refined Blichfeldt outer-parallel bound:** Using the piecewise-quadratic Blichfeldt gauge $g(r) = 1$ ($r \le 2-\sqrt{2}$), $(2-r)^2/2$ ($2-\sqrt{2} \le r \le 1$), $1 - r^2/2$ ($1 \le r \le \sqrt{2}$) in unit-radius scaling (where $K_\alpha$ has radius $1$ and core length $2\alpha$) gives
   $$\delta_{\mathrm{FTK}}(\alpha) = \frac{1 + \frac{3}{2}\alpha}{C_{\mathrm{ball}} + \frac{3}{2} C_{\mathrm{disk}} \alpha}, \quad C_{\mathrm{ball}} = \frac{25}{2} - 8\sqrt{2} \approx 1.186292, \quad C_{\mathrm{disk}} = \frac{29}{6} - \frac{8\sqrt{2}}{3} \approx 1.062097.$$
   This is the sharpest classical upper bound for $\alpha \in [1/5, 125]$ (and already lies below $\pi/\sqrt{12}$ for $\alpha < 1.37$):
   - $\alpha = 1/10$: `0.854633` (slightly above 1-ball Kepler `0.851553`)
   - $\alpha = 1/5$:  `0.863833`
   - $\alpha = 1/4$:  `0.867739`
   - $\alpha = 1/2$:  `0.882562`
   - $\alpha = 3/4$:  `0.892426`
   - $\alpha = 1$:    `0.899463`
   - $\alpha \to \infty$: $1/C_{\mathrm{disk}} = 6/(29 - 16\sqrt{2}) \approx 0.941533$.
4. **Infinite cylinders and high-aspect-ratio bounds:** Bezdek & Kuperberg (1990) proved $\delta_{\mathrm{cong}}(C_\infty) = \pi/\sqrt{12} \approx 0.906900$ for infinite cylinders. Kusner (2014, arXiv:1309.6996, Theorem 1) proved asymptotic bounds approaching $\pi/\sqrt{12}$ for high-aspect-ratio finite cylinders (nontrivial $< 1$ for $\alpha > 48.33$ in diameter-scaled units, direct comparison with $\delta_{\mathrm{FTK}}$ places the crossover for capped cylinders at radius-$1$ length $t \approx 250.751$, i.e. $\alpha \approx 125.38$, with the hyperbolic rule of thumb $\pi/\sqrt{12} + 5/\alpha$).
5. **Harmonic-SDP packing bounds:** Cohn & Elkies (2003) introduced LP/Fourier bounds for spheres; **de Oliveira Filho & Vallentin (2013/2018, arXiv:1308.4893)** introduced the congruent-body harmonic-SDP framework on $SE(n)$; de Laat, de Oliveira Filho & Vallentin (2014) studied multi-radius sphere packings and spherical caps; Dostert, Guzmán, de Oliveira Filho & Vallentin (2017) studied translative 3D bodies with tetrahedral symmetry. Companion prior works established translative 3D spherocylinder bounds (`aiXiv:2612.08539`) and congruent 3D polytope bounds (`aiXiv:2612.08520`). No prior work produced harmonic-SDP or formally verified upper bounds for freely rotating (congruent) 3D spherocylinders.

## 4. Summary of New Improvements vs. Sharpest Prior Bounds
Our $\mathbb{R}P^2$ harmonic-SDP + exact three-chart KKT Putinar certificates strictly improve upon EVERY prior rigorous congruent bound (including FTK 1993, $k$-ball Kepler, and Blichfeldt 1929; Kusner 2014 applies only to high aspect ratios $\alpha > 48.33$) across all five tested aspect ratios $\alpha \in \{1/10, 1/5, 1/4, 1/2, 3/4\}$:
- $\alpha = 1/10$: `0.815042` vs. `0.851553` (1-ball Kepler; FTK `0.854633`) — closes **39.30%** of open gap to HCP (`0.758639`).
- $\alpha = 1/5$:  `0.839023` ($L=1$) vs. `0.863833` (FTK) — closes **27.38%** of open gap to HCP (`0.773224`).
- $\alpha = 1/4$:  `0.827275` vs. `0.867739` (FTK) — closes **45.85%** of open gap to HCP (`0.779491`).
- $\alpha = 1/2$:  `0.857407` vs. `0.882562` (FTK) — closes **31.89%** of open gap to HCP (`0.803686`).
- $\alpha = 3/4$:  `0.886741` vs. `0.892426` (FTK) — closes **7.87%** of open gap to HCP (`0.820158`).
- $\alpha = 1$:    `0.906783` ($L=2, D=5$ crossover benchmark: beats Blichfeldt `0.950075`, 2-ball Kepler `0.925601`, and $\pi/\sqrt{12} \approx 0.906900$, while `0.0073` above FTK `0.899463`; formally verified in Lean 4 alongside the four strictly improved bounds above).
