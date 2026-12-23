/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import CongruentCapsules.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Geometry of freely rotating capsules

* `volume_KRot`: the volume of `KRot α x u` is `π (3 α + 2) / 12`.
* `segment_dist_of_disjoint`: capsules with disjoint interiors have core segments at distance `≥ 1`.
* `three_chart_covering`: the exterior configuration space is covered, up to the eight symmetries
  `u ↦ ±u`, `v ↦ ±v`, `u ↔ v`, by three explicit semialgebraic charts (KKT conditions of the
  closest-point problem for two segments).
-/

@[expose] public section

namespace CongruentCapsules

open Real MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-! ## Volume -/

/-- The axis-aligned capsule centred at the origin, in coordinates. -/
def KAxis (α : ℝ) : Set E :=
  {x : E | (x 0) ^ 2 + (x 1) ^ 2 + (max (|x 2| - α / 2) 0) ^ 2 ≤ 1 / 4}

/-- The third standard basis vector. -/
noncomputable def e3 : E := EuclideanSpace.single 2 1

lemma norm_e3 : ‖e3‖ = 1 := by simp [e3]

lemma norm_sq_coords (x : E) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma norm_le_half_iff (x : E) : ‖x‖ ≤ 1 / 2 ↔ ‖x‖ ^ 2 ≤ 1 / 4 := by
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

lemma KAxis_eq_KRot {α : ℝ} (hα : 0 ≤ α) : KAxis α = KRot α 0 e3 := by
  ext y
  have key : ∀ t : ℝ, ‖y - (0 + t • e3)‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 + (y 2 - t) ^ 2 := by
    intro t
    rw [norm_sq_coords]
    simp [e3]
  simp only [KAxis, KRot, Set.mem_ofPred_eq, Set.mem_Icc]
  simp_rw [norm_le_half_iff, key]
  constructor
  · intro h
    by_cases h1 : α / 2 < y 2
    · refine ⟨α / 2, ⟨by linarith, le_rfl⟩, ?_⟩
      rwa [abs_of_pos (by linarith), max_eq_left (by linarith)] at h
    · by_cases h2 : y 2 < -(α / 2)
      · refine ⟨-(α / 2), ⟨le_rfl, by linarith⟩, ?_⟩
        rw [abs_of_neg (by linarith), max_eq_left (by linarith)] at h
        linarith [h, show (y 2 - -(α / 2)) ^ 2 = (-y 2 - α / 2) ^ 2 by ring]
      · refine ⟨y 2, ⟨by linarith, by linarith⟩, ?_⟩
        nlinarith [sq_nonneg (max (|y 2| - α / 2) 0)]
  · rintro ⟨t, ⟨ht1, ht2⟩, h⟩
    have h0 : 0 ≤ max (|y 2| - α / 2) 0 := le_max_right _ _
    have h1 : max (|y 2| - α / 2) 0 ≤ |y 2 - t| := by
      refine max_le ?_ (abs_nonneg _)
      have : |t| ≤ α / 2 := abs_le.mpr ⟨ht1, ht2⟩
      linarith [abs_sub_abs_le_abs_sub (y 2) t]
    have h2 : (max (|y 2| - α / 2) 0) ^ 2 ≤ (y 2 - t) ^ 2 := by
      rw [← sq_abs (y 2 - t)]
      exact pow_le_pow_left₀ h0 h1 2
    linarith

lemma isClosed_KAxis (α : ℝ) : IsClosed (KAxis α) := by
  have hc : Continuous fun x : E => (x 0) ^ 2 + (x 1) ^ 2 + (max (|x 2| - α / 2) 0) ^ 2 := by
    fun_prop
  exact isClosed_le hc continuous_const

lemma volume_slab (h : ℝ) :
    volume {x : E | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 4 ∧ |x 2| ≤ h} = ENNReal.ofReal (π * h / 2) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let split21 : E → E2 × ℝ := fun x => (!₂[x 0, x 1], x 2)
  have hmp_split : MeasurePreserving split21 volume volume := by
    have mp_E3 : MeasurePreserving (WithLp.ofLp : E → (Fin 3 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    have mp_E2_inv : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    have mp_last : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
        volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    have mp_swap : MeasurePreserving
        (MeasurableEquiv.prodComm : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have mp_prod : MeasurePreserving
        (fun p : (Fin 2 → ℝ) × ℝ => (WithLp.toLp 2 p.1, p.2)) volume volume :=
      mp_E2_inv.prod (MeasurePreserving.id volume)
    have hcomp := ((mp_prod.comp mp_swap).comp mp_last).comp mp_E3
    refine hcomp.congr (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    ext i
    · fin_cases i <;> rfl
    · rfl
  have hM_pre : {x : E | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 4 ∧ |x 2| ≤ h} =
      split21 ⁻¹' (Metric.closedBall (0 : E2) (1 / 2) ×ˢ Set.Icc (-h) h) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Metric.mem_closedBall,
      dist_zero_right, Set.mem_Icc, split21]
    have hnorm2 : ‖(!₂[x 0, x 1] : E2)‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [abs_le]
    refine and_congr_left fun _ => ?_
    have hnn : 0 ≤ ‖(!₂[x 0, x 1] : E2)‖ := norm_nonneg _
    constructor <;> intro <;> nlinarith
  have hm_prod : MeasurableSet (Metric.closedBall (0 : E2) (1 / 2) ×ˢ Set.Icc (-h) h) :=
    Metric.isClosed_closedBall.measurableSet.prod measurableSet_Icc
  rw [hM_pre, hmp_split.measure_preimage hm_prod.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, EuclideanSpace.volume_closedBall, Real.volume_Icc]
  simp only [Fintype.card_fin]
  have hgam2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by ring, Real.Gamma_add_one (by norm_num), Real.Gamma_one]
    ring
  have hsqrt2 : (Real.sqrt π) ^ 2 = π := Real.sq_sqrt (le_of_lt Real.pi_pos)
  rw [Nat.cast_ofNat, hgam2, div_one, hsqrt2]
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma volume_ball_half :
    volume (Metric.closedBall (0 : E) (1 / 2)) = ENNReal.ofReal (π / 6) := by
  rw [EuclideanSpace.volume_closedBall_fin_three,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma volume_plane_zero : volume {x : E | x 2 = 0} = 0 := by
  have h := Measure.addHaar_submodule (volume : Measure E)
    (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E →L[ℝ] ℝ).toLinearMap) (by
      intro htop
      have h1 : e3 ∈ LinearMap.ker
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E →L[ℝ] ℝ).toLinearMap := by
        rw [htop]; trivial
      simp [e3] at h1)
  refine measure_mono_null (fun x hx => ?_) h
  simpa using hx

/-- Volume of the axis-aligned capsule. -/
lemma volume_KAxis {α : ℝ} (hα : 0 ≤ α) :
    volume (KAxis α) = ENNReal.ofReal (π * (3 * α + 2) / 12) := by
  let M : Set E := {x : E | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 4 ∧ |x 2| ≤ α / 2}
  let Up : Set E := {x : E | α / 2 < x 2}
  let Lo : Set E := {x : E | x 2 < -(α / 2)}
  let B : Set E := Metric.closedBall (0 : E) (1 / 2)
  let Hp : Set E := {x : E | 0 < x 2}
  let Hn : Set E := {x : E | x 2 < 0}
  let c : E := (α / 2) • e3
  have hc2 : Continuous fun x : E => x 2 := by fun_prop
  have hUp : MeasurableSet Up := (isOpen_lt continuous_const hc2).measurableSet
  have hLo : MeasurableSet Lo := (isOpen_lt hc2 continuous_const).measurableSet
  have hHp : MeasurableSet Hp := (isOpen_lt continuous_const hc2).measurableSet
  have hHn : MeasurableSet Hn := (isOpen_lt hc2 continuous_const).measurableSet
  have hmemB : ∀ y : E, y ∈ B ↔ (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 ≤ 1 / 4 := by
    intro y
    rw [Metric.mem_closedBall, dist_zero_right, norm_le_half_iff, norm_sq_coords]
  have c0 : c 0 = 0 := by simp [c, e3]
  have c1 : c 1 = 0 := by simp [c, e3]
  have c2 : c 2 = α / 2 := by simp [c, e3]
  have hKU : KAxis α ∩ Up = (fun x => x + -c) ⁻¹' (B ∩ Hp) := by
    ext x
    simp only [KAxis, Up, Hp, Set.mem_inter_iff, Set.mem_preimage, hmemB, Set.mem_ofPred_eq,
      PiLp.add_apply, PiLp.neg_apply, c0, c1, c2, neg_zero, add_zero]
    constructor
    · rintro ⟨h, h2⟩
      rw [abs_of_pos (by linarith), max_eq_left (by linarith)] at h
      exact ⟨by linarith [h, show (x 2 + -(α / 2)) ^ 2 = (x 2 - α / 2) ^ 2 by ring], by linarith⟩
    · rintro ⟨h, h2⟩
      refine ⟨?_, by linarith⟩
      rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
      linarith [h, show (x 2 + -(α / 2)) ^ 2 = (x 2 - α / 2) ^ 2 by ring]
  have hKL : KAxis α ∩ Lo = (fun x => x + c) ⁻¹' (B ∩ Hn) := by
    ext x
    simp only [KAxis, Lo, Hn, Set.mem_inter_iff, Set.mem_preimage, hmemB, Set.mem_ofPred_eq,
      PiLp.add_apply, c0, c1, c2, add_zero]
    constructor
    · rintro ⟨h, h2⟩
      rw [abs_of_neg (by linarith), max_eq_left (by linarith)] at h
      exact ⟨by linarith [h, show (x 2 + α / 2) ^ 2 = (-x 2 - α / 2) ^ 2 by ring], by linarith⟩
    · rintro ⟨h, h2⟩
      refine ⟨?_, by linarith⟩
      rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
      linarith [h, show (x 2 + α / 2) ^ 2 = (-x 2 - α / 2) ^ 2 by ring]
  have hKM : (KAxis α \ Up) \ Lo = M := by
    ext x
    simp only [KAxis, Up, Lo, M, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    constructor
    · rintro ⟨⟨h, h1⟩, h2⟩
      exact ⟨by nlinarith [sq_nonneg (max (|x 2| - α / 2) 0)], abs_le.mpr ⟨h2, h1⟩⟩
    · rintro ⟨h, h1⟩
      refine ⟨⟨?_, (abs_le.mp h1).2⟩, (abs_le.mp h1).1⟩
      rw [max_eq_right (by linarith)]
      linarith
  have hdiffLo : (KAxis α \ Up) ∩ Lo = KAxis α ∩ Lo := by
    ext x
    simp only [Up, Lo, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
  have hBsplit : volume (B ∩ Hp) + volume (B ∩ Hn) = volume B := by
    have h1 := measure_inter_add_sdiff (μ := volume) B hHp
    have h2 := measure_inter_add_sdiff (μ := volume) (B \ Hp) hHn
    have h3 : volume ((B \ Hp) \ Hn) = 0 := by
      refine measure_mono_null (fun x hx => ?_) volume_plane_zero
      simp only [Hp, Hn, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hx
      exact le_antisymm hx.1.2 hx.2
    have h4 : (B \ Hp) ∩ Hn = B ∩ Hn := by
      ext x
      simp only [Hp, Hn, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
    rw [h3, add_zero, h4] at h2
    rw [h2, h1]
  have e1 := measure_inter_add_sdiff (μ := volume) (KAxis α) hUp
  have e2 := measure_inter_add_sdiff (μ := volume) (KAxis α \ Up) hLo
  rw [hdiffLo, hKM, hKL, measure_preimage_add_right] at e2
  rw [← e2, hKU, measure_preimage_add_right, ← add_assoc, hBsplit] at e1
  rw [← e1, volume_ball_half, volume_slab (α / 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Any two unit vectors are related by a linear isometry of `ℝ³`. -/
lemma exists_isometry_e3 {u : E} (hu : ‖u‖ = 1) : ∃ R : E ≃ₗᵢ[ℝ] E, R e3 = u :=
  ⟨(ℝ ∙ (e3 - u))ᗮ.reflection, Submodule.reflection_sub (by rw [norm_e3, hu])⟩

lemma KRot_eq_image {α : ℝ} (hα : 0 ≤ α) (x : E) (R : E ≃ₗᵢ[ℝ] E) :
    KRot α x (R e3) = (x + ·) '' (R '' KAxis α) := by
  rw [KAxis_eq_KRot hα]
  ext y
  simp only [KRot, Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨R.symm (y - x), ⟨t, ht, ?_⟩, by simp⟩
    rw [← R.norm_map]
    simpa [sub_sub] using h
  · rintro ⟨z, ⟨t, ht, h⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [← R.norm_map] at h
    simpa using h

/-- **Volume of a rotated and translated capsule.** -/
theorem volume_KRot {α : ℝ} (hα : 0 ≤ α) (x : E) {u : E} (hu : ‖u‖ = 1) :
    volume (KRot α x u) = ENNReal.ofReal (π * (3 * α + 2) / 12) := by
  obtain ⟨R, rfl⟩ := exists_isometry_e3 hu
  rw [KRot_eq_image hα, Set.image_add_left, measure_preimage_add, R.image_eq_preimage_symm,
    R.symm.measurePreserving.measure_preimage (isClosed_KAxis α).measurableSet.nullMeasurableSet,
    volume_KAxis hα]

lemma mem_KRot_coord {α : ℝ} {x u y : E} (hu : ‖u‖ = 1) (hy : y ∈ KRot α x u) (i : Fin 3) :
    |y i - x i| ≤ (α + 1) / 2 := by
  obtain ⟨t, ht, h⟩ := hy
  have h1 : ‖y - x‖ ≤ (α + 1) / 2 := by
    calc ‖y - x‖ = ‖(y - (x + t • u)) + t • u‖ := by congr 1; abel
      _ ≤ ‖y - (x + t • u)‖ + ‖t • u‖ := norm_add_le _ _
      _ ≤ 1 / 2 + α / 2 := by
          refine add_le_add h ?_
          rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
          exact abs_le.mpr ht
      _ = (α + 1) / 2 := by ring
  have h2 := PiLp.norm_apply_le (y - x) i
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h2
  linarith

/-! ## Separation -/

lemma ball_subset_interior_KRot {α t : ℝ} (ht : t ∈ Set.Icc (-(α / 2)) (α / 2)) (x u : E) :
    Metric.ball (x + t • u) (1 / 2) ⊆ interior (KRot α x u) := by
  refine interior_maximal (fun y hy => ⟨t, ht, ?_⟩) Metric.isOpen_ball
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact hy.le

/-- Capsules with disjoint interiors have core segments at distance at least `1`. -/
theorem segment_dist_of_disjoint {α : ℝ} {x₁ u₁ x₂ u₂ : E}
    (hd : Disjoint (interior (KRot α x₁ u₁)) (interior (KRot α x₂ u₂))) :
    ∀ t₁ ∈ Set.Icc (-(α / 2)) (α / 2), ∀ t₂ ∈ Set.Icc (-(α / 2)) (α / 2),
      1 ≤ ‖(x₁ - x₂) + t₂ • u₂ - t₁ • u₁‖ ^ 2 := by
  intro t₁ ht₁ t₂ ht₂
  by_contra hlt
  push Not at hlt
  have hs₁ : -t₁ ∈ Set.Icc (-(α / 2)) (α / 2) := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
  have hs₂ : -t₂ ∈ Set.Icc (-(α / 2)) (α / 2) := ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
  set P := x₁ + (-t₁) • u₁ with hP
  set P' := x₂ + (-t₂) • u₂ with hP'
  have hPP : (x₁ - x₂) + t₂ • u₂ - t₁ • u₁ = P - P' := by rw [hP, hP']; module
  have hn : ‖P - P'‖ < 1 := by
    rw [hPP] at hlt; nlinarith [norm_nonneg (P - P')]
  have h1 : (1 / 2 : ℝ) • (P + P') ∈ Metric.ball P (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm,
      show (1 / 2 : ℝ) • (P + P') - P = (-(1 / 2) : ℝ) • (P - P') by module, norm_smul]
    norm_num; linarith
  have h2 : (1 / 2 : ℝ) • (P + P') ∈ Metric.ball P' (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm,
      show (1 / 2 : ℝ) • (P + P') - P' = (1 / 2 : ℝ) • (P - P') by module, norm_smul]
    norm_num; linarith
  exact Set.disjoint_left.mp hd (ball_subset_interior_KRot hs₁ _ _ h1)
    (ball_subset_interior_KRot hs₂ _ _ h2)

/-! ## The three-chart covering -/

/-- Chart 1 (interior–interior) in the invariants `vs = ‖x‖² - 1`, `p₁ = ⟪x,u⟫`, `p₂ = ⟪x,v⟫`,
`η = ⟪u,v⟫`. -/
def Chart1 (vs p1 p2 η : ℝ) : Prop :=
  0 ≤ vs ∧ 0 ≤ 1 - η ^ 2 ∧ 0 ≤ vs - p1 ^ 2 ∧ 0 ≤ vs - p2 ^ 2 ∧
    0 ≤ vs * (1 - η ^ 2) - (p1 ^ 2 + p2 ^ 2 - 2 * η * p1 * p2)

/-- Constraints valid for every configuration (Cauchy–Schwarz and the Gram determinant). -/
def GramOK (vs p1 p2 η : ℝ) : Prop :=
  0 ≤ 1 - η ^ 2 ∧ 0 ≤ (1 + vs) - p1 ^ 2 ∧ 0 ≤ (1 + vs) - p2 ^ 2 ∧
    0 ≤ (1 + vs) * (1 - η ^ 2) - (p1 ^ 2 + p2 ^ 2 - 2 * η * p1 * p2)

/-- Chart 2 (endpoint–interior). -/
def Chart2 (h vs p1 p2 η : ℝ) : Prop :=
  GramOK vs p1 p2 η ∧ 0 ≤ vs - 2 * h * p1 + h ^ 2 - (h * η - p2) ^ 2 ∧
    0 ≤ p1 - η * p2 - h * (1 - η ^ 2)

/-- Chart 3 (endpoint–endpoint). -/
def Chart3 (h vs p1 p2 η : ℝ) : Prop :=
  GramOK vs p1 p2 η ∧ 0 ≤ vs - 2 * h * (p1 + p2) + 2 * h ^ 2 * (1 + η) ∧
    0 ≤ p1 - h * (1 + η) ∧ 0 ≤ p2 - h * (1 + η)

/-- `(u', v')` is obtained from `(u, v)` by one of the eight operations generated by
`u ↦ -u`, `v ↦ -v` and `u ↔ v`. -/
def SymmRel (u v u' v' : E) : Prop :=
  ((u' = u ∨ u' = -u) ∧ (v' = v ∨ v' = -v)) ∨ ((u' = v ∨ u' = -v) ∧ (v' = u ∨ v' = -u))

lemma gramOK (x : E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    GramOK (‖x‖ ^ 2 - 1) ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ := by
  have hη := abs_real_inner_le_norm u v
  have h1 := abs_real_inner_le_norm x u
  have h2 := abs_real_inner_le_norm x v
  rw [hu, hv, mul_one] at hη
  rw [hu, mul_one] at h1
  rw [hv, mul_one] at h2
  have hη' := sq_le_sq' (abs_le.mp hη).1 (abs_le.mp hη).2
  have h1' := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  have h2' := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hcs := real_inner_mul_inner_self_le (x - ⟪x, u⟫ • u) (v - ⟪u, v⟫ • u)
  have e1 : ⟪x - ⟪x, u⟫ • u, v - ⟪u, v⟫ • u⟫ = ⟪x, v⟫ - ⟪u, v⟫ * ⟪x, u⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
    ring
  have e2 : ⟪x - ⟪x, u⟫ • u, x - ⟪x, u⟫ • u⟫ = ‖x‖ ^ 2 - ⟪x, u⟫ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu, real_inner_comm x u]
    ring
  have e3' : ⟪v - ⟪u, v⟫ • u, v - ⟪u, v⟫ • u⟫ = 1 - ⟪u, v⟫ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu, hv, real_inner_comm u v]
    ring
  rw [e1, e2, e3'] at hcs
  nlinarith

/-- One-dimensional first-order (KKT) condition on `[-h, h]`. -/
lemma kkt_one_dim {h t q : ℝ} (ht : t ∈ Set.Icc (-h) h)
    (hmin : ∀ t' ∈ Set.Icc (-h) h, 0 ≤ -(2 * (t' - t) * q) + (t' - t) ^ 2) :
    q = 0 ∨ (t = h ∧ 0 ≤ q) ∨ (t = -h ∧ q ≤ 0) := by
  rcases lt_trichotomy q 0 with hq | hq | hq
  · right; right
    refine ⟨?_, hq.le⟩
    by_contra hne
    have hlt : -h < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
    have hδ : 0 < min (-q) (t + h) := lt_min (by linarith) (by linarith)
    have h1 := hmin (t - min (-q) (t + h))
      ⟨by linarith [min_le_right (-q) (t + h)], by linarith [ht.2]⟩
    nlinarith [min_le_left (-q) (t + h)]
  · exact Or.inl hq
  · right; left
    refine ⟨?_, hq.le⟩
    by_contra hne
    have hlt : t < h := lt_of_le_of_ne ht.2 hne
    have hδ : 0 < min q (h - t) := lt_min hq (by linarith)
    have h1 := hmin (t + min q (h - t))
      ⟨by linarith [ht.1], by linarith [min_le_right q (h - t)]⟩
    nlinarith [min_le_left q (h - t)]

/-- Orthogonal residual along both axes gives Chart 1. -/
lemma chart1_of_orthogonal {x u v y : E} {t₁ t₂ : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x = y + t₁ • u + t₂ • v) (hy : 1 ≤ ‖y‖ ^ 2) (hyu : ⟪y, u⟫ = 0) (hyv : ⟪y, v⟫ = 0) :
    Chart1 (‖x‖ ^ 2 - 1) ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ := by
  have hη := (gramOK x hu hv).1
  have s : ‖x‖ ^ 2 = ‖y‖ ^ 2 + t₁ ^ 2 + t₂ ^ 2 + 2 * t₁ * t₂ * ⟪u, v⟫ := by
    rw [hx, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu, hv, hyu, hyv, real_inner_comm y u, real_inner_comm y v,
      real_inner_comm u v]
    ring
  have p1 : ⟪x, u⟫ = t₁ + t₂ * ⟪u, v⟫ := by
    rw [hx]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, hyu,
      real_inner_comm u v]
    ring
  have p2 : ⟪x, v⟫ = t₁ * ⟪u, v⟫ + t₂ := by
    rw [hx]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, hyv]
    ring
  rw [s, p1, p2]
  generalize ⟪u, v⟫ = η at *
  generalize ‖y‖ ^ 2 = d at *
  have a1 := mul_nonneg (sq_nonneg t₂) hη
  have a2 := mul_nonneg (sq_nonneg t₁) hη
  have a3 := mul_nonneg (sub_nonneg.mpr hy) hη
  refine ⟨?_, hη, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (t₁ + t₂ * η)]
  · nlinarith
  · nlinarith
  · nlinarith

/-- Residual orthogonal to `v`, with `t₁ = h` active, gives Chart 2. -/
lemma chart2_of_endpoint {x u v y : E} {h t₂ : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x = y + h • u + t₂ • v) (hy : 1 ≤ ‖y‖ ^ 2) (hyu : 0 ≤ ⟪y, u⟫) (hyv : ⟪y, v⟫ = 0) :
    Chart2 h (‖x‖ ^ 2 - 1) ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ := by
  refine ⟨gramOK x hu hv, ?_⟩
  have s : ‖x‖ ^ 2 = ‖y‖ ^ 2 + h ^ 2 + t₂ ^ 2 + 2 * h * t₂ * ⟪u, v⟫ + 2 * h * ⟪y, u⟫ := by
    rw [hx, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu, hv, hyv, real_inner_comm y u, real_inner_comm y v,
      real_inner_comm u v]
    ring
  have p1 : ⟪x, u⟫ = ⟪y, u⟫ + h + t₂ * ⟪u, v⟫ := by
    rw [hx]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
      real_inner_comm u v]
    ring
  have p2 : ⟪x, v⟫ = h * ⟪u, v⟫ + t₂ := by
    rw [hx]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, hyv]
    ring
  rw [s, p1, p2]
  constructor <;> nlinarith

/-- Both endpoints active gives Chart 3. -/
lemma chart3_of_endpoints {x u v y : E} {h : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x = y + h • u + h • v) (hy : 1 ≤ ‖y‖ ^ 2) (hyu : 0 ≤ ⟪y, u⟫) (hyv : 0 ≤ ⟪y, v⟫) :
    Chart3 h (‖x‖ ^ 2 - 1) ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ := by
  refine ⟨gramOK x hu hv, ?_⟩
  have s : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * h ^ 2 * (1 + ⟪u, v⟫) + 2 * h * (⟪y, u⟫ + ⟪y, v⟫) := by
    rw [hx, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu, hv, real_inner_comm y u, real_inner_comm y v,
      real_inner_comm u v]
    ring
  have p1 : ⟪x, u⟫ = ⟪y, u⟫ + h * (1 + ⟪u, v⟫) := by
    rw [hx]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
      real_inner_comm u v]
    ring
  have p2 : ⟪x, v⟫ = ⟪y, v⟫ + h * (1 + ⟪u, v⟫) := by
    rw [hx]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    ring
  rw [s, p1, p2]
  refine ⟨by nlinarith, by linarith, by linarith⟩

/-- **Three-chart KKT covering.** If the segments `[-h,h] • u` and `x + [-h,h] • v` are at distance
at least `1`, then after one of the eight symmetries the invariants of the configuration lie in
Chart 1, Chart 2 or Chart 3. -/
theorem three_chart_covering {h : ℝ} (hh : 0 ≤ h) (x : E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hext : ∀ t₁ ∈ Set.Icc (-h) h, ∀ t₂ ∈ Set.Icc (-h) h, 1 ≤ ‖x + t₂ • v - t₁ • u‖ ^ 2) :
    ∃ u' v' : E, ‖u'‖ = 1 ∧ ‖v'‖ = 1 ∧ SymmRel u v u' v' ∧
      (Chart1 (‖x‖ ^ 2 - 1) ⟪x, u'⟫ ⟪x, v'⟫ ⟪u', v'⟫ ∨
       Chart2 h (‖x‖ ^ 2 - 1) ⟪x, u'⟫ ⟪x, v'⟫ ⟪u', v'⟫ ∨
       Chart3 h (‖x‖ ^ 2 - 1) ⟪x, u'⟫ ⟪x, v'⟫ ⟪u', v'⟫) := by
  have hne : (Set.Icc (-h) h).Nonempty := ⟨0, by constructor <;> linarith⟩
  have hF : Continuous fun p : ℝ × ℝ => ‖x - p.1 • u - p.2 • v‖ ^ 2 := by fun_prop
  obtain ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, hmin⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn (hne.prod hne) hF.continuousOn
  simp only at ht₁ ht₂
  rw [isMinOn_iff] at hmin
  set y := x - t₁ • u - t₂ • v with hy
  have hx : x = y + t₁ • u + t₂ • v := by rw [hy]; abel
  have hy1 : 1 ≤ ‖y‖ ^ 2 := by
    have := hext t₁ ht₁ (-t₂) ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    rwa [show x + (-t₂) • v - t₁ • u = y by rw [hy]; module] at this
  have hexp : ∀ (w : E) (d : ℝ), ‖w‖ = 1 →
      ‖y - d • w‖ ^ 2 = ‖y‖ ^ 2 - 2 * d * ⟪y, w⟫ + d ^ 2 := by
    intro w d hw
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have k1 := kkt_one_dim (q := ⟪y, u⟫) ht₁ fun t' ht' => by
    have h1 := hmin (t', t₂) ⟨ht', ht₂⟩
    simp only at h1
    rw [show x - t' • u - t₂ • v = y - (t' - t₁) • u by rw [hy]; module, hexp u _ hu] at h1
    linarith
  have k2 := kkt_one_dim (q := ⟪y, v⟫) ht₂ fun t' ht' => by
    have h1 := hmin (t₁, t') ⟨ht₁, ht'⟩
    simp only at h1
    rw [show x - t₁ • u - t' • v = y - (t' - t₂) • v by rw [hy]; module, hexp v _ hv] at h1
    linarith
  have hu' : ‖-u‖ = 1 := by rwa [norm_neg]
  have hv' : ‖-v‖ = 1 := by rwa [norm_neg]
  rcases k1 with k1 | k1
  · rcases k2 with k2 | ⟨k2, q2⟩ | ⟨k2, q2⟩
    · exact ⟨u, v, hu, hv, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩,
        Or.inl (chart1_of_orthogonal hu hv hx hy1 k1 k2)⟩
    · refine ⟨v, u, hv, hu, Or.inr ⟨Or.inl rfl, Or.inl rfl⟩, Or.inr (Or.inl ?_)⟩
      exact chart2_of_endpoint (y := y) (t₂ := t₁) hv hu (by rw [hx, k2]; abel) hy1 q2 k1
    · refine ⟨-v, u, hv', hu, Or.inr ⟨Or.inr rfl, Or.inl rfl⟩, Or.inr (Or.inl ?_)⟩
      exact chart2_of_endpoint (y := y) (t₂ := t₁) hv' hu (by rw [hx, k2]; module) hy1
        (by rw [inner_neg_right]; linarith) k1
  · obtain ⟨u', hu1, hru, hxu, hyu⟩ : ∃ u' : E, ‖u'‖ = 1 ∧ (u' = u ∨ u' = -u) ∧
        t₁ • u = h • u' ∧ 0 ≤ ⟪y, u'⟫ := by
      rcases k1 with ⟨k1, q1⟩ | ⟨k1, q1⟩
      · exact ⟨u, hu, Or.inl rfl, by rw [k1], q1⟩
      · exact ⟨-u, hu', Or.inr rfl, by rw [k1]; module, by rw [inner_neg_right]; linarith⟩
    rcases k2 with k2 | k2
    · exact ⟨u', v, hu1, hv, Or.inl ⟨hru, Or.inl rfl⟩, Or.inr (Or.inl
        (chart2_of_endpoint hu1 hv (by rw [← hxu]; exact hx) hy1 hyu k2))⟩
    · obtain ⟨v', hv1, hrv, hxv, hyv⟩ : ∃ v' : E, ‖v'‖ = 1 ∧ (v' = v ∨ v' = -v) ∧
          t₂ • v = h • v' ∧ 0 ≤ ⟪y, v'⟫ := by
        rcases k2 with ⟨k2, q2⟩ | ⟨k2, q2⟩
        · exact ⟨v, hv, Or.inl rfl, by rw [k2], q2⟩
        · exact ⟨-v, hv', Or.inr rfl, by rw [k2]; module, by rw [inner_neg_right]; linarith⟩
      exact ⟨u', v', hu1, hv1, Or.inl ⟨hru, hrv⟩, Or.inr (Or.inr
        (chart3_of_endpoints hu1 hv1 (by rw [← hxu, ← hxv]; exact hx) hy1 hyu hyv))⟩

end CongruentCapsules
