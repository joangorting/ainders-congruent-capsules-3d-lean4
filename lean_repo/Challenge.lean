/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Challenge: certified upper bounds for congruent packings of 3D spherocylinders (capsules)

Statement template only: definitions as in `CongruentCapsules/Defs.lean`, with the proofs left
open. The proofs are in `Solution.lean`. This file is not imported by the library.

- `δ_cong(K_{1/10}) ≤ 815041565 / 1000000000` (`0.815041565`)
- `δ_cong(K_{1/4})  ≤ 827274722 / 1000000000` (`0.827274722`)
- `δ_cong(K_{1/2})  ≤ 857407338 / 1000000000` (`0.857407338`)
- `δ_cong(K_{3/4})  ≤ 886740869 / 1000000000` (`0.886740869`)
- `δ_cong(K_1)      ≤ 906782621 / 1000000000` (`0.906782621`)
-/

@[expose] public section

namespace CongruentCapsules

open MeasureTheory Filter
open scoped ENNReal

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The capsule of diameter `1` and cylindrical length `α`, centred at `x`, with axis direction
`u`: all points within distance `1/2` of the segment `x + [-α/2, α/2] • u`. -/
def KRot (α : ℝ) (x u : E) : Set E :=
  {y : E | ∃ t ∈ Set.Icc (-(α / 2)) (α / 2), ‖y - (x + t • u)‖ ≤ 1 / 2}

/-- A set `X` of (centre, unit axis) pairs is a congruent packing if the corresponding capsules
have pairwise disjoint interiors (boundary contact is permitted). -/
def CongruentPacking (α : ℝ) (X : Set (E × E)) : Prop :=
  (∀ p ∈ X, ‖p.2‖ = 1) ∧ X.PairwiseDisjoint (fun p => interior (KRot α p.1 p.2))

/-- Upper density of the union of the capsules indexed by `X`, measured in balls `ball 0 R`
as `R → ∞`. -/
noncomputable def upperDensityCong (α : ℝ) (X : Set (E × E)) : ℝ≥0∞ :=
  limsup (fun R : ℝ =>
    volume ((⋃ p ∈ X, KRot α p.1 p.2) ∩ Metric.ball (0 : E) R) /
    volume (Metric.ball (0 : E) R)) atTop

/-- Supremum of the upper densities of all congruent packings of the capsule of length `α`. -/
noncomputable def deltaCong (α : ℝ) : ℝ≥0∞ :=
  ⨆ X : Set (E × E), ⨆ _ : CongruentPacking α X, upperDensityCong α X

theorem upper_bound_tenth : deltaCong (1 / 10) ≤ (815041565 : ℝ≥0∞) / 1000000000 := by
  sorry

theorem upper_bound_quarter : deltaCong (1 / 4) ≤ (827274722 : ℝ≥0∞) / 1000000000 := by
  sorry

theorem upper_bound_half : deltaCong (1 / 2) ≤ (857407338 : ℝ≥0∞) / 1000000000 := by
  sorry

theorem upper_bound_three_quarters : deltaCong (3 / 4) ≤ (886740869 : ℝ≥0∞) / 1000000000 := by
  sorry

theorem upper_bound_one : deltaCong 1 ≤ (906782621 : ℝ≥0∞) / 1000000000 := by
  sorry

end CongruentCapsules
