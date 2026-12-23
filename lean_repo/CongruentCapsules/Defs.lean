/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-!
# Shared definitions for congruent packings of 3D spherocylinders (capsules)

These definitions match `Challenge.lean` verbatim.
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

end CongruentCapsules
