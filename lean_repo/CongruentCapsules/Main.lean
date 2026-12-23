/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import CongruentCapsules.CertTenth
public import CongruentCapsules.CertQuarter
public import CongruentCapsules.CertHalf
public import CongruentCapsules.CertThreeQuarters
public import CongruentCapsules.CertOne

/-!
# Certified upper bounds for congruent packings of 3D spherocylinders
-/

@[expose] public section

namespace CongruentCapsules

open scoped ENNReal

theorem upper_bound_tenth : deltaCong (1 / 10) ≤ (815041565 : ℝ≥0∞) / 1000000000 :=
  CertTenth.bound

theorem upper_bound_quarter : deltaCong (1 / 4) ≤ (827274722 : ℝ≥0∞) / 1000000000 :=
  CertQuarter.bound

theorem upper_bound_half : deltaCong (1 / 2) ≤ (857407338 : ℝ≥0∞) / 1000000000 :=
  CertHalf.bound

theorem upper_bound_three_quarters : deltaCong (3 / 4) ≤ (886740869 : ℝ≥0∞) / 1000000000 :=
  CertThreeQuarters.bound

theorem upper_bound_one : deltaCong 1 ≤ (906782621 : ℝ≥0∞) / 1000000000 :=
  CertOne.bound

end CongruentCapsules
