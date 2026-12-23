/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under CC-BY-NC-SA-4.0 license as described in the file LICENSE.
-/
module

public import CongruentCapsules.PackingBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Certificate verifier

A certificate consists of an integer kernel polynomial `Q` (in `s = ‖x‖²`, `p₁ = ⟪x,u⟫`,
`p₂ = ⟪x,v⟫`, `η = ⟪u,v⟫`) and lists of weighted quadratic forms (`Blk`) with positive semidefinite
integer Gram matrices. `deltaCong_le_of_cert` reduces the density bound to Boolean checks:

* `Cert.okF`: the Fourier transform of `Q` is a nonnegative combination of the kernels
  `t^ε C_m(u,v) φ(t,⟪e,u⟫) φ(t,⟪e,v⟫)`, where `C_m` is the reproducing kernel
  of the azimuthal harmonics `Re ζ^m`, `Im ζ^m`;
* `Cert.okD`: dominance at frequency zero, by the same kind of identity;
* `Cert.ok1`, `Cert.ok2`, `Cert.ok3`: `-Q` is a weighted sum of squares on each of the three charts.

Bases, harmonic degree `L` and radial degree `D` are data, so the verifier applies to every `L ≤ 2`
(azimuthal orders `m ≤ 4`) and every `D`.
-/

@[expose] public section

namespace CongruentCapsules

open Real
open scoped ENNReal BigOperators RealInnerProductSpace

/-! ## Blocks -/

/-- A weighted quadratic form `s · g · bᵀ W b`; `R` is a Cholesky-type factor certifying `W ⪰ 0`. -/
structure Blk where
  /-- Scalar multiplier. -/
  s : Nat
  /-- Selector of the multiplier polynomial. -/
  g : Nat
  /-- Basis polynomials. -/
  B : List SP
  /-- Scaling of `W` against `C • R Rᵀ`. -/
  S2 : Nat
  /-- Scaling of `R Rᵀ`. -/
  C : Nat
  /-- Integer Gram matrix. -/
  W : List (List SNat)
  /-- Integer factor, by rows; trailing zeros of a row are omitted. -/
  R : List (List SNat)

/-- The Gram matrix is certified positive semidefinite. The block is destructured once. -/
noncomputable def Blk.ok (b : Blk) : Bool :=
  Blk.rec (motive := fun _ => Bool) (fun _ _ _ S2 C W R => psdOK S2 C W R) b

/-- All Gram matrices are certified. -/
noncomputable def blksOK : List Blk → Bool
  | [] => true
  | b :: bs => if b.ok then blksOK bs else false

lemma blksOK_cons {b : Blk} {bs : List Blk} (h : blksOK (b :: bs) = true) :
    b.ok = true ∧ blksOK bs = true := by
  simpa only [blksOK, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] using h

lemma blksOK_append {bs cs : List Blk} (h₁ : blksOK bs = true) (h₂ : blksOK cs = true) :
    blksOK (bs ++ cs) = true := by
  induction bs with
  | nil => exact h₂
  | cons b bs ih =>
    obtain ⟨h, h'⟩ := blksOK_cons h₁
    simp only [List.cons_append, blksOK, h, ih h', ite_true]

lemma Blk.ok_psd {b : Blk} (h : b.ok = true) (x : Fin b.B.length → ℝ) :
    0 ≤ ∑ i : Fin b.B.length, ∑ j : Fin b.B.length, matEntry b.W i.val j.val * x i * x j := by
  exact psdOK_sound (C := b.C) (R := b.R) h x

/-- `∑ s · g · bᵀ W b`. -/
def blkSum (gs : Nat → SP) : List Blk → P4
  | [] => []
  | b :: bs => p4Add (mulTerm (.p b.s, 0, 0, 0, 0) (mulSP (gs b.g) (quadForm b.B b.W b.B)))
      (blkSum gs bs)

lemma tEv_const {A : Type*} [CommRing A] [Algebra ℝ A] (a b c d : A) (x : SNat) :
    tEv a b c d (x, 0, 0, 0, 0) = cEv x := by simp [tEv]

lemma blkSum_nonneg {gs : Nat → SP} {bs : List Blk} (h : blksOK bs = true) {a b c d : ℝ}
    (hg : ∀ i, 0 ≤ spEv a b c d (gs i)) : 0 ≤ p4Ev a b c d (blkSum gs bs) := by
  induction bs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := blksOK_cons h
    rw [blkSum, p4Ev_add, p4Ev_mulTerm, p4Ev_mulSP, tEv_const, cEv_real,
      p4Ev_quadForm x.B _ rfl a b c d x.W x.B _ rfl]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hg _) (x.ok_psd h1 _))) (ih h2)

/-! ## Sparse arithmetic for multiplier polynomials -/

def spMul (S T : SP) : SP := toSP (mulSP S (insSP T []))

def spScale (c : SNat) (S : SP) : SP := mapSP (fun t => (sNatMul c t.1, t.2)) S

section

variable (a b c d : ℝ)

lemma spEv_spMul (S T : SP) : spEv a b c d (spMul S T) = spEv a b c d S * spEv a b c d T := by
  rw [spMul, spEv_toSP, p4Ev_mulSP, p4Ev_insSP, p4Ev_nil, add_zero]

lemma spEv_spScale (x : SNat) (S : SP) :
    spEv a b c d (spScale x S) = x.toReal * spEv a b c d S := by
  induction S with
  | nil => simp [spScale, mapSP, spEv]
  | cons t ts ih =>
    rw [spScale] at ih ⊢
    simp only [mapSP, spEv, ih, tEv, cEv_mul, cEv_real]
    ring

end

/-! ## Positive definite kernels -/

/-- `η - z₁ z₂`. -/
def cpS : SP := [(.p 1, 0, 0, 0, 1), (.m 1, 0, 1, 1, 0)]

/-- `(1 - z₁²)(1 - z₂²)`. -/
def rrS : SP := [(.p 1, 0, 0, 0, 0), (.m 1, 0, 2, 0, 0), (.m 1, 0, 0, 2, 0), (.p 1, 0, 2, 2, 0)]

/-- The azimuthal kernels `C_m(u,v) = Re (ζ_u^m conj(ζ_v)^m)` as polynomials in `z₁, z₂, η`. -/
def azim : Nat → SP
  | 0 => [(.p 1, 0, 0, 0, 0)]
  | 1 => cpS
  | 2 => spScale (.p 2) (spMul cpS cpS) ++ spScale (.m 1) rrS
  | 3 => spScale (.p 4) (spMul cpS (spMul cpS cpS)) ++ spScale (.m 3) (spMul cpS rrS)
  | 4 => spScale (.p 8) (spMul (spMul cpS cpS) (spMul cpS cpS)) ++
      (spScale (.m 8) (spMul (spMul cpS cpS) rrS) ++ spMul rrS rrS)
  | _ => []

/-- Real and imaginary parts of `(x + i y)^m`. -/
def harm : Nat → Bool → ℝ → ℝ → ℝ
  | 0, true, _, _ => 1
  | 0, false, _, _ => 0
  | m + 1, true, x, y => harm m true x y * x - harm m false x y * y
  | m + 1, false, x, y => harm m true x y * y + harm m false x y * x

lemma azim_eval {m : Nat} (hm : m ≤ 4) (t : ℝ) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₁ : x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 1) (h₂ : x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 1) :
    spEv t z₁ z₂ (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) (azim m) =
      harm m true x₁ y₁ * harm m true x₂ y₂ + harm m false x₁ y₁ * harm m false x₂ y₂ := by
  have hcp : spEv t z₁ z₂ (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) cpS = x₁ * x₂ + y₁ * y₂ := by
    simp [cpS, spEv, tEv, cEv, SNat.toReal]
  have hrr : spEv t z₁ z₂ (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) rrS =
      (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
    have e1 : x₁ ^ 2 + y₁ ^ 2 = 1 - z₁ ^ 2 := by linarith
    have e2 : x₂ ^ 2 + y₂ ^ 2 = 1 - z₂ ^ 2 := by linarith
    rw [e1, e2]
    simp [rrS, spEv, tEv, cEv, SNat.toReal]
    ring
  match m, hm with
  | 0, _ => simp [azim, harm, spEv, tEv, cEv, SNat.toReal]
  | 1, _ => simp only [azim, harm, hcp]; ring
  | 2, _ =>
    simp only [azim, harm, spEv_append, spEv_spScale, spEv_spMul, hcp, hrr, SNat.toReal]
    push_cast; ring
  | 3, _ =>
    simp only [azim, harm, spEv_append, spEv_spScale, spEv_spMul, hcp, hrr, SNat.toReal]
    push_cast; ring
  | 4, _ =>
    simp only [azim, harm, spEv_append, spEv_spScale, spEv_spMul, hcp, hrr, SNat.toReal]
    push_cast; ring

/-- Keep the variables `(t, z)` as `(a, b)`. -/
def leftT (t : Term) : Term := (t.1, t.2.1, t.2.2.1, 0, 0)

/-- Move the variables `(t, z)` to `(a, c)`. -/
def rightT (t : Term) : Term := (t.1, t.2.1, 0, t.2.2.1, 0)

def mapB (f : Term → Term) : List SP → List SP
  | [] => []
  | S :: Ss => mapSP f S :: mapB f Ss

lemma mapB_length (f : Term → Term) (B : List SP) : (mapB f B).length = B.length := by
  induction B with
  | nil => rfl
  | cons S Ss ih => simp [mapB, ih]

lemma mapB_getD (f : Term → Term) (B : List SP) (i : Nat) :
    (mapB f B).getD i [] = mapSP f (B.getD i []) := by
  induction B generalizing i with
  | nil => simp [mapB, mapSP]
  | cons S Ss ih =>
    cases i with
    | zero => simp [mapB]
    | succ i => simpa [mapB] using ih i

/-- Value of a two-variable basis polynomial `φ(t, z)`. -/
noncomputable def phiVal (B : List SP) (i : Nat) (t z : ℝ) : ℝ :=
  spEv t z 1 1 (mapSP leftT (B.getD i []))

lemma bVal_left (B : List SP) (i : Nat) (t z₁ z₂ η : ℝ) :
    bVal (mapB leftT B) t z₁ z₂ η i = phiVal B i t z₁ := by
  rw [bVal, mapB_getD, phiVal]
  generalize B.getD i [] = S
  induction S with
  | nil => rfl
  | cons s ss ih => simp only [mapSP, spEv, ih]; simp [tEv, leftT]

lemma bVal_right (B : List SP) (i : Nat) (t z₁ z₂ η : ℝ) :
    bVal (mapB rightT B) t z₁ z₂ η i = phiVal B i t z₂ := by
  rw [bVal, mapB_getD, phiVal]
  generalize B.getD i [] = S
  induction S with
  | nil => rfl
  | cons s ss ih => simp only [mapSP, spEv, ih]; simp [tEv, leftT, rightT]

/-- Multiplier of a kernel block with selector `g = 2 m + ε`: `t^ε C_m`. -/
def kerMul (g : Nat) : SP := spMul [(.p 1, g % 2, 0, 0, 0)] (azim (g / 2))

/-- Sum of kernel blocks, as a polynomial in `(t, z₁, z₂, η)`. -/
def kerSum : List Blk → P4
  | [] => []
  | b :: bs => p4Add (mulTerm (.p b.s, 0, 0, 0, 0) (mulSP (kerMul b.g)
      (quadForm (mapB rightT b.B) b.W (mapB leftT b.B)))) (kerSum bs)

/-- Selectors stay within the supported azimuthal orders. -/
def kerSelOK : List Blk → Bool
  | [] => true
  | b :: bs => if Nat.ble b.g 9 then kerSelOK bs else false

/-- Kernel blocks are positive definite functions of the axis. -/
theorem kerSum_psd {ι : Type*} {bs : List Blk} (h : blksOK bs = true) (hs : kerSelOK bs = true)
    {t : ℝ} (ht : 0 ≤ t) (A : Finset ι) (r x y z : ι → ℝ)
    (hu : ∀ p ∈ A, x p ^ 2 + y p ^ 2 + z p ^ 2 = 1) :
    0 ≤ ∑ p ∈ A, ∑ q ∈ A, r p * r q *
      p4Ev t (z p) (z q) (x p * x q + y p * y q + z p * z q) (kerSum bs) := by
  induction bs with
  | nil => simp [kerSum, p4Ev_nil]
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := blksOK_cons h
    simp only [kerSelOK, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq,
      Nat.ble_eq] at hs
    have ih' := ih h2 hs.2
    let n := b.B.length
    let m := b.g / 2
    have hm : m ≤ 4 := by simp only [m]; omega
    -- one azimuthal component
    let Y : Bool → Fin n → ℝ := fun σ i =>
      ∑ p ∈ A, r p * harm m σ (x p) (y p) * phiVal b.B i.val t (z p)
    have hY : ∀ σ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, matEntry b.W i.val j.val * Y σ i * Y σ j :=
      fun σ => b.ok_psd h1 (Y σ)
    have hexp : ∀ σ, ∑ i : Fin n, ∑ j : Fin n, matEntry b.W i.val j.val * Y σ i * Y σ j =
        ∑ p ∈ A, ∑ q ∈ A, r p * r q * (harm m σ (x p) (y p) * harm m σ (x q) (y q)) *
          ∑ i : Fin n, ∑ j : Fin n, matEntry b.W i.val j.val * phiVal b.B i.val t (z p) *
            phiVal b.B j.val t (z q) := by
      intro σ
      simp only [Y, Finset.mul_sum, Finset.sum_mul]
      calc _ = ∑ i : Fin n, ∑ q ∈ A, ∑ p ∈ A, ∑ j : Fin n, _ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ q ∈ A, ∑ p ∈ A, ∑ i : Fin n, ∑ j : Fin n, _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
    have hblock : ∀ p ∈ A, ∀ q ∈ A,
        p4Ev t (z p) (z q) (x p * x q + y p * y q + z p * z q) (kerSum (b :: bs)) =
        (b.s : ℝ) * t ^ (b.g % 2) *
          ((harm m true (x p) (y p) * harm m true (x q) (y q) +
            harm m false (x p) (y p) * harm m false (x q) (y q)) *
          ∑ i : Fin n, ∑ j : Fin n, matEntry b.W i.val j.val * phiVal b.B i.val t (z p) *
            phiVal b.B j.val t (z q)) +
        p4Ev t (z p) (z q) (x p * x q + y p * y q + z p * z q) (kerSum bs) := by
      intro p hp q hq
      rw [kerSum, p4Ev_add, p4Ev_mulTerm, p4Ev_mulSP, tEv_const, cEv_real,
        p4Ev_quadForm _ n (mapB_length _ _) _ _ _ _ b.W _ n (mapB_length _ _), kerMul, spEv_spMul,
        azim_eval hm t (hu p hp) (hu q hq)]
      simp only [bVal_left, bVal_right]
      simp [spEv, tEv, cEv, SNat.toReal]
      ring
    have hpos : 0 ≤ (b.s : ℝ) * t ^ (b.g % 2) := by positivity
    have hsum := add_nonneg (mul_nonneg hpos (add_nonneg (hY true) (hY false))) ih'
    rw [hexp, hexp] at hsum
    refine hsum.trans_eq ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hblock p hp q hq]
    ring

/-! ## Chart multipliers -/

/-- `v (1 - η²) - (p₁² + p₂² - 2 η p₁ p₂)`. -/
def gG1 : SP := [(.p 1, 1, 0, 0, 0), (.m 1, 1, 0, 0, 2), (.m 1, 0, 2, 0, 0), (.m 1, 0, 0, 2, 0),
  (.p 2, 0, 1, 1, 1)]

/-- `1 - η²`. -/
def gE : SP := [(.p 1, 0, 0, 0, 0), (.m 1, 0, 0, 0, 2)]

/-- Gram determinant `(1 + v)(1 - η²) - (p₁² + p₂² - 2 η p₁ p₂)`. -/
def gGram : SP := gG1 ++ gE

/-- `1 + v - p₁²` and `1 + v - p₂²`. -/
def gS1 : SP := [(.p 1, 0, 0, 0, 0), (.p 1, 1, 0, 0, 0), (.m 1, 0, 2, 0, 0)]
def gS2 : SP := [(.p 1, 0, 0, 0, 0), (.p 1, 1, 0, 0, 0), (.m 1, 0, 0, 2, 0)]

def gOne : SP := [(.p 1, 0, 0, 0, 0)]

/-- Multipliers for Chart 1. -/
def mul1 : Nat → SP
  | 0 => gOne
  | 1 => gG1
  | 2 => [(.p 1, 1, 0, 0, 0)]
  | 3 => gE
  | 4 => [(.p 1, 1, 0, 0, 0), (.m 1, 0, 2, 0, 0)]
  | _ => []

/-- `hd² (v + h² - 2 h p₁ - (h η - p₂)²)` with `h = hn / hd`. -/
def g2A (hn hd : Nat) : SP := [(.p (hd * hd), 1, 0, 0, 0), (.p (hn * hn), 0, 0, 0, 0),
  (.m (2 * hn * hd), 0, 1, 0, 0), (.m (hn * hn), 0, 0, 0, 2), (.p (2 * hn * hd), 0, 0, 1, 1),
  (.m (hd * hd), 0, 0, 2, 0)]

/-- `hd (p₁ - η p₂ - h (1 - η²))`. -/
def g2B (hn hd : Nat) : SP := [(.p hd, 0, 1, 0, 0), (.m hd, 0, 0, 1, 1), (.m hn, 0, 0, 0, 0),
  (.p hn, 0, 0, 0, 2)]

/-- Multipliers for Chart 2. -/
def mul2 (hn hd : Nat) : Nat → SP
  | 0 => gOne
  | 1 => g2A hn hd
  | 2 => g2B hn hd
  | 3 => gGram
  | 4 => gE
  | 5 => spMul (g2A hn hd) (g2B hn hd)
  | 6 => gS1
  | 7 => gS2
  | _ => []

/-- `hd² (v - 2 h (p₁ + p₂) + 2 h² (1 + η))`. -/
def g3A (hn hd : Nat) : SP := [(.p (hd * hd), 1, 0, 0, 0), (.p (2 * hn * hn), 0, 0, 0, 0),
  (.m (2 * hn * hd), 0, 1, 0, 0), (.m (2 * hn * hd), 0, 0, 1, 0), (.p (2 * hn * hn), 0, 0, 0, 1)]

/-- `hd (p₁ - h (1 + η))` and `hd (p₂ - h (1 + η))`. -/
def g3B (hn hd : Nat) : SP := [(.p hd, 0, 1, 0, 0), (.m hn, 0, 0, 0, 0), (.m hn, 0, 0, 0, 1)]
def g3C (hn hd : Nat) : SP := [(.p hd, 0, 0, 1, 0), (.m hn, 0, 0, 0, 0), (.m hn, 0, 0, 0, 1)]

/-- Multipliers for Chart 3. -/
def mul3 (hn hd : Nat) : Nat → SP
  | 0 => gOne
  | 1 => g3A hn hd
  | 2 => spMul (g3B hn hd) (g3C hn hd)
  | 3 => gGram
  | 4 => gE
  | 5 => g3B hn hd
  | 6 => gS1
  | _ => []

section Mult

variable {v p₁ p₂ η h : ℝ}

lemma gOne_eval : spEv v p₁ p₂ η gOne = 1 := by simp [gOne, spEv, tEv, cEv, SNat.toReal]

lemma gG1_eval : spEv v p₁ p₂ η gG1 =
    v * (1 - η ^ 2) - (p₁ ^ 2 + p₂ ^ 2 - 2 * η * p₁ * p₂) := by
  simp [gG1, spEv, tEv, cEv, SNat.toReal]; ring

lemma gE_eval : spEv v p₁ p₂ η gE = 1 - η ^ 2 := by
  simp [gE, spEv, tEv, cEv, SNat.toReal]; ring

lemma gGram_eval : spEv v p₁ p₂ η gGram =
    (1 + v) * (1 - η ^ 2) - (p₁ ^ 2 + p₂ ^ 2 - 2 * η * p₁ * p₂) := by
  rw [gGram, spEv_append, gG1_eval, gE_eval]; ring

lemma gS1_eval : spEv v p₁ p₂ η gS1 = (1 + v) - p₁ ^ 2 := by
  simp [gS1, spEv, tEv, cEv, SNat.toReal]; ring

lemma gS2_eval : spEv v p₁ p₂ η gS2 = (1 + v) - p₂ ^ 2 := by
  simp [gS2, spEv, tEv, cEv, SNat.toReal]; ring

lemma mul1_nonneg (hc : Chart1 v p₁ p₂ η) (i : Nat) : 0 ≤ spEv v p₁ p₂ η (mul1 i) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := hc
  match i with
  | 0 => rw [mul1, gOne_eval]; exact zero_le_one
  | 1 => rw [mul1, gG1_eval]; exact h5
  | 2 => simpa [mul1, spEv, tEv, cEv, SNat.toReal] using h1
  | 3 => rw [mul1, gE_eval]; exact h2
  | 4 =>
    refine h3.trans_eq ?_
    simp [mul1, spEv, tEv, cEv, SNat.toReal]; ring
  | _ + 5 => exact le_rfl

variable {hn hd : Nat}

lemma g2A_eval (hd0 : (hd : ℝ) ≠ 0) (hh : h = hn / hd) : spEv v p₁ p₂ η (g2A hn hd) =
    (hd : ℝ) ^ 2 * (v - 2 * h * p₁ + h ^ 2 - (h * η - p₂) ^ 2) := by
  have e : (hn : ℝ) = h * hd := by rw [hh]; field_simp
  simp only [g2A, spEv, tEv, cEv_real, SNat.toReal]
  push_cast
  rw [e]
  ring

lemma g2B_eval (hd0 : (hd : ℝ) ≠ 0) (hh : h = hn / hd) : spEv v p₁ p₂ η (g2B hn hd) =
    (hd : ℝ) * (p₁ - η * p₂ - h * (1 - η ^ 2)) := by
  have e : (hn : ℝ) = h * hd := by rw [hh]; field_simp
  simp only [g2B, spEv, tEv, cEv_real, SNat.toReal]
  rw [e]
  ring

lemma mul2_nonneg (hd0 : (hd : ℝ) ≠ 0) (hh : h = hn / hd) (hc : Chart2 h v p₁ p₂ η) (i : Nat) :
    0 ≤ spEv v p₁ p₂ η (mul2 hn hd i) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hc
  have hA : 0 ≤ spEv v p₁ p₂ η (g2A hn hd) := by rw [g2A_eval hd0 hh]; positivity
  have hB : 0 ≤ spEv v p₁ p₂ η (g2B hn hd) := by rw [g2B_eval hd0 hh]; positivity
  match i with
  | 0 => rw [mul2, gOne_eval]; exact zero_le_one
  | 1 => exact hA
  | 2 => exact hB
  | 3 => rw [mul2, gGram_eval]; exact h4
  | 4 => rw [mul2, gE_eval]; exact h1
  | 5 => rw [mul2, spEv_spMul]; exact mul_nonneg hA hB
  | 6 => rw [mul2, gS1_eval]; exact h2
  | 7 => rw [mul2, gS2_eval]; exact h3
  | _ + 8 => exact le_rfl

lemma mul3_nonneg (hd0 : (hd : ℝ) ≠ 0) (hh : h = hn / hd) (hc : Chart3 h v p₁ p₂ η) (i : Nat) :
    0 ≤ spEv v p₁ p₂ η (mul3 hn hd i) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := hc
  have e : (hn : ℝ) = h * hd := by rw [hh]; field_simp
  have hA : spEv v p₁ p₂ η (g3A hn hd) =
      (hd : ℝ) ^ 2 * (v - 2 * h * (p₁ + p₂) + 2 * h ^ 2 * (1 + η)) := by
    simp only [g3A, spEv, tEv, cEv_real, SNat.toReal]
    push_cast; rw [e]; ring
  have hB : spEv v p₁ p₂ η (g3B hn hd) = (hd : ℝ) * (p₁ - h * (1 + η)) := by
    simp only [g3B, spEv, tEv, cEv_real, SNat.toReal]
    rw [e]; ring
  have hC : spEv v p₁ p₂ η (g3C hn hd) = (hd : ℝ) * (p₂ - h * (1 + η)) := by
    simp only [g3C, spEv, tEv, cEv_real, SNat.toReal]
    rw [e]; ring
  match i with
  | 0 => rw [mul3, gOne_eval]; exact zero_le_one
  | 1 => rw [mul3, hA]; positivity
  | 2 => rw [mul3, spEv_spMul, hB, hC]; positivity
  | 3 => rw [mul3, gGram_eval]; exact h4
  | 4 => rw [mul3, gE_eval]; exact h1
  | 5 => rw [mul3, hB]; positivity
  | 6 => rw [mul3, gS1_eval]; exact h2
  | _ + 7 => exact le_rfl

end Mult

/-! ## Symmetries -/

/-- `p₁ ↔ p₂`. -/
def swT (t : Term) : Term := (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2)

/-- `(p₁, p₂) ↦ (-p₁, -p₂)`. -/
def fxT (t : Term) : Term :=
  (if (t.2.2.1 + t.2.2.2.1) % 2 = 0 then t.1 else sNatNeg t.1, t.2)

/-- `(p₁, η) ↦ (-p₁, -η)`. -/
def fuT (t : Term) : Term :=
  (if (t.2.2.1 + t.2.2.2.2) % 2 = 0 then t.1 else sNatNeg t.1, t.2)

lemma neg_one_pow_sign (n : ℕ) (x : SNat) :
    (if n % 2 = 0 then x else sNatNeg x).toReal = (-1 : ℝ) ^ n * x.toReal := by
  split_ifs with h
  · rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul]
  · rw [(Nat.odd_iff.mpr (by omega) : Odd n).neg_one_pow, sNatNeg_toReal]; ring

section Symm

variable (a b c d : ℝ)

lemma tEv_swT (t : Term) : tEv a b c d (swT t) = tEv a c b d t := by
  simp only [tEv, swT]; ring

lemma tEv_fxT (t : Term) : tEv a b c d (fxT t) = tEv a (-b) (-c) d t := by
  simp only [tEv, fxT, cEv_real, neg_one_pow_sign, pow_add]
  rw [neg_pow b, neg_pow c]; ring

lemma tEv_fuT (t : Term) : tEv a b c d (fuT t) = tEv a (-b) c (-d) t := by
  simp only [tEv, fuT, cEv_real, neg_one_pow_sign, pow_add]
  rw [neg_pow b, neg_pow d]; ring

end Symm

/-- Both `(p₁, η)` and `(p₂, η)` occur with even total degree. -/
def parityOK (t : Term) : Bool :=
  Nat.beq ((t.2.2.1 + t.2.2.2.2) % 2) 0 && Nat.beq ((t.2.2.2.1 + t.2.2.2.2) % 2) 0

/-- `Q` is even in each axis and symmetric under exchange. -/
def symmOK (Q : P4) : Bool :=
  allSP parityOK (toSP Q) && p4Eq (insSP (mapSP swT (toSP Q)) []) Q

lemma allSP_cons {p : Term → Bool} {t : Term} {ts : SP} (h : allSP p (t :: ts) = true) :
    p t = true ∧ allSP p ts = true := by
  simpa only [allSP, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] using h

lemma parity_flips {S : SP} (h : allSP parityOK S = true) (s p₁ p₂ η : ℝ) :
    spEv s (-p₁) p₂ (-η) S = spEv s p₁ p₂ η S ∧ spEv s p₁ (-p₂) (-η) S = spEv s p₁ p₂ η S := by
  induction S with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := allSP_cons h
    obtain ⟨i1, i2⟩ := ih h2
    simp only [parityOK, Bool.and_eq_true, Nat.beq_eq] at h1
    have e1 := (Nat.even_iff.mpr h1.1).neg_one_pow (α := ℝ)
    have e2 := (Nat.even_iff.mpr h1.2).neg_one_pow (α := ℝ)
    rw [pow_add] at e1 e2
    constructor
    · rw [spEv, spEv, i1]
      simp only [tEv]
      rw [neg_pow p₁, neg_pow η]
      linear_combination (cEv t.1 * s ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2.1 *
        η ^ t.2.2.2.2) * e1
    · rw [spEv, spEv, i2]
      simp only [tEv]
      rw [neg_pow p₂, neg_pow η]
      linear_combination (cEv t.1 * s ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2.1 *
        η ^ t.2.2.2.2) * e2

/-- Invariance of the kernel under the eight symmetries of `SymmRel`. -/
lemma symm_invariant {Q : P4} (hQ : symmOK Q = true) (s : ℝ) (x : E) {u v u' v' : E}
    (h : SymmRel u v u' v') :
    p4Ev s ⟪x, u'⟫ ⟪x, v'⟫ ⟪u', v'⟫ Q = p4Ev s ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ Q := by
  simp only [symmOK, Bool.and_eq_true] at hQ
  have fl := parity_flips hQ.1 s
  simp only [spEv_toSP] at fl
  have sw : ∀ p₁ p₂ η, p4Ev s p₂ p₁ η Q = p4Ev s p₁ p₂ η Q := by
    intro p₁ p₂ η
    have h1 := p4Ev_eq s p₁ p₂ η _ _ hQ.2
    rwa [p4Ev_insSP, p4Ev_nil, add_zero, spEv_mapSP s p₁ p₂ η (tEv_swT s p₁ p₂ η),
      spEv_toSP] at h1
  have f1 : ∀ p₁ p₂ η, p4Ev s (-p₁) p₂ (-η) Q = p4Ev s p₁ p₂ η Q := fun a b c => (fl a b c).1
  have f2 : ∀ p₁ p₂ η, p4Ev s p₁ (-p₂) (-η) Q = p4Ev s p₁ p₂ η Q := fun a b c => (fl a b c).2
  have f3 : ∀ p₁ p₂ η, p4Ev s (-p₁) (-p₂) η Q = p4Ev s p₁ p₂ η Q := fun a b c => by
    have h1 := f1 a (-b) (-c)
    rw [neg_neg] at h1
    rw [h1, f2]
  rcases h with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;> rw [h1, h2] <;>
    (try simp only [inner_neg_left, inner_neg_right, neg_neg, f1, f2, f3]) <;>
    rw [real_inner_comm u v, sw]

/-! ## Polar form of the Fourier transform -/

/-- Substitute `s = t`, `pᵢ = √t zᵢ`; valid when the degree in `(p₁, p₂)` is even. -/
def polarT (t : Term) : Term :=
  (t.1, t.2.1 + (t.2.2.1 + t.2.2.2.1) / 2, t.2.2.1, t.2.2.2.1, t.2.2.2.2)

def evenOK (t : Term) : Bool := Nat.beq ((t.2.2.1 + t.2.2.2.1) % 2) 0

lemma polar_eval {S : SP} (h : allSP evenOK S = true) (ρ z₁ z₂ η : ℝ) :
    spEv (ρ ^ 2) z₁ z₂ η (mapSP polarT S) = spEv (ρ ^ 2) (ρ * z₁) (ρ * z₂) η S := by
  induction S with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := allSP_cons h
    simp only [evenOK, Nat.beq_eq] at h1
    rw [mapSP, spEv, spEv, ih h2]
    congr 1
    simp only [tEv, polarT]
    have e : (ρ ^ 2) ^ ((t.2.2.1 + t.2.2.2.1) / 2) = ρ ^ t.2.2.1 * ρ ^ t.2.2.2.1 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [pow_add, e, mul_pow, mul_pow]
    ring

/-- Restriction to `s = p₁ = p₂ = 0`. -/
def atZero : P4 → P4
  | ((r :: _) :: _) :: _ => [[[r]]]
  | _ => []

lemma atZero_eval (P : P4) (a b c d : ℝ) : p4Ev a b c d (atZero P) = p4Ev 0 0 0 d P := by
  match P with
  | [] => rfl
  | [] :: _ => simp [atZero, p4Ev, evL]
  | ([] :: _) :: _ => simp [atZero, p4Ev, evL]
  | ((_ :: _) :: _) :: _ => simp [atZero, p4Ev, evL]

/-- Value of a univariate coefficient list at `1`. -/
def sumRow : P1 → SNat
  | [] => .p 0
  | x :: xs => sNatAdd x (sumRow xs)

lemma sumRow_eval (r : P1) : (sumRow r).toReal = evL (cEv : SNat → ℝ) 1 r := by
  induction r with
  | nil => simp [sumRow, evL, SNat.toReal]
  | cons x xs ih => rw [sumRow, sNatAdd_toReal, ih, evL, one_mul, cEv_real]

/-- Value at `s = p₁ = p₂ = 0`, `η = 1`. -/
def originVal : P4 → SNat
  | ((r :: _) :: _) :: _ => sumRow r
  | _ => .p 0

lemma originVal_eval (P : P4) : p4Ev 0 0 0 (1 : ℝ) P = (originVal P).toReal := by
  match P with
  | [] => simp [originVal, p4Ev_nil, SNat.toReal]
  | [] :: _ => simp [originVal, p4Ev, evL, SNat.toReal]
  | ([] :: _) :: _ => simp [originVal, p4Ev, evL, SNat.toReal]
  | ((r :: _) :: _) :: _ => simp [originVal, p4Ev, evL, sumRow_eval]

/-! ## Certificates -/

/-- Exact certificate for the bound `deltaCong (αn / αd) ≤ U / 10⁹`. The kernel is
`(Q / Dc) exp(-(rn/rd)² ‖x‖²)`. -/
structure Cert where
  /-- Numerator and denominator of `α`. -/
  αn : Nat
  αd : Nat
  /-- Numerator and denominator of `√a`. -/
  rn : Nat
  rd : Nat
  /-- Common denominator of the kernel coefficients. -/
  Dc : Nat
  /-- Bound on half the spatial degree of `Q`. -/
  M : Nat
  /-- Value of `Q` at the origin with equal axes. -/
  p0 : Nat
  /-- Integer kernel polynomial. -/
  Q : P4
  /-- Fourier blocks and their common multiplier. -/
  mF : Nat
  F : List Blk
  /-- Frequency-zero blocks and their common multiplier. -/
  mD : Nat
  D : List Blk
  /-- Chart blocks and their common multipliers. -/
  m1 : Nat
  C1 : List Blk
  m2 : Nat
  C2 : List Blk
  m3 : Nat
  C3 : List Blk

namespace Cert

variable (C : Cert)

/-- Integer Fourier transform, over the denominator `Dc (4 rn²)^M`. -/
def hat : P4 := kernelHat (C.rn * C.rn) (C.rd * C.rd) C.M C.Q

/-- Positivity of parameters, degrees, symmetry and origin value. -/
def okP : Bool :=
  (Nat.blt 0 C.αd && Nat.blt 0 C.rn && Nat.blt 0 C.rd && Nat.blt 0 C.Dc && Nat.blt 0 C.mF &&
    Nat.blt 0 C.mD && Nat.blt 0 C.m1 && Nat.blt 0 C.m2 && Nat.blt 0 C.m3) &&
  (allSP (termDegOK C.M) (toSP C.Q) && symmOK C.Q && sNatEqVal (originVal C.Q) (.p C.p0))

/-- Fourier identity. -/
def okF : Bool :=
  kerSelOK C.F && allSP evenOK (toSP C.hat) &&
    p4Eq (insSP (mapSP polarT (toSP (mulTerm (.p C.mF, 0, 0, 0, 0) C.hat))) []) (kerSum C.F) &&
    allSP evenOK (toSP (mulTerm (.p C.mF, 0, 0, 0, 0) C.hat))

/-- Frequency-zero identity. -/
def okD : Bool :=
  kerSelOK C.D && p4Eq (mulTerm (.p C.mD, 0, 0, 0, 0)
    (p4Ins (.m (C.Dc * (4 * (C.rn * C.rn)) ^ C.M), 0, 0, 0, 0) (atZero C.hat))) (kerSum C.D)

/-- Chart identities (with `h = αn / (2 αd)`). -/
def ok1 : Bool :=
  p4Eq (mulTerm (.m C.m1, 0, 0, 0, 0) (substSucc C.Q))
    (symStep swT (symStep fxT (symStep fuT (blkSum mul1 C.C1))))

def ok2 : Bool :=
  p4Eq (mulTerm (.m C.m2, 0, 0, 0, 0) (substSucc C.Q)) (blkSum (mul2 C.αn (2 * C.αd)) C.C2)

def ok3 : Bool :=
  p4Eq (mulTerm (.m C.m3, 0, 0, 0, 0) (substSucc C.Q))
    (symStep swT (blkSum (mul3 C.αn (2 * C.αd)) C.C3))

/-- Final numerical inequality. -/
def okU (U : Nat) : Bool :=
  let N := (3 * C.αn + 2 * C.αd) * C.rn ^ 3 * C.p0
  let D := 12 * C.αd * C.rd ^ 3 * C.Dc
  Nat.ble (N * N * 1000000000000000000 * 100000000000000000000)
    (U * U * D * D * 314159265358979323846)

end Cert

section Final

variable {C : Cert}

lemma Cert.okP_spec (h : C.okP = true) :
    (0 < C.αd ∧ 0 < C.rn ∧ 0 < C.rd ∧ 0 < C.Dc ∧ 0 < C.mF ∧ 0 < C.mD ∧ 0 < C.m1 ∧ 0 < C.m2 ∧
      0 < C.m3) ∧ allSP (termDegOK C.M) (toSP C.Q) = true ∧ symmOK C.Q = true ∧
      sNatEqVal (originVal C.Q) (.p C.p0) = true := by
  simp only [Cert.okP, Bool.and_eq_true, Nat.blt_eq] at h
  tauto

lemma chart1_symm {v p₁ p₂ η : ℝ} (h : Chart1 v p₁ p₂ η) :
    Chart1 v p₂ p₁ η ∧ Chart1 v (-p₁) (-p₂) η ∧ Chart1 v (-p₁) p₂ (-η) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨h1, h2, h4, h3, by linarith⟩, ⟨h1, h2, by linarith, by linarith, by linarith⟩,
    ⟨h1, by linarith, by linarith, h4, by linarith⟩⟩

lemma chart3_symm {h v p₁ p₂ η : ℝ} (hc : Chart3 h v p₁ p₂ η) : Chart3 h v p₂ p₁ η := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := hc
  exact ⟨⟨h1, h3, h2, by linarith⟩, by linarith, h7, h6⟩

/-- `Q ≤ 0` whenever `m · (-Q)` is identically a nonnegative quantity. -/
lemma nonpos_of_chart {m : Nat} (hm : 0 < m) {Q P : P4} {v p₁ p₂ η : ℝ}
    (h : p4Eq (mulTerm (.m m, 0, 0, 0, 0) (substSucc Q)) P = true)
    (hP : 0 ≤ p4Ev v p₁ p₂ η P) : p4Ev (1 + v) p₁ p₂ η Q ≤ 0 := by
  have h1 := p4Ev_eq v p₁ p₂ η _ _ h
  rw [p4Ev_mulTerm, tEv_const, p4Ev_substSucc, cEv_real, SNat.toReal_m] at h1
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos hm' hcon]

/-- Exterior nonpositivity from the three chart identities. -/
theorem Cert.exterior (hP : C.okP = true) (b1 : blksOK C.C1 = true) (b2 : blksOK C.C2 = true)
    (b3 : blksOK C.C3 = true) (h1 : C.ok1 = true) (h2 : C.ok2 = true) (h3 : C.ok3 = true)
    (x : E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hext : ∀ t₁ ∈ Set.Icc (-((C.αn : ℝ) / C.αd / 2)) ((C.αn : ℝ) / C.αd / 2),
      ∀ t₂ ∈ Set.Icc (-((C.αn : ℝ) / C.αd / 2)) ((C.αn : ℝ) / C.αd / 2),
        1 ≤ ‖x + t₂ • v - t₁ • u‖ ^ 2) :
    p4Ev (‖x‖ ^ 2) ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ C.Q ≤ 0 := by
  obtain ⟨⟨hαd, -, -, -, -, -, m1, m2, m3⟩, -, hsym, -⟩ := Cert.okP_spec hP
  have hαd' : (0 : ℝ) < C.αd := Nat.cast_pos.mpr hαd
  have hd0 : ((2 * C.αd : ℕ) : ℝ) ≠ 0 := by positivity
  have hh : (C.αn : ℝ) / C.αd / 2 = (C.αn : ℝ) / ((2 * C.αd : ℕ) : ℝ) := by
    push_cast; field_simp
  obtain ⟨u', v', -, -, hrel, hcase⟩ := three_chart_covering (by positivity) x hu hv hext
  rw [← symm_invariant hsym _ x hrel, show ‖x‖ ^ 2 = 1 + (‖x‖ ^ 2 - 1) by ring]
  generalize ‖x‖ ^ 2 - 1 = w at *
  generalize ⟪x, u'⟫ = p₁ at *
  generalize ⟪x, v'⟫ = p₂ at *
  generalize ⟪u', v'⟫ = η at *
  rcases hcase with hc | hc | hc
  · refine nonpos_of_chart m1 h1 ?_
    have key : ∀ q₁ q₂ θ, Chart1 w q₁ q₂ θ → 0 ≤ p4Ev w q₁ q₂ θ (blkSum mul1 C.C1) :=
      fun q₁ q₂ θ h => blkSum_nonneg b1 (mul1_nonneg h)
    have k1 : ∀ q₁ q₂ θ, Chart1 w q₁ q₂ θ →
        0 ≤ p4Ev w q₁ q₂ θ (symStep fuT (blkSum mul1 C.C1)) := fun q₁ q₂ θ h => by
      rw [p4Ev_symStep w q₁ q₂ θ (tEv_fuT w q₁ q₂ θ)]
      exact add_nonneg (key _ _ _ h) (key _ _ _ (chart1_symm h).2.2)
    have k2 : ∀ q₁ q₂ θ, Chart1 w q₁ q₂ θ →
        0 ≤ p4Ev w q₁ q₂ θ (symStep fxT (symStep fuT (blkSum mul1 C.C1))) := fun q₁ q₂ θ h => by
      rw [p4Ev_symStep w q₁ q₂ θ (tEv_fxT w q₁ q₂ θ)]
      exact add_nonneg (k1 _ _ _ h) (k1 _ _ _ (chart1_symm h).2.1)
    rw [p4Ev_symStep w p₁ p₂ η (tEv_swT w p₁ p₂ η)]
    exact add_nonneg (k2 _ _ _ hc) (k2 _ _ _ (chart1_symm hc).1)
  · exact nonpos_of_chart m2 h2 (blkSum_nonneg b2 (mul2_nonneg hd0 hh hc))
  · refine nonpos_of_chart m3 h3 ?_
    rw [p4Ev_symStep w p₁ p₂ η (tEv_swT w p₁ p₂ η)]
    exact add_nonneg (blkSum_nonneg b3 (mul3_nonneg hd0 hh hc))
      (blkSum_nonneg b3 (mul3_nonneg hd0 hh (chart3_symm hc)))

lemma inner_coords (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- Positive semidefiniteness of the certified Fourier transform. -/
theorem Cert.fourier_psd (hP : C.okP = true) (bF : blksOK C.F = true) (hF : C.okF = true)
    (w : Fin 3 → ℝ) (A : Finset (E × E)) (r : E × E → ℝ) (hA : ∀ p ∈ A, ‖p.2‖ = 1) :
    0 ≤ ∑ p ∈ A, ∑ q ∈ A, r p * r q * kernelVal C.hat p.2 q.2 ⟪p.2, q.2⟫ w := by
  obtain ⟨⟨-, -, -, -, mF, -⟩, -⟩ := Cert.okP_spec hP
  have hmF : (0 : ℝ) < C.mF := Nat.cast_pos.mpr mF
  simp only [Cert.okF, Bool.and_eq_true] at hF
  obtain ⟨⟨⟨hsel, -⟩, heq⟩, heven⟩ := hF
  let W : E := WithLp.toLp 2 w
  -- a rotation taking the third axis to the direction of `w`
  obtain ⟨T, hT⟩ : ∃ T : E ≃ₗᵢ[ℝ] E, W = ‖W‖ • T e3 := by
    by_cases h0 : W = 0
    · exact ⟨LinearIsometryEquiv.refl ℝ E, by rw [h0, norm_zero, zero_smul]⟩
    · have hn : ‖W‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      obtain ⟨T, hT⟩ := exists_isometry_e3 (u := ‖W‖⁻¹ • W) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      exact ⟨T, by rw [hT, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
  have hWn : ‖W‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := norm_sq_coords W
  have hWu : ∀ u : E, u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = ‖W‖ * (T.symm u) 2 := by
    intro u
    have h1 : ⟪u, W⟫ = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := inner_coords u W
    rw [← h1]
    conv_lhs => rw [hT]
    rw [real_inner_smul_right, ← T.symm.inner_map_map u (T e3), T.symm_apply_apply, inner_coords]
    simp [e3]
  have hη : ∀ u v : E, ⟪u, v⟫ = (T.symm u) 0 * (T.symm v) 0 + (T.symm u) 1 * (T.symm v) 1 +
      (T.symm u) 2 * (T.symm v) 2 := fun u v => by
    rw [← inner_coords, T.symm.inner_map_map]
  have hval : ∀ u v : E, (C.mF : ℝ) * kernelVal C.hat u v ⟪u, v⟫ w =
      p4Ev (‖W‖ ^ 2) ((T.symm u) 2) ((T.symm v) 2)
        ((T.symm u) 0 * (T.symm v) 0 + (T.symm u) 1 * (T.symm v) 1 +
          (T.symm u) 2 * (T.symm v) 2) (kerSum C.F) := by
    intro u v
    rw [← p4Ev_eq _ _ _ _ _ _ heq, p4Ev_insSP, p4Ev_nil, add_zero, polar_eval heven, spEv_toSP,
      p4Ev_mulTerm, tEv_const, cEv_real, SNat.toReal_p, ← hη, kernelVal, hWu u, hWu v, hWn]
  have hpsd := kerSum_psd bF hsel (sq_nonneg ‖W‖) A r (fun p => (T.symm p.2) 0)
    (fun p => (T.symm p.2) 1) (fun p => (T.symm p.2) 2) (fun p hp => by
      rw [← norm_sq_coords, T.symm.norm_map, hA p hp, one_pow])
  simp only [← hval] at hpsd
  have hfac : ∑ p ∈ A, ∑ q ∈ A, r p * r q * ((C.mF : ℝ) *
      kernelVal C.hat p.2 q.2 ⟪p.2, q.2⟫ w) =
      (C.mF : ℝ) * ∑ p ∈ A, ∑ q ∈ A, r p * r q * kernelVal C.hat p.2 q.2 ⟪p.2, q.2⟫ w := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hfac] at hpsd
  exact nonneg_of_mul_nonneg_right hpsd hmF

/-- Dominance at frequency zero. -/
theorem Cert.dc_dominance (hP : C.okP = true) (bD : blksOK C.D = true) (hD : C.okD = true)
    (A : Finset (E × E)) (hA : ∀ p ∈ A, ‖p.2‖ = 1) :
    0 ≤ ∑ p ∈ A, ∑ q ∈ A, (kernelVal C.hat p.2 q.2 ⟪p.2, q.2⟫ 0 -
      (C.Dc : ℝ) * (4 * ((C.rn * C.rn : ℕ) : ℝ)) ^ C.M) := by
  obtain ⟨⟨-, -, -, -, -, mD, -⟩, -⟩ := Cert.okP_spec hP
  have hmD : (0 : ℝ) < C.mD := Nat.cast_pos.mpr mD
  simp only [Cert.okD, Bool.and_eq_true] at hD
  obtain ⟨hsel, heq⟩ := hD
  have hval : ∀ u v : E, (C.mD : ℝ) * (kernelVal C.hat u v ⟪u, v⟫ 0 -
      (C.Dc : ℝ) * (4 * ((C.rn * C.rn : ℕ) : ℝ)) ^ C.M) =
      p4Ev 0 (u 2) (v 2) (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) (kerSum C.D) := by
    intro u v
    rw [← p4Ev_eq _ _ _ _ _ _ heq, p4Ev_mulTerm, tEv_const, cEv_real, SNat.toReal_p, p4Ev_ins,
      tEv_const, cEv_real, SNat.toReal_m, atZero_eval, ← inner_coords, kernelVal]
    simp only [Pi.zero_apply, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    push_cast
    ring
  have hpsd := kerSum_psd bD hsel le_rfl A (fun _ => 1) (fun p => p.2 0)
    (fun p => p.2 1) (fun p => p.2 2) (fun p hp => by
      rw [← norm_sq_coords, hA p hp, one_pow])
  simp only [← hval, one_mul] at hpsd
  simp_rw [← Finset.mul_sum] at hpsd
  exact nonneg_of_mul_nonneg_right hpsd hmD

/-- Exact `Nat` bound bridge using Mathlib's `Real.pi_gt_d20`:
If `C_num / C_den` represents `(a * rb * (3 * α + 2) / 12) * (P(0,0) / Q(0,0))` and
`C_num^2 * 10^18 * 10^20 < U_num^2 * C_den^2 * 314159265358979323846`,
then `ENNReal.ofReal ((C_num / C_den) / √π) ≤ U_num / 10^9`. -/
theorem ofReal_div_sqrt_pi_le {C_num C_den U_num : Nat} (hCd : 0 < C_den)
    (hineq : C_num * C_num * 1000000000000000000 * 100000000000000000000 ≤
             U_num * U_num * C_den * C_den * 314159265358979323846) :
    ENNReal.ofReal (((C_num : ℝ) / (C_den : ℝ)) / Real.sqrt Real.pi) ≤ (U_num : ℝ≥0∞) / 1000000000 := by
  have hpi : (314159265358979323846 : ℝ) / 100000000000000000000 < Real.pi := by
    have := Real.pi_gt_d20
    linarith
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hCd_pos : (0 : ℝ) < (C_den : ℝ) := Nat.cast_pos.mpr hCd
  have hineqR : (C_num : ℝ) ^ 2 * (1000000000 : ℝ) ^ 2 * 100000000000000000000 ≤
      (U_num : ℝ) ^ 2 * (C_den : ℝ) ^ 2 * 314159265358979323846 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hineq
    push_cast at h
    nlinarith
  have hsq : ((C_num : ℝ) / (C_den : ℝ)) ^ 2 ≤ ((U_num : ℝ) / 1000000000) ^ 2 * Real.pi := by
    have h1 : ((C_num : ℝ) / (C_den : ℝ)) ^ 2 ≤
        ((U_num : ℝ) / 1000000000) ^ 2 * (314159265358979323846 / 100000000000000000000) := by
      rw [div_pow, div_pow, div_le_iff₀ (pow_pos hCd_pos 2)]
      have h10 : (0 : ℝ) < (1000000000 : ℝ) ^ 2 * 100000000000000000000 := by positivity
      calc (C_num : ℝ) ^ 2
          ≤ ((U_num : ℝ) ^ 2 * (C_den : ℝ) ^ 2 * 314159265358979323846) /
              ((1000000000 : ℝ) ^ 2 * 100000000000000000000) := by
                rw [le_div_iff₀ h10]; linarith [hineqR]
        _ = (U_num : ℝ) ^ 2 / 1000000000 ^ 2 * (314159265358979323846 / 100000000000000000000) * (C_den : ℝ) ^ 2 := by ring
    have hu_nn : 0 ≤ ((U_num : ℝ) / 1000000000) ^ 2 := by positivity
    nlinarith
  have hle : ((C_num : ℝ) / (C_den : ℝ)) / Real.sqrt Real.pi ≤ (U_num : ℝ) / 1000000000 := by
    rw [div_le_iff₀ hsqrt_pos]
    have hsq' : ((C_num : ℝ) / (C_den : ℝ)) ^ 2 ≤ ((U_num : ℝ) / 1000000000 * Real.sqrt Real.pi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]; exact hsq
    nlinarith [div_nonneg (Nat.cast_nonneg C_num) (le_of_lt hCd_pos),
      mul_nonneg (div_nonneg (Nat.cast_nonneg U_num) (by norm_num : (0 : ℝ) ≤ 1000000000)) (le_of_lt hsqrt_pos)]
  calc ENNReal.ofReal (((C_num : ℝ) / (C_den : ℝ)) / Real.sqrt Real.pi)
      ≤ ENNReal.ofReal ((U_num : ℝ) / 1000000000) := ENNReal.ofReal_le_ofReal hle
    _ = (U_num : ℝ≥0∞) / 1000000000 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

/-- **Main verifier theorem.** All hypotheses are Boolean checks in exact `Nat` arithmetic. -/
theorem deltaCong_le_of_cert (C : Cert) (U : Nat) (hP : C.okP = true)
    (bF : blksOK C.F = true) (bD : blksOK C.D = true) (b1 : blksOK C.C1 = true)
    (b2 : blksOK C.C2 = true) (b3 : blksOK C.C3 = true)
    (hF : C.okF = true) (hD : C.okD = true) (h1 : C.ok1 = true) (h2 : C.ok2 = true)
    (h3 : C.ok3 = true) (hU : C.okU U = true) :
    deltaCong ((C.αn : ℝ) / C.αd) ≤ (U : ℝ≥0∞) / 1000000000 := by
  obtain ⟨⟨hαd, hrn, hrd, hDc, -⟩, hdeg, -, horig⟩ := Cert.okP_spec hP
  have hαd' : (0 : ℝ) < C.αd := Nat.cast_pos.mpr hαd
  have hrn' : (0 : ℝ) < C.rn := Nat.cast_pos.mpr hrn
  have hrd' : (0 : ℝ) < C.rd := Nat.cast_pos.mpr hrd
  have hDc' : (0 : ℝ) < C.Dc := Nat.cast_pos.mpr hDc
  set ra : ℝ := (C.rn : ℝ) / C.rd with hra_def
  have hra : 0 < ra := div_pos hrn' hrd'
  have ha : ((C.rn * C.rn : ℕ) : ℝ) / ((C.rd * C.rd : ℕ) : ℝ) = ra ^ 2 := by
    rw [hra_def]; push_cast; rw [div_pow]; ring
  have hsa : Real.sqrt (ra ^ 2) = ra := Real.sqrt_sq hra.le
  have hspi : Real.sqrt (π / ra ^ 2) = Real.sqrt π / ra := by
    rw [Real.sqrt_div Real.pi_pos.le, hsa]
  set K : ℝ := (C.Dc : ℝ) * (4 * ((C.rn * C.rn : ℕ) : ℝ)) ^ C.M with hK
  have hKpos : 0 < K := by
    have : (0 : ℝ) < ((C.rn * C.rn : ℕ) : ℝ) := by push_cast; positivity
    positivity
  have hwit : KernelWitness ((C.αn : ℝ) / C.αd) ra
      (fun x u v => kernelVal C.Q u v ⟪u, v⟫ x / C.Dc)
      (fun x u v => kernelVal C.hat u v ⟪u, v⟫ x / K) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv
      have cu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
        rw [← inner_coords, real_inner_self_eq_norm_sq, hu, one_pow]
      have cv : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
        rw [← inner_coords, real_inner_self_eq_norm_sq, hv, one_pow]
      have h := (poissonPair_kernel (Nat.mul_pos hrn hrn) (Nat.mul_pos hrd hrd) cu cv
        (inner_coords u v).symm C.Q hdeg).const_mul ((C.Dc : ℝ)⁻¹)
      rw [ha, hsa, hspi] at h
      convert h using 1
      · ext x; ring
      · ext ξ
        rw [hK, Cert.hat]
        have h4 : (4 * ((C.rn * C.rn : ℕ) : ℝ)) ^ C.M ≠ 0 := by
          have : (0 : ℝ) < ((C.rn * C.rn : ℕ) : ℝ) := by push_cast; positivity
          positivity
        field_simp
    · intro w A r hA
      have h := div_nonneg (Cert.fourier_psd hP bF hF w A r hA) hKpos.le
      refine h.trans_eq ?_
      simp_rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    · intro A hA
      have h := div_nonneg (Cert.dc_dominance hP bD hD A hA) hKpos.le
      refine h.trans_eq ?_
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [sub_div, div_self hKpos.ne']
    · intro x u v hu hv hext
      refine div_nonpos_of_nonpos_of_nonneg ?_ hDc'.le
      have h := Cert.exterior hP b1 b2 b3 h1 h2 h3 x hu hv hext
      rw [norm_sq_coords, real_inner_comm u x, real_inner_comm v x, inner_coords u x,
        inner_coords v x] at h
      exact h
    · intro u hu
      simp only [kernelVal, Pi.zero_apply, real_inner_self_eq_norm_sq, hu, norm_e3]
      simp
  have hmain := deltaCong_le_of_kernel (by positivity) hra hwit
  have hQ0 : kernelVal C.Q e3 e3 ⟪e3, e3⟫ 0 = C.p0 := by
    have h := originVal_eval C.Q
    rw [sNatEqVal_sound _ _ horig, SNat.toReal_p] at h
    rw [← h, kernelVal, real_inner_self_eq_norm_sq, norm_e3]
    simp
  refine hmain.trans ?_
  have hCd : 0 < 12 * C.αd * C.rd ^ 3 * C.Dc := by positivity
  have hfin := ofReal_div_sqrt_pi_le (C_num := (3 * C.αn + 2 * C.αd) * C.rn ^ 3 * C.p0)
    (U_num := U) hCd (Nat.ble_eq.mp hU)
  refine le_trans (le_of_eq ?_) hfin
  congr 1
  rw [hQ0, hra_def]
  have hsp : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast
  field_simp

end Final

end CongruentCapsules
