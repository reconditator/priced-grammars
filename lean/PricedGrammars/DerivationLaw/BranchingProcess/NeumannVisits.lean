/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer

/-!
# Real Neumann series carried to `ℝ≥0∞` for an offspring law

The expected visit counts of a multitype branching process are sums in `ℝ≥0∞` of powers of the
law's mean matrix, while the linear algebra of `Skeleton` is real-valued. This module
carries a convergent real Neumann series of the mean matrix to the `ℝ≥0∞` sum and reads off the
expected number of visits to a type.

## Main results

* `tsum_mulVec_ofReal` — a convergent real Neumann series of the mean matrix against a
  nonnegative vector has the same sum, read in `ℝ≥0∞`.
* `expect_derivVisits_ofReal` — for any subcritical offspring law with a convergent real
  entrywise Neumann series, the expected visit count of a type is its sum.

## Modeling decisions

* Expectations are taken in `ℝ≥0∞` against `derivPMF`; the real-valued linear algebra of
  `Skeleton` is reached through `ℝ≥0`, so the mean matrix has three readings
  (`ℝ≥0`, `ℝ`, `ℝ≥0∞`) that are identified here.
* The offspring law is arbitrary: no charge, share vector or pricing output enters the
  statements.

## Scope

* The statements are first moments only; no tail or higher-moment statement is made here.
* `expect_derivVisits_ofReal` assumes both subcriticality and the convergent real Neumann
  series; it does not derive either for a general law.

## Implementation notes

The passage from the real-valued series to the `ℝ≥0∞` one factors through `ℝ≥0` because both
`NNReal.toRealHom` and `ENNReal.ofNNRealHom` are ring homomorphisms, so a matrix power commutes
with either coercion (`toReal_pow_mulVec`, `ofNNReal_pow_mulVec`).

## Tags

branching process, offspring law, mean matrix, Neumann series
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal Matrix
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Transfer of the decay across `ℝ≥0` -/

/-- `mulVec` transported along a ring hom lifted to matrices. -/
lemma mapMatrix_mulVec {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (M : Matrix V V R) (v : V → R) (i : V) :
    (f.mapMatrix M *ᵥ fun j => f (v j)) i = f ((M *ᵥ v) i) :=
  (f.map_mulVec M v i).symm

/-- A power of an `ℝ≥0` matrix applied to an `ℝ≥0` vector commutes with the
coercion to `ℝ`. -/
lemma toReal_pow_mulVec (A : Matrix V V ℝ≥0) (v : V → ℝ≥0) (R : V) (n : ℕ) :
    ((NNReal.toRealHom.mapMatrix A ^ n) *ᵥ (fun S => (v S : ℝ))) R
      = (((A ^ n) *ᵥ v) R : ℝ) := by
  rw [← map_pow]; exact mapMatrix_mulVec NNReal.toRealHom (A ^ n) v R

/-- A power of an `ℝ≥0` matrix applied to an `ℝ≥0` vector commutes with the
coercion to `ℝ≥0∞`. -/
lemma ofNNReal_pow_mulVec (A : Matrix V V ℝ≥0) (v : V → ℝ≥0) (R : V) (n : ℕ) :
    ((ENNReal.ofNNRealHom.mapMatrix A ^ n) *ᵥ (fun S => ((v S : ℝ≥0) : ℝ≥0∞))) R
      = (((A ^ n) *ᵥ v) R : ℝ≥0∞) := by
  rw [← map_pow]; exact mapMatrix_mulVec ENNReal.ofNNRealHom (A ^ n) v R

/-! ### Neumann series over `ℝ` transferred to `ℝ≥0∞` -/

/-- A convergent real Neumann series against a nonnegative vector transfers to
`ℝ≥0∞` through `ℝ≥0`. -/
lemma tsum_mulVec_ofReal (L : ProperLaw G) {v : V → ℝ} (hv : ∀ S, 0 ≤ v S)
    {x : ℝ} {R : V}
    (hreal : HasSum (fun k => ((G.meanMatrix (prodProb L) ^ k) *ᵥ v) R) x) :
    ∑' k, ((lawMeanMatrix L ^ k) *ᵥ (fun S => ENNReal.ofReal (v S))) R
      = ENNReal.ofReal x := by
  classical
  set A := lawMeanMatrixNN L with hA
  set vNN : V → ℝ≥0 := fun S => (v S).toNNReal with hvNN
  have hvcoe : (fun S => ((vNN S : ℝ≥0) : ℝ)) = v :=
    funext fun S => Real.coe_toNNReal (v S) (hv S)
  have hcoe : ∀ k, ((lawMeanMatrix L ^ k) *ᵥ (fun S => ENNReal.ofReal (v S))) R
      = (((A ^ k) *ᵥ vNN) R : ℝ≥0∞) := by
    intro k
    rw [lawMeanMatrix_eq_map, ← hA]
    exact ofNNReal_pow_mulVec A vNN R k
  rw [meanMatrix_eq_map, ← hA, ← hvcoe] at hreal
  simp only [toReal_pow_mulVec] at hreal
  have hx : 0 ≤ x := hreal.nonneg fun k => NNReal.coe_nonneg _
  rw [← Real.coe_toNNReal x hx] at hreal
  have henn := ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp hreal)
  rw [tsum_congr hcoe, henn.tsum_eq]
  rfl

/-! ### The summed readings -/

/-- **Expected visitation, for any offspring law.** Given a convergent real entrywise Neumann series
for the law's mean matrix, the expected number of type-`T` individuals in the derivation from `s`,
across all generations, is its sum. Here `L` is subcritical and `x` is the sum of the series. -/
theorem expect_derivVisits_ofReal (L : ProperLaw G) (hsub : IsSubcritical L)
    (s T : V) {x : ℝ}
    (hreal : HasSum (fun k => (G.meanMatrix (prodProb L) ^ k) s T) x) :
    PMF.expect (derivPMF L hsub s) (fun w => derivVisits G w T) = ENNReal.ofReal x := by
  classical
  set e : V → ℝ := Pi.single T (1 : ℝ) with he
  have hv : ∀ S, (0 : ℝ) ≤ e S := fun S => by
    rw [he, Pi.single_apply]; split_ifs <;> norm_num
  have hsingle : (fun S => ENNReal.ofReal (e S)) = Pi.single T (1 : ℝ≥0∞) := by
    funext S
    rw [he, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have hreal' : HasSum
      (fun k => ((G.meanMatrix (prodProb L) ^ k) *ᵥ e) s) x := by
    rw [he]; simpa only [mulVec_single_apply] using hreal
  have htr := tsum_mulVec_ofReal L hv hreal'
  rw [hsingle] at htr
  rw [expect_derivVisits, ← htr]
  exact tsum_congr fun _ => (mulVec_single_apply _ T s).symm

end PricedGrammars.DerivationLaw
