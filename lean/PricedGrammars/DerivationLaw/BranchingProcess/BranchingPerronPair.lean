/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
import PricedGrammars.Classical.NonnegMatrix.PowerAsymptotics
import PricedGrammars.Classical.PolynomialSystem.SecondOrderRemainder
import PricedGrammars.Classical.PolynomialSystem.YaglomCore

/-!
# The Perron data of a critical class with a branching production

A critical class of a polynomial system, with irreducible block, its Perron vectors and a
production with two references into the class, is packaged as one structure. Its class constant
is positive, and for a probabilistic system one step of the complement map
`Φ(y) = 1 - 𝔉(1 - y)` is computed to second order on the test vector `σ l v + σ² (w + τ)`: the
irreducibility of the block gives a correction `w` for which the second-order term is a multiple
of `v`.

## Main results

* `PricedGrammars.DepthTail.IsBranchingPerronPair` — a critical class with irreducible block, its
  Perron vectors and a production with two references into it.
* `PricedGrammars.DepthTail.IsBranchingPerronPair.restrictSystem` — the block system of the class
  has an irreducible mean matrix with fixed vectors `u`, `v`, and the class constant is positive.
* `PricedGrammars.DepthTail.IsBranchingPerronPair.exists_testVector` — the one-step gain of the
  test vector at second order.

## Modeling decisions

* The Perron vectors are vectors on all rules, zero off the class.
* A production is counted when its coefficient is positive, and its references into the class are
  counted with multiplicity.

## Scope

* Finite systems.
* The test vector is treated at a probabilistic system, as a one-sided limit `σ → 0⁺`.
-/

@[expose] public section

open Matrix Filter MonotonePolySystem
open scoped Topology

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

/-- A critical class `D` of `F`, not required to be a maximal class, with its Perron data: the block
of the mean matrix on `D` is irreducible, `u` and `v` are its left and right Perron vectors
(positive on `D`, zero off `D`, `u ⬝ v = 1`), and some rule of `D` has a production of positive
coefficient with at least two references into `D`. -/
structure IsBranchingPerronPair (F : MonotonePolySystem V) (D : Set V) (u v : V → ℝ) : Prop where
  /-- The block is irreducible. -/
  isIrreducible : (F.meanMatrix.submatrix (Subtype.val : D → V) Subtype.val).IsIrreducible
  /-- `u` and `v` are the Perron pair of the block. -/
  isClassPerronPair : IsClassPerronPair F.meanMatrix D u v
  /-- A rule of the class has a production of positive coefficient with at least two references into
the class. -/
  exists_two_le : ∃ R ∈ D, ∃ k, 0 < F.coeff R k ∧
    2 ≤ ∑ S, (open scoped Classical in if S ∈ D then F.exponent R k S else 0)

namespace IsBranchingPerronPair

variable {D : Set V} {u v : V → ℝ}

/-- `u` is positive on the class. Here `u`, `v` are the Perron pair of a critical class `D` in the
sense of `IsBranchingPerronPair`, so that some rule of `D` has a production of positive coefficient
with at least two references into `D`. -/
theorem left_pos (hC : IsBranchingPerronPair F D u v) : ∀ R ∈ D, 0 < u R :=
  fun R hR => (hC.isClassPerronPair.1 R hR).1

/-- `u` vanishes off the class. Here `u`, `v` are the Perron pair of a critical class `D` in the
sense of `IsBranchingPerronPair`, so that some rule of `D` has a production of positive coefficient
with at least two references into `D`. -/
theorem left_eq_zero (hC : IsBranchingPerronPair F D u v) : ∀ R, R ∉ D → u R = 0 :=
  fun R hR => (hC.isClassPerronPair.2.1 R hR).1

/-- `v` is positive on the class. Here `u`, `v` are the Perron pair of a critical class `D` in the
sense of `IsBranchingPerronPair`, so that some rule of `D` has a production of positive coefficient
with at least two references into `D`. -/
theorem right_pos (hC : IsBranchingPerronPair F D u v) : ∀ R ∈ D, 0 < v R :=
  fun R hR => (hC.isClassPerronPair.1 R hR).2

/-- `v` vanishes off the class. Here `u`, `v` are the Perron pair of a critical class `D` in the
sense of `IsBranchingPerronPair`, so that some rule of `D` has a production of positive coefficient
with at least two references into `D`. -/
theorem right_eq_zero (hC : IsBranchingPerronPair F D u v) : ∀ R, R ∉ D → v R = 0 :=
  fun R hR => (hC.isClassPerronPair.2.1 R hR).2

/-- `(u M)_S = u S` at every `S` of the class, `M` the mean matrix. Here `u`, `v` are the Perron
pair of a critical class `D` in the sense of `IsBranchingPerronPair`, so that some rule of `D` has a
production of positive coefficient with at least two references into `D`. -/
theorem vecMul_apply (hC : IsBranchingPerronPair F D u v) :
    ∀ S ∈ D, (u ᵥ* F.meanMatrix) S = u S := fun S hS => by
  refine Eq.trans (Finset.sum_congr rfl fun R _ => ?_)
    (congrFun hC.isClassPerronPair.2.2.1 S)
  change u R * F.meanMatrix R S = u R * Matrix.blockOn F.meanMatrix D R S
  by_cases hR : R ∈ D
  · rw [Matrix.blockOn_of_mem hR hS]
  · rw [hC.left_eq_zero R hR, zero_mul, zero_mul]

/-- `(M v)_R = v R` at every `R` of the class, `M` the mean matrix. Here `u`, `v` are the Perron
pair of a critical class `D` in the sense of `IsBranchingPerronPair`, so that some rule of `D` has a
production of positive coefficient with at least two references into `D`. -/
theorem mulVec_apply (hC : IsBranchingPerronPair F D u v) :
    ∀ R ∈ D, (F.meanMatrix *ᵥ v) R = v R := fun R hR => by
  refine Eq.trans (Finset.sum_congr rfl fun S _ => ?_)
    (congrFun hC.isClassPerronPair.2.2.2.1 R)
  change F.meanMatrix R S * v S = Matrix.blockOn F.meanMatrix D R S * v S
  by_cases hS : S ∈ D
  · rw [Matrix.blockOn_of_mem hR hS]
  · rw [hC.right_eq_zero S hS, mul_zero, mul_zero]

/-- The normalisation `u ⬝ v = 1`. Here `u`, `v` are the Perron pair of a critical class `D` in the
sense of `IsBranchingPerronPair`, so that some rule of `D` has a production of positive coefficient
with at least two references into `D`. -/
theorem dotProduct_eq_one (hC : IsBranchingPerronPair F D u v) : u ⬝ᵥ v = 1 :=
  hC.isClassPerronPair.2.2.2.2

end IsBranchingPerronPair

end

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} {D : Set V} {u v : V → ℝ}

open scoped Classical in
/-- The block system of the class has an irreducible mean matrix, `u` and `v` restricted to the
class are its left and right fixed vectors with `u ⬝ v = 1`, and the class constant
`½ ⟨u, 𝔉″(𝟙)[v, v]⟩` of the system `F`, `𝔉` its map, is positive. Here `u`, `v` are the Perron pair
of a critical class `D` with irreducible block, and some rule of `D` has a production of positive
coefficient with at least two references into `D`. -/
theorem IsBranchingPerronPair.restrictSystem (hC : IsBranchingPerronPair F D u v) :
    (DepthTail.restrictSystem F D).meanMatrix.IsIrreducible ∧
    (fun R : D => u R) ᵥ* (DepthTail.restrictSystem F D).meanMatrix = (fun R : D => u R) ∧
    (DepthTail.restrictSystem F D).meanMatrix *ᵥ (fun R : D => v R) = (fun R : D => v R) ∧
    (fun R : D => u R) ⬝ᵥ (fun R : D => v R) = 1 ∧ 0 < u ⬝ᵥ F.hessianOne v / 2 := by
  have hnl := DepthTail.exists_two_le_restrict F D hC.exists_two_le
  refine ⟨by rw [DepthTail.restrictSystem_meanMatrix]; exact hC.isIrreducible, ?_, ?_, ?_, ?_⟩
  · funext S
    rw [← hC.vecMul_apply S S.2, DepthTail.restrictSystem_meanMatrix]
    exact (Matrix.sum_eq_sum_subtype (fun R => u R * F.meanMatrix R S)
      fun R hR => by rw [hC.left_eq_zero R hR, zero_mul]).symm
  · funext R
    rw [← hC.mulVec_apply R R.2, DepthTail.restrictSystem_meanMatrix]
    exact (Matrix.sum_eq_sum_subtype (fun S => F.meanMatrix R S * v S)
      fun S hS => by rw [hC.right_eq_zero S hS, mul_zero]).symm
  · rw [DepthTail.dotProduct_restrict D hC.left_eq_zero, hC.dotProduct_eq_one]
  · have := dotProduct_hessianOne_pos (F := DepthTail.restrictSystem F D)
      (u := fun R : D => u R) (v := fun R : D => v R) (fun R => hC.left_pos R R.2)
      (fun R => hC.right_pos R R.2) hnl
    rw [DepthTail.dot_hessianOne_restrict F D hC.left_eq_zero hC.right_eq_zero] at this
    linarith

open scoped Classical in
/-- The one-step gain of the test vector `y_σ = σ l v + σ² (w + τ)`: for a probabilistic system,
`τ ≥ 0` and `l ≥ 0` there is `w ≥ 0` supported on the class with
`(Φ(y_σ)_R - σ l v R - σ² w R) / σ² → (⟨u, M τ⟩ - l² B) v R` at every `R` of the class as `σ → 0⁺`,
where `B = ½ ⟨u, 𝔉″(𝟙)[v, v]⟩`, `𝔉` is the map of the system `F`, `M` its mean matrix and
`Φ(y) = 1 - 𝔉(1 - y)`. Here `u`, `v` are the Perron pair of a critical class `D` in the sense of
`IsBranchingPerronPair`, so that some rule of `D` has a production of positive coefficient with at
least two references into `D`. -/
theorem IsBranchingPerronPair.exists_testVector (hC : IsBranchingPerronPair F D u v)
    (hF : F.IsProbabilistic) {τ : V → ℝ}
    (hτ : ∀ S, 0 ≤ τ S) {l : ℝ} (hl : 0 ≤ l) :
    ∃ w : V → ℝ, (∀ S, 0 ≤ w S) ∧ (∀ S, S ∉ D → w S = 0) ∧ ∀ R ∈ D,
      Tendsto (fun σ : ℝ => (1 - F.evalReal (1 - (σ • (l • v) + σ ^ 2 • (w + τ))) R -
        (σ * (l * v R) + σ ^ 2 * w R)) / σ ^ 2) (𝓝[>] 0)
        (𝓝 ((u ⬝ᵥ (F.meanMatrix *ᵥ τ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2)) * v R)) := by
  obtain ⟨hirr, hum, hvm, huv, -⟩ := hC.restrictSystem
  set δ := u ⬝ᵥ (F.meanMatrix *ᵥ τ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) with hδ
  set g : V → ℝ := fun R => (F.meanMatrix *ᵥ τ) R - l ^ 2 * (F.hessianOne v R / 2) - δ * v R
    with hg
  have hne : Nonempty D := by
    obtain ⟨R, hR, -⟩ := hC.exists_two_le
    exact ⟨⟨R, hR⟩⟩
  have hug : (fun R : D => u R) ⬝ᵥ (fun R : D => g R) = 0 := by
    rw [DepthTail.dotProduct_restrict D hC.left_eq_zero]
    have : u ⬝ᵥ g = u ⬝ᵥ (F.meanMatrix *ᵥ τ) - l ^ 2 * (u ⬝ᵥ F.hessianOne v / 2) -
        δ * (u ⬝ᵥ v) := by
      simp only [dotProduct, hg, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun R _ => by ring
      · exact Finset.sum_congr rfl fun R _ => by ring
    rw [this, hC.dotProduct_eq_one, ← hδ]; ring
  obtain ⟨w', hw0, hw⟩ := IsIrreducible.exists_sub_mulVec_eq hirr (fun R => hC.left_pos R R.2)
    (fun R => hC.right_pos R R.2) hum hvm hug
  set w : V → ℝ := fun S => if h : S ∈ D then w' ⟨S, h⟩ else 0 with hwd
  have hwD : ∀ S, S ∉ D → w S = 0 := fun S hS => by simp [hwd, hS]
  have hwp : ∀ S, 0 ≤ w S := fun S => by
    by_cases h : S ∈ D
    · simpa [hwd, h] using hw0 ⟨S, h⟩
    · rw [hwD S h]
  refine ⟨w, hwp, hwD, fun R hR => ?_⟩
  have hMw : (F.meanMatrix *ᵥ w) R = w R - g R := by
    have e : (F.meanMatrix *ᵥ w) R =
        ((DepthTail.restrictSystem F D).meanMatrix *ᵥ w') ⟨R, hR⟩ := by
      rw [DepthTail.restrictSystem_meanMatrix]
      refine (Matrix.sum_eq_sum_subtype (fun S => F.meanMatrix R S * w S)
        fun S hS => by rw [hwD S hS, mul_zero]).trans (Finset.sum_congr rfl fun S _ => ?_)
      simp [hwd]
    have := hw ⟨R, hR⟩
    rw [e, show w R = w' ⟨R, hR⟩ by simp [hwd, hR]]
    linarith
  have hE := tendsto_one_sub_evalReal_sub_mulVec_div_sq hF (V₁ := l • v) (V₂ := w + τ)
    (fun S => mul_nonneg hl (by
    by_cases h : S ∈ D
    · exact (hC.right_pos S h).le
    · rw [hC.right_eq_zero S h])) (fun S => add_nonneg (hwp S) (hτ S)) R
  have e1 : (F.meanMatrix *ᵥ (l • v)) R = l * v R := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, hC.mulVec_apply R hR, smul_eq_mul]
  have e2 : (F.meanMatrix *ᵥ (w + τ)) R - F.hessianOne (l • v) R / 2 - w R = δ * v R := by
    rw [Matrix.mulVec_add, F.hessianOne_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hMw, hg]; ring
  rw [e1] at hE
  have := hE.sub_const (w R)
  rw [e2] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : (0 : ℝ) < σ := hσ
  field_simp
  ring

end

end PricedGrammars.DepthTail
