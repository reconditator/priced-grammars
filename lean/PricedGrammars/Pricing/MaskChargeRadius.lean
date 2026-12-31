/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.ChargeCeiling
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.OneReferenceClass
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.MaskChargeLimit

/-!
# The spectral radius of the mean matrix when every terminal production is priced away

On a skeleton where every production references at most one distinct rule, and every rule has a
production that references one, keep exactly the productions that reference a rule and send the
charge of every terminal production to infinity. No rule derives inside the kept set, so every
solved charge diverges; nevertheless the mean matrix stays comparable to the reference matrix, entry
by entry, up to the diagonal similarity by the solved charges. Since the diagonal similarity does
not move the spectral radius, the radius of the mean matrix converges to the radius of the reference
matrix.

## Main results

* `MaskChargeRadius.not_isProductive_maskSub` — with every terminal production removed, no rule
  derives in the restricted skeleton.
* `MaskChargeRadius.meanMat_le_diagConj`,
  `MaskChargeRadius.smul_diagConj_le_meanMat` — the two-sided entrywise comparison of the mean
  matrix with the diagonal similarity of the reference matrix by a positive state `x`.
* `MaskChargeRadius.tendsto_realRadius_meanMat` — the spectral radius of the mean matrix converges
  to the spectral radius of the reference matrix.

## Modeling decisions

* **No continuity of the spectral radius is used.** The comparison is entrywise and two-sided,
  and it is turned into a comparison of radii by the entrywise monotonicity, the scaled comparison
  and the invariance of the radius under a diagonal similarity by a strictly
  positive vector. The mean matrix itself does not converge entrywise (its entries are ratios of
  diverging solved charges); only its radius converges. The production charge of a one-reference
  production and the reading of both matrices as sums over the productions that reference the
  column are other modules' lemmas (`MaskChargeRadius.prodCharge_eq_of_oneReference`,
  `MaskChargeRadius.meanMat_eq_sum_refSet`, of `PricingOutput`;
  `MaskChargeRadius.referenceMatrix_diagConj_eq_sum_refSet` of `ChargeCeiling`), used here.
* **The kept set is exactly the non-terminal productions.** That every production that references
  a rule is kept is what makes the removed productions invisible to the mean matrix: a terminal
  production contributes a zero row entry whatever its charge.
* **The empty rule type is admitted.** With no rule both matrices are the unique empty matrix and
  the statement is a constant limit; the comparison arguments, which need a rule, are used only
  when there is one.

## Scope

Only the one-reference component is treated, and only the kept set consisting of exactly the
non-terminal productions: the limit for a proper subset of them is not computed here. No rate of
convergence is proved, no statement is made about the eigenvectors or about the mean matrix's
entries themselves, and productivity of the skeleton is never used. No probability row is formed or
edited: the mean matrix is read from the pricing output of the solved charges.

## Tags

skeleton, mean matrix, reference matrix, spectral radius, diagonal similarity, kept set
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace MaskChargeRadius

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}
  {A : ∀ R, Finset (G.Production R)} {γg : ℝ → G.ProdFun} {Γg : ℝ → V → ℝ}

/-! ### No rule derives once every terminal production is removed -/

/-- **With exactly the non-terminal productions kept, no rule derives in the restricted skeleton**:
a derivation inside the kept set never terminates. Here every rule has a production that references
a rule. -/
theorem not_isProductive_maskSub (hA : G.IsKeptSet A)
    (hAnonterm : ∀ (R : V) (p : G.Production R), p ∈ A R ↔ ∃ S : V, G.mult R p S ≠ 0) (S : V) :
    ¬ (G.maskSub ⟨A, hA⟩).IsProductive S := by
  intro h
  induction h with
  | @step S p _ ih =>
      obtain ⟨T, hT⟩ := (hAnonterm S p.1).1 p.2
      exact ih T hT

/-! ### Both matrices as sums over the productions that reference the column -/

/-! ### The two-sided entrywise comparison -/

/-- **The mean matrix is entrywise below the diagonal similarity of the reference matrix by a
positive state `x`.** Here every production references at most one distinct rule, `m` is a vector of
positive unnormalised shares and the charge `γ'` is nonnegative. -/
theorem meanMat_le_diagConj (hone : Skeleton.OneReference G)
    (hm : G.IsUnnormalizedShares m) (γ' : G.ProdFun) (hγ' : ∀ R (p : G.Production R), 0 ≤ γ' R p)
    {x : V → ℝ} (hx : ∀ T, 0 < x T) (R S : V) :
    G.meanMat γ' m x R S ≤ ((G.referenceMatrix m).diagConj fun T => (x T)⁻¹) R S := by
  rw [meanMat_eq_sum_refSet hone γ' x R S, referenceMatrix_diagConj_eq_sum_refSet x R S]
  refine Finset.sum_le_sum fun p hp => ?_
  have hmult : G.mult R p S ≠ 0 := (Finset.mem_filter.1 hp).2
  have hk : (1 : ℝ) ≤ (G.mult R p S : ℝ) := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hmult)
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p⟩)
  have hden : 0 < γ' R p + (G.mult R p S : ℝ) * x S := by
    have := hγ' R p
    nlinarith [hx S]
  rw [div_le_div_iff₀ (mul_pos hn hden) (mul_pos hn (hx S))]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (hm R p).le (hx R).le) hn.le) (hγ' R p)]

/-- **The diagonal similarity of the reference matrix by a positive state `x` is entrywise below the
mean matrix up to a factor `1 − ε`**, once every charge on a referencing production is at most `ε`
times the value of `x` at the rule it references. Here every production references at most one rule,
`m` is a vector of unnormalised shares, `ε` is positive and the charge `γ'` is nonnegative. -/
theorem smul_diagConj_le_meanMat (hone : Skeleton.OneReference G)
    (hm : G.IsUnnormalizedShares m) {ε : ℝ} (hε0 : 0 < ε) (γ' : G.ProdFun)
    (hγ' : ∀ R (p : G.Production R), 0 ≤ γ' R p) {x : V → ℝ} (hx : ∀ T, 0 < x T)
    (hb : ∀ (R : V) (p : G.Production R) (T : V), G.mult R p T ≠ 0 → γ' R p ≤ ε * x T) (R S : V) :
    (1 - ε) * ((G.referenceMatrix m).diagConj fun T => (x T)⁻¹) R S ≤ G.meanMat γ' m x R S := by
  rw [meanMat_eq_sum_refSet hone γ' x R S, referenceMatrix_diagConj_eq_sum_refSet x R S,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hmult : G.mult R p S ≠ 0 := (Finset.mem_filter.1 hp).2
  have hk : (1 : ℝ) ≤ (G.mult R p S : ℝ) := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hmult)
  have hn : (0 : ℝ) < (G.n R : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p⟩)
  have hden : 0 < γ' R p + (G.mult R p S : ℝ) * x S := by
    have := hγ' R p
    nlinarith [hx S]
  have hcore : (1 - ε) * (γ' R p + (G.mult R p S : ℝ) * x S) ≤ (G.mult R p S : ℝ) * x S := by
    have h1 := hb R p S hmult
    have h2 := hγ' R p
    nlinarith [mul_nonneg (mul_nonneg hε0.le (hx S).le) (by linarith : (0 : ℝ) ≤
      (G.mult R p S : ℝ) - 1), mul_nonneg h2 hε0.le]
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hn (hx S)) (mul_pos hn hden)]
  nlinarith [mul_le_mul_of_nonneg_left hcore
    (mul_nonneg (mul_nonneg (hm R p).le (hx R).le) hn.le)]

/-! ### The limit of the spectral radius -/

/-- **The spectral radius of the mean matrix converges to the spectral radius of the reference
matrix** on a one-reference skeleton whose kept set is exactly the non-terminal productions, along a
charge family that blows up on every terminal production. Here `m` is a share vector, every rule
keeps at least one production, every `γg g` is a positive charge equal to `γ` on the kept
productions, and `Γg g` is a nonnegative fixed point of the operator at `γg g` and `m`. -/
theorem tendsto_realRadius_meanMat [DecidableEq V] (hm : G.IsShareVector m)
    (hone : Skeleton.OneReference G) (hA : G.IsKeptSet A)
    (hAnonterm : ∀ (R : V) (p : G.Production R), p ∈ A R ↔ ∃ S : V, G.mult R p S ≠ 0)
    (hγgpos : ∀ g, G.IsPositiveCharge (γg g))
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (R : V) (p : G.Production R), p ∉ A R → Tendsto (fun g => γg g R p) atTop atTop)
    (hΓg : ∀ g, G.IsNonnegFixedPoint (γg g) m (Γg g)) :
    Tendsto (fun g => Matrix.realRadius (G.meanMat (γg g) m (Γg g))) atTop
      (𝓝 (Matrix.realRadius (G.referenceMatrix m))) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have hEq : ∀ g : ℝ, G.meanMat (γg g) m (Γg g) = G.referenceMatrix m := by
      intro g
      ext R S
      exact (IsEmpty.false R).elim
    simp only [hEq]
    exact tendsto_const_nhds
  · have hWdiv : ∀ S : V, Tendsto (fun g => Γg g S) atTop atTop := fun S =>
      MaskChargeLimit.tendsto_atTop_of_not_isProductive hm hγgpos hγgoff hΓg
        fun hS => not_isProductive_maskSub hA hAnonterm S
          (G.isProductive_maskSub_of_isMaskProductive ⟨A, hA⟩ hS)
    have hE0 : 0 ≤ Matrix.realRadius (G.referenceMatrix m) := Matrix.realRadius_nonneg _
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    set ρE : ℝ := Matrix.realRadius (G.referenceMatrix m) with hρE
    set δ : ℝ := min (1 / 2) (ε / (ρE + 1)) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδε : δ * ρE < ε := by
      have h1 : δ ≤ ε / (ρE + 1) := min_le_right _ _
      have h2 : δ * ρE ≤ ε / (ρE + 1) * ρE := mul_le_mul_of_nonneg_right h1 hE0
      have h3 : ε / (ρE + 1) * ρE < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have hev : ∀ᶠ g in atTop, ∀ S : V, max (G.maxCharge γ / δ) 1 ≤ Γg g S := by
      rw [Filter.eventually_all]
      exact fun S => (hWdiv S).eventually_ge_atTop _
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun g hg => ?_⟩
    have hWpos : ∀ S : V, 0 < Γg g S := fun S =>
      lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (hN g hg S))
    have hM0 : ∀ R S : V, 0 ≤ G.meanMat (γg g) m (Γg g) R S := by
      intro R S
      rw [Skeleton.meanMat_apply]
      refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (Nat.cast_nonneg _)
      rw [Skeleton.pricingOutput_apply]
      exact div_nonneg (mul_nonneg (hm.1 R p).le ((hΓg g).1 R))
        (mul_nonneg (Nat.cast_nonneg _)
          (ChargedSolveDynamics.prodCharge_pos (hγgpos g) (hΓg g).1 p).le)
    have hN0 : ∀ R S : V,
        0 ≤ ((G.referenceMatrix m).diagConj fun T => (Γg g T)⁻¹) R S := by
      intro R S
      rw [referenceMatrix_diagConj_eq_sum_refSet (Γg g) R S]
      exact Finset.sum_nonneg fun p _ => div_nonneg
        (mul_nonneg (hm.1 R p).le (hWpos R).le)
        (mul_nonneg (Nat.cast_nonneg _) (hWpos S).le)
    have hdpos : ∀ T : V, 0 < (Γg g T)⁻¹ := fun T => inv_pos.2 (hWpos T)
    have hup : Matrix.realRadius (G.meanMat (γg g) m (Γg g)) ≤ ρE := by
      have h := Matrix.realRadius_mono hM0 (fun R S =>
        meanMat_le_diagConj hone hm.1 (γg g) (fun R p => (hγgpos g R p).le) hWpos R S)
      rwa [Matrix.realRadius_diagConj _ hdpos] at h
    have hbcharge : ∀ (R : V) (p : G.Production R) (T : V), G.mult R p T ≠ 0 →
        γg g R p ≤ δ * Γg g T := by
      intro R p T hT
      have hpA : p ∈ A R := (hAnonterm R p).2 ⟨T, hT⟩
      rw [hγgkeep g R p hpA]
      have h1 : γ R p ≤ G.maxCharge γ := G.le_maxCharge γ R p
      have h2 : G.maxCharge γ / δ ≤ Γg g T := le_trans (le_max_left _ _) (hN g hg T)
      rw [div_le_iff₀ hδ0] at h2
      nlinarith
    have hlow : (1 - δ) * ρE ≤ Matrix.realRadius (G.meanMat (γg g) m (Γg g)) := by
      have hcle : ∀ R S : V, ((G.referenceMatrix m).diagConj fun T => (Γg g T)⁻¹) R S
          ≤ (1 - δ)⁻¹ * G.meanMat (γg g) m (Γg g) R S := by
        intro R S
        have h := smul_diagConj_le_meanMat hone hm.1 hδ0 (γg g)
          (fun R p => (hγgpos g R p).le) hWpos hbcharge R S
        rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
        linarith [h]
      have h := Matrix.realRadius_le_mul_of_entrywise_le (c := (1 - δ)⁻¹) hN0 hM0 hcle
      rw [Matrix.realRadius_diagConj _ hdpos] at h
      rw [inv_mul_eq_div, le_div_iff₀ (by linarith)] at h
      linarith [h]
    rw [Real.dist_eq, abs_lt]
    constructor
    · nlinarith
    · linarith

end MaskChargeRadius

end PricedGrammars
