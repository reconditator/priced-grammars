/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.Moments
public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Countable.TreeSystem
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# A finite skeleton as a countable skeleton: the embedding and the pricing

A finite skeleton is a countable skeleton: the same rules and productions, each production's
reference multiset being the reference multiplicities as a finitely supported function. This module
builds that embedding and the maps on the data (a real charge, real shares, a proper law), and
proves, for the pricing objects listed below and under the hypotheses each agreement names, that the
object of the countable skeleton, read at the image, is the finite library's object read in
`[0, ∞]`. A later proof on a countable skeleton specialises to a finite one by rewriting with these
equations, and a finite theorem enters a countable proof the same way.

## Main definitions

* `Skeleton.toCountableSkeleton` — the countable skeleton of a finite skeleton.
* `Skeleton.toCountableCharge` — a real charge with values read in `ℝ≥0`.
* `Skeleton.toCountableShares` — real shares `m` as the countable shares `m / n_R`.
* `Skeleton.toProperLaw` — a proper law as a law of the countable skeleton.

## Main results

All on a finite skeleton.
* `Skeleton.shareScale_toCountableShares`, `Skeleton.IsShareVector.isShareProfile_toCountableShares`
  — the share scale of `m / n_R` is `(Σ_p m_p)/n_R` (nonnegative shares); a share vector becomes
  a share profile.
* `Skeleton.toCountableShares_smul` — the passage of shares commutes with a nonnegative share
  scale.
* `Skeleton.chargedPhiAtShares_toCountableSkeleton` — the charged operator at `m / n_R` applied to a
  nonnegative real vector is `n_R / Σ_p m_p·γ_x(p)⁻¹` (positive charge, unnormalised shares).
* `Skeleton.chargedLfp_toCountableSkeleton`,
  `Skeleton.isSolvedCharge_toCountableSkeleton` — on a productive skeleton, at a positive charge
  and unnormalised shares, the least fixed point is the finite solved charge, a solved
  charge of the countable skeleton.
* `Skeleton.pricingOutput_toCountableSkeleton`,
  `Skeleton.pricingOutput_chargedLfp_toCountableSkeleton` — the pricing output agrees
  (positive charge, nonnegative shares and vector); at the least fixed point it is the chart
  (productive, positive charge, unnormalised shares).
* `Skeleton.chargePerNode_toCountableSkeleton`, `Skeleton.meanMatrix_toCountableSkeleton`,
  `Skeleton.toMatrix_meanMatrix_toCountableSkeleton` — the charge per node (a nonnegative function
  `γ` in place of the charge, and nonnegative rows) is `chargePerNode`; the mean matrix of
  nonnegative rows is `NonnegKernel.ofMatrix` of the mean matrix, and its real matrix is the mean
  matrix.
* `Skeleton.lawFamily_toCountableSkeleton` — the family of a proper law at a positive vector is the
  countable shares of the finite family `n_R·Q(p|R)·γ_y(p)/y(R)` (`γ` nonnegative).
* `Skeleton.expectedCharge_toCountableSkeleton` — the expected charge of a subcritical law (`γ`
  and the rows nonnegative) is the finite one;
  `Skeleton.hasFiniteExpectedCharge_toCountableSkeleton_iff` — at a positive charge and a proper
  law it is finite at every rule exactly when the law is subcritical;
  `Skeleton.chartInv_toCountableSkeleton` — the exact read-off agrees (positive charge, proper
  subcritical law).
* `Skeleton.generatingMap_toCountableSkeleton`, `Skeleton.extinctionVector_toCountableSkeleton`
  — the tree system agrees at nonnegative rows and a nonnegative vector; at a proper law the
  finishing probabilities are the finite ones.
* `Skeleton.IsPositiveCharge.hasChargeFloor_toCountableCharge`,
  `Skeleton.IsPositiveCharge.hasPositiveRuleFloor_toCountableSkeleton`,
  `Skeleton.hasFiniteProductions_toCountableSkeleton`, `Skeleton.hasBoundedRefs_toCountableSkeleton`
  — a positive charge has a charge floor and the positive rule floor (RF) holds at all real shares;
  finitely many productions at each rule; boundedly many references per production.
* `Skeleton.IsShareVector.isExactProfile_toCountableShares` — on a productive skeleton, at a
  positive charge and a share vector, the harmonic part at the least fixed point vanishes.
* `Skeleton.toProperLaw_rows_ne_zero` — the rows of a strictly positive proper law read on the
  countable skeleton have no zero entry.
* `Skeleton.generatingMap_iterate_zero_toProperLaw` — at a proper law, the iterates `T^n(0)` of
  the countable tree system are the finite ones read in `[0, ∞]`.

## Modeling decisions

* **A reducible embedding.** The embedding is reducible, so its productions are the finite
  productions for rewriting.
* **The share normalisation.** The countable charged operator is the share-weighted harmonic mean
  `(Σ_p m_p/γ_x(p))⁻¹`; the finite operator is `n_R / Σ_p m_p γ_x(p)⁻¹`. Real shares `m` are
  therefore sent to `m / n_R`: a share vector (summing to `n_R`) becomes a share profile, and the
  countable share scale of unnormalised shares is the finite share scale `(Σ_p m_p)/n_R`.
* **Real values read in `[0, ∞]`.** Vectors, charges, shares and rows pass by `ENNReal.ofReal`
  (a charge by `Real.toNNReal`); each agreement carries the nonnegativity or positivity that makes
  the reading faithful (a positive charge where an inverse of a production
  charge is read).
* **One equation per object.** Each agreement is an equation between total functions, stated in
  the direction a proof rewrites with: the countable object at the image on the left, the finite
  object read in `[0, ∞]` on the right.

## Scope

* The structural bound is not compared: the finite and the countable bounds follow witness
  productions chosen independently, and nothing makes the choices agree; both are upper bounds of
  the least fixed point.
* The least fixed point is identified only on a productive skeleton; off it the finite from-zero
  solve carries a junk value and is not compared.
* The expected charge of a law is identified only for a subcritical law; for a proper law that is
  not subcritical (at a positive charge) it is `⊤` at some rule, and no finite value is compared.
* Exactness is proved at share vectors only (share scale one); unnormalised shares are not
  covered.

## Tags

countable skeleton, finite skeleton, embedding, charged operator, least fixed point, share profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The embedding and the maps on the data -/

/-- **A finite skeleton as a countable skeleton**: the same rules and productions,
the references of a production its reference multiplicities `c_p(S)` as a finitely supported
function.
-/
abbrev toCountableSkeleton : CountableSkeleton V where
  Production := G.Production
  countable _ := inferInstance
  nonempty R := Fintype.card_pos_iff.mp (G.n_pos R)
  mult R p := Finsupp.equivFunOnFinite.symm (G.mult R p)

/-- **A real charge as a charge of the countable skeleton**: its values read in `ℝ≥0` (a negative
value is read as `0`; a nonnegative function in place of the charge is unchanged). -/
def toCountableCharge (γ : G.ProdFun) :
    ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0 :=
  fun R p => (γ R p).toNNReal

/-- **Real shares as shares of the countable skeleton**: `m_p / n_R` in `[0, ∞]`, a negative share
read as `0`. A share vector (shares summing to `n_R`) becomes a share profile; unnormalised shares
become unnormalised shares of share scale `(Σ_p m_p) / n_R`. -/
def toCountableShares (m : G.ProdFun) :
    ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞ :=
  fun R p => ENNReal.ofReal (m R p) / G.n R

variable {G}

/-- The productions of the countable skeleton are the productions. -/
@[simp]
theorem toCountableSkeleton_production (R : V) :
    (G.toCountableSkeleton).Production R = G.Production R := rfl

/-- The reference multisets of the countable skeleton read the reference multiplicities. -/
@[simp]
theorem toCountableSkeleton_mult_apply (R : V) (p : G.Production R) (S : V) :
    (G.toCountableSkeleton).mult R p S = G.mult R p S := rfl

/-- The countable charge read in `[0, ∞]` is the real charge read in `[0, ∞]`. -/
@[simp]
theorem coe_toCountableCharge (γ : G.ProdFun) (R : V) (p : G.Production R) :
    (G.toCountableCharge γ R p : ℝ≥0∞) = ENNReal.ofReal (γ R p) := rfl

/-- Unfolding the countable shares. -/
theorem toCountableShares_apply (m : G.ProdFun) (R : V) (p : G.Production R) :
    G.toCountableShares m R p = ENNReal.ofReal (m R p) / G.n R := rfl

/-- **The passage of shares commutes with a share scale**: for `s ≥ 0`, the countable shares of
`s • m` are `s` times the countable shares of `m`. -/
theorem toCountableShares_smul {s : ℝ} (hs : 0 ≤ s) (m : G.ProdFun) :
    G.toCountableShares (s • m) = ENNReal.ofReal s • G.toCountableShares m := by
  funext R p
  rw [Pi.smul_apply, Pi.smul_apply, toCountableShares_apply,
    toCountableShares_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.ofReal_mul hs, mul_div_assoc]

/-- A positive charge is a positive charge of the countable skeleton. -/
theorem IsPositiveCharge.isPositiveCharge_toCountableCharge {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    (G.toCountableSkeleton).IsPositiveCharge (G.toCountableCharge γ) :=
  fun R p => Real.toNNReal_pos.mpr (hγ R p)

/-- Unnormalised shares are unnormalised shares of the countable skeleton. -/
theorem isUnnormalizedShares_toCountableShares {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) :
    (G.toCountableSkeleton).IsUnnormalizedShares (G.toCountableShares m) := by
  intro R p
  refine ⟨ENNReal.div_pos (ENNReal.ofReal_pos.mpr (hm R p)).ne' (ENNReal.natCast_ne_top _), ?_⟩
  exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (Nat.cast_ne_zero.mpr (G.n_ne_zero R))

/-- **The share scale of the countable shares is the share scale** `(Σ_p m_p)/n_R` of
nonnegative shares. -/
theorem shareScale_toCountableShares {m : G.ProdFun}
    (hm : ∀ R p, 0 ≤ m R p) (R : V) :
    (G.toCountableSkeleton).shareScale (G.toCountableShares m) R =
      ENNReal.ofReal (G.shareScale m R) := by
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  rw [CountableSkeleton.shareScale_apply, Skeleton.shareScale_apply,
    ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg
      fun p _ => hm R p, tsum_fintype]
  simp only [toCountableShares_apply, div_eq_mul_inv, Finset.sum_mul]

/-- **A share vector becomes a share profile** `m / n_R`. -/
theorem IsShareVector.isShareProfile_toCountableShares {m : G.ProdFun}
    (hm : G.IsShareVector m) :
    (G.toCountableSkeleton).IsShareProfile (G.toCountableShares m) := by
  refine ⟨isUnnormalizedShares_toCountableShares hm.1, fun R => ?_⟩
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  rw [shareScale_toCountableShares (fun R p => (hm.1 R p).le), Skeleton.shareScale_apply,
    hm.2 R, div_self hn, ENNReal.ofReal_one]

/-! ### The charged operator -/

/-- **The production charge agrees** at a nonnegative function in place of the
charge and a nonnegative vector. -/
theorem prodCharge_toCountableSkeleton {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V} (p : G.Production R) :
    (G.toCountableSkeleton).prodCharge (G.toCountableCharge γ) (fun S => ENNReal.ofReal (x S))
      p = ENNReal.ofReal (G.prodCharge γ x p) := by
  rw [CountableSkeleton.prodCharge_eq_tsum, tsum_fintype, Skeleton.prodCharge,
    ENNReal.ofReal_add (hγ R p) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _)
      (hx S)), ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S)]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rfl

/-- **The charged operator agrees**: at a positive charge and unnormalised shares, the charged
operator of the countable skeleton at the countable shares `m / n_R`, applied to a nonnegative real
vector read in `[0, ∞]`, is the finite operator `n_R / Σ_p m_p·γ_x(p)⁻¹` read in `[0, ∞]`. -/
theorem chargedPhiAtShares_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) :
    (G.toCountableSkeleton).chargedPhiAtShares (G.toCountableCharge γ)
        (G.toCountableShares m) (fun S => ENNReal.ofReal (x S)) =
      fun R => ENNReal.ofReal (G.chargedPhiAtShares γ m x R) := by
  funext R
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  have hw := fun p : G.Production R => prodCharge_pos_of_pos_charge hγ hx p
  have hterm : ∀ p : G.Production R,
      G.toCountableShares m R p /
          (G.toCountableSkeleton).prodCharge (G.toCountableCharge γ)
            (fun S => ENNReal.ofReal (x S)) p =
        ENNReal.ofReal (m R p * (G.prodCharge γ x p)⁻¹ / G.n R) := by
    intro p
    rw [prodCharge_toCountableSkeleton (fun R p => (hγ R p).le) hx,
      toCountableShares_apply, ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_mul (hm R p).le,
      ENNReal.ofReal_inv_of_pos (hw p), ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv, mul_right_comm]
  have hsum : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ / G.n R := by
    obtain ⟨p⟩ := (G.toCountableSkeleton).nonempty R
    exact Finset.sum_pos (fun p _ => div_pos (mul_pos (hm R p) (inv_pos.mpr (hw p))) hn)
      ⟨p, Finset.mem_univ p⟩
  rw [CountableSkeleton.chargedPhiAtShares_apply, tsum_fintype,
    Finset.sum_congr rfl fun p _ => hterm p,
    ← ENNReal.ofReal_sum_of_nonneg fun p _ => div_nonneg (mul_nonneg (hm R p).le
      (inv_pos.mpr (hw p)).le) hn.le,
    ← ENNReal.ofReal_inv_of_pos hsum, chargedPhiAtShares_apply,
    ← Finset.sum_div, inv_div]

/-- **The least fixed point agrees**: on a productive skeleton, at a positive
charge and unnormalised shares, the least fixed point of the countable charged operator is the
finite solved charge read in `[0, ∞]`. -/
theorem chargedLfp_toCountableSkeleton (hprod : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (G.toCountableSkeleton).chargedLfp (G.toCountableCharge γ)
        (G.toCountableShares m) =
      fun R => ENNReal.ofReal (G.chargedLfp γ m R) := by
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm
    hprod
  have hfix := chargedPhiAtShares_toCountableSkeleton hγ hm hΓ.1
  simp only [hΓ.2] at hfix
  have hle := OrderHom.lfp_le _ hfix.le
  refine le_antisymm hle fun R => ?_
  have hz : ∀ R, (G.toCountableSkeleton).chargedLfp (G.toCountableCharge γ)
      (G.toCountableShares m) R ≠ ⊤ :=
    fun R => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle R)
  have hzr : (fun R => ENNReal.ofReal ((G.toCountableSkeleton).chargedLfp
      (G.toCountableCharge γ) (G.toCountableShares m) R).toReal) =
      (G.toCountableSkeleton).chargedLfp (G.toCountableCharge γ)
        (G.toCountableShares m) :=
    funext fun R => ENNReal.ofReal_toReal (hz R)
  have hsup : G.IsSupersolution γ m fun R => ((G.toCountableSkeleton).chargedLfp
      (G.toCountableCharge γ) (G.toCountableShares m) R).toReal := by
    refine ⟨fun R => ENNReal.toReal_nonneg, fun R => ?_⟩
    have h1 := congrFun (chargedPhiAtShares_toCountableSkeleton hγ hm
      fun R => ENNReal.toReal_nonneg (a := (G.toCountableSkeleton).chargedLfp
        (G.toCountableCharge γ) (G.toCountableShares m) R)) R
    rw [hzr, CountableSkeleton.chargedPhiAtShares_chargedLfp] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (chargedPhiAtShares_nonneg (fun R p => (hm R p).le)
      (fun R p => (hγ R p).le) (fun _ => ENNReal.toReal_nonneg) R)] at h2
    exact h2.ge
  calc ENNReal.ofReal (G.chargedLfp γ m R)
      ≤ ENNReal.ofReal ((G.toCountableSkeleton).chargedLfp
          (G.toCountableCharge γ) (G.toCountableShares m) R).toReal :=
        ENNReal.ofReal_le_ofReal
          (ChargedSolveDynamics.le_of_isSupersolution hγ hm hΓ hsup R)
    _ = _ := ENNReal.ofReal_toReal (hz R)

/-- **The least fixed point is a solved charge** of the countable skeleton: on a productive
skeleton, at a positive charge and unnormalised shares, the finite solved
charge read in `[0, ∞]` is finite, positive and fixed by the countable charged operator. -/
theorem isSolvedCharge_toCountableSkeleton (hprod : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (G.toCountableSkeleton).IsSolvedCharge (G.toCountableCharge γ)
      (G.toCountableShares m) fun R => ENNReal.ofReal (G.chargedLfp γ m R) where
  pos R := by
    have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
      hm hprod
    rw [ENNReal.ofReal_pos, ← hΓ.2 R]
    exact chargedPhiAtShares_pos hm fun p => prodCharge_pos_of_pos_charge hγ hΓ.1 p
  ne_top _ := ENNReal.ofReal_ne_top
  fixed := by
    rw [← chargedLfp_toCountableSkeleton hprod hγ hm]
    exact CountableSkeleton.chargedPhiAtShares_chargedLfp _ _

/-! ### The pricing output, the chart, the charge per node, the mean matrix -/

/-- **The pricing output agrees**: at a positive charge, nonnegative shares and a nonnegative
vector, the countable pricing output `m_p·x(R)/(n_R·γ_x(p))` is the finite one read in
`[0, ∞]`. -/
theorem pricingOutput_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : ∀ R p, 0 ≤ m R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S)
    (R : V) (p : G.Production R) :
    (G.toCountableSkeleton).pricingOutput (G.toCountableCharge γ)
        (G.toCountableShares m) (fun S => ENNReal.ofReal (x S)) R p =
      ENNReal.ofReal (G.pricingOutput γ m x R p) := by
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  have hw := prodCharge_pos_of_pos_charge hγ hx p
  rw [CountableSkeleton.pricingOutput_apply, prodCharge_toCountableSkeleton
    (fun R p => (hγ R p).le) hx, pricingOutput_apply,
    toCountableShares_apply,
    ENNReal.ofReal_div_of_pos (mul_pos hn hw), ENNReal.ofReal_mul hn.le,
    ENNReal.ofReal_mul (hm R p), ENNReal.ofReal_natCast,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (G.n_ne_zero R)))
      (Or.inl (ENNReal.natCast_ne_top _))]
  ring

/-- **The chart agrees**: on a productive skeleton, at a positive charge and
unnormalised shares, the countable pricing output at the countable least fixed point is the
finite chart read in `[0, ∞]`. -/
theorem pricingOutput_chargedLfp_toCountableSkeleton
    (hprod : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (R : V) (p : G.Production R) :
    (G.toCountableSkeleton).pricingOutput (G.toCountableCharge γ)
        (G.toCountableShares m) ((G.toCountableSkeleton).chargedLfp
          (G.toCountableCharge γ) (G.toCountableShares m)) R p =
      ENNReal.ofReal (G.chart γ m R p) := by
  rw [chargedLfp_toCountableSkeleton hprod hγ hm, chart_eq,
    pricingOutput_toCountableSkeleton hγ (fun R p => (hm R p).le)
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm
        hprod).1]

/-- **The charge per node agrees**: at a nonnegative function in place of the charge and nonnegative
rows, the countable charge per node `Σ_p Q(p|R)·γ(p)` is the finite one read in `[0, ∞]`. -/
theorem chargePerNode_toCountableSkeleton {γ Q : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (hQ : ∀ R p, 0 ≤ Q R p) :
    (G.toCountableSkeleton).chargePerNode (G.toCountableCharge γ)
        (fun R p => ENNReal.ofReal (Q R p)) =
      fun R => ENNReal.ofReal (G.chargePerNode γ Q R) := by
  funext R
  rw [CountableSkeleton.chargePerNode_apply, tsum_fintype, chargePerNode_apply,
    ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hQ R p) (hγ R p)]
  exact Finset.sum_congr rfl fun p _ => (ENNReal.ofReal_mul (hQ R p)).symm

/-- **The mean matrix agrees**: at nonnegative rows, the countable mean matrix
`Σ_p Q(p|R)·c_p(S)` is the finite mean matrix read in `[0, ∞]`. -/
theorem meanMatrix_toCountableSkeleton {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) :
    (G.toCountableSkeleton).meanMatrix (fun R p => ENNReal.ofReal (Q R p)) =
      NonnegKernel.ofMatrix (G.meanMatrix Q) := by
  funext R S
  rw [CountableSkeleton.meanMatrix_apply, tsum_fintype, NonnegKernel.ofMatrix_apply,
    meanMatrix_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hQ R p)
      (Nat.cast_nonneg _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul (hQ R p), ENNReal.ofReal_natCast]
  rfl

/-- **The real matrix of the countable mean matrix is the finite mean matrix**: at nonnegative rows,
the countable mean matrix read as a real matrix is the finite mean matrix. -/
theorem toMatrix_meanMatrix_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) :
    NonnegKernel.toMatrix ((G.toCountableSkeleton).meanMatrix
      (fun R p => ENNReal.ofReal (Q R p))) = G.meanMatrix Q := by
  rw [meanMatrix_toCountableSkeleton hQ, NonnegKernel.toMatrix_ofMatrix (G.meanMatrix_nonneg hQ)]

/-! ### Laws, the family of a law, the expected charge of a law -/

variable (G) in
/-- **A proper law as a law of the countable skeleton**: its rows read in `[0, ∞]`, each a
probability row because the finite rows are proper. -/
def toProperLaw (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    (G.toCountableSkeleton).ProperLaw where
  productionLaw R := ⟨fun p => ENNReal.ofReal (Q R p), ENNReal.summable.hasSum_iff.mpr (by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun p _ => hQ.1 R p, hQ.2 R,
      ENNReal.ofReal_one])⟩

/-- The rows of the countable law read from a proper law `Q` are those of `Q` read in `[0, ∞]`. -/
@[simp]
theorem rows_toProperLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    (G.toProperLaw Q hQ).rows = fun R p => ENNReal.ofReal (Q R p) := rfl

/-- A strictly positive proper law is a strictly positive law of the countable skeleton. -/
theorem IsPositiveLaw.isPositiveLaw_toProperLaw {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQ' : G.IsPositiveLaw Q) :
    CountableSkeleton.IsPositiveLaw (G.toProperLaw Q hQ) :=
  fun R p => ENNReal.ofReal_pos.mpr (hQ' R p)

/-- **The family of a law agrees**: at a nonnegative function in place of the charge, a proper law
and a positive vector `y`, the countable family `Q(p|R)·γ_y(p)/y(R)` is the countable shares of the
finite family `n_R·Q(p|R)·γ_y(p)/y(R)`. -/
theorem lawFamily_toCountableSkeleton {γ Q : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    (hQ : G.IsProperLaw Q) {y : V → ℝ} (hy : ∀ R, 0 < y R) :
    (G.toCountableSkeleton).lawFamily (G.toCountableCharge γ) (G.toProperLaw Q hQ)
        (fun R => ENNReal.ofReal (y R)) =
      G.toCountableShares fun R p => G.n R * Q R p * G.prodChargeFun γ y R p / y R := by
  funext R p
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  have hy0 : ∀ S, 0 ≤ y S := fun S => (hy S).le
  have hw : 0 ≤ G.prodCharge γ y p :=
    add_nonneg (hγ R p) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S))
  rw [CountableSkeleton.lawFamily_apply, prodCharge_toCountableSkeleton hγ hy0,
    toCountableShares_apply, prodChargeFun_apply, mul_assoc,
    ENNReal.ofReal_div_of_pos (hy R), ENNReal.ofReal_mul hn.le,
    ENNReal.ofReal_mul (hQ.1 R p), ENNReal.ofReal_natCast]
  change ENNReal.ofReal (Q R p) * _ / _ = _
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc _ = ((G.n R : ℝ≥0∞) * (G.n R : ℝ≥0∞)⁻¹) * (ENNReal.ofReal (Q R p) *
        ENNReal.ofReal (G.prodCharge γ y p) * (ENNReal.ofReal (y R))⁻¹) := by
        rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (G.n_ne_zero R)) (ENNReal.natCast_ne_top
            _),
          one_mul]
    _ = _ := by simp only [Skeleton.prodCharge]; ring

/-- **The expected charge of a law agrees below spectral radius one**: at a nonnegative function in
place of the charge and nonnegative rows of a subcritical law, the potential `Σ_k M_Q^k d^γ_Q` of
the countable skeleton is the finite expected charge read in `[0, ∞]`. -/
theorem expectedCharge_toCountableSkeleton [DecidableEq V]
    {γ Q : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) (hQ : ∀ R p, 0 ≤ Q R p)
    (hsub : G.IsSubcriticalLaw Q) :
    (G.toCountableSkeleton).expectedCharge (G.toCountableCharge γ)
        (fun R p => ENNReal.ofReal (Q R p)) =
      fun R => ENNReal.ofReal (G.expectedCharge γ Q R) := by
  rw [CountableSkeleton.expectedCharge, meanMatrix_toCountableSkeleton hQ,
    chargePerNode_toCountableSkeleton hγ hQ]
  exact NonnegKernel.potential_ofMatrix_of_spectralRadius_lt_one (G.meanMatrix_nonneg hQ)
    (fun R => Finset.sum_nonneg fun p _ => mul_nonneg (hQ R p) (hγ R p)) hsub

/-- **Finite expected charge is subcriticality**: on a skeleton, at a positive
charge and a proper law, the countable expected charge of the law is finite at every rule exactly
when the law is subcritical; otherwise it is `⊤` at some rule. -/
theorem hasFiniteExpectedCharge_toCountableSkeleton_iff [DecidableEq V]
    {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) :
    (G.toCountableSkeleton).HasFiniteExpectedCharge (G.toCountableCharge γ)
        (fun R p => ENNReal.ofReal (Q R p)) ↔ G.IsSubcriticalLaw Q := by
  have hM := G.meanMatrix_nonneg hQ.1
  have hd : ∀ R, 0 ≤ G.chargePerNode γ Q R :=
    fun R => Finset.sum_nonneg fun p _ => mul_nonneg (hQ.1 R p) (hγ R p).le
  have hterm : ∀ R k, 0 ≤ ((G.meanMatrix Q ^ k).mulVec (G.chargePerNode γ Q)) R :=
    fun R k => Matrix.mulVec_nonneg (Matrix.pow_apply_nonneg hM k) hd R
  rw [G.isSubcriticalLaw_iff_summable_chargePerNode hγ hQ]
  refine forall_congr' fun R => ?_
  rw [CountableSkeleton.expectedCharge_apply, meanMatrix_toCountableSkeleton hQ.1,
    chargePerNode_toCountableSkeleton (fun R p => (hγ R p).le) hQ.1]
  simp only [NonnegKernel.ofMatrix_pow hM, NonnegKernel.ofMatrix_smul
    (Matrix.pow_apply_nonneg hM _) hd]
  change ∑' k, ((((G.meanMatrix Q ^ k).mulVec (G.chargePerNode γ Q)) R).toNNReal : ℝ≥0∞) ≠ ⊤ ↔ _
  rw [ENNReal.tsum_coe_ne_top_iff_summable_coe]
  simp only [Real.coe_toNNReal _ (hterm R _)]

/-- **The exact read-off agrees**: on a skeleton, at a positive charge and a proper
subcritical law, the countable exact read-off is the countable shares of the finite read-off
`n_R·Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)`. -/
theorem chartInv_toCountableSkeleton [DecidableEq V] {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    (G.toCountableSkeleton).chartInv (G.toCountableCharge γ) (G.toProperLaw Q hQ) =
      G.toCountableShares (G.chartInv γ Q) := by
  have hdoor := expectedCharge_toCountableSkeleton (fun R p => (hγ R p).le) hQ.1 hsub
  have hpos : ∀ R, 0 < G.expectedCharge γ Q R := fun R => by
    have h := CountableSkeleton.expectedCharge_pos
      (IsPositiveCharge.isPositiveCharge_toCountableCharge hγ) (G.toProperLaw Q hQ) R
    rw [rows_toProperLaw, hdoor] at h
    exact ENNReal.ofReal_pos.mp h
  rw [CountableSkeleton.chartInv, rows_toProperLaw, hdoor,
    lawFamily_toCountableSkeleton (fun R p => (hγ R p).le) hQ hpos]
  rfl


/-! ### The tree system and the finishing probabilities -/

/-- **The tree system agrees**: at nonnegative rows and a nonnegative vector `s`, the countable
tree system `Σ_p Q(p|R)·Π_S s(S)^{c_p(S)}` is the finite generating map read in `[0, ∞]`. -/
theorem generatingMap_toCountableSkeleton {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) {s : V → ℝ} (hs : ∀ S, 0 ≤ s S) :
    (G.toCountableSkeleton).generatingMap (fun R p => ENNReal.ofReal (Q R p))
        (fun S => ENNReal.ofReal (s S)) =
      fun R => ENNReal.ofReal (G.generatingMap Q s R) := by
  funext R
  have hprod : ∀ p : G.Production R, 0 ≤ ∏ S, s S ^ G.mult R p S :=
    fun p => Finset.prod_nonneg fun S _ => pow_nonneg (hs S) _
  rw [CountableSkeleton.generatingMap_apply, tsum_fintype, generatingMap,
    ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hQ R p) (hprod p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul (hQ R p), ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (hs S) _,
    Finsupp.prod_fintype _ _ fun S => pow_zero _]
  congr 1
  exact Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (hs S) _).symm

/-- **The finishing probabilities agree**: on a skeleton, at a proper law, the least
fixed point of the countable tree system is the finite finishing probabilities read in `[0, ∞]`. -/
theorem extinctionVector_toCountableSkeleton {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) :
    (G.toCountableSkeleton).extinctionVector (fun R p => ENNReal.ofReal (Q R p)) =
      fun R => ENNReal.ofReal (G.extinctionVector Q R) := by
  have hq0 : ∀ R, 0 ≤ G.extinctionVector Q R := fun R => by
    rw [extinctionVector_eq_toReal_mass hQ]
    exact ENNReal.toReal_nonneg
  have hfix : G.generatingMap Q (G.extinctionVector Q) = G.extinctionVector Q := funext fun R => by
    rw [generatingMap]
    exact (extinctionVector_eq_sum hQ R).symm
  have hfix' := generatingMap_toCountableSkeleton hQ.1 hq0
  rw [hfix] at hfix'
  have hle := OrderHom.lfp_le _ hfix'.le
  refine le_antisymm hle fun R => ?_
  have hit : ∀ k, ((G.toCountableSkeleton).generatingMap
      (fun R p => ENNReal.ofReal (Q R p)))^[k] 0 =
      fun R => ENNReal.ofReal ((G.generatingMap Q)^[k] 0 R) := by
    intro k
    induction k with
    | zero => funext R; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        generatingMap_toCountableSkeleton hQ.1
          fun S => (CertifiedDecisions.generatingMap_iterate_le_mass hQ k S).1]
  have hbelow : ∀ k, ((G.toCountableSkeleton).generatingMap
      (fun R p => ENNReal.ofReal (Q R p)))^[k] 0 ≤
      (G.toCountableSkeleton).extinctionVector (fun R p => ENNReal.ofReal (Q R p)) := by
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ((OrderHom.monotone _) ih).trans (OrderHom.map_lfp _).le
  have hfin : (G.toCountableSkeleton).extinctionVector (fun R p => ENNReal.ofReal (Q R p)) R ≠
      ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle R)
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).mpr ?_
  rw [extinctionVector_apply]
  refine ciSup_le fun k => ?_
  have h := hbelow k R
  rw [hit k] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h

/-! ### What the image always satisfies -/

/-- **A positive charge has a charge floor** on the countable skeleton: finitely many
productions attain their least charge. -/
theorem IsPositiveCharge.hasChargeFloor_toCountableCharge {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    (G.toCountableSkeleton).HasChargeFloor (G.toCountableCharge γ) := by
  obtain ⟨c, hc, hle⟩ := hγ.exists_floor
  exact ⟨c.toNNReal, Real.toNNReal_pos.mpr hc, fun R p => Real.toNNReal_le_toNNReal (hle R p)⟩

/-- **(RF) holds at all real shares**: at a positive charge every rule floor
`(Σ_p (m_p/n_R)/γ(p))⁻¹` of the countable skeleton is positive, the rule having finitely many
productions; no hypothesis on the shares. -/
theorem IsPositiveCharge.hasPositiveRuleFloor_toCountableSkeleton
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (m : G.ProdFun) :
    (G.toCountableSkeleton).HasPositiveRuleFloor (G.toCountableCharge γ)
      (G.toCountableShares m) := by
  intro R
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.div_ne_top
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top (Nat.cast_ne_zero.mpr (G.n_ne_zero R)))
    (ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr (hγ R p)).ne')

/-- The countable skeleton has finitely many productions at each rule. -/
theorem hasFiniteProductions_toCountableSkeleton :
    (G.toCountableSkeleton).HasFiniteProductions :=
  fun R => (inferInstance : Finite (G.Production R))

/-- The countable skeleton has boundedly many references per production: finitely many
productions. -/
theorem hasBoundedRefs_toCountableSkeleton :
    (G.toCountableSkeleton).HasBoundedRefs := by
  let f : (Σ R, G.Production R) → ℕ :=
    fun x => (G.toCountableSkeleton).refCount (R := x.1) x.2
  refine ⟨Finset.univ.sup f, fun R p => ?_⟩
  exact Finset.le_sup (f := f) (Finset.mem_univ ⟨R, p⟩)


/-- **A share vector is an exact profile on the countable skeleton**: on a productive skeleton,
at a positive charge and a share vector, the harmonic part at the least fixed point
of the countable charged operator vanishes, the mean matrix of the chart being subcritical. -/
theorem IsShareVector.isExactProfile_toCountableShares
    (hprod : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) :
    (G.toCountableSkeleton).IsExactProfile (G.toCountableCharge γ)
      (G.toCountableShares m) := by
  classical
  have hsol := isSolvedCharge_toCountableSkeleton hprod hγ hm.1
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1
    hprod
  obtain ⟨hQ, -, hsub⟩ := ChargedChartBijection.chart_mem hprod hγ hm
  have hM := G.meanMatrix_nonneg hQ.1
  have hx := CountableSkeleton.eq_chargePerNode_add_meanMatrix_smul_pricingOutput
    (hγ.isPositiveCharge_toCountableCharge)
    (hm.isShareProfile_toCountableShares).isClosedShareProfile hsol.ne_top
  have hpo : (G.toCountableSkeleton).pricingOutput (G.toCountableCharge γ)
      (G.toCountableShares m) (fun R => ENNReal.ofReal (G.chargedLfp γ m R)) =
      fun R p => ENNReal.ofReal (G.chart γ m R p) := by
    funext R p
    rw [chart_eq, pricingOutput_toCountableSkeleton hγ (fun R p => (hm.1 R p).le) hΓ.1]
  rw [hpo, meanMatrix_toCountableSkeleton hQ.1] at hx
  have hexc : (NonnegKernel.ofMatrix (G.meanMatrix (G.chart γ m))).IsExcessive
      fun S => ENNReal.ofReal (G.chargedLfp γ m S) := le_add_self.trans_eq hx.symm
  rw [CountableSkeleton.isExactProfile_iff, chargedLfp_toCountableSkeleton hprod hγ
    hm.1, CountableSkeleton.harmonicPart, hpo, meanMatrix_toCountableSkeleton hQ.1,
    NonnegKernel.harmonicPart_eq_zero_iff_tendsto hexc]
  intro R
  simp only [NonnegKernel.ofMatrix_pow hM, NonnegKernel.ofMatrix_smul
    (Matrix.pow_apply_nonneg hM _) hΓ.1]
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal ?_
  rw [show (0 : ℝ) = ∑ S, 0 * G.chargedLfp γ m S by simp]
  exact tendsto_finsetSum _ fun S _ =>
    ((Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub R S).tendsto_atTop_zero).mul_const _

end Skeleton

namespace Skeleton

section

variable {V : Type} [Fintype V] {G : Skeleton V}

/-- The rows of a strictly positive proper law, read on the countable skeleton, have no zero entry.
-/
theorem toProperLaw_rows_ne_zero {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hpos : G.IsPositiveLaw P) (R : V) (p : (G.toCountableSkeleton).Production R) :
    (G.toProperLaw P hP).rows R p ≠ 0 := by
  rw [rows_toProperLaw]
  exact (ENNReal.ofReal_pos.mpr (hpos R p)).ne'

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The tree-system iterates agree**: on a skeleton, at a proper law, the `n`-th
iterate from `0` of the countable tree system of the law read on `G.toCountableSkeleton` is the
finite iterate read in `[0, ∞]`. -/
theorem generatingMap_iterate_zero_toProperLaw {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (n : ℕ) :
    ((G.toCountableSkeleton).generatingMap (G.toProperLaw Q hQ).rows)^[n] 0 =
      fun R => ENNReal.ofReal ((G.generatingMap Q)^[n] 0 R) := by
  induction n with
  | zero => funext R; simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rows_toProperLaw,
        generatingMap_toCountableSkeleton hQ.1
          fun S => (CertifiedDecisions.generatingMap_iterate_le_mass hQ n S).1]

end

end Skeleton

end PricedGrammars

end
