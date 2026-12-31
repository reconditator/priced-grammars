/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Pricing.ShareScaleChart
import PricedGrammars.ChargedOperator.SubcriticalCertificate
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingGenerations
import PricedGrammars.DerivationLaw.Visitation.LawVisits

/-!
# The discounted expected charge read depth by depth

Let `Q` be a proper law on a skeleton, `γ` a charge, `M_Q` the mean matrix and `d^γ_Q` the charge
per node (`Skeleton.chargePerNode`). For a share scale `𝔰 > ρ(M_Q)` the discounted expected charge
`Γ̄^{γ,𝔰}_Q` is the Neumann series `Σ_k 𝔰^{−(k+1)} M_Q^k d^γ_Q`
(`Skeleton.hasSum_discountedExpectedCharge`). When every derivation finishes, this module reads
that series on the derivations themselves: `Γ̄^{γ,𝔰}_Q(R)` is the expectation, over a complete
derivation from `R` drawn from the rows `Q`, of the charge collected at its nodes, generation `k`
discounted by `𝔰^{−(k+1)}`.

## Main results

* `Skeleton.tsum_derivMass_mul_discounted_nodeStat` — at a rule `R` from which the rows law has
  total mass one, at a nonnegative function `γ` in place of the charge, the expected discounted
  node charge equals `ENNReal.ofReal (Γ̄^{γ,𝔰}_Q(R))` for every `𝔰 > ρ(M_Q)`.
* `Skeleton.discountedExpectedCharge_eq_tsum_generations` — on a productive skeleton, at
  a proper strictly positive law with `ρ(M_Q) ≤ 1` and a positive charge, the same identity at
  every rule.

## Modeling decisions

* **The law on finite derivations is the rows law** `G.rowsLaw Q hQ`: a complete derivation `τ`
  carries `DerivationLaw.derivMass` (the product of `Q` over its internal nodes); sums are taken
  in `ℝ≥0∞` over complete derivations only, so the identity holds at `ρ(M_Q) = 1` as well.
* **Generations** are read by `DerivationLaw.nodeStat r τ k`, the sum of `r(p_u)` over the nodes of
  depth `k` of `τ` (the root at depth `0`), at `r = ofReal ∘ γ`.
* Total mass one at every rule of a productive skeleton, at strictly positive rows with
  `ρ(M_Q) ≤ 1`, is `Skeleton.mass_rowsLaw_eq_one_of_realRadius_le_one`.

## Scope

* The rule-wise result assumes total mass one at the rule; on a productive skeleton at strictly
  positive rows, a supercritical law has a rule that finishes with probability below one
  (`Skeleton.forall_extinctionVector_eq_one_iff`), and nothing is claimed there.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The discounted expected charge by generation, at a rule that finishes**: when the rows law of
a proper law `Q` has total mass one from `R`, at a nonnegative function `γ` in place of the charge
and a share scale `𝔰 > ρ(M_Q)`, `M_Q` the mean matrix, the expected charge collected over a
derivation from `R`, generation `k` discounted by `𝔰^{−(k+1)}`, is `Γ̄^{γ,𝔰}_Q(R)`. -/
theorem tsum_derivMass_mul_discounted_nodeStat {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hmass : DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) {𝔰 : ℝ}
    (h𝔰 : (G.meanMatrix Q).realRadius < 𝔰) :
    ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
        ∑' k : ℕ, ENNReal.ofReal ((𝔰 ^ (k + 1))⁻¹) *
          DerivationLaw.nodeStat (fun T p => ENNReal.ofReal (γ T p)) τ k =
      ENNReal.ofReal (G.discountedExpectedCharge γ Q 𝔰 R) := by
  have hd0 : ∀ S, 0 ≤ G.chargePerNode γ Q S := fun S =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hQ.1 S p) (hγ S p)
  have h𝔰0 : 0 < 𝔰 := lt_of_le_of_lt (Matrix.realRadius_nonneg _) h𝔰
  have hswap : ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
        ∑' k : ℕ, ENNReal.ofReal ((𝔰 ^ (k + 1))⁻¹) *
          DerivationLaw.nodeStat (fun T p => ENNReal.ofReal (γ T p)) τ k =
      ∑' k : ℕ, ENNReal.ofReal ((𝔰 ^ (k + 1))⁻¹) *
        DerivationLaw.depthStat (G.rowsLaw Q hQ) (fun T p => ENNReal.ofReal (γ T p)) k R := by
    rw [show (∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
        ∑' k : ℕ, ENNReal.ofReal ((𝔰 ^ (k + 1))⁻¹) *
          DerivationLaw.nodeStat (fun T p => ENNReal.ofReal (γ T p)) τ k) =
        ∑' τ : G.Derivation R, ∑' k : ℕ, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
          (ENNReal.ofReal ((𝔰 ^ (k + 1))⁻¹) *
          DerivationLaw.nodeStat (fun T p => ENNReal.ofReal (γ T p)) τ k) from
        tsum_congr fun τ => ENNReal.tsum_mul_left.symm, ENNReal.tsum_comm]
    refine tsum_congr fun k => ?_
    rw [DerivationLaw.depthStat, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun τ => by rw [mul_left_comm]
  rw [hswap]
  have hpow0 : ∀ k S, 0 ≤ (G.meanMatrix Q ^ k) R S := fun k S => by
    rw [← meanMatrix_prodProb_rowsLaw hQ, SubcriticalCertificate.meanMatrix_pow_apply]
    exact NNReal.coe_nonneg _
  have hterm : ∀ k : ℕ, ENNReal.ofReal ((𝔰 ^ (k + 1))⁻¹) *
      DerivationLaw.depthStat (G.rowsLaw Q hQ) (fun T p => ENNReal.ofReal (γ T p)) k R =
      ENNReal.ofReal ((𝔰 ^ (k + 1))⁻¹ * ((G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q) R) := by
    intro k
    rw [LawVisitation.depthStat_eq_of_mass_eq_one _ _ k hmass]
    have hsr : DerivationLaw.statRowMean (G.rowsLaw Q hQ) (fun T p => ENNReal.ofReal (γ T p)) =
        fun S => ENNReal.ofReal (G.chargePerNode γ Q S) :=
      funext fun S => DerivationLaw.statRowMean_ofAssignment hγ hQ.1 hQ.2 S
    rw [hsr, ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg h𝔰0.le _))]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => mul_nonneg (hpow0 k S) (hd0 S))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [lawMeanMatrix_rowsLaw_pow_apply hQ, ENNReal.ofReal_mul (hpow0 k S)]
  simp_rw [hterm]
  have hs := hasSum_discountedExpectedCharge γ hQ.1 h𝔰 R
  have hnn : ∀ k : ℕ, 0 ≤ (𝔰 ^ (k + 1))⁻¹ * ((G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q) R :=
    fun k => mul_nonneg (inv_nonneg.2 (pow_nonneg h𝔰0.le _))
      (Finset.sum_nonneg fun S _ => mul_nonneg (hpow0 k S) (hd0 S))
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs.summable, hs.tsum_eq]

/-- **The discounted expected charge by generation.** On a productive skeleton, at a proper strictly
positive law `Q` with `ρ(M_Q) ≤ 1`, `M_Q` the mean matrix, and a positive charge `γ`, for every
share scale `𝔰 > ρ(M_Q)` and every rule `R`, `Γ̄^{γ,𝔰}_Q(R)` is the expected charge collected over a
derivation from `R`, generation `k` discounted by `𝔰^{−(k+1)}`. -/
theorem discountedExpectedCharge_eq_tsum_generations (G : Skeleton V)
    (hG : G.Productive) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1) :
    ∀ 𝔰 : ℝ, (G.meanMatrix Q).realRadius < 𝔰 → ∀ R,
      ∑' τ : G.Derivation R, DerivationLaw.derivMass (G.rowsLaw Q hQ) τ *
        ∑' k : ℕ, ENNReal.ofReal ((𝔰 ^ (k + 1))⁻¹) *
          DerivationLaw.nodeStat (fun T p => ENNReal.ofReal (γ T p)) τ k =
        ENNReal.ofReal (G.discountedExpectedCharge γ Q 𝔰 R) := fun _ h𝔰 R =>
  tsum_derivMass_mul_discounted_nodeStat (fun R p => (hγ R p).le) hQ
    (mass_rowsLaw_eq_one_of_realRadius_le_one hG hQ hQpos hρ R) h𝔰

end Skeleton

end PricedGrammars
