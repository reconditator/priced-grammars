/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.MaskShares
public import PricedGrammars.StructureChange.KeptRestriction
import PricedGrammars.Charge.PreconditionAdmissible
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ChargedUnproductiveDivergence
import PricedGrammars.Pricing.PreconditionPricing
import PricedGrammars.Pricing.UnnormalizedSharePricing
import PricedGrammars.StructureChange.KeptPresentation

/-!
# Masks at a general charge: the gate, the from-zero solve and the production-count-kept convention

A mask keeps, at every rule, a set `A R` of productions, nonempty at every rule: a kept set
(`Skeleton.KeptSet`). The restricted grammar `G_A = G.maskSub A` carries the inherited charge
`G.maskCharge γ A`. This file
proves what the mask operation does with a grammar at a general positive charge:

* when `G_A` is productive, preconditioning `G_A` at the start rule gives an admissible grammar,
  positive shares on the survivors summing to the full production count `n_R` rescale to a share
  vector of `G_A`, and the operator of `G_A` at the rescaled shares is the operator with numerator
  `n_R` and the unrescaled shares on the survivors;
* when `G_A` is not productive, no share vector of `G_A` has a nonnegative fixed point;
* the production-count-kept convention (numerator `n_R`, unit shares on the survivors) is the
  operator of `G_A` at the unnormalised shares `k_R/n_R`: on a productive `G_A` it has a unique
  nonnegative fixed point `Γ̄^A`, its induced law is proper, positive on the survivors and
  subcritical, and `Γ̄^A − Γ̄^γ_{P^A} = Σ_k M^k·ζ` with `ζ(R) = (1 − k_R/n_R)·Γ̄^A(R)`, positive
  exactly at the rules from which a rule with a removed production is reachable under the law; on a
  non-productive `G_A` it has no nonnegative fixed point and every fair iteration from `0` diverges
  at the non-productive rules;
* the same holds at every share vector `m`, and on a productive `G_A` at every positive `m` whose
  kept part sums to at most `n_R`: the shares on the survivors need not be equal, and
  `ζ(R) = (1 − (Σ_{p ∈ A R} m_p)/n_R)·Γ̄^A(R)`.

## Main results

* `Skeleton.maskSub_precondition_admissible_and_shares` — at an admissible grammar, preconditioning
  `G_A` at the start gives an admissible grammar and positive survivor shares summing to `n_R`
  rescale to a share vector of `G_A`, with the gate read only on the rules the start rule still
  reaches in `G_A`.
* `Skeleton.not_exists_isNonnegFixedPoint_maskSub_precondition` — the refusal read on
  the preconditioned `G_A` of a kept set `A`.
* `Skeleton.maskSub_precondition_isAdmissibleGrammar_iff` — the formation statement, along every
  family `A` of productions at an admissible grammar: the mask is not refused (`IsMaskRefused`)
  exactly when the restriction along `A` at the start is formed, admissible at the restricted
  charge, and keeps every rule the start reaches through productions of `A`.
* `Skeleton.exists_usedReaches_eq_empty_of_isMaskRefused` — the refusal on the
  production-count-kept operator, forming nothing: along every family, at a positive charge and
  shares positive on the family summing to at most `n_R`, a refused mask admits a nonnegative
  fixed point on the rules reached along the family only through a reached rule at which the
  family keeps no production.
* `Skeleton.existsUnique_productionCountKeptPhi_fixedPoint_of_maskProductive`,
  `Skeleton.productionCountKeptChargedLfp_fixedPoint_of_maskProductive`,
  `MaskChargeLimit.productionCountKeptPhi_productionCountKeptChargedLfp_of_maskProductive` —
  along every family through which every rule is productive (`Skeleton.MaskProductive`; such a
  family is a kept set, `Skeleton.isKeptSet_of_maskProductive`), at a positive charge: the
  production-count-kept operator has a unique nonnegative fixed point, and its solved charges are
  one.
* `Skeleton.existsUnique_productionCountKeptPhi_fixedPoint`,
  `Skeleton.isProperLaw_productionCountKeptLaw`,
  `Skeleton.productionCountKeptLaw_pos_of_mem`,
  `Skeleton.isSubcriticalLaw_productionCountKeptLaw`,
  `Skeleton.productionCountKeptChargedLfp_sub_expectedCharge_eq`,
  `Skeleton.productionCountKeptChargedLfp_sub_expectedCharge_pos_iff`,
  `Skeleton.productionCountKeptChargedLfp_eq_expectedCharge` — at a positive charge,
  a kept set and a productive `G_A`: the production-count-kept operator has a unique
  nonnegative fixed point, its law is proper, positive on the survivors and subcritical, and the
  over-report is the Neumann sum of `ζ`, positive exactly where a removed production is
  reachable under the law.
* `Skeleton.not_exists_productionCountKeptPhi_fixedPoint`,
  `Skeleton.tendsto_maskSub_chargedIter_maskMult_atTop` — on a non-productive `G_A`, at a
  positive charge, the operator has no nonnegative fixed point and every fair iteration at the
  unnormalised shares `k_R/n_R` from `0` diverges at every non-productive rule.
* `ImportedLaw.maskExtend_supportRestrict_self`, `ImportedLaw.meanMatrix_supportRestrict` —
  extending a nonnegative law back from its support by zero returns it, so the mean matrix does
  not see the support restriction.
* `ImportedLaw.sum_supportRestrict` — the law's row over its support (the support of a proper
  law is a kept set, `Skeleton.IsProperLaw.support`) still sums to one.
* `Skeleton.chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult` — **the reduction**: at
  a nonnegative boundary point of the share simplex whose support is a kept set the operator
  `Φ_{γ,m̄}` is the operator of the face at `faceMult m̄`; with
  `Skeleton.isNonnegFixedPoint_maskSub_faceMult_iff`,
  `Skeleton.isSupersolution_maskSub_faceMult_iff`,
  `Skeleton.maskChargedLfp_faceShares_eq_chargedLfp` and
  `Skeleton.maskLaw_faceShares_eq_chart` the fixed points, the supersolutions, the from-zero
  solve and the chart at the boundary point are the face's own.
* `Skeleton.chargedPhiAtShares_le_productionCountKeptPhi` — dropping the productions outside a
  family, on which a dominated family is positive at every rule, raises the
  operator.
* `Skeleton.HasProductiveSupport` — nonnegative shares, normalized or not, leave a positive share
  at every rule and the productions of positive share form a productive skeleton;
  `Skeleton.HasProductiveSupport.isNonnegFixedPoint_chargedLfp`,
  `Skeleton.HasProductiveSupport.chargedLfp_eq_of_isNonnegFixedPoint` — the from-zero solve is
  then the unique nonnegative fixed point.
* `Skeleton.isNonnegFixedPoint_chargedLfp_of_isClosedShare`,
  `Skeleton.chargedLfp_eq_of_isNonnegFixedPoint_of_isClosedShare`,
  `Skeleton.chargedLfp_le_of_isSupersolution_of_isClosedShare`,
  `Skeleton.productive_maskSub_of_isNonnegFixedPoint` — above a productive face the
  from-zero solve at the boundary point is the unique nonnegative fixed point and the least
  supersolution, and conversely a nonnegative fixed point there forces the face productive.
* `Skeleton.productionCountKeptChargedLfp_fixedPoint` — at a positive charge and a productive `G_A`,
  the production-count-kept solved charges of a kept set are a nonnegative fixed point.
* `Skeleton.productionCountKeptLaw_theory_of_isShareVector` — the production-count-kept convention
  at a positive charge and any share vector: on a productive `G_A` one nonnegative fixed point, a
  law proper, positive on the survivors and subcritical, the over-report `Σ_k M^k·ζ`, positive
  exactly at the rules from which a rule with a removed production is reachable under the law; on a
  non-productive `G_A` no nonnegative fixed point, and divergence from `0`.
* `Skeleton.productionCountKeptLaw_theory_of_sum_le` — the productive half at positive shares whose
  kept part sums to at most `n_R` at every rule, the over-report positive exactly at the rules from
  which a rule whose kept part sums to less than `n_R` is reachable;
  `Skeleton.sum_maskSubShares_maskRestrict`, `Skeleton.sum_maskSubShares_maskRestrict_le`,
  `Skeleton.productionCountKeptExcess_eq`, `Skeleton.sum_kept_lt_iff_exists_notMem` — the sums of
  the rescaled shares, the formula for `ζ`, and when a kept part sums to less than `n_R`.

## Modeling decisions

* **Masks are kept sets.** Every masked grammar `G.maskSub A` here is formed on a kept set
  `A : G.KeptSet`; a support `G.supportMask m` enters as the kept set `G.supportOf m hA`, with
  the row hypothesis `hA : G.IsKeptSet (G.supportMask m)` where only nonnegativity of `m` is
  assumed, and through `Skeleton.IsClosedShare.support` or `Skeleton.IsProperLaw.support` where
  the point is a closed share vector or a proper law. The production-count-kept operator, its
  solve and its law read the kept set as its plain family.
* **The mask then the pruning along an arbitrary family is the restriction along it.** Along a
  family `A` that may keep nothing at some rule, no masked grammar is formed: the mask's refusal
  `Skeleton.IsMaskRefused` and the restriction `Skeleton.restrictToKept` along `A` are read
  instead, and the refusal's content on the solve is read on the production-count-kept operator,
  which needs no grammar. At a rule that keeps no production of `A`, that
  operator's sum is empty and its value is zero.
* **Extension by zero of an external law.** A law on the productions of `G_A` is read on `G`
  through
  the `maskExtend`; that its mean matrix, charge vector, accumulated charge and subcriticality
  do not see the removed productions is read from `PricedGrammars.Pricing.MaskShares`.
* **The production-count-kept convention is an operator of `G_A` at unnormalised shares**, at
  `k_R/n_R` (the `maskMult`), which sum to `k_R²/n_R ≤ k_R`: the solve theory at positive
  unnormalised shares, the theory of subnormalised shares, and the defect identity at subnormalised
  shares are read there.
* **Reachability under the law** is `Relation.ReflTransGen` of the positive entries of the mean
  matrix of the production-count-kept law, so a rule with a removed production is reachable from
  itself.

## Scope

Every result on the existence or absence of a fixed point assumes a positive charge; the law's
positivity, subcriticality and over-report assume a kept set. Along a family that keeps nothing at
some rule the masked grammar is not formed, so the gate with its shares, the divergence of the
iteration and the statements on `G_A` are not stated for it here. The refusal on the
production-count-kept operator concludes a reached rule keeping no production, not the absence of a
fixed point. The over-report is read only where the kept shares sum to at most `n_R` at every rule.
No rate of convergence, no bound on the size of the over-report and no statement at a nonpositive
charge is made. No probability row is formed, edited or normalised: every law is the output of the
solved charges.
-/

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V) (A : G.KeptSet)

/-! ### The gate -/

/-- **A mask whose surviving reach derives passes the gate.** For an admissible grammar at start
rule `s` and a kept set `A` such that every rule the start rule still reaches in `G_A` derives in
`G_A`: preconditioning `G_A` at `s` gives an admissible grammar at the restricted inherited charge;
and positive shares `m'` on the survivors summing to the full production count `n_R` rescale to a
share vector of `G_A` at which the operator of `G_A` is the operator with numerator `n_R` and the
shares `m'` on the survivors. The gate is read only on the reach: a rule the mask cuts off from `s`
is an orphan and is no ground for refusal.

Kept, though the proof does not read it: `x ≥ 0`. The two operators act on states, which are `≥ 0`.
-/
theorem maskSub_precondition_admissible_and_shares (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hgate : ∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) :
    ((G.maskSub A).precondition s).IsAdmissibleGrammar ((G.maskSub A).reachStart s)
      ((G.maskSub A).restrictProdFun s (G.maskCharge γ A)) ∧
    ∀ m' : (G.maskSub A).ProdFun, G.IsMaskShare A m' →
      (G.maskSub A).IsShareVector (G.maskSubShares A m') ∧
      ∀ x : V → ℝ, 0 ≤ x →
        (G.maskSub A).chargedPhiAtShares (G.maskCharge γ A) (G.maskSubShares A m') x =
          G.productionCountKeptPhi γ (G.maskExtend A m') A x :=
  ⟨(G.maskSub A).isAdmissibleGrammar_precondition s
      hgate (fun R _ p => hadm.charge_pos R p.1),
    fun m' hm' => ⟨G.isShareVector_maskSubShares A hm',
      fun x _ => congrFun (G.chargedPhiAtShares_maskSub_maskSubShares A γ m') x⟩⟩

/-- **A mask whose surviving reach contains a rule that is not productive is refused**, read on
the masked grammar of a kept set `A`. At a charge positive on every production, if some rule the
start rule still reaches in `G_A` does not derive in `G_A`, then no share vector of the
preconditioned `G_A` admits a nonnegative fixed point of the operator of the preconditioned `G_A`
at the restricted inherited charge: the mask is not priced. Along an arbitrary family the refusal
is the formation statement `Skeleton.maskSub_precondition_isAdmissibleGrammar_iff` with its
companion on the production-count-kept operator,
`Skeleton.exists_usedReaches_eq_empty_of_isMaskRefused`. -/
theorem not_exists_isNonnegFixedPoint_maskSub_precondition (s : V)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hfail : ∃ R, (G.maskSub A).Reach s R ∧ ¬ (G.maskSub A).IsProductive R) :
    ∀ m'' : ((G.maskSub A).precondition s).ProdFun,
      ((G.maskSub A).precondition s).IsShareVector m'' →
      ¬ ∃ Γ : {R : V // R ∈ (G.maskSub A).reachSet s} → ℝ,
        ((G.maskSub A).precondition s).IsNonnegFixedPoint
          ((G.maskSub A).restrictProdFun s (G.maskCharge γ A)) m'' Γ :=
  (G.maskSub A).not_exists_isNonnegFixedPoint_precondition s (fun R p => hγ R p.1) hfail

/-- **The refusal on the production-count-kept operator, forming nothing.** Along an arbitrary
family `F` of productions, at a charge positive on every production and shares positive on `F`
summing over `F R` to at most the production count `n_R`: if the mask is refused at `s` (a rule
reached from `s` through productions of `F` does not derive within `F`), then a nonnegative fixed
point of the production-count-kept operator on the rules reached along `F` exists only through a
reached rule at which `F` keeps no production, where the operator takes its empty-sum value. So
along a family keeping a production at every rule reached from `s`, a refused mask has no
nonnegative fixed point of the operator. -/
theorem exists_usedReaches_eq_empty_of_isMaskRefused (F : ∀ R, Finset (G.Production R))
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : ∀ R, ∀ p ∈ F R, 0 < m R p)
    (hsum : ∀ R, ∑ p ∈ F R, m R p ≤ G.n R) {s : V} (href : G.IsMaskRefused F s) {Γ : V → ℝ}
    (hΓ0 : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ F T) s R → 0 ≤ Γ R)
    (hΓ : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ F T) s R →
      G.productionCountKeptPhi γ m F Γ R = Γ R) :
    ∃ R, CountFlow.UsedReaches G (fun T q => q ∈ F T) s R ∧ F R = ∅ := by
  classical
  by_contra hne
  push Not at hne
  set N := Finset.univ.filter fun R =>
    CountFlow.UsedReaches G (fun T q => q ∈ F T) s R ∧ ¬ G.IsMaskProductive F R with hNdef
  have hN : N.Nonempty := by
    obtain ⟨R, hR, hg⟩ := href
    exact ⟨R, by simp [hNdef, hR, hg]⟩
  obtain ⟨R₀, hR₀N, hmin⟩ := N.exists_min_image Γ hN
  have hR₀ : CountFlow.UsedReaches G (fun T q => q ∈ F T) s R₀ ∧ ¬ G.IsMaskProductive F R₀ := by
    simpa [hNdef] using hR₀N
  obtain ⟨c, hc, hcγ⟩ := hγ.exists_floor
  have hy : 0 < c + Γ R₀ := add_pos_of_pos_of_nonneg hc (hΓ0 R₀ hR₀.1)
  have key : ∀ p ∈ F R₀, c + Γ R₀ ≤ G.prodCharge γ Γ p := by
    intro p hp
    obtain ⟨S, hS, hSg⟩ : ∃ S, G.mult R₀ p S ≠ 0 ∧ ¬ G.IsMaskProductive F S := by
      by_contra h
      push Not at h
      exact hR₀.2 (.step p hp h)
    have hSr : CountFlow.UsedReaches G (fun T q => q ∈ F T) s S := hR₀.1.step p hp hS
    have hSN : S ∈ N := by simp [hNdef, hSr, hSg]
    have hterm : ∀ T ∈ Finset.univ, 0 ≤ (G.mult R₀ p T : ℝ) * Γ T := fun T _ => by
      by_cases hT : G.mult R₀ p T = 0
      · simp [hT]
      · exact mul_nonneg (Nat.cast_nonneg _) (hΓ0 T (hR₀.1.step p hp hT))
    have h1 : Γ S ≤ (G.mult R₀ p S : ℝ) * Γ S :=
      le_mul_of_one_le_left (hΓ0 S hSr) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hS))
    have h2 := Finset.single_le_sum hterm (Finset.mem_univ S)
    simp only [prodCharge]
    linarith [hcγ R₀ p, hmin S hSN]
  obtain ⟨q, hq⟩ := hne R₀ hR₀.1
  have hpc : ∀ p ∈ F R₀, 0 < G.prodCharge γ Γ p := fun p hp => hy.trans_le (key p hp)
  have hD : 0 < ∑ p ∈ F R₀, m R₀ p * (G.prodCharge γ Γ p)⁻¹ :=
    Finset.sum_pos (fun p hp => mul_pos (hm R₀ p hp) (inv_pos.2 (hpc p hp))) ⟨q, hq⟩
  have hyD : (c + Γ R₀) * ∑ p ∈ F R₀, m R₀ p * (G.prodCharge γ Γ p)⁻¹ ≤ G.n R₀ := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (hsum R₀)
    rw [mul_left_comm]
    refine mul_le_of_le_one_right (hm R₀ p hp).le ?_
    rw [← div_eq_mul_inv]
    exact (div_le_one (hpc p hp)).2 (key p hp)
  have hfix := hΓ R₀ hR₀.1
  rw [productionCountKeptPhi_apply _ _ _ _ _] at hfix
  have hle := (le_div_iff₀ hD).2 hyD
  rw [hfix] at hle
  linarith

/-! ### The production-count-kept convention -/

variable [DecidableEq V]

omit [DecidableEq V] in
/-- **The production-count-kept operator at unit shares is the operator of `G_A` at the unnormalised
shares `k_R/n_R`**: its nonnegative fixed points are exactly the fixed points of `G_A` at the
inherited charge and `G.maskMult A`. -/
theorem productionCountKeptPhi_fixedPoint_iff (γ : G.ProdFun) (Γ : V → ℝ) :
    ((∀ R, 0 ≤ Γ R) ∧ ∀ R, G.productionCountKeptPhi γ G.equalShares A Γ R = Γ R) ↔
      (G.maskSub A).IsNonnegFixedPoint (G.maskCharge γ A) (G.maskMult A) Γ := by
  rw [G.productionCountKeptPhi_equalShares A γ]
  rfl

omit [DecidableEq V] in
/-- **The production-count-kept solved charges at unit shares are a fixed point of `G_A` at the
unnormalised shares `k_R/n_R`**, at a positive charge, when `G_A` is productive. -/
theorem isNonnegFixedPoint_maskMult_productionCountKeptChargedLfp (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hP : (G.maskSub A).Productive) :
    (G.maskSub A).IsNonnegFixedPoint (G.maskCharge γ A) (G.maskMult A)
      (G.productionCountKeptChargedLfp γ G.equalShares A) := by
  rw [productionCountKeptChargedLfp_eq_chargedLfp,
    maskSubShares_maskRestrict_equalShares]
  exact ChargedLfp.isNonnegFixedPoint_chargedLfp
    (G.isPositiveCharge_maskCharge γ hγ A) (G.maskMult_pos A) hP

omit [DecidableEq V] in
/-- **The production-count-kept law at unit shares is the extension by zero of a pricing output of
`G_A`**: the output at the inherited charge, the unnormalised shares `k_R/n_R` and the
production-count-kept from-zero solve. -/
theorem productionCountKeptLaw_equalShares_eq_maskExtend (γ : G.ProdFun) :
    G.productionCountKeptLaw γ G.equalShares A =
      G.maskExtend A ((G.maskSub A).pricingOutput (G.maskCharge γ A) (G.maskMult A)
        (G.productionCountKeptChargedLfp γ G.equalShares A)) := by
  rw [productionCountKeptLaw_eq_maskExtend, maskSubShares_maskRestrict_equalShares]

omit [DecidableEq V] in
/-- **On a productive `G_A` the production-count-kept operator has exactly one nonnegative fixed
point**, at a positive charge and unit shares. -/
theorem existsUnique_productionCountKeptPhi_fixedPoint (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hP : (G.maskSub A).Productive) :
    ∃! W : V → ℝ, (∀ R, 0 ≤ W R) ∧ ∀ R, G.productionCountKeptPhi γ G.equalShares A W R = W R := by
  have hfp := G.isNonnegFixedPoint_maskMult_productionCountKeptChargedLfp A γ hγ hP
  exact ⟨G.productionCountKeptChargedLfp γ G.equalShares A,
    (G.productionCountKeptPhi_fixedPoint_iff A γ _).2 hfp, fun Γ hΓ =>
      ChargedSolveDynamics.isNonnegFixedPoint_unique (G.isPositiveCharge_maskCharge γ hγ A)
        (G.maskMult_pos A) ((G.productionCountKeptPhi_fixedPoint_iff A γ Γ).1 hΓ) hfp⟩

omit [DecidableEq V] in
/-- **On a productive `G_A` the production-count-kept law is proper**, at a positive charge, unit
shares and a kept set `A`. -/
theorem isProperLaw_productionCountKeptLaw (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hP : (G.maskSub A).Productive) :
    G.IsProperLaw (G.productionCountKeptLaw γ G.equalShares A) := by
  rw [G.productionCountKeptLaw_equalShares_eq_maskExtend A γ]
  exact G.isProperLaw_maskExtend A (UnnormalizedSharePricing.isProperLaw_pricingOutput
    (G.isPositiveCharge_maskCharge γ hγ A) (G.maskMult_pos A)
    (G.isNonnegFixedPoint_maskMult_productionCountKeptChargedLfp A γ hγ hP))

omit [DecidableEq V] in
/-- **On a productive `G_A` the production-count-kept law is positive on the survivors**, on a
skeleton, at a positive charge, unit shares and a kept set `A`. -/
theorem productionCountKeptLaw_pos_of_mem (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hP : (G.maskSub A).Productive) (R : V)
    (p : G.Production R) (hp : p ∈ A R) : 0 < G.productionCountKeptLaw γ G.equalShares A R p := by
  rw [G.productionCountKeptLaw_equalShares_eq_maskExtend A γ, G.maskExtend_of_mem A _ hp]
  exact UnnormalizedSharePricing.pricingOutput_pos (G.isPositiveCharge_maskCharge γ hγ A)
      (G.maskMult_pos A)
    (G.isNonnegFixedPoint_maskMult_productionCountKeptChargedLfp A γ hγ hP) R ⟨p, hp⟩

/-- **On a productive `G_A` the production-count-kept law is subcritical**, at a positive charge,
unit shares and a kept set `A`. -/
theorem isSubcriticalLaw_productionCountKeptLaw (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hP : (G.maskSub A).Productive) :
    G.IsSubcriticalLaw (G.productionCountKeptLaw γ G.equalShares A) := by
  rw [G.productionCountKeptLaw_equalShares_eq_maskExtend A γ, isSubcriticalLaw_maskExtend_iff]
  exact UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput (G.isPositiveCharge_maskCharge
      γ hγ A)
    (G.maskMult_pos A) (G.sum_maskMult_le A)
    (G.isNonnegFixedPoint_maskMult_productionCountKeptChargedLfp A γ hγ hP)

/-- **The over-report of the production-count-kept convention is a Neumann sum.** At a positive
charge, unit shares, a kept set `A` and a productive `G_A`: `Γ̄^A − Γ̄^γ_{P^A} = Σ_k M^k·ζ` with `M`
the mean matrix of `P^A` and `ζ` the over-report source. -/
theorem productionCountKeptChargedLfp_sub_expectedCharge_eq
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hP : (G.maskSub A).Productive) (R : V) :
    G.productionCountKeptChargedLfp γ G.equalShares A R -
        G.expectedCharge γ (G.productionCountKeptLaw γ G.equalShares A) R =
      (G.meanMatrix (G.productionCountKeptLaw γ G.equalShares A)).neumannSolve
        (G.productionCountKeptExcess γ G.equalShares A) R := by
  rw [G.productionCountKeptExcess_equalShares A γ,
    G.productionCountKeptLaw_equalShares_eq_maskExtend A γ, expectedCharge_maskExtend,
    meanMatrix_maskExtend]
  exact UnnormalizedSharePricing.sub_expectedCharge_pricingOutput_eq_neumannSolve
    (G.isPositiveCharge_maskCharge γ hγ A) (G.maskMult_pos A) (G.sum_maskMult_le A)
    (G.isNonnegFixedPoint_maskMult_productionCountKeptChargedLfp A γ hγ hP) R

/-- **Where the production-count-kept convention over-reports.** On a skeleton, at a positive
charge, unit shares, a kept set `A` and a productive `G_A`: `Γ̄^A(R) − Γ̄^γ_{P^A}(R) > 0` iff a rule
with a production outside `A` is reachable from `R` along positive entries of the mean matrix of
`P^A`. -/
theorem productionCountKeptChargedLfp_sub_expectedCharge_pos_iff
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hP : (G.maskSub A).Productive) (R : V) :
    0 < G.productionCountKeptChargedLfp γ G.equalShares A R -
        G.expectedCharge γ (G.productionCountKeptLaw γ G.equalShares A) R ↔
      ∃ S, Relation.ReflTransGen
          (fun R S => 0 < G.meanMatrix (G.productionCountKeptLaw γ G.equalShares A) R S) R S ∧
        ∃ p : G.Production S, p ∉ A S := by
  have hγA : (G.maskSub A).IsPositiveCharge (G.maskCharge γ A) := fun R p => hγ R p.1
  have hfp := G.isNonnegFixedPoint_maskMult_productionCountKeptChargedLfp A γ hγ hP
  have hΓpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγA (G.maskMult_pos A) hfp
  have hζ_nonneg : ∀ S, 0 ≤ G.productionCountKeptExcess γ G.equalShares A S := fun S => by
    rw [productionCountKeptExcess_apply]
    refine mul_nonneg (sub_nonneg.2 ?_) (hfp.1 S)
    simp only [equalShares, unitCharge, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact div_le_one_of_le₀ (Nat.cast_le.2 (G.maskDeg_le_n A S)) (Nat.cast_nonneg _)
  have hζ_pos : ∀ S,
      0 < G.productionCountKeptExcess γ G.equalShares A S ↔ ∃ p : G.Production S, p ∉ A S :=
    fun S => by
      rw [productionCountKeptExcess_apply, mul_pos_iff_of_pos_right (hΓpos S), sub_pos]
      simp only [equalShares, unitCharge, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hn : (0 : ℝ) < G.n S := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero S))
      rw [div_lt_one hn, Nat.cast_lt]
      change (A S).card < Fintype.card (G.Production S) ↔ _
      rw [Finset.card_lt_iff_ne_univ, Ne, Finset.eq_univ_iff_forall]
      push Not
      rfl
  have hsubcrit := G.isSubcriticalLaw_productionCountKeptLaw A γ hγ hP
  have hproper := G.isProperLaw_productionCountKeptLaw A γ hγ hP
  have hsum : ∀ i j, Summable fun k =>
      (G.meanMatrix (G.productionCountKeptLaw γ G.equalShares A) ^ k) i j :=
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsubcrit
  have hM : ∀ i j, 0 ≤ G.meanMatrix (G.productionCountKeptLaw γ G.equalShares A) i j :=
    G.meanMatrix_nonneg hproper.1
  rw [G.productionCountKeptChargedLfp_sub_expectedCharge_eq A γ hγ hP R,
    neumannSolve_pos_iff_exists_reflTransGen hM hsum hζ_nonneg R]
  exact exists_congr fun S => and_congr_right fun _ => hζ_pos S

/-- **Where no removed production is reachable, the production-count-kept convention is exact.** On
a skeleton, at a positive charge, unit shares, a kept set `A` and a productive `G_A`: if no rule
with a production outside `A` is reachable from `R` along positive entries of the mean matrix of
`P^A`, then `Γ̄^A(R) = Γ̄^γ_{P^A}(R)`. -/
theorem productionCountKeptChargedLfp_eq_expectedCharge (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hP : (G.maskSub A).Productive) (R : V)
    (hno : ¬ ∃ S, Relation.ReflTransGen
          (fun R S => 0 < G.meanMatrix (G.productionCountKeptLaw γ G.equalShares A) R S) R S ∧
        ∃ p : G.Production S, p ∉ A S) :
    G.productionCountKeptChargedLfp γ G.equalShares A R =
      G.expectedCharge γ (G.productionCountKeptLaw γ G.equalShares A) R := by
  have hle := UnnormalizedSharePricing.expectedCharge_pricingOutput_le
      (G.isPositiveCharge_maskCharge γ hγ A)
    (G.maskMult_pos A) (G.sum_maskMult_le A)
    (G.isNonnegFixedPoint_maskMult_productionCountKeptChargedLfp A γ hγ hP) R
  refine le_antisymm (sub_nonpos.1 (not_lt.1 fun h =>
    hno ((G.productionCountKeptChargedLfp_sub_expectedCharge_pos_iff A γ hγ hP R).1
      h))) ?_
  rw [G.productionCountKeptLaw_equalShares_eq_maskExtend A γ, expectedCharge_maskExtend]
  exact hle

omit [DecidableEq V] in
/-- **On a non-productive `G_A` the production-count-kept operator has no nonnegative fixed point**,
at a positive charge and unit shares. -/
theorem not_exists_productionCountKeptPhi_fixedPoint (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (hnP : ¬ (G.maskSub A).Productive) :
    ¬ ∃ Γ : V → ℝ, (∀ R, 0 ≤ Γ R) ∧ ∀ R, G.productionCountKeptPhi γ G.equalShares A Γ R = Γ R := by
  classical
  have hγA : (G.maskSub A).IsPositiveCharge (G.maskCharge γ A) := fun R p => hγ R p.1
  rintro ⟨Γ, hΓ⟩
  have hΓA := (G.productionCountKeptPhi_fixedPoint_iff A γ Γ).1 hΓ
  obtain ⟨R, hR⟩ := not_forall.1 hnP
  have htend := tendsto_chargedIter_atTop_of_sum_le hγA (G.maskMult_pos A)
    (fun S _ => G.sum_maskMult_le A S) (U := fun _ => Finset.univ) isFair_const_univ (x₀ := 0)
    (fun _ => le_rfl) hR
  obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop (Γ R)).exists
  exact absurd (ChargedSolveDynamics.chargedIter_le_of_isSupersolution hγA (G.maskMult_pos A)
    hΓA.isSupersolution (fun _ => le_rfl) hΓA.1 t R) (not_le.2 ht)

/-- **Every fair iteration of `G_A` at the unnormalised shares `k_R/n_R` diverges at a
non-productive rule**, from `0`, at a positive charge. -/
theorem tendsto_maskSub_chargedIter_maskMult_atTop (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (U : ℕ → Finset V) (hU : Skeleton.IsFair U) (R : V)
    (hR : ¬ (G.maskSub A).IsProductive R) :
    Tendsto (fun t => (G.maskSub A).chargedIter (G.maskCharge γ A) (G.maskMult A) U 0 t R)
      atTop atTop :=
  tendsto_chargedIter_atTop_of_sum_le (G.isPositiveCharge_maskCharge γ hγ A)
    (G.maskMult_pos A) (fun S _ => G.sum_maskMult_le A S) hU (fun _ => le_rfl) hR

end Skeleton

/-! ### The reduction of a boundary point to its face -/

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The reduction at a general charge.** At a nonnegative boundary point of the share simplex the
operator `Φ_{γ,m̄}` IS the operator of the face `G_A`, `A = supp(m̄)`, at the inherited charge and
the shares `m'_p = (k_R/n_R)·m̄_p` (a share vector of the face when `m̄` is a closed share vector,
`Skeleton.isShareVector_faceMult`): the productions of share zero contribute nothing, and the
surviving count replaces the full out-degree exactly as the rescaling prescribes. The support is
read as a kept set (it keeps a production at every rule). -/
theorem chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult (γ mbar : G.ProdFun)
    (hA : G.IsKeptSet (G.supportMask mbar)) (hmbar : ∀ R (p : G.Production R), 0 ≤ mbar R p) :
    G.chargedPhiAtShares γ mbar =
      (G.maskSub (G.supportOf mbar hA)).chargedPhiAtShares
        (G.maskCharge γ (G.supportOf mbar hA)) (G.faceMult mbar hA) := by
  have hface : G.maskSubShares (G.supportOf mbar hA)
      (G.maskRestrict (G.supportOf mbar hA) mbar) = G.faceMult mbar hA := rfl
  rw [← hface,
    G.chargedPhiAtShares_maskSub_maskSubShares_maskRestrict (G.supportOf mbar hA) γ mbar]
  funext x R
  simp only [chargedPhiAtShares, productionCountKeptPhi, coe_supportOf]
  rw [G.sum_supportMask_mul_eq mbar hmbar fun p => (G.prodCharge γ x p)⁻¹]

/-- **The reduction at a closed share vector**, read at a state: the operator at the boundary
point and the face's operator agree at every state. -/
theorem chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult_of_isClosedShare (γ mbar
    : G.ProdFun)
    (hmbar : G.IsClosedShare mbar) (x : V → ℝ) :
    G.chargedPhiAtShares γ mbar x =
      (G.maskSub hmbar.support).chargedPhiAtShares (G.maskCharge γ hmbar.support)
        (G.faceMult mbar hmbar.2.isKeptSet_supportMask) x :=
  congrFun (G.chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult γ mbar
    hmbar.2.isKeptSet_supportMask hmbar.1) x

/-- At a nonnegative boundary point whose support is a kept set a nonnegative fixed point of
`Φ_{γ,m̄}` is the same thing as a nonnegative fixed point of the face's own system. -/
theorem isNonnegFixedPoint_maskSub_faceMult_iff (γ mbar : G.ProdFun)
    (hA : G.IsKeptSet (G.supportMask mbar)) (hmbar : ∀ R (p : G.Production R), 0 ≤ mbar R p)
    {y : V → ℝ} :
    G.IsNonnegFixedPoint γ mbar y ↔
      (G.maskSub (G.supportOf mbar hA)).IsNonnegFixedPoint
        (G.maskCharge γ (G.supportOf mbar hA)) (G.faceMult mbar hA) y := by
  have h :=
      congrFun (congrFun (G.chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult γ
          mbar hA hmbar) y)
  exact ⟨fun hy => ⟨hy.1, fun R => (h R).symm.trans (hy.2 R)⟩,
    fun hy => ⟨hy.1, fun R => (h R).trans (hy.2 R)⟩⟩

/-- At a nonnegative boundary point whose support is a kept set a supersolution of `Φ_{γ,m̄}` is
the same thing as a supersolution of the face's own system. -/
theorem isSupersolution_maskSub_faceMult_iff (γ mbar : G.ProdFun)
    (hA : G.IsKeptSet (G.supportMask mbar)) (hmbar : ∀ R (p : G.Production R), 0 ≤ mbar R p)
    {y : V → ℝ} :
    G.IsSupersolution γ mbar y ↔
      (G.maskSub (G.supportOf mbar hA)).IsSupersolution
        (G.maskCharge γ (G.supportOf mbar hA)) (G.faceMult mbar hA) y := by
  have h :=
      congrFun (congrFun (G.chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult γ
          mbar hA hmbar) y)
  exact ⟨fun hy => ⟨hy.1, fun R => (h R).symm.trans_le (hy.2 R)⟩,
    fun hy => ⟨hy.1, fun R => (h R).trans_le (hy.2 R)⟩⟩

/-- **The face's from-zero solve is the solution read at the boundary point.** Since the two
operators agree, so do their from-zero suprema (at a nonnegative point whose support is a kept
set). -/
theorem maskChargedLfp_faceShares_eq_chargedLfp (γ mbar : G.ProdFun)
    (hA : G.IsKeptSet (G.supportMask mbar)) (hmbar : ∀ R (p : G.Production R), 0 ≤ mbar R p) :
    G.maskChargedLfp γ (G.supportOf mbar hA) (G.faceShares mbar hA)
        = G.chargedLfp γ mbar := by
  funext R
  rw [maskChargedLfp_faceShares, chargedLfp_apply,
    ← G.chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult γ mbar hA hmbar,
        ← chargedLfp_apply]

/-- **The face's pricing output extended by zero is the chart read at the boundary point.** Off the
support the boundary point's share is zero, so the chart already vanishes there (at a nonnegative
point whose support is a kept set). -/
theorem maskLaw_faceShares_eq_chart (γ mbar : G.ProdFun)
    (hA : G.IsKeptSet (G.supportMask mbar)) (hmbar : ∀ R (p : G.Production R), 0 ≤ mbar R p) :
    G.maskLaw γ (G.supportOf mbar hA) (G.faceShares mbar hA) = G.chart γ mbar := by
  have hW : G.productionCountKeptChargedLfp γ mbar (G.supportOf mbar hA)
      = G.chargedLfp γ mbar := by
    rw [productionCountKeptChargedLfp_eq_chargedLfp]
    exact G.maskChargedLfp_faceShares_eq_chargedLfp γ mbar hA hmbar
  have hlaw : G.maskLaw γ (G.supportOf mbar hA) (G.faceShares mbar hA)
      = G.productionCountKeptLaw γ mbar (G.supportOf mbar hA) := by
    rw [productionCountKeptLaw_eq_maskExtend,
        productionCountKeptChargedLfp_eq_chargedLfp]
    exact rfl
  rw [hlaw]
  funext R p
  by_cases hp : p ∈ G.supportMask mbar R
  · rw [G.productionCountKeptLaw_of_mem γ mbar (G.supportOf mbar hA) hp, hW, chart_eq]
    rfl
  · rw [G.productionCountKeptLaw_of_notMem γ mbar (G.supportOf mbar hA) hp,
      chart_eq, pricingOutput_apply,
      G.eq_zero_of_notMem_supportMask mbar hmbar hp, zero_mul, zero_div]

/-! ### A ceiling free of the approach parameter -/

/-- **Dropping the productions outside a family raises the operator.** If a nonnegative family
dominates, on a family `A` of productions, a family that is positive somewhere in `A` at every rule,
then the operator of the dominating family is below the production-count-kept operator of the
dominated one. Here `γ` is a positive charge, the dominated family `m'` is nonnegative on `A` and
the state `x` is nonnegative. -/
theorem chargedPhiAtShares_le_productionCountKeptPhi (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (A : ∀ R, Finset (G.Production R)) {m m' : G.ProdFun} (hm : ∀ R (p : G.Production R), 0 ≤ m R p)
    (hm' : ∀ R, ∀ p ∈ A R, 0 ≤ m' R p) (hle : ∀ R, ∀ p ∈ A R, m' R p ≤ m R p)
    (hpos : ∀ R, ∃ p ∈ A R, 0 < m' R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    G.chargedPhiAtShares γ m x R ≤ G.productionCountKeptPhi γ m' A x R := by
  obtain ⟨q, hqA, hq⟩ := hpos R
  have hcm : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
    ChargedSolveDynamics.prodCharge_pos hγ hx p
  have hD' : 0 < ∑ p ∈ A R, m' R p * (G.prodCharge γ x p)⁻¹ :=
    lt_of_lt_of_le (mul_pos hq (inv_pos.mpr (hcm q)))
      (Finset.single_le_sum
        (fun p hp => mul_nonneg (hm' R p hp) (inv_nonneg.mpr (hcm p).le)) hqA)
  have hDle : ∑ p ∈ A R, m' R p * (G.prodCharge γ x p)⁻¹
      ≤ ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ := by
    refine le_trans (Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right (hle R p hp) (inv_nonneg.mpr (hcm p).le)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ => mul_nonneg (hm R p) (inv_nonneg.mpr (hcm p).le)
  rw [chargedPhiAtShares_apply, G.productionCountKeptPhi_apply γ m' A x]
  gcongr

/-! ### The solution at a boundary point above a productive face -/

/-- **Shares with a productive support**: at every rule some production has a positive share, and
the skeleton of the productions with a positive share is productive. -/
def HasProductiveSupport (m : G.ProdFun) : Prop :=
  ∃ hA : G.IsKeptSet (G.supportMask m), (G.maskSub (G.supportOf m hA)).Productive

variable {G} in
/-- **The solved charge solves the pricing equation** at a positive charge and nonnegative shares
with a productive support, whatever the shares sum to. -/
theorem HasProductiveSupport.isNonnegFixedPoint_chargedLfp {γ m : G.ProdFun}
    (h : G.HasProductiveSupport m) (hγ : G.IsPositiveCharge γ) (hm : ∀ R p, 0 ≤ m R p) :
    G.IsNonnegFixedPoint γ m (G.chargedLfp γ m) := by
  obtain ⟨hA, hprod⟩ := h
  rw [G.isNonnegFixedPoint_maskSub_faceMult_iff γ m hA hm,
    ← G.maskChargedLfp_faceShares_eq_chargedLfp γ m hA hm]
  exact ChargedLfp.isNonnegFixedPoint_chargedLfp
    (G.isPositiveCharge_maskCharge γ hγ (G.supportOf m hA)) (G.faceMult_pos m hA) hprod

variable {G} in
/-- **Nothing else solves it**: at a positive charge and nonnegative shares with a productive
support every nonnegative fixed point is the solved charge. -/
theorem HasProductiveSupport.chargedLfp_eq_of_isNonnegFixedPoint {γ m : G.ProdFun}
    (h : G.HasProductiveSupport m) (hγ : G.IsPositiveCharge γ) (hm : ∀ R p, 0 ≤ m R p)
    {y : V → ℝ} (hy : G.IsNonnegFixedPoint γ m y) : G.chargedLfp γ m = y :=
  ChargedSolveDynamics.isNonnegFixedPoint_unique
    (G.isPositiveCharge_maskCharge γ hγ (G.supportOf m h.1)) (G.faceMult_pos m h.1)
    ((G.isNonnegFixedPoint_maskSub_faceMult_iff γ m h.1 hm).1
      (h.isNonnegFixedPoint_chargedLfp hγ hm))
    ((G.isNonnegFixedPoint_maskSub_faceMult_iff γ m h.1 hm).1 hy)

/-- **Above a productive face the solution at the boundary point is a fixed point.** Here `γ` is a
positive charge and the boundary point `mbar` is a closed share vector. -/
theorem isNonnegFixedPoint_chargedLfp_of_isClosedShare (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar)
    (hface : (G.maskSub hmbar.support).Productive) :
    G.IsNonnegFixedPoint γ mbar (G.chargedLfp γ mbar) :=
  HasProductiveSupport.isNonnegFixedPoint_chargedLfp ⟨_, hface⟩ hγ hmbar.1

/-- **Above a productive face the nonnegative fixed point at the boundary point is unique.** Here
`γ` is a positive charge and the boundary point `mbar` is a closed share vector. -/
theorem chargedLfp_eq_of_isNonnegFixedPoint_of_isClosedShare (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar)
    (hface : (G.maskSub hmbar.support).Productive) {y : V → ℝ}
    (hy : G.IsNonnegFixedPoint γ mbar y) : G.chargedLfp γ mbar = y :=
  HasProductiveSupport.chargedLfp_eq_of_isNonnegFixedPoint ⟨_, hface⟩ hγ hmbar.1 hy

/-- **Above a productive face the solution at the boundary point is the least supersolution.** Here
`γ` is a positive charge and the boundary point `mbar` is a closed share vector. -/
theorem chargedLfp_le_of_isSupersolution_of_isClosedShare (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar)
    (hface : (G.maskSub hmbar.support).Productive) {y : V → ℝ}
    (hy : G.IsSupersolution γ mbar y) (R : V) : G.chargedLfp γ mbar R ≤ y R :=
  ChargedSolveDynamics.le_of_isSupersolution
    (G.isPositiveCharge_maskCharge γ hγ hmbar.support) (G.faceMult_pos mbar _)
    ((G.isNonnegFixedPoint_maskSub_faceMult_iff γ mbar _ hmbar.1).1
      (G.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ mbar hmbar hface))
    ((G.isSupersolution_maskSub_faceMult_iff γ mbar _ hmbar.1).1 hy) R

/-- **A fixed point at the boundary forces the face productive.** If the charged operator at a
positive charge and a closed share vector `m̄` has a nonnegative fixed point, the skeleton masked to
the support of `m̄` is productive. -/
theorem productive_maskSub_of_isNonnegFixedPoint (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar) {y : V → ℝ}
    (hy : G.IsNonnegFixedPoint γ mbar y) : (G.maskSub hmbar.support).Productive :=
  ChargedSolveDynamics.productive_of_isNonnegFixedPoint
    (G.isPositiveCharge_maskCharge γ hγ hmbar.support)
    (G.isShareVector_faceMult mbar hmbar)
    ((G.isNonnegFixedPoint_maskSub_faceMult_iff γ mbar _ hmbar.1).1 hy)

end Skeleton

/-! ### The support subskeleton of an external law -/

namespace ImportedLaw

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Extending a law back from its support returns it.** Off the support a nonnegative law
vanishes, which is exactly the value extension by zero gives; the support is read as a kept set. -/
theorem maskExtend_supportRestrict_self {Q : G.ProdFun} (hA : G.IsKeptSet (G.supportMask Q))
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p) :
    G.maskExtend (G.supportOf Q hA) (G.supportRestrict Q Q hA) = Q := by
  classical
  funext R p
  by_cases h : p ∈ G.supportMask Q R
  · rw [G.maskExtend_of_mem _ _ h]; rfl
  · rw [maskExtend, dif_neg (show p ∉ (G.supportOf Q hA) R from h)]
    exact (le_antisymm (not_lt.1 ((G.mem_supportMask Q p).not.1 h)) (hQ0 R p)).symm

/-- **The mean matrix does not see the support restriction**: a nonnegative law whose support is
a kept set and its restriction to its own support have the same mean matrix. -/
theorem meanMatrix_supportRestrict {Q : G.ProdFun} (hA : G.IsKeptSet (G.supportMask Q))
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p) :
    (G.maskSub (G.supportOf Q hA)).meanMatrix (G.supportRestrict Q Q hA) = G.meanMatrix Q := by
  rw [← G.meanMatrix_maskExtend (G.supportOf Q hA) (G.supportRestrict Q Q hA),
    maskExtend_supportRestrict_self hA hQ0]

/-- **The row of a proper law over its support still sums to one**: the values it drops are
zero. -/
theorem sum_supportRestrict {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V} :
    ∑ p : (G.maskSub hQ.support).Production R,
      G.supportRestrict Q Q hQ.isKeptSet_supportMask R p = 1 := by
  classical
  rw [show (∑ p : (G.maskSub hQ.support).Production R,
      G.supportRestrict Q Q hQ.isKeptSet_supportMask R p)
      = ∑ p ∈ G.supportMask Q R, Q R p from Finset.sum_attach _ _]
  rw [Finset.sum_subset (Finset.subset_univ _) ?_]
  · exact hQ.2 R
  · intro p _ hp
    exact le_antisymm (not_lt.1 ((G.mem_supportMask Q p).not.1 hp)) (hQ.1 R p)

end ImportedLaw

open Filter Topology Asymptotics in
/-- **The production-count-kept operator only reads the charge on the kept set**: two charges that
agree on every kept production give the same operator. -/
theorem MaskChargeLimit.productionCountKeptPhi_congr {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun}
    {A : (R : V) → Finset (G.Production R)} {γ' : G.ProdFun} (h : ∀ (R : V), ∀ p ∈ A R, γ R p = γ' R
        p)
    (x : V → ℝ) (R : V) : G.productionCountKeptPhi γ m A x R
        = G.productionCountKeptPhi γ' m A x R := by
  have hsum : ∑ p ∈ A R, m R p * (G.prodCharge γ x p)⁻¹
      = ∑ p ∈ A R, m R p * (G.prodCharge γ' x p)⁻¹ :=
    Finset.sum_congr rfl fun p hp => by
      simp only [Skeleton.prodCharge, h R p hp]
  simp only [Skeleton.productionCountKeptPhi, hsum]

open Filter Topology Asymptotics in
/-- **The production-count-kept solved charge is a fixed point of the restricted skeleton's
operator** when every rule derives there. Here `γ` is a positive charge and `m` unnormalised shares.
-/
theorem MaskChargeLimit.isNonnegFixedPoint_productionCountKeptChargedLfp {V :
    Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun}
    {A : G.KeptSet} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hprod : (G.maskSub A).Productive) : (G.maskSub A).IsNonnegFixedPoint (G.maskCharge γ A)
    (G.maskSubShares A (G.maskRestrict A m)) (G.productionCountKeptChargedLfp γ m A) := by
  rw [G.productionCountKeptChargedLfp_eq_chargedLfp A γ m]
  exact ChargedLfp.isNonnegFixedPoint_chargedLfp
    (G.isPositiveCharge_maskCharge γ hγ A) (isUnnormalizedShares_maskSubShares_maskRestrict hm A)
        hprod

open Filter Topology Asymptotics in
/-- **The production-count-kept solved charge is a fixed point of the production-count-kept
operator** when every rule derives in the restricted skeleton. Here `γ` is a positive charge and `m`
unnormalised shares. -/
theorem MaskChargeLimit.productionCountKeptPhi_productionCountKeptChargedLfp {V :
    Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun}
    {A : G.KeptSet} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hprod : (G.maskSub A).Productive) : G.productionCountKeptPhi γ m A
        (G.productionCountKeptChargedLfp γ m A) =
    G.productionCountKeptChargedLfp γ m A := by
  funext R
  have h := (isNonnegFixedPoint_productionCountKeptChargedLfp hγ hm hprod).2 R
  rwa [G.chargedPhiAtShares_maskSub_maskSubShares_maskRestrict A γ m] at h

open Filter Topology Asymptotics in
/-- **Every nonnegative fixed point of the production-count-kept operator is the
production-count-kept from-zero solve**, at a positive charge, positive unnormalised shares and a
kept set `A`, on every skeleton. -/
theorem MaskChargeLimit.eq_productionCountKeptChargedLfp {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun}
    {A : G.KeptSet} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Y : V → ℝ} (hY0 : ∀ (R : V), (0 : ℝ) ≤ Y R) (hY : ∀ (R : V),
        G.productionCountKeptPhi γ m A Y R = Y R) :
    Y = G.productionCountKeptChargedLfp γ m A := by
  rw [G.productionCountKeptChargedLfp_eq_chargedLfp A γ m]
  refine (ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
    (G.isPositiveCharge_maskCharge γ hγ A) (isUnnormalizedShares_maskSubShares_maskRestrict hm A)
    ⟨hY0, fun R => ?_⟩).symm
  rw [G.chargedPhiAtShares_maskSub_maskSubShares_maskRestrict A γ m]
  exact hY R

/-- **The mask then the pruning is formed exactly when the mask is not refused** (the formation
statement), along every family `A` of productions. At an admissible grammar, the mask by `A` at the
start `s` is not refused (every rule reached from `s` through productions of `A` derives within
`A`) exactly when the restriction along `A` at `s` is formed (the start derives within `A`), is an
admissible grammar at the restricted charge, and keeps every rule reached from `s` through
productions of `A`: the pruning then removes only what the start does not reach. -/
theorem Skeleton.maskSub_precondition_isAdmissibleGrammar_iff {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (A : ∀ R, Finset (G.Production R)) :
    ¬ G.IsMaskRefused A s ↔ ∃ hs : G.IsMaskProductive A s,
      (G.restrictToKept A s hs).IsAdmissibleGrammar (G.keptStart A s hs)
          (G.keptProdFun A s hs γ) ∧
        ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R → R ∈ G.keptReachSet A s hs := by
  refine ⟨fun h => ?_, fun ⟨hs, _, hreach⟩ ⟨R, hR, hg⟩ =>
    hg (G.isMaskProductive_of_mem_keptReachSet A hs (hreach R hR))⟩
  have hs := G.isMaskProductive_of_not_isMaskRefused A h
  obtain ⟨hpre, hprod⟩ := restrictToKept_isPreconditioned_productive G A hs
  exact ⟨hs, ⟨hpre, hprod, fun R _ p => hadm.charge_pos R.1 p.1⟩, fun R hR =>
    (G.mem_keptReachSet A hs).2
      ((G.usedReaches_keptProductiveMask_iff_of_not_isMaskRefused A h).2 hR)⟩

open MeasureTheory in
open scoped ENNReal in
/-- On a kept set whose mask skeleton derives everywhere, at a positive charge and unit shares, the
production-count-kept solved charges are nonnegative and a fixed point of the production-count-kept
operator. -/
theorem Skeleton.productionCountKeptChargedLfp_fixedPoint {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (A : G.KeptSet)
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hP : (G.maskSub A).Productive) : (∀ (R : V), (0 :
    ℝ) ≤ G.productionCountKeptChargedLfp γ G.equalShares A R) ∧ ∀ (R : V),
    G.productionCountKeptPhi γ G.equalShares A (G.productionCountKeptChargedLfp γ G.equalShares
    A) R = G.productionCountKeptChargedLfp γ G.equalShares A R := by
  classical
  exact (productionCountKeptPhi_fixedPoint_iff G A γ _).2
    (isNonnegFixedPoint_maskMult_productionCountKeptChargedLfp G A γ hγ hP)

/-! ### The production-count-kept operator along an arbitrary family -/

/-- A family along which every rule is productive through its productions keeps a production at
every rule. -/
theorem Skeleton.isKeptSet_of_maskProductive {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {F : ∀ R, Finset (G.Production R)}
    (hP : G.MaskProductive F) : G.IsKeptSet F :=
  fun R => G.nonempty_unmasked_of_isMaskProductive F (hP R)

/-- **Along a family through which every rule is productive the production-count-kept operator has
exactly one nonnegative fixed point**, at a positive charge and unit shares; the family is
arbitrary, productivity read through its productions. -/
theorem Skeleton.existsUnique_productionCountKeptPhi_fixedPoint_of_maskProductive {V : Type*}
    [Fintype V] (G : PricedGrammars.Skeleton V) (F : ∀ R, Finset (G.Production R))
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hP : G.MaskProductive F) :
    ∃! W : V → ℝ, (∀ R, 0 ≤ W R) ∧ ∀ R, G.productionCountKeptPhi γ G.equalShares F W R = W R :=
  G.existsUnique_productionCountKeptPhi_fixedPoint ⟨F, isKeptSet_of_maskProductive hP⟩ γ hγ
    ((G.maskProductive_iff_maskSub_productive ⟨F, isKeptSet_of_maskProductive hP⟩).1 hP)

/-- **Along a family through which every rule is productive the production-count-kept solved charges
are a nonnegative fixed point of the production-count-kept operator**, at a positive charge and unit
shares; the family is arbitrary, productivity read through its productions. -/
theorem Skeleton.productionCountKeptChargedLfp_fixedPoint_of_maskProductive {V : Type*}
    [Fintype V] (G : PricedGrammars.Skeleton V) (F : ∀ R, Finset (G.Production R))
    (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hP : G.MaskProductive F) :
    (∀ R, 0 ≤ G.productionCountKeptChargedLfp γ G.equalShares F R) ∧ ∀ R,
      G.productionCountKeptPhi γ G.equalShares F
          (G.productionCountKeptChargedLfp γ G.equalShares F) R =
        G.productionCountKeptChargedLfp γ G.equalShares F R :=
  G.productionCountKeptChargedLfp_fixedPoint ⟨F, isKeptSet_of_maskProductive hP⟩ γ hγ
    ((G.maskProductive_iff_maskSub_productive ⟨F, isKeptSet_of_maskProductive hP⟩).1 hP)

/-- **Along a family through which every rule is productive the production-count-kept solved
charge is a fixed point of the production-count-kept operator**, at a positive charge and
positive unnormalised shares; the family is arbitrary, productivity read through its
productions. -/
theorem MaskChargeLimit.productionCountKeptPhi_productionCountKeptChargedLfp_of_maskProductive
    {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun}
    {F : ∀ R, Finset (G.Production R)} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hP : G.MaskProductive F) :
    G.productionCountKeptPhi γ m F (G.productionCountKeptChargedLfp γ m F) =
      G.productionCountKeptChargedLfp γ m F :=
  productionCountKeptPhi_productionCountKeptChargedLfp
    (A := ⟨F, Skeleton.isKeptSet_of_maskProductive hP⟩) hγ hm
    ((G.maskProductive_iff_maskSub_productive ⟨F, Skeleton.isKeptSet_of_maskProductive hP⟩).1 hP)

end PricedGrammars

namespace PricedGrammars.Skeleton

/-! ### Any shares on the kept productions -/

variable {V : Type*} [Fintype V] (G : Skeleton V) (A : G.KeptSet)

/-- The rescaled shares of a kept set sum, at every rule, to `k_R/n_R` times the kept shares. -/
theorem sum_maskSubShares_maskRestrict (m : G.ProdFun) (R : V) :
    ∑ p : (G.maskSub A).Production R, G.maskSubShares A (G.maskRestrict A m) R p =
      (G.maskDeg A R : ℝ) / (G.n R : ℝ) * ∑ p ∈ A R, m R p := by
  simp only [maskSubShares_apply, maskRestrict_apply]
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort (A R) fun p => m R p

variable {m : G.ProdFun}

/-- Shares whose kept part sums to at most `n_R` at every rule rescale to shares on the restricted
skeleton that sum to at most its production counts. -/
theorem sum_maskSubShares_maskRestrict_le (hle : ∀ R, ∑ p ∈ A R, m R p ≤ G.n R) (R : V) :
    ∑ p : (G.maskSub A).Production R, G.maskSubShares A (G.maskRestrict A m) R p ≤
      (G.maskSub A).n R := by
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  rw [sum_maskSubShares_maskRestrict, G.maskSub_n A, div_mul_eq_mul_div, div_le_iff₀ hn]
  exact mul_le_mul_of_nonneg_left (hle R) (Nat.cast_nonneg _)

/-- The over-report source of the production-count-kept operator is the defect of the rescaled
shares on the restricted skeleton. -/
theorem productionCountKeptExcess_eq (γ m : G.ProdFun) :
    G.productionCountKeptExcess γ m A = fun S =>
      (1 - (∑ p : (G.maskSub A).Production S, G.maskSubShares A (G.maskRestrict A m) S p) /
        ((G.maskSub A).n S : ℝ)) * G.productionCountKeptChargedLfp γ m A S := by
  funext S
  have hk : (G.maskDeg A S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h =>
    Fintype.card_ne_zero ((G.maskSub_n A S).trans h)
  rw [productionCountKeptExcess_apply, sum_maskSubShares_maskRestrict, G.maskSub_n A]
  congr 2
  field_simp

variable [DecidableEq V] {γ : G.ProdFun}

/-- **The production-count-kept pricing of a mask, at unnormalised shares**: let `γ` be a positive
charge, `m` positive on every production with `Σ_{p ∈ A(R)} m_p ≤ n_R` at every rule, and `A` a kept
set whose restricted skeleton is productive. The operator that keeps the original production counts
has exactly one nonnegative fixed point, `Γ`, the from-zero solve; the induced law on `A` is proper,
positive on `A` and subcritical; `Γ` minus the expected charge under that law is `Σ_k M^k ζ`, `M`
the mean matrix of the law and `ζ(R) = (1 − (Σ_{p ∈ A(R)} m_p)/n_R) Γ(R)`; and at a rule `R` the
difference is positive exactly when a rule `S` with `Σ_{p ∈ A(S)} m_p < n_S` is reachable from `R`
under the law, and is zero otherwise. -/
theorem productionCountKeptLaw_theory_of_sum_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hle : ∀ R, ∑ p ∈ A R, m R p ≤ G.n R)
    (hP : (G.maskSub A).Productive) :
    (∃! W : V → ℝ, (∀ R, 0 ≤ W R) ∧ ∀ R, G.productionCountKeptPhi γ m A W R = W R) ∧
    ((∀ R, 0 ≤ G.productionCountKeptChargedLfp γ m A R) ∧
      ∀ R, G.productionCountKeptPhi γ m A (G.productionCountKeptChargedLfp γ m A) R =
        G.productionCountKeptChargedLfp γ m A R) ∧
    G.IsProperLaw (G.productionCountKeptLaw γ m A) ∧
    (∀ R (p : G.Production R), p ∈ A R → 0 < G.productionCountKeptLaw γ m A R p) ∧
    G.IsSubcriticalLaw (G.productionCountKeptLaw γ m A) ∧
    (∀ R, G.productionCountKeptChargedLfp γ m A R -
        G.expectedCharge γ (G.productionCountKeptLaw γ m A) R =
      (G.meanMatrix (G.productionCountKeptLaw γ m A)).neumannSolve
        (G.productionCountKeptExcess γ m A) R) ∧
    ∀ R, (0 < G.productionCountKeptChargedLfp γ m A R -
          G.expectedCharge γ (G.productionCountKeptLaw γ m A) R ↔
        ∃ S, Relation.ReflTransGen
            (fun R S => 0 < G.meanMatrix (G.productionCountKeptLaw γ m A) R S) R S ∧
          ∑ p ∈ A S, m S p < G.n S) ∧
      ((¬ ∃ S, Relation.ReflTransGen
            (fun R S => 0 < G.meanMatrix (G.productionCountKeptLaw γ m A) R S) R S ∧
          ∑ p ∈ A S, m S p < G.n S) →
        G.productionCountKeptChargedLfp γ m A R =
          G.expectedCharge γ (G.productionCountKeptLaw γ m A) R) := by
  have hγA := G.isPositiveCharge_maskCharge γ hγ A
  have hmA := MaskChargeLimit.isUnnormalizedShares_maskSubShares_maskRestrict hm A
  have hsA := G.sum_maskSubShares_maskRestrict_le A hle
  have hfp := MaskChargeLimit.isNonnegFixedPoint_productionCountKeptChargedLfp hγ hm hP
  have hfix := fun R => congrFun
    (MaskChargeLimit.productionCountKeptPhi_productionCountKeptChargedLfp hγ hm hP) R
  have hΓpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγA hmA hfp
  have hproper : G.IsProperLaw (G.productionCountKeptLaw γ m A) := by
    rw [G.productionCountKeptLaw_eq_maskExtend A γ m]
    exact G.isProperLaw_maskExtend A
      (UnnormalizedSharePricing.isProperLaw_pricingOutput hγA hmA hfp)
  have hsubcrit : G.IsSubcriticalLaw (G.productionCountKeptLaw γ m A) := by
    rw [G.productionCountKeptLaw_eq_maskExtend A γ m, isSubcriticalLaw_maskExtend_iff]
    exact UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput hγA hmA hsA hfp
  have heq : ∀ R, G.productionCountKeptChargedLfp γ m A R -
      G.expectedCharge γ (G.productionCountKeptLaw γ m A) R =
        (G.meanMatrix (G.productionCountKeptLaw γ m A)).neumannSolve
          (G.productionCountKeptExcess γ m A) R := fun R => by
    rw [G.productionCountKeptExcess_eq A γ m, G.productionCountKeptLaw_eq_maskExtend A γ m,
      expectedCharge_maskExtend, meanMatrix_maskExtend]
    exact UnnormalizedSharePricing.sub_expectedCharge_pricingOutput_eq_neumannSolve
      hγA hmA hsA hfp R
  have hn : ∀ S, (0 : ℝ) < G.n S := fun S => Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero S))
  have hζ_nonneg : ∀ S, 0 ≤ G.productionCountKeptExcess γ m A S := fun S => by
    rw [productionCountKeptExcess_apply]
    exact mul_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (hle S) (Nat.cast_nonneg _))) (hfp.1 S)
  have hζ_pos : ∀ S, 0 < G.productionCountKeptExcess γ m A S ↔ ∑ p ∈ A S, m S p < G.n S :=
    fun S => by
      rw [productionCountKeptExcess_apply, mul_pos_iff_of_pos_right (hΓpos S), sub_pos,
        div_lt_one (hn S)]
  have hiff : ∀ R, 0 < G.productionCountKeptChargedLfp γ m A R -
      G.expectedCharge γ (G.productionCountKeptLaw γ m A) R ↔
        ∃ S, Relation.ReflTransGen
            (fun R S => 0 < G.meanMatrix (G.productionCountKeptLaw γ m A) R S) R S ∧
          ∑ p ∈ A S, m S p < G.n S := fun R => by
    rw [heq R, neumannSolve_pos_iff_exists_reflTransGen (G.meanMatrix_nonneg hproper.1)
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hsubcrit) hζ_nonneg R]
    exact exists_congr fun S => and_congr_right fun _ => hζ_pos S
  refine ⟨⟨_, ⟨hfp.1, hfix⟩, fun W hW =>
      MaskChargeLimit.eq_productionCountKeptChargedLfp hγ hm hW.1 hW.2⟩, ⟨hfp.1, hfix⟩, hproper,
    fun R p hp => ?_, hsubcrit, heq, fun R => ⟨hiff R, fun hno => ?_⟩⟩
  · rw [G.productionCountKeptLaw_eq_maskExtend A γ m, G.maskExtend_of_mem A _ hp]
    exact UnnormalizedSharePricing.pricingOutput_pos hγA hmA hfp R ⟨p, hp⟩
  · refine le_antisymm (sub_nonpos.1 (not_lt.1 fun h => hno ((hiff R).1 h))) ?_
    rw [G.productionCountKeptLaw_eq_maskExtend A γ m, expectedCharge_maskExtend]
    exact UnnormalizedSharePricing.expectedCharge_pricingOutput_le hγA hmA hsA hfp R

omit [DecidableEq V] in
/-- At a share vector the kept shares of a rule sum to less than its production count exactly when
the mask removes one of its productions. -/
theorem sum_kept_lt_iff_exists_notMem (hm : G.IsShareVector m) (S : V) :
    ∑ p ∈ A S, m S p < G.n S ↔ ∃ p : G.Production S, p ∉ A S := by
  classical
  have h := Finset.sum_add_sum_compl (A S) (m S)
  rw [hm.2 S] at h
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    rw [(Finset.eq_univ_iff_forall (s := A S)).2 hno, hm.2 S] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨p, hp⟩
    have : 0 < ∑ q ∈ (A S)ᶜ, m S q :=
      Finset.sum_pos (fun q _ => hm.1 S q) ⟨p, Finset.mem_compl.2 hp⟩
    linarith

/-- **The production-count-kept pricing of a mask, at every share vector**: at a positive charge
`γ`, a share vector `m` and a kept set `A`, let `Γ` be the from-zero solve of the operator that
keeps the original production counts. If the restricted skeleton is productive, `Γ` is the only
nonnegative fixed point of that operator; the induced law on `A` is proper, positive on `A` and
subcritical; `Γ` minus the expected charge under that law is `Σ_k M^k ζ`, `M` the mean matrix of the
law and `ζ(R) = (1 − (Σ_{p ∈ A(R)} m_p)/n_R) Γ(R)`; so `Γ` is above the expected charge exactly at
the rules from which a rule with a production outside `A` is reachable under the law, and equals it
at the others. If the restricted skeleton is not productive, the operator has no nonnegative fixed
point and every fair iteration from `0` diverges at every rule that is not productive there. -/
theorem productionCountKeptLaw_theory_of_isShareVector (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) :
    ((G.maskSub A).Productive →
      (∃! W : V → ℝ, (∀ R, 0 ≤ W R) ∧ ∀ R, G.productionCountKeptPhi γ m A W R = W R) ∧
      ((∀ R, 0 ≤ G.productionCountKeptChargedLfp γ m A R) ∧
        ∀ R, G.productionCountKeptPhi γ m A (G.productionCountKeptChargedLfp γ m A) R =
          G.productionCountKeptChargedLfp γ m A R) ∧
      G.IsProperLaw (G.productionCountKeptLaw γ m A) ∧
      (∀ R (p : G.Production R), p ∈ A R → 0 < G.productionCountKeptLaw γ m A R p) ∧
      G.IsSubcriticalLaw (G.productionCountKeptLaw γ m A) ∧
      (∀ R, G.productionCountKeptChargedLfp γ m A R -
          G.expectedCharge γ (G.productionCountKeptLaw γ m A) R =
        (G.meanMatrix (G.productionCountKeptLaw γ m A)).neumannSolve
          (G.productionCountKeptExcess γ m A) R) ∧
      ∀ R, (0 < G.productionCountKeptChargedLfp γ m A R -
            G.expectedCharge γ (G.productionCountKeptLaw γ m A) R ↔
          ∃ S, Relation.ReflTransGen
              (fun R S => 0 < G.meanMatrix (G.productionCountKeptLaw γ m A) R S) R S ∧
            ∃ p : G.Production S, p ∉ A S) ∧
        ((¬ ∃ S, Relation.ReflTransGen
              (fun R S => 0 < G.meanMatrix (G.productionCountKeptLaw γ m A) R S) R S ∧
            ∃ p : G.Production S, p ∉ A S) →
          G.productionCountKeptChargedLfp γ m A R =
            G.expectedCharge γ (G.productionCountKeptLaw γ m A) R)) ∧
    (¬ (G.maskSub A).Productive →
      (¬ ∃ Γ : V → ℝ, (∀ R, 0 ≤ Γ R) ∧ ∀ R, G.productionCountKeptPhi γ m A Γ R = Γ R) ∧
      ∀ U : ℕ → Finset V, Skeleton.IsFair U → ∀ R, ¬ (G.maskSub A).IsProductive R →
        Tendsto (fun t => (G.maskSub A).chargedIter (G.maskCharge γ A)
          (G.maskSubShares A (G.maskRestrict A m)) U 0 t R) atTop atTop) := by
  have hle : ∀ R, ∑ p ∈ A R, m R p ≤ G.n R := fun R => by
    rw [← hm.2 R]
    exact Finset.sum_le_univ_sum_of_nonneg fun p => (hm.1 R p).le
  have hγA := G.isPositiveCharge_maskCharge γ hγ A
  have hmA := MaskChargeLimit.isUnnormalizedShares_maskSubShares_maskRestrict (m := m) hm.1 A
  have hsA := G.sum_maskSubShares_maskRestrict_le A hle
  refine ⟨fun hP => ?_, fun hnP => ⟨?_, fun U hU R hR =>
    tendsto_chargedIter_atTop_of_sum_le hγA hmA (fun S _ => hsA S) hU (fun _ => le_rfl) hR⟩⟩
  · have h := G.productionCountKeptLaw_theory_of_sum_le A hγ hm.1 hle hP
    simp only [G.sum_kept_lt_iff_exists_notMem A hm] at h
    exact h
  · rintro ⟨Γ, hΓ0, hΓ⟩
    have hΓA : (G.maskSub A).IsNonnegFixedPoint (G.maskCharge γ A)
        (G.maskSubShares A (G.maskRestrict A m)) Γ := ⟨hΓ0, fun R => by
      rw [G.chargedPhiAtShares_maskSub_maskSubShares_maskRestrict A γ m]
      exact hΓ R⟩
    obtain ⟨R, hR⟩ := not_forall.1 hnP
    have htend := tendsto_chargedIter_atTop_of_sum_le hγA hmA (fun S _ => hsA S)
      (U := fun _ => Finset.univ) isFair_const_univ (x₀ := 0) (fun _ => le_rfl) hR
    obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop (Γ R)).exists
    exact absurd (ChargedSolveDynamics.chargedIter_le_of_isSupersolution hγA hmA
      hΓA.isSupersolution (fun _ => le_rfl) hΓA.1 t R) (not_le.2 ht)

end PricedGrammars.Skeleton
