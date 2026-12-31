/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.Pricing.ConditionedSupportRestriction
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.Pricing.ConditionedSubcritical
import PricedGrammars.Pricing.ImportedLawChart
import PricedGrammars.Pricing.ImportedLawSupport
import PricedGrammars.Pricing.UnnormalizedSharePricing
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.Sweep.Ramp.CounterLawDoors

/-!
# The import conditioned on finishing

For a proper law `Q` on a skeleton whose start finishes with positive probability, the conditioned
rows `Q_fin` on the conditioned skeleton `Ĝ` (the restriction along the support of `Q` at the start)
are the law of `Q` given that the derivation finishes. This file reads them through the chart: when
`Q_fin` is subcritical it is the pricing output of exactly one share vector at every positive
charge, and it has finite expected size; when it is not subcritical no share vector prices to it.
Two refusals of `Q` itself follow: a start that finishes with probability one and has infinite
expected size, and a start that finishes with probability below one whose conditioned skeleton keeps
a component with `q ≡ 1` that is not subcritical.

## Main results

* `Skeleton.tsum_nodeCount_mul_ofReal_prob_ne_top` — a proper subcritical law has finite
  expected size `Σ_τ |τ|·Q(τ)`, from every rule; `Skeleton.summable_prob_mul_nodeCount`
  reads it as a summable real family `τ ↦ Q(τ)·|τ|`.
* `Skeleton.extinctionVector_le_of_eq_sum` — on a skeleton, `q` lies below every
  nonnegative solution of the finishing equations of nonnegative rows.
* `Skeleton.tsum_precondition_maskSub_supportOf` — for a proper law `f` on a skeleton,
  any weight of the size times the likelihood sums to the same value over the derivations of the
  preconditioned support of `f` and over those of the skeleton; the special case, at a proper
  law's own support, of `Skeleton.tsum_precondition_supportMask`, proved from it.
* `Skeleton.productive_precondition_extinctionDualRows` — for `q_s > 0` and `Q_fin`
  subcritical on `Ĝ`: `Ĝ` is productive. With `Q_fin` proper and strictly
  positive on `Ĝ` (`Skeleton.isProperLaw_precondition_extinctionDualRows`,
  `Skeleton.keptConditionedRows_pos`),
  the reading of an external law (`PricedGrammars.Pricing.ImportedLawChart`) applies at
  `Ĝ`: at every positive charge `Ĝ` is admissible at its start and `chartInv γ Q_fin` is the unique
  share vector pricing to `Q_fin`, with expected charges those read off `Q_fin`.
* `Skeleton.tsum_nodeCount_precondition_extinctionDualRows_ne_top` — for `q_s > 0`, a
  subcritical `Q_fin` has finite expected size from the start of `Ĝ`.
* `Skeleton.pricingOutput_ne_precondition_extinctionDualRows` — for `q_s > 0`, if `Q_fin` is not
  subcritical on `Ĝ`, no share vector at any positive charge prices to it.
* `Skeleton.conditioned_refusal_of_critical` — `q_s = 1` with infinite expected size from
  `s`: refused on the preconditioned support of `Q` and on `Ĝ`.
* `Skeleton.conditioned_refusal_of_kept_critical` — `q_s < 1` with a kept component of `Ĝ` on
  which `q ≡ 1` and which is not subcritical under `Q`: refused on both skeletons.
* `Skeleton.isAdmissibleGrammar_conditionedSkeleton` — for `q_s > 0` and `Q_fin` subcritical on `Ĝ`,
  the conditioned skeleton is an admissible grammar at every positive charge.
* `Skeleton.isShareVector_chartInv_conditionedSkeleton`,
  `Skeleton.chart_chartInv_conditionedSkeleton`,
  `Skeleton.eq_chartInv_conditionedSkeleton_of_chart_eq` — under the same hypotheses, the chart
  preimage of the conditioned rows is a share vector whose pricing output they are, and the only
  one.
* `Skeleton.isNonnegFixedPoint_chartInv_conditionedSkeleton` — under the same hypotheses, the
  expected charges of the conditioned rows are the nonnegative fixed point at the chart preimage.

## Modeling decisions

* **The law is read, never installed.** `Q_fin` is recovered as the pricing output of the share
  vector `chartInv γ Q_fin`; no statement edits a probability or steers anything by one.
* **"Prices to"** is `pricingOutput γ m Γ` at a positive charge `γ`, a share vector `m` and a
  fixed point `Γ` of the pricing equation, as for the refusal
  `ImportedLaw.pricingOutput_ne_of_not_isSubcriticalLaw`.
* **The preconditioned support of `Q`** is `(G.maskSub hQ.support).precondition s` with `Q`
  read there by restriction; the support of a proper law keeps a production at every rule.
* **The conditioned skeleton `Ĝ`** is the restriction along the support of `Q` at `s`
  (`restrictToKept (supportMask Q) s`), formed from `q_s > 0` through
  `extinctionVector_pos_iff_isMaskProductive`, and `Q_fin` is `keptConditionedRows` there: at
  every rule and production of `Ĝ` the extinction-dual rows
  (`keptConditionedRows_supportMask_eq_extinctionDualRows`).

## Scope

The conditioned reading needs `q_s > 0` (at `q_s = 0` there is no law given finishing and no
conditioned skeleton): the import, the finite expected size and the refusal on `Ĝ` carry it. The two
refusals of `Q` take no hypothesis `q_s > 0` of their own: their conditioned conjunct is stated for
every proof of `q_s > 0` (which `q_s = 1` gives, and which the kept critical component's hypothesis
carries). Whether the import is offered as a separate mode of an operation is not modelled. The
remaining clauses of the chart reading (equal shares, change of charge, rescaling) are the lemmas of
`PricedGrammars.Pricing.ImportedLawChart` read at `Ĝ`, and are not restated here.

## Tags

conditioned law, import, chart, share vector, refusal, subcritical, expected size
-/

@[expose] public section

open scoped BigOperators ENNReal
open PricedGrammars.DerivationLaw MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A proper subcritical law has finite expected size**, as a sum over the derivations:
`Σ_τ |τ|·Q(τ) < ∞` from every rule. -/
theorem tsum_nodeCount_mul_ofReal_prob_ne_top [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (R : V) :
    ∑' τ : G.Derivation R, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) ≠ ⊤ := by
  have h := G.lintegral_nodeCount_eq_expectedCharge_unitCharge hQ hsub R
  rw [lintegral_countable'] at h
  simp only [RootConditioning.derivationMeasure_singleton G hQ hsub] at h
  rw [h]
  exact ENNReal.ofReal_ne_top

/-- **Leastness of the finishing probabilities**: on a skeleton, every nonnegative
solution of the finishing equations of a nonnegative law lies above `q`. -/
theorem extinctionVector_le_of_eq_sum {Q : G.ProdFun}
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p) {x : V → ℝ} (hx0 : ∀ R, 0 ≤ x R)
    (hfix : ∀ R, x R = ∑ p : G.Production R, Q R p * ∏ S, x S ^ G.mult R p S) (R : V) :
    G.extinctionVector Q R ≤ x R :=
  extinctionVector_le_of_generatingMap_le hQ0 hx0 (fun T => by
    rw [generatingMap_apply _ _ _, ← hfix T]) R

/-- **Sums over the derivations of the preconditioned support of a proper law are sums over the
derivations of the skeleton**: for a proper law `f` on a skeleton (its support keeps a
production at every rule), any weight of the size times the likelihood under `f` sums to the
same value over the derivations from the reached start of the preconditioned masked support and
over the derivations of the skeleton from `s` (a derivation through a production outside the
support has likelihood zero). This is the special case, at a proper law's own support, of
`tsum_precondition_supportMask` (any nonnegative `f`, on the restriction along its support), and is
proved from it: when `s` derives within the support, the derivations of the preconditioned masked
support and those of the restriction read the same derivations of the skeleton; when it does not,
both sums are zero. -/
theorem tsum_precondition_maskSub_supportOf {f : G.ProdFun}
    (hQ : G.IsProperLaw f) (s : V) (φ : ℕ → ℝ≥0∞) :
    ∑' t : ((G.maskSub hQ.support).precondition s).Derivation
        ((G.maskSub hQ.support).reachStart s),
      φ (nodeCount t) * ENNReal.ofReal (t.prob
        ((G.maskSub hQ.support).restrictProdFun s
          (G.supportRestrict f f hQ.isKeptSet_supportMask))) =
      ∑' τ : G.Derivation s, φ (nodeCount τ) * ENNReal.ofReal (τ.prob f) := by
  classical
  have hf := hQ.1
  have hA := hQ.isKeptSet_supportMask
  set A := G.supportOf f hA with hAdef
  set H := G.maskSub A with hHdef
  have hstep : (∑' t : (H.precondition s).Derivation (H.reachStart s),
      φ (nodeCount t) * ENNReal.ofReal (t.prob (H.restrictProdFun s (G.supportRestrict f f hA)))) =
      ∑' u : H.Derivation s, φ (nodeCount u) *
        ENNReal.ofReal (u.prob (G.supportRestrict f f hA)) := by
    refine Eq.trans ?_ ((Equiv.ofBijective _ (H.bijective_preconditionCoarsening_forget s
      (H.reachStart s))).tsum_eq (fun u : H.Derivation s => φ (nodeCount u) *
        ENNReal.ofReal (u.prob (G.supportRestrict f f hA))))
    refine tsum_congr fun t => ?_
    have h1 := H.prob_preconditionCoarsening_forget s (G.supportRestrict f f hA) t
    have h2 : nodeCount ((H.preconditionCoarsening s).forget (H.reachStart s) t) =
        nodeCount t := by
      rw [← Derivation.card_uses, ← Derivation.card_uses,
        GrammarCoarsening.Coarsening.uses_forget, Multiset.card_map]
    exact (congrArg₂ (fun a b => φ a * ENNReal.ofReal b) h2 h1).symm
  rw [hstep]
  have hex : ∀ u : H.Derivation s, ∃ σ, G.maskForget A u = some σ :=
    fun u => exists_maskForget_eq_some A u
  let g : H.Derivation s → G.Derivation s := fun u => Classical.choose (hex u)
  have hg : ∀ u, G.maskForget A u = some (g u) := fun u => Classical.choose_spec (hex u)
  have hginj : Function.Injective g := fun u₁ u₂ h =>
    maskForget_injective A u₁ u₂ (hg u₁) (h ▸ hg u₂)
  have hval : ∀ u, φ (nodeCount (g u)) * ENNReal.ofReal ((g u).prob f) =
      φ (nodeCount u) * ENNReal.ofReal (u.prob (G.supportRestrict f f hA)) := by
    intro u
    have huses := uses_maskForget A u (hg u)
    rw [← Derivation.card_uses, ← Derivation.card_uses, huses, Multiset.card_map,
      Derivation.prob_eq, Derivation.prob_eq, huses, Multiset.map_map]
    rfl
  simp only [← hval]
  by_cases hs : G.IsMaskProductive (G.supportMask f) s
  swap
  · simp only [prob_eq_zero_of_not_isMaskProductive_supportMask hf hs, ENNReal.ofReal_zero,
      mul_zero, tsum_zero]
  -- the special case: the general statement on the restriction along the support
  rw [← tsum_precondition_supportMask hf s hs φ]
  set c := G.restrictToKeptCoarsening (G.supportMask f) s hs with hc
  have hval' : ∀ t : (G.restrictToKept (G.supportMask f) s hs).Derivation
      (G.keptStart (G.supportMask f) s hs),
      φ (nodeCount (c.forget _ t)) * ENNReal.ofReal ((c.forget _ t).prob f) =
        φ (nodeCount t) * ENNReal.ofReal (t.prob (G.keptProdFun (G.supportMask f) s hs f)) := by
    intro t
    have huses := GrammarCoarsening.Coarsening.uses_forget c _ t
    rw [← Derivation.card_uses, ← Derivation.card_uses, huses, Multiset.card_map,
      Derivation.prob_eq, Derivation.prob_eq, huses, Multiset.map_map]
    rfl
  simp only [← hval']
  have hread : ∀ t : (G.restrictToKept (G.supportMask f) s hs).Derivation
      (G.keptStart (G.supportMask f) s hs), ∃ u, g u = c.forget _ t := by
    intro t
    have huse : ∀ x ∈ (c.forget _ t).uses, x.2 ∈ A x.1 := by
      intro x hx
      rw [GrammarCoarsening.Coarsening.uses_forget c _ t] at hx
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
      exact ((G.mem_keptProductiveMask _).1 y.2.2).1
    obtain ⟨σ, hσ⟩ := exists_maskForget_eq_of_uses A (c.forget _ t) huse
    exact ⟨σ, Option.some_injective _ ((hg σ).symm.trans hσ)⟩
  choose j hj using hread
  have hjinj : Function.Injective j := fun t₁ t₂ h =>
    G.injective_restrictToKeptCoarsening_forget _ s hs _ ((hj t₁).symm.trans (h ▸ hj t₂))
  refine Eq.trans (hjinj.tsum_eq (f := fun u : H.Derivation s => φ (nodeCount (g u)) *
    ENNReal.ofReal ((g u).prob f)) fun u hu => ?_).symm (tsum_congr fun t =>
      congrArg (fun τ : G.Derivation s => φ (nodeCount τ) * ENNReal.ofReal (τ.prob f)) (hj t))
  have hpos : (g u).prob f ≠ 0 := by
    intro h0
    exact hu (by simp only [h0, ENNReal.ofReal_zero, mul_zero])
  have huse : ∀ x ∈ (g u).uses, x.2 ∈ G.supportMask f x.1 := by
    intro x hx
    refine (G.mem_supportMask f x.2).2 (lt_of_le_of_ne (hf _ _) fun h0 => hpos ?_)
    rw [Derivation.prob_eq]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨x, hx, h0.symm⟩)
  obtain ⟨t, ht⟩ := G.exists_restrictToKeptCoarsening_forget_eq _ s hs (g u)
    ((G.mem_keptReachSet _ hs).2 .refl)
    (isMaskProductive_and_uses_mem_keptProductiveMask _ (g u) huse).2
  exact ⟨t, hginj ((hj t).trans ht)⟩

variable [DecidableEq V]

/-- **The conditioned skeleton of a subcritical conditioned law is productive.** At a proper
law whose start finishes with positive probability, if the conditioned
rows are subcritical on the conditioned skeleton (the restriction along the support of `Q` at the
start) then every rule of that skeleton derives. -/
theorem productive_precondition_extinctionDualRows {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (s : V) (hq0 : 0 < G.extinctionVector Q s)
    (hsub : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) :
    (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).Productive :=
  ImportedLaw.productive_of_importable
    (isPositiveCharge_stepCharge _) (isProperLaw_precondition_extinctionDualRows hQ hq0)
    (keptConditionedRows_pos hQ (fun _ p hp => (G.mem_supportMask Q p).1 hp) _) hsub

/-- **The expected size under a subcritical conditioned law is finite**: when the start finishes
with positive probability and the conditioned rows are subcritical on the conditioned skeleton, the
expected size from its start is finite. Here the law being conditioned is proper. -/
theorem tsum_nodeCount_precondition_extinctionDualRows_ne_top
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V) (hq0 : 0 < G.extinctionVector Q s)
    (hsub : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) :
    ∑' τ : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).Derivation
        (G.keptStart (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)),
      (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) ≠ ⊤ :=
  tsum_nodeCount_mul_ofReal_prob_ne_top (isProperLaw_precondition_extinctionDualRows hQ hq0)
    hsub _

/-- **Refusal of the conditioned import**: when the start finishes with positive probability and the
conditioned rows are not subcritical on the conditioned skeleton, no share vector at any positive
charge prices to them there. Here `Q` is proper. -/
theorem pricingOutput_ne_precondition_extinctionDualRows {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (s : V) (hq0 : 0 < G.extinctionVector Q s)
    (hcrit : ¬ (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) :
    ∀ γ m : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).ProdFun,
      (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsPositiveCharge γ →
      (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsShareVector m →
      ∀ Γ, (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsNonnegFixedPoint γ m Γ →
        (G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).pricingOutput γ m Γ ≠
          G.keptConditionedRows Q (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0) :=
  fun _ _ hγ hm _ hΓ => ImportedLaw.pricingOutput_ne_of_not_isSubcriticalLaw
    hγ hm hΓ hcrit

omit [DecidableEq V] in
/-- **Critical from the start, refused in both modes**: a proper law whose start finishes almost
surely (`q_s = 1`) but has infinite expected size from the start is the pricing output of no
share vector at any positive charge, neither on its preconditioned support nor (as the
conditioned law) on the conditioned skeleton. -/
theorem conditioned_refusal_of_critical {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (s : V) (hq : G.extinctionVector Q s = 1)
    (hsize : ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) = ⊤) :
    (∀ γ m : ((G.maskSub hQ.support).precondition s).ProdFun,
      ((G.maskSub hQ.support).precondition s).IsPositiveCharge γ →
      ((G.maskSub hQ.support).precondition s).IsShareVector m →
      ∀ Γ, ((G.maskSub hQ.support).precondition s).IsNonnegFixedPoint γ m Γ →
        ((G.maskSub hQ.support).precondition s).pricingOutput γ m Γ ≠
          (G.maskSub hQ.support).restrictProdFun s
            (G.supportRestrict Q Q hQ.isKeptSet_supportMask)) ∧
    ∀ hq0 : 0 < G.extinctionVector Q s,
    ∀ γ m : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).ProdFun,
      (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsPositiveCharge γ →
      (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsShareVector m →
      ∀ Γ, (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsNonnegFixedPoint γ m Γ →
        (G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).pricingOutput γ m Γ ≠
          G.keptConditionedRows Q (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0) := by
  classical
  refine ⟨fun γ m hγ hm Γ hΓ => ImportedLaw.pricingOutput_ne_of_not_isSubcriticalLaw
    hγ hm hΓ fun hsub => ?_,
    fun hq0 => pricingOutput_ne_precondition_extinctionDualRows hQ s hq0 fun hsub => ?_⟩
  · exact tsum_nodeCount_mul_ofReal_prob_ne_top (ImportedLaw.isProperLaw_restrict hQ s) hsub
      ((G.maskSub hQ.support).reachStart s)
      ((tsum_precondition_maskSub_supportOf hQ s (fun n => (n : ℝ≥0∞))).trans hsize)
  · have h2 : ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) *
        ENNReal.ofReal (τ.prob (G.extinctionDualRows Q)) =
        ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) :=
      tsum_congr fun τ => by rw [prob_extinctionDualRows hQ, hq, div_one]
    exact tsum_nodeCount_precondition_extinctionDualRows_ne_top hQ s hq0 hsub
      ((tsum_restrictToKept_keptConditionedRows hQ hq0
        (fun n => (n : ℝ≥0∞))).trans (h2.trans hsize))

/-- **A kept critical component, refused in both modes**: a proper law whose start finishes with
probability below one, and whose conditioned skeleton keeps a component on which finishing is
certain and which is not subcritical under the law, is the pricing output of no share vector at any
positive charge, neither on its preconditioned support nor (as the conditioned law) on the
conditioned skeleton. -/
theorem conditioned_refusal_of_kept_critical {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (s : V) (hq1 : G.extinctionVector Q s < 1)
    (hkeep : ∃ hq0 : 0 < G.extinctionVector Q s,
      ∃ R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)},
        (∀ T ∈ Condensation.component (G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)) R,
            G.extinctionVector Q T.1 = 1) ∧
        ¬ Matrix.componentRadius ((G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).meanMatrix
            (G.keptProdFun (G.supportMask Q) s
              ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0) Q))
          (Condensation.component (G.restrictToKept (G.supportMask Q) s
              ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)) R) < 1) :
    (∀ γ m : ((G.maskSub hQ.support).precondition s).ProdFun,
      ((G.maskSub hQ.support).precondition s).IsPositiveCharge γ →
      ((G.maskSub hQ.support).precondition s).IsShareVector m →
      ∀ Γ, ((G.maskSub hQ.support).precondition s).IsNonnegFixedPoint γ m Γ →
        ((G.maskSub hQ.support).precondition s).pricingOutput γ m Γ ≠
          (G.maskSub hQ.support).restrictProdFun s
            (G.supportRestrict Q Q hQ.isKeptSet_supportMask)) ∧
    ∀ hq0 : 0 < G.extinctionVector Q s,
    ∀ γ m : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).ProdFun,
      (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsPositiveCharge γ →
      (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsShareVector m →
      ∀ Γ, (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsNonnegFixedPoint γ m Γ →
        (G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).pricingOutput γ m Γ ≠
          G.keptConditionedRows Q (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0) := by
  refine ⟨fun γ m hγ hm Γ hΓ => ImportedLaw.pricingOutput_ne_of_not_isSubcriticalLaw
    hγ hm hΓ fun hsub => ?_,
    fun hq0 => pricingOutput_ne_precondition_extinctionDualRows hQ s hq0 fun hsub => ?_⟩
  · have h1 := tsum_ofReal_prob_eq_one (ImportedLaw.isProperLaw_restrict hQ s) hsub
      ((G.maskSub hQ.support).reachStart s)
    have h2 := tsum_precondition_maskSub_supportOf hQ s (fun _ => 1)
    simp only [one_mul] at h2
    rw [h2, tsum_ofReal_prob_eq_ofReal_extinctionVector hQ s, ENNReal.ofReal_eq_one] at h1
    exact absurd h1 hq1.ne
  · obtain ⟨_, R, h1, hnot⟩ := hkeep
    exact hnot ((isSubcriticalLaw_precondition_extinctionDualRows_iff hQ hq0).1 hsub R h1)

/-- **The expected size of a proper subcritical law is finite**: `τ ↦ Q(τ)·|τ|` is summable over
the derivations from every rule. -/
theorem summable_prob_mul_nodeCount {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQs : G.IsSubcriticalLaw Q) (s : V) :
    Summable (fun τ : G.Derivation s => τ.prob Q * (DerivationLaw.nodeCount τ : ℝ)) := by
  have h := ENNReal.summable_toReal (tsum_nodeCount_mul_ofReal_prob_ne_top hQp hQs s)
  refine h.congr fun τ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hQp.1 τ), mul_comm]

/-- The conditioned skeleton is an admissible grammar, at its start, at every positive charge. Here
`Q` is proper, derivations from `s` finish with positive probability and the conditioned law is
subcritical on the conditioned skeleton. -/
theorem isAdmissibleGrammar_conditionedSkeleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hq0 : (0 : ℝ) < G.extinctionVector Q s)
    (hsub : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)))
    {γ : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).ProdFun}
    (hγ : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsPositiveCharge γ) :
    (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsAdmissibleGrammar
      (G.keptStart (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)) γ := by
  exact ImportedLaw.isAdmissibleGrammar_of_importable
    (restrictToKept_isPreconditioned_productive G (G.supportMask Q)
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).1 hγ
    (isProperLaw_precondition_extinctionDualRows hQ hq0)
    (keptConditionedRows_pos hQ (fun _ p hp => (G.mem_supportMask Q p).1 hp) _) hsub

/-- The chart preimage of the conditioned rows is a share vector of the conditioned skeleton. Here
`Q` is proper, derivations from `s` finish with positive probability, the conditioned law is
subcritical on the conditioned skeleton and `γ` is a positive charge there. -/
theorem isShareVector_chartInv_conditionedSkeleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hq0 : (0 : ℝ) < G.extinctionVector Q s)
    (hsub : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)))
    {γ : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).ProdFun}
    (hγ : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsPositiveCharge γ) :
    (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsShareVector
      ((G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).chartInv γ
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) :=
  ChargedChartBijection.isShareVector_chartInv
    hγ (isProperLaw_precondition_extinctionDualRows hQ hq0)
    (keptConditionedRows_pos hQ (fun _ p hp => (G.mem_supportMask Q p).1 hp) _) hsub

/-- The conditioned rows are the pricing output of their chart preimage. Here `Q` is proper,
derivations from `s` finish with positive probability, the conditioned law is subcritical on the
conditioned skeleton and `γ` is a positive charge there. -/
theorem chart_chartInv_conditionedSkeleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hq0 : (0 : ℝ) < G.extinctionVector Q s)
    (hsub : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)))
    {γ : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).ProdFun}
    (hγ : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsPositiveCharge γ) :
    (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).chart γ
      ((G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).chartInv γ
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) =
      G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0) :=
  ChargedChartBijection.chart_chartInv hγ
    (isProperLaw_precondition_extinctionDualRows hQ hq0)
    (keptConditionedRows_pos hQ (fun _ p hp => (G.mem_supportMask Q p).1 hp) _) hsub

/-- The chart preimage is the only share vector whose pricing output is the conditioned rows. Here
`Q` is proper, derivations from `s` finish with positive probability, the conditioned law is
subcritical on the conditioned skeleton and `γ` is a positive charge there. -/
theorem eq_chartInv_conditionedSkeleton_of_chart_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hq0 : (0 : ℝ) < G.extinctionVector Q s)
    (hsub : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)))
    {γ : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).ProdFun}
    (hγ : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsPositiveCharge γ)
    {m' : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).ProdFun}
    (hm' : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsShareVector m')
    (hchart : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).chart γ m' =
      G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)) :
    m' = (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).chartInv γ
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)) :=
  ImportedLaw.eq_chartInv_of_chart_eq
    (productive_precondition_extinctionDualRows hQ s hq0 hsub) hγ hm' hchart

/-- The expected charges of the conditioned rows are the nonnegative fixed point at the chart
preimage. Here `Q` is proper, derivations from `s` finish with positive probability, the conditioned
law is subcritical on the conditioned skeleton and `γ` is a positive charge there. -/
theorem isNonnegFixedPoint_chartInv_conditionedSkeleton {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hq0 : (0 : ℝ) < G.extinctionVector Q s)
    (hsub : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)))
    {γ : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).ProdFun}
    (hγ : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsPositiveCharge γ) :
    (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsNonnegFixedPoint γ
      ((G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).chartInv γ
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)))
      ((G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).expectedCharge γ
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) :=
  (ChargedChartBijection.isNonnegFixedPoint_chartInv_expectedCharge
      hγ
      (isProperLaw_precondition_extinctionDualRows hQ hq0)
    hsub).1

end Skeleton

end PricedGrammars
