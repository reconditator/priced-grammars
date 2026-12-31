/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Moments.Variance
public import PricedGrammars.Pricing.PricingOutputStopRate
public import PricedGrammars.Skeleton.NodeSubtree
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Classical.NonnegMatrix.SubstochasticLeak
import PricedGrammars.Classical.Probability.CondLintegral
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.PricedStatisticMean
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.FringeDerivationLaw
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.PricedRadiusMargin
import PricedGrammars.Skeleton.NodeTransport

/-!
# Charge-pointed derivations and the spine

A *charge-pointed derivation* from a rule `s` is a derivation `τ` from `s` together with one marked
node `u`, given the mass `P(τ)·γ(p_u)`: the probability of `τ` under the output of a priced grammar
times the charge of the production applied at `u`. Its masses are lower integrals, against the
derivation measure from `s`, of sums over the nodes of `τ` (`DerivationNodes.Node`). This module
computes them at every charge and every share vector of a priced grammar on a skeleton: the total
mass is the solved charge `Γ̄(s)`, the expected charge of a derivation from `s`; the marked node
applies `p` with mass `t_s(p)·γ(p)` and is labelled `R` with mass `v_s(R)·d(R)`; the root applies
`p` with mass `P(p|s)·Γ̄(p) = m_p·Γ̄(s)/n_s`, so the share vector is the root choice of a unit of
charge.

Reading the marked node from the root gives the *spine*: the chain on rules with kernel
`𝔎(R, S) = M(R, S)·Γ̄(S)/Γ̄(R)` and killing `d(R)/Γ̄(R)`. Its Green function is the Neumann series
of `M` transformed by `Γ̄`, its stopping law is the normalised charge-pointed mass of the marked
node, and the derivation below the marked node, given the production applied there, has the
derivation law of that production's rule conditioned on its root applying it.

## Main definitions

* `Skeleton.PricedGrammar.spineKernel` — the kernel `𝔎(R, S) = M(R, S)·Γ̄(S)/Γ̄(R)` on rules.
* `Skeleton.PricedGrammar.spineKilling` — the killing rate `d(R)/Γ̄(R)`; it is the stop rate
  `Skeleton.stopRate` at the charge and shares (`Skeleton.PricedGrammar.spineKilling_eq_stopRate`).

## Main results

* `DerivationNodes.Node.tsum_prod_elim_eq_derivAccum`,
  `DerivationNodes.Node.tsum_ite_rule_eq_derivFringeTotal`,
  `DerivationNodes.Node.tsum_mul_count_path_eq_derivFringeTotal` — on every derivation of every
  skeleton: a reward summed over the nodes is the accumulated reward; a statistic of the
  sub-derivation summed over the `S`-nodes is the fringe total; the reward weighted by the number
  of `S`-nodes on the path from the root is the fringe total of the accumulated reward.
* `Skeleton.PricedGrammar.lintegral_tsum_node_ite_rule` — at every priced grammar, the mean of a
  statistic summed over the `S`-nodes is `v_s(S)·𝔼_S[χ]`.
* `Skeleton.PricedGrammar.lintegral_tsum_node_charge` — on a skeleton, the total charge-pointed mass
  is `Γ̄(s)`.
* `Skeleton.PricedGrammar.lintegral_tsum_node_ite_prod` (at every priced grammar),
  `Skeleton.PricedGrammar.lintegral_tsum_node_ite_rule_charge` (every rule) — the marked node
  applies `p` with mass `t_s(p)·γ(p)` and is labelled `R` with mass `v_s(R)·d(R)`.
* `Skeleton.PricedGrammar.rootApplies_chargePointed` — every rule: the root applies `p` with mass
  `P(p|s)·Γ̄(p) = m_p·Γ̄(s)/n_s`, a share `m_p/n_s` of the total.
* `Skeleton.PricedGrammar.spineKernel_spec` — every rule (and a production to exist): the production
  choice, stop and move probabilities sum to one, `𝔎` and the killing are their marginals, `𝔎 ≥ 0`,
  each row of `𝔎` plus the killing is one, the killing is at least `γ_min/max_T Γ̄(T) > 0`, and the
  row sums of `𝔎^k` are at most `(1 − γ_min/max_T Γ̄(T))^k`.
* `Skeleton.PricedGrammar.spine_occupation` — every rule: `Σ_k 𝔎^k(s, R) = v_s(R)·Γ̄(R)/Γ̄(s)`, and
  the `R`-nodes on the path to the marked node carry charge-pointed mass `v_s(R)·Γ̄(R)`.
* `Skeleton.PricedGrammar.spine_stopping` — every rule: the stopping law is `v_s(R)·d(R)/Γ̄(s)` on
  rules and `t_s(p)·γ(p)/Γ̄(s)` on productions, sums to one on rules, and is `v_s(R)/Σ_S v_s(S)` at
  the unit charge.
* `Skeleton.PricedGrammar.chargePointed_manyToOne` — every rule, every nonnegative statistic `F`:
  `𝔼[Σ_u γ(p_u)·F(τ_u)] = Σ_p t_s(p)·γ(p)·𝔼[F | the root applies p]`, equivalently
  `Γ̄(s)·Σ_p stop_s(p)·𝔼[F | the root applies p]`.
* `Skeleton.PricedGrammar.equalShares_iff_rootApplies` — every rule: the shares are the equal shares
  exactly when every production of every rule `R` holds the root mass `Γ̄(R)/n_R`; then the spine
  picks each production with probability `1/n_R` and `Γ̄(R)` is the harmonic mean `n_R/Σ_p Γ̄(p)⁻¹`.

## Modeling decisions

* **A mass is a measurement.** The mass of a set of charge-pointed derivations is the lower
  integral, against `PricedGrammar.derivationMeasure`, of the sum over the marked nodes in the set
  of `γ(p_u)`, read as `u.prod.elim 0 (ofReal ∘ γ)`: the charge of the production the node applies,
  `0` at a node that terminates (none does on a skeleton). Nothing is drawn from the charge-pointed
  masses and no law is formed from them.
* **The spine is its kernel.** `spineKernel` is the mean matrix of the output conjugated by the
  solved charges (`Matrix.diagConj`), `spineKilling` is `d/Γ̄`. "The probability that the spine
  survives `k` steps" is the row sum of `𝔎^k`, its occupation the Green function `Σ_k 𝔎^k(s, ·)`
  and its stopping law `Σ_k 𝔎^k(s, R)·kill(R)`, all as real series.
* **Expected counts.** `t_s(p)` is `PricedGrammar.expectedUses`, `v_s(R)` is
  `PricedGrammar.expectedVisits`, `d(R)` is `PricedGrammar.chargePerNode`, `Γ̄(p)` is
  `PricedGrammar.prodSolvedCharge`; all masses live in `[0, ∞]`.
* **The path count.** The `S`-nodes on the path from the root to `u` are counted from
  `u.path` (each step records the parent's rule) plus one when `u` itself is labelled `S`.
* **Conditioning.** "Given that the root applies `p`" is `ProbabilityTheory.cond` of the law from
  the rule of `p` at the event `{σ | ∃ ch, σ = Derivation.node p ch}`.

## Scope

* Productivity of the skeleton is not assumed. The pathwise node identities hold on every
  derivation of every skeleton.
* The share vector is the one a `PricedGrammar` carries: positive and summing to `n_R` at every
  rule. Shares that do not sum to `n_R` are not treated here.
* No law of a spine process on paths is constructed: the spine is described by the kernel, the
  killing and the series above, and the many-to-one identity reads only the derivation below the
  marked node, not the path leading to it.

## Tags

charge-pointed derivation, spine, many-to-one, Green function, harmonic mean, share vector
-/
@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace DerivationNodes

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The charge summed over the nodes is the accumulated charge**: the sum over the nodes of a
derivation of the reward of the production each node applies is the reward
accumulated along the derivation. -/
theorem Node.tsum_prod_elim_eq_derivAccum (r : ∀ T : V, G.Production T → ℝ≥0∞) :
    ∀ {R : V} (τ : G.Derivation R),
      ∑' u : Node τ, u.prod.elim 0 (fun e => r e.1 e.2) = DerivationLaw.derivAccum r τ := by
  intro R τ
  induction τ with
  | node p ch ih =>
      rw [Node.tsum_node]
      exact congrArg (r _ p + ·) (Finset.sum_congr rfl fun c _ => ih c.1 c.2)

variable [DecidableEq V]

/-- **The sum over the `S`-labelled nodes is the fringe total**: summing a statistic of the
sub-derivation over the nodes of rule `S` gives `DerivationLaw.derivFringeTotal`. -/
theorem Node.tsum_ite_rule_eq_derivFringeTotal (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) (S : V) :
    ∀ {R : V} (τ : G.Derivation R),
      ∑' u : Node τ, (if u.rule = S then χ u.rule u.subtree else 0) =
        DerivationLaw.derivFringeTotal χ S τ := by
  intro R τ
  induction τ with
  | node p ch ih =>
      rw [Node.tsum_node, DerivationLaw.derivFringeTotal_node]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun c _ => ih c.1 c.2)

/-- **The sum over all nodes is the sum of the fringe totals over the rules.** -/
theorem Node.tsum_eq_sum_derivFringeTotal (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) {R : V}
    (τ : G.Derivation R) :
    ∑' u : Node τ, χ u.rule u.subtree = ∑ S, DerivationLaw.derivFringeTotal χ S τ := by
  simp_rw [← Node.tsum_ite_rule_eq_derivFringeTotal]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact tsum_congr fun u => by simp

/-- **The path count is a fringe total of the accumulated reward.** Weighting every node by the
reward of its production and by the number of `S`-nodes on its path from the root (both ends
included) gives the sum, over the `S`-nodes, of the reward accumulated in their sub-derivations. -/
theorem Node.tsum_mul_count_path_eq_derivFringeTotal (r : ∀ T : V, G.Production T → ℝ≥0∞)
    (S : V) : ∀ {R : V} (τ : G.Derivation R),
      ∑' u : Node τ, u.prod.elim 0 (fun e => r e.1 e.2) *
          (((u.path.map fun z => z.1.1).count S + if u.rule = S then 1 else 0 : ℕ) : ℝ≥0∞) =
        DerivationLaw.derivFringeTotal (fun _ σ => DerivationLaw.derivAccum r σ) S τ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
      rw [Node.tsum_node, DerivationLaw.derivFringeTotal_node]
      have hc : ∀ c : Σ T : V, Fin (G.mult R p T),
          ∑' n : Node (ch c.1 c.2), n.prod.elim 0 (fun e => r e.1 e.2) *
            (((((⟨⟨R, p⟩, c⟩ : Stepdata G) :: n.path).map fun z => z.1.1).count S +
              if n.rule = S then 1 else 0 : ℕ) : ℝ≥0∞) =
          DerivationLaw.derivFringeTotal (fun _ σ => DerivationLaw.derivAccum r σ) S (ch c.1 c.2) +
            (if R = S then DerivationLaw.derivAccum r (ch c.1 c.2) else 0) := by
        intro c
        rw [← ih c.1 c.2, ← Node.tsum_prod_elim_eq_derivAccum r (ch c.1 c.2)]
        by_cases hR : R = S
        · rw [if_pos hR, ← ENNReal.tsum_add]
          refine tsum_congr fun n => ?_
          simp only [List.map_cons, List.count_cons, beq_iff_eq, if_pos hR]
          push_cast
          ring
        · rw [if_neg hR, add_zero]
          refine tsum_congr fun n => ?_
          simp only [List.map_cons, List.count_cons, beq_iff_eq, if_neg hR, add_zero]
      have hroot : r R p *
          (((([] : List (Stepdata G)).map fun z => z.1.1).count S + if R = S then 1 else 0 : ℕ) :
            ℝ≥0∞) = if R = S then r R p else 0 := by
        split_ifs <;> simp
      refine (congrArg₂ (· + ·) hroot (Finset.sum_congr rfl fun c _ => hc c)).trans ?_
      by_cases hR : R = S
      · simp only [if_pos hR, Finset.sum_add_distrib]
        change _ = (r R p + _) + _
        ring
      · simp only [if_neg hR, add_zero, zero_add]

end DerivationNodes

namespace Skeleton

namespace PricedGrammar

open DerivationNodes

section Spine

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The spine kernel on rules**, `𝔎(R, S) = M(R, S)·Γ̄(S)/Γ̄(R)`: the mean matrix of the output of
a priced grammar conjugated by its solved charges, `M` that matrix and `Γ̄` those charges. -/
noncomputable def spineKernel (P : G.PricedGrammar) : Matrix V V ℝ :=
  P.meanMat.diagConj P.solvedCharge

/-- **The killing rate of the spine**, `d(R)/Γ̄(R)`: the charge per node over the
solved charge. -/
noncomputable def spineKilling (P : G.PricedGrammar) : V → ℝ :=
  fun R => P.chargePerNode R / P.solvedCharge R

/-- **The killing rate of the spine is the stop rate**: the charge per node `d(R)` over the solved
charge `Γ̄(R)` is the stop rate of the pricing output at the charge and the shares of the priced
grammar. -/
theorem spineKilling_eq_stopRate (P : G.PricedGrammar) :
    P.spineKilling = G.stopRate P.charge P.shares := by
  have h : P.solvedCharge = G.chargedLfp P.charge P.shares :=
    (ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint P.charge_pos P.isShareVector.1
      P.isFixedPoint).symm
  funext R
  simp only [spineKilling, stopRate, ← h]
  simp only [chart, ← h]
  rfl

end Spine

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A statistic summed over the nodes of one rule** is a fringe decomposition: summing a statistic
`χ` of the sub-derivation over the `S`-nodes of a derivation from `s` has mean `v_s(S)·𝔼_S[χ]`. Here
the derivation law is that of the output of a priced grammar, `v_s(S)` the expected number of
`S`-nodes from `s` and `𝔼_S` the mean over derivations from `S`. -/
theorem lintegral_tsum_node_ite_rule (P : G.PricedGrammar) (χ : ∀ T : V, G.Derivation T → ℝ≥0∞)
    (s S : V) :
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ, (if u.rule = S then χ u.rule u.subtree else 0)
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.expectedVisits s S) * ∫⁻ σ, χ S σ ∂P.derivationMeasure S := by
  simp_rw [Node.tsum_ite_rule_eq_derivFringeTotal]
  exact lintegral_derivFringeTotal_eq_ofReal_mul P.output_isProperLaw P.isSubcriticalLaw_output
    χ s S

/-- **The charge at the root, against a statistic.** On a skeleton, the mean over derivations from
`R` of the charge of the root production times a statistic `F ≥ 0` is
`Σ_p γ(p)·𝔼[F; the root applies p]`. Here the derivation law is that of the output of a priced
grammar with charge `γ`. -/
theorem lintegral_prod_root_charge_mul (P : G.PricedGrammar) (R : V)
    (F : G.Derivation R → ℝ≥0∞) :
    ∫⁻ σ, (Node.root σ).prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F σ
        ∂P.derivationMeasure R =
      ∑ p : G.Production R, ENNReal.ofReal (P.charge R p) *
        ∫⁻ σ in {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}, F σ
          ∂P.derivationMeasure R := by
  rw [lintegral_eq_sum_setLIntegral_rootApplies]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← lintegral_const_mul _ Measurable.of_discrete]
  refine setLIntegral_congr_fun MeasurableSet.of_discrete fun σ hσ => ?_
  obtain ⟨ch, rfl⟩ := hσ
  rfl

/-! ### Charge-pointed masses -/

/-- **The total charge-pointed mass is the solved charge.** On a skeleton, at every charge and share
vector: the mean over derivations from `s` of the charge summed over their nodes is `Γ̄(s)`. -/
theorem lintegral_tsum_node_charge (P : G.PricedGrammar) (s : V) :
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) ∂P.derivationMeasure s =
      ENNReal.ofReal (P.solvedCharge s) := by
  rw [← P.lintegral_accumulatedCharge s]
  refine lintegral_congr fun τ => ?_
  exact (Node.tsum_prod_elim_eq_derivAccum (DerivationLaw.chargeStat P.charge) τ).trans
    (congrFun (P.derivAccum_chargeStat_eq_accumulatedCharge s) τ)

open scoped Classical in
/-- **The charge-pointed mass of a production.** The charge-pointed derivations from `s` whose
marked node applies `p ∈ R` have mass `t_s(p)·γ(p)`, `t_s(p)` the expected number of uses of `p`
from `s` and `γ` the charge of the priced grammar. -/
theorem lintegral_tsum_node_ite_prod (P : G.PricedGrammar) (s R : V)
    (p : G.Production R) :
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        (if u.prod = some ⟨R, p⟩ then ENNReal.ofReal (P.charge R p) else 0)
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.expectedUses s p * P.charge R p) := by
  have hv : 0 ≤ P.expectedVisits s R := ENNReal.toReal_nonneg
  set A : Set (G.Derivation R) := {σ | ∃ ch, σ = Derivation.node p ch}
  have hpt : ∀ τ : G.Derivation s, ∑' u : Node τ,
      (if u.prod = some ⟨R, p⟩ then ENNReal.ofReal (P.charge R p) else 0) =
      ∑' u : Node τ, (if u.rule = R then
        (fun (T : V) (σ : G.Derivation T) =>
          if (Node.root σ).prod = some ⟨R, p⟩ then ENNReal.ofReal (P.charge R p) else 0)
          u.rule u.subtree else 0) := fun τ => tsum_congr fun u => by
    beta_reduce
    rw [← Node.prod_eq_prod_root_subtree u]
    by_cases hu : u.prod = some ⟨R, p⟩
    · rw [if_pos hu, if_pos (Node.fst_prod_eq_rule G u _ hu).symm]
    · rw [if_neg hu]; split_ifs <;> rfl
  refine (lintegral_congr hpt).trans ((P.lintegral_tsum_node_ite_rule (fun T σ =>
    if (Node.root σ).prod = some ⟨R, p⟩ then ENNReal.ofReal (P.charge R p) else 0) s R).trans ?_)
  have hA : P.derivationMeasure R A = ENNReal.ofReal (P.output R p) :=
    RootConditioning.measure_rootApplies G P.output_isProperLaw P.isSubcriticalLaw_output p
  have hχ : (fun σ : G.Derivation R =>
      if (Node.root σ).prod = some ⟨R, p⟩ then ENNReal.ofReal (P.charge R p) else 0) =
      A.indicator fun _ => ENNReal.ofReal (P.charge R p) := by
    funext σ
    by_cases hσ : σ ∈ A
    · rw [Set.indicator_of_mem hσ, if_pos ((Node.prod_root_eq_some_iff σ p).2 hσ)]
    · rw [Set.indicator_of_notMem hσ, if_neg fun h => hσ ((Node.prod_root_eq_some_iff σ p).1 h)]
  simp only [hχ]
  rw [lintegral_indicator_const MeasurableSet.of_discrete, hA,
    P.expectedUses_eq, VisitationNeumann.expectedUses_eq_expectedVisits_mul G
      P.output_isProperLaw P.isSubcriticalLaw_output, ← P.expectedVisits_eq,
    ← ENNReal.ofReal_mul (P.charge_pos R p).le, ← ENNReal.ofReal_mul hv]
  congr 1
  ring

/-- **The charge-pointed mass of a rule.** On a skeleton: the charge-pointed derivations from `s`
whose marked node is labelled `R` have mass `v_s(R)·d(R)`, `v_s(R)` the expected number of `R`-nodes
from `s` and `d(R)` the charge per node of the priced grammar at `R`. -/
theorem lintegral_tsum_node_ite_rule_charge (P : G.PricedGrammar) (s R : V) :
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        (if u.rule = R then u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) else 0)
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.expectedVisits s R * P.chargePerNode R) := by
  have hv : 0 ≤ P.expectedVisits s R := ENNReal.toReal_nonneg
  have hpt : ∀ τ : G.Derivation s, ∑' u : Node τ,
      (if u.rule = R then u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) else 0) =
      ∑' u : Node τ, (if u.rule = R then
        (fun (T : V) (σ : G.Derivation T) =>
          (Node.root σ).prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * 1)
          u.rule u.subtree else 0) := fun τ => tsum_congr fun u => by
    beta_reduce
    rw [mul_one, ← Node.prod_eq_prod_root_subtree u]
  refine (lintegral_congr hpt).trans ((P.lintegral_tsum_node_ite_rule (fun T σ =>
    (Node.root σ).prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * 1) s R).trans ?_)
  rw [lintegral_prod_root_charge_mul]
  have hA : ∀ p : G.Production R,
      P.derivationMeasure R {σ | ∃ ch, σ = Derivation.node p ch} = ENNReal.ofReal (P.output R p) :=
    fun p =>
      RootConditioning.measure_rootApplies G P.output_isProperLaw P.isSubcriticalLaw_output p
  simp only [setLIntegral_one, hA]
  rw [ENNReal.ofReal_mul hv, P.chargePerNode_eq, chargePerNodeOfOutput_apply, ← P.output_eq,
    ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg (P.output_isProperLaw.1 R p) (P.charge_pos R p).le]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [ENNReal.ofReal_mul (P.output_isProperLaw.1 R p), mul_comm]

/-- **The charge-pointed mass of a root choice.** On a skeleton: the charge-pointed derivations from
`s` whose root applies `p` have mass `P(p|s)·Γ̄(p)`, `P(p|s)` the probability of `p` under the
output of the priced grammar and `Γ̄(p)` the solved charge through `p`. -/
theorem setLIntegral_rootApplies_tsum_node_charge (P : G.PricedGrammar) (s : V)
    (p : G.Production s) :
    ∫⁻ τ in {σ : G.Derivation s | ∃ ch, σ = Derivation.node p ch},
        ∑' u : Node τ, u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2))
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.output s p * P.prodSolvedCharge s p) := by
  set A : Set (G.Derivation s) := {σ | ∃ ch, σ = Derivation.node p ch}
  set r := DerivationLaw.chargeStat P.charge
  have hsub := P.isSubcritical_law
  have hpt : ∀ τ : G.Derivation s, ∑' u : Node τ,
      u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) = DerivationLaw.derivAccum r τ :=
    fun τ => Node.tsum_prod_elim_eq_derivAccum r τ
  rw [setLIntegral_congr_fun MeasurableSet.of_discrete fun τ _ => hpt τ,
    ← lintegral_indicator MeasurableSet.of_discrete,
    P.derivationMeasure_eq_derivPMF s, PMF.lintegral_toMeasure, PMF.expect_def]
  simp_rw [DerivationLaw.derivPMF_apply]
  classical
  rw [DerivationLaw.tsum_weight_node P.law _
    (fun q c => if q = p then r s q + ∑ y, DerivationLaw.derivAccum r (c y) else 0)]
  · rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (fun h => absurd (Finset.mem_univ p) h)]
    simp only [↓reduceIte, mul_add, Finset.mul_sum]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, DerivationLaw.tsum_weight_offspring P.law hsub p,
      one_mul, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [DerivationLaw.tsum_weight_single P.law hsub p
      (fun _ w => DerivationLaw.derivAccum r w)]
    rw [DerivationLaw.sum_sigma_mult p (fun T => ∑' w : G.Derivation T,
      DerivationLaw.derivMass P.law w * DerivationLaw.derivAccum r w)]
    have hfm : ∀ T : V, ∑' w : G.Derivation T,
        DerivationLaw.derivMass P.law w * DerivationLaw.derivAccum r w =
          ENNReal.ofReal (P.solvedCharge T) := P.firstMoment_chargeStat
    have hpm : P.law.productionLaw s p = ENNReal.ofReal (P.output s p) := by
      rw [law_productionLaw_apply P s, ← P.output_eq]
    simp only [hfm, hpm]
    rw [prodSolvedCharge_eq, prodChargeFun_apply,
      ENNReal.ofReal_mul (P.output_isProperLaw.1 s p),
      ENNReal.ofReal_add (P.charge_pos s p).le
        (Finset.sum_nonneg fun T _ => mul_nonneg (Nat.cast_nonneg _) (P.solvedCharge_nonneg T)),
      ENNReal.ofReal_sum_of_nonneg
        fun T _ => mul_nonneg (Nat.cast_nonneg _) (P.solvedCharge_nonneg T)]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun T _ => ?_))
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro q ch
    by_cases hq : q = p
    · subst hq
      rw [Set.indicator_of_mem (show Derivation.node q ch ∈ A from ⟨ch, rfl⟩), if_pos rfl]
      rfl
    · rw [if_neg hq]
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨ch', h⟩
      exact hq (Derivation.node.inj h).1

/-- **The share vector is the root choice of a unit of charge.** On a skeleton, at every charge and
share vector: the charge-pointed derivations from `s` whose root applies `p` have mass `P(p|s)·Γ̄(p)
= m_p·Γ̄(s)/n_s`, and their share of the total charge-pointed mass is `m_p/n_s`. -/
theorem rootApplies_chargePointed (P : G.PricedGrammar) (s : V)
    (p : G.Production s) :
    ∫⁻ τ in {σ : G.Derivation s | ∃ ch, σ = Derivation.node p ch},
        ∑' u : Node τ, u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2))
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.output s p * P.prodSolvedCharge s p) ∧
    ∫⁻ τ in {σ : G.Derivation s | ∃ ch, σ = Derivation.node p ch},
        ∑' u : Node τ, u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2))
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.shares s p * P.solvedCharge s / (G.n s : ℝ)) ∧
    (∫⁻ τ in {σ : G.Derivation s | ∃ ch, σ = Derivation.node p ch},
        ∑' u : Node τ, u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2))
        ∂P.derivationMeasure s) /
      (∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) ∂P.derivationMeasure s) =
      ENNReal.ofReal (P.shares s p / (G.n s : ℝ)) := by
  have h1 := P.setLIntegral_rootApplies_tsum_node_charge s p
  have h2 := h1.trans (congrArg ENNReal.ofReal (P.output_mul_prodSolvedCharge s p))
  refine ⟨h1, h2, ?_⟩
  have hΓ := P.solvedCharge_pos s
  rw [h2, P.lintegral_tsum_node_charge s, ← ENNReal.ofReal_div_of_pos hΓ]
  congr 1
  field_simp

/-! ### The spine kernel -/

/-- **The spine kernel and its killing.** On a skeleton, at every priced grammar (positive charge
`γ`, share vector `m`, solved charges `Γ̄`): the production choice `m_p/n_R` sums to one over the
productions of `R`; after `p` the spine stops with probability `γ(p)/Γ̄(p)` and moves to each
reference to `S` with probability `Γ̄(S)/Γ̄(p)`, which sum to one; marginalised to rules these give
the kernel `𝔎` and the killing, nonnegative, each row of `𝔎` plus the killing summing to one; the
killing is at least `γ_min/max_T Γ̄(T) > 0`, `γ_min` the least charge, and the row sums of `𝔎^k` are
at most `(1 − γ_min/max_T Γ̄(T))^k`. -/
theorem spineKernel_spec [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) :
    (∀ R : V, ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) = 1) ∧
    (∀ (R : V) (p : G.Production R),
      P.charge R p / P.prodSolvedCharge R p +
        ∑ S, (G.mult R p S : ℝ) * (P.solvedCharge S / P.prodSolvedCharge R p) = 1) ∧
    (∀ R S : V, P.spineKernel R S = ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) *
        ((G.mult R p S : ℝ) * (P.solvedCharge S / P.prodSolvedCharge R p))) ∧
    (∀ R : V, P.spineKilling R = ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) *
        (P.charge R p / P.prodSolvedCharge R p)) ∧
    (∀ R S : V, 0 ≤ P.spineKernel R S) ∧
    (∀ R : V, ∑ S, P.spineKernel R S + P.spineKilling R = 1) ∧
    0 < G.leastCharge P.charge / (⨆ T, P.solvedCharge T) ∧
    (∀ R : V, G.leastCharge P.charge / (⨆ T, P.solvedCharge T) ≤ P.spineKilling R) ∧
    ∀ (k : ℕ) (R : V), ∑ S, (P.spineKernel ^ k) R S ≤
      (1 - G.leastCharge P.charge / ⨆ T, P.solvedCharge T) ^ k := by
  have hΓ := P.solvedCharge_pos
  have hΓp : ∀ (R : V) (p : G.Production R), 0 < P.prodSolvedCharge R p :=
    fun R p => P.prodCharge_charge_solvedCharge_pos p
  have hn : ∀ R : V, (G.n R : ℝ) ≠ 0 := fun R => Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hout : ∀ (R : V) (p : G.Production R),
      P.output R p =
        P.shares R p / (G.n R : ℝ) * (P.solvedCharge R / P.prodSolvedCharge R p) := by
    intro R p
    have hpe : G.prodCharge P.charge P.solvedCharge p = P.prodSolvedCharge R p := rfl
    rw [P.output_eq, pricingOutput_apply, hpe]
    field_simp
  have hrow : ∀ R : V, ∑ S, P.spineKernel R S + P.spineKilling R = 1 := by
    intro R
    have h := congrFun P.solvedCharge_eq_chargePerNode_add_meanMat_mulVec R
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at h
    simp only [spineKernel, Matrix.diagConj_apply, spineKilling, ← Finset.sum_div, ← add_div]
    rw [div_eq_one_iff_eq (hΓ R).ne', add_comm, ← h]
  have hK0 : ∀ R S : V, 0 ≤ P.spineKernel R S := fun R S =>
    div_nonneg (mul_nonneg (G.meanMatrix_nonneg P.output_isProperLaw.1 R S)
      (P.solvedCharge_nonneg S)) (hΓ R).le
  have hc0 : 0 < G.leastCharge P.charge / (⨆ T, P.solvedCharge T) := by
    linarith [P.one_sub_leastCharge_div_iSup_lt_one]
  have hkill : ∀ R : V, G.leastCharge P.charge / (⨆ T, P.solvedCharge T) ≤ P.spineKilling R :=
    fun R => by
      have h1 := P.one_sub_iInf_le_one_sub_leastCharge_div_iSup
      have h2 : ⨅ T, P.chargePerNode T / P.solvedCharge T ≤ P.spineKilling R :=
        ciInf_le (Set.finite_range _).bddBelow R
      linarith
  refine ⟨fun R => ?_, fun R p => ?_, fun R S => ?_, fun R => ?_, hK0, hrow, hc0, hkill, ?_⟩
  · rw [← Finset.sum_div, P.isShareVector.2 R, div_self (hn R)]
  · simp only [← mul_div_assoc, ← Finset.sum_div, ← add_div]
    rw [div_eq_one_iff_eq (hΓp R p).ne', prodSolvedCharge_eq, prodChargeFun_apply]
  · rw [spineKernel, Matrix.diagConj_apply, P.meanMat_eq, meanMat_apply, ← P.output_eq,
      Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hout]
    field_simp [(hΓ R).ne', (hΓp R p).ne']
  · rw [spineKilling, P.chargePerNode_eq, chargePerNodeOfOutput_apply, ← P.output_eq,
        Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hout]
    field_simp [(hΓ R).ne', (hΓp R p).ne']
  · intro k R
    obtain ⟨⟨R₀, _⟩⟩ := ‹Nonempty ((R : V) × G.Production R)›
    have hle : ∀ R : V, P.spineKilling R ≤ 1 := fun R => by
      linarith [hrow R, Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) => hK0 R S]
    refine Matrix.sum_pow_apply_le_pow (by linarith [hkill R₀, hle R₀]) hK0 (fun R => ?_) k R
    linarith [hrow R, hkill R]

/-! ### Occupation and stopping law of the spine -/

/-- **The Green function of the spine kernel** is the Neumann series of the mean matrix
transformed by the solved charges: `Σ_k 𝔎^k(s, R) = v_s(R)·Γ̄(R)/Γ̄(s)`. -/
theorem hasSum_spineKernel_pow (P : G.PricedGrammar) (s R : V) :
    HasSum (fun k : ℕ => (P.spineKernel ^ k) s R)
      (P.expectedVisits s R * P.solvedCharge R / P.solvedCharge s) := by
  have hM : HasSum (fun k : ℕ => (P.meanMat ^ k) s R) (P.expectedVisits s R) := by
    have h := Pi.hasSum.1 (VisitationNeumann.hasSum_transpose_pow_single_of_pricedGrammar G P s) R
    simpa [Matrix.mulVec_single_one, ← Matrix.transpose_pow] using h
  have hK : (fun k : ℕ => (P.spineKernel ^ k) s R) =
      fun k => (P.meanMat ^ k) s R * P.solvedCharge R / P.solvedCharge s := by
    funext k
    rw [spineKernel, Matrix.diagConj_pow _ (P.solvedCharge_pos),
      Matrix.diagConj_apply]
  rw [hK]
  exact (hM.mul_right _).div_const _

/-- **The occupation read on the charge-pointed derivations.** The nodes labelled `R` on the
path from the root to the marked node, both ends included, carry charge-pointed mass
`v_s(R)·Γ̄(R)`. -/
theorem lintegral_tsum_node_charge_mul_count (P : G.PricedGrammar)
    (s R : V) :
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) *
          (((u.path.map fun z => z.1.1).count R + if u.rule = R then 1 else 0 : ℕ) : ℝ≥0∞)
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.expectedVisits s R * P.solvedCharge R) := by
  have hv : 0 ≤ P.expectedVisits s R := ENNReal.toReal_nonneg
  refine (lintegral_congr fun τ =>
      Node.tsum_mul_count_path_eq_derivFringeTotal (DerivationLaw.chargeStat P.charge) R τ).trans ?_
  refine (lintegral_derivFringeTotal_eq_ofReal_mul P.output_isProperLaw
    P.isSubcriticalLaw_output _ s R).trans ?_
  have h := P.lintegral_accumulatedCharge R
  rw [← P.derivAccum_chargeStat_eq_accumulatedCharge R] at h
  change ENNReal.ofReal (P.expectedVisits s R) * _ = _
  rw [show (∫⁻ σ, DerivationLaw.derivAccum (DerivationLaw.chargeStat P.charge) σ
      ∂G.derivationMeasure P.output P.output_isProperLaw R) = ENNReal.ofReal (P.solvedCharge R)
      from h, ← ENNReal.ofReal_mul hv]

/-- **The occupation of the spine.** The Green function of the spine kernel from `s` is
`v_s(R)·Γ̄(R)/Γ̄(s)`, and the nodes labelled `R` on the path from the root to the marked node carry
charge-pointed mass `v_s(R)·Γ̄(R)`. -/
theorem spine_occupation (P : G.PricedGrammar) (s : V) :
    (∀ R : V, HasSum (fun k : ℕ => (P.spineKernel ^ k) s R)
      (P.expectedVisits s R * P.solvedCharge R / P.solvedCharge s)) ∧
    ∀ R : V,
      ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
          u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) *
            (((u.path.map fun z => z.1.1).count R + if u.rule = R then 1 else 0 : ℕ) : ℝ≥0∞)
          ∂P.derivationMeasure s =
        ENNReal.ofReal (P.expectedVisits s R * P.solvedCharge R) :=
  ⟨P.hasSum_spineKernel_pow s, P.lintegral_tsum_node_charge_mul_count s⟩

/-- **The expected visits weighted by the charge per node sum to the solved charge**:
`Σ_R v_s(R)·d(R) = Γ̄(s)`. -/
theorem sum_expectedVisits_mul_chargePerNode (P : G.PricedGrammar) (s : V) :
    ∑ R, P.expectedVisits s R * P.chargePerNode R = P.solvedCharge s := by
  rw [← P.sum_meanTreeLawVisitation_mul_chargePerNode s,
    ← VisitationNeumann.expectedVisits_eq_meanTreeLawVisitation G P s]

/-- **The stopping law of the spine.** The spine from `s` stops at a node of rule `R` with
probability `v_s(R)·d(R)/Γ̄(s)` and stops having applied `p ∈ R` with probability
`t_s(p)·γ(p)/Γ̄(s)`; the stopping law on rules sums to one, and at the unit charge it is
`v_s(R)/Σ_S v_s(S)`. -/
theorem spine_stopping (P : G.PricedGrammar) (s : V) :
    (∀ R : V, HasSum (fun k : ℕ => (P.spineKernel ^ k) s R * P.spineKilling R)
      (P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s)) ∧
    (∀ (R : V) (p : G.Production R), HasSum (fun k : ℕ => (P.spineKernel ^ k) s R *
        (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p)))
      (P.expectedUses s p * P.charge R p / P.solvedCharge s)) ∧
    ∑ R, P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s = 1 ∧
    (P.charge = G.unitCharge → ∀ R : V,
      P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s =
        P.expectedVisits s R / ∑ S, P.expectedVisits s S) := by
  have hΓ := P.solvedCharge_pos
  have hsum := P.sum_expectedVisits_mul_chargePerNode s
  refine ⟨fun R => ?_, fun R p => ?_, ?_, fun hc R => ?_⟩
  · have hval : P.expectedVisits s R * P.solvedCharge R / P.solvedCharge s *
        P.spineKilling R = P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s := by
      simp only [spineKilling]
      field_simp [(hΓ R).ne', (hΓ s).ne']
    rw [← hval]
    exact (P.hasSum_spineKernel_pow s R).mul_right _
  · have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    have hval : P.expectedVisits s R * P.solvedCharge R / P.solvedCharge s *
        (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p)) =
        P.expectedUses s p * P.charge R p / P.solvedCharge s := by
      rw [VisitationNeumann.expectedUses_eq_of_pricedGrammar G P s p]
      field_simp [(hΓ R).ne', (hΓ s).ne', (P.prodCharge_charge_solvedCharge_pos p).ne']
    rw [← hval]
    exact (P.hasSum_spineKernel_pow s R).mul_right _
  · rw [← Finset.sum_div, hsum, div_self (hΓ s).ne']
  · have hd : ∀ T : V, P.chargePerNode T = 1 := fun T => by
      rw [P.chargePerNode_eq, chargePerNodeOfOutput_apply, ← P.output_eq, hc]
      simpa [unitCharge] using P.output_isProperLaw.2 T
    simp only [hd, mul_one] at hsum ⊢
    rw [hsum]

/-! ### Many-to-one at the marked node -/

/-- **Many-to-one at the marked node.** On a skeleton, for every nonnegative statistic `F` of the
derivation below a node: the mean over derivations from `s` of `Σ_u γ(p_u)·F(τ_u)` is `Σ_p
t_s(p)·γ(p)·𝔼[F | the root applies p]`, the conditional law being the derivation law from the rule
of `p` given that its root applies `p`. -/
theorem lintegral_tsum_node_charge_mul_subtree (P : G.PricedGrammar) (s : V)
    (F : ∀ T : V, G.Derivation T → ℝ≥0∞) :
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F u.rule u.subtree
        ∂P.derivationMeasure s =
      ∑ R, ∑ p : G.Production R, ENNReal.ofReal (P.expectedUses s p * P.charge R p) *
        ∫⁻ σ, F R σ
          ∂(P.derivationMeasure R)[|{σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}] := by
  have hpt : ∀ τ : G.Derivation s, ∑' u : Node τ,
      u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F u.rule u.subtree =
      ∑ R, DerivationLaw.derivFringeTotal (fun (T : V) (σ : G.Derivation T) =>
        (Node.root σ).prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F T σ) R τ :=
    fun τ => by
      rw [← Node.tsum_eq_sum_derivFringeTotal]
      exact tsum_congr fun u => by rw [Node.prod_eq_prod_root_subtree u]
  rw [lintegral_congr hpt, lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hv : 0 ≤ P.expectedVisits s R := ENNReal.toReal_nonneg
  have := P.isProbabilityMeasure_derivationMeasure R
  refine (lintegral_derivFringeTotal_eq_ofReal_mul P.output_isProperLaw
    P.isSubcriticalLaw_output _ s R).trans ?_
  change ENNReal.ofReal (P.expectedVisits s R) * ∫⁻ σ, _ ∂P.derivationMeasure R = _
  rw [lintegral_prod_root_charge_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hA : P.derivationMeasure R {σ | ∃ ch, σ = Derivation.node p ch} =
      ENNReal.ofReal (P.output R p) :=
    RootConditioning.measure_rootApplies G P.output_isProperLaw P.isSubcriticalLaw_output p
  rw [← lintegral_cond_mul_measure, hA, P.expectedUses_eq,
    VisitationNeumann.expectedUses_eq_expectedVisits_mul G P.output_isProperLaw
      P.isSubcriticalLaw_output, ← P.expectedVisits_eq,
    ENNReal.ofReal_mul (mul_nonneg hv (P.output_isProperLaw.1 R p)),
    ENNReal.ofReal_mul hv]
  ring

/-- **Many-to-one at the marked node, read through the spine.** The same mean is
`Γ̄(s)·Σ_p stop_s(p)·𝔼[F | the root applies p]`, with `stop_s(p)` the spine's stopping law on
productions written as the series of the kernel's powers. -/
theorem lintegral_tsum_node_charge_mul_subtree_spine (P : G.PricedGrammar)
    (s : V) (F : ∀ T : V, G.Derivation T → ℝ≥0∞) :
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F u.rule u.subtree
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.solvedCharge s) *
        ∑ R, ∑ p : G.Production R,
          ENNReal.ofReal (∑' k : ℕ, (P.spineKernel ^ k) s R *
            (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) *
          ∫⁻ σ, F R σ
            ∂(P.derivationMeasure R)[|{σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}] := by
  have hΓ := P.solvedCharge_pos s
  rw [P.lintegral_tsum_node_charge_mul_subtree s F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [((P.spine_stopping s).2.1 R p).tsum_eq, ← mul_assoc, ← ENNReal.ofReal_mul hΓ.le,
    mul_div_cancel₀ _ hΓ.ne']

/-- **Many-to-one at the marked node**, both readings. -/
theorem chargePointed_manyToOne (P : G.PricedGrammar) (s : V)
    (F : ∀ T : V, G.Derivation T → ℝ≥0∞) :
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F u.rule u.subtree
        ∂P.derivationMeasure s =
      ∑ R, ∑ p : G.Production R, ENNReal.ofReal (P.expectedUses s p * P.charge R p) *
        ∫⁻ σ, F R σ
          ∂(P.derivationMeasure R)[|{σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}] ∧
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F u.rule u.subtree
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.solvedCharge s) *
        ∑ R, ∑ p : G.Production R,
          ENNReal.ofReal (∑' k : ℕ, (P.spineKernel ^ k) s R *
            (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) *
          ∫⁻ σ, F R σ
            ∂(P.derivationMeasure R)[|{σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}] :=
  ⟨P.lintegral_tsum_node_charge_mul_subtree s F,
    P.lintegral_tsum_node_charge_mul_subtree_spine s F⟩

/-! ### Equal shares -/

/-- **Equal shares are equal root masses.** On a skeleton: the shares are the equal shares exactly
when each production of every rule `R` holds the share `Γ̄(R)/n_R` of the charge-pointed mass from
`R` by the root's choice; at the equal shares the spine picks every production of `R` with
probability `1/n_R`, and `Γ̄(R)` is the harmonic mean `n_R/Σ_p Γ̄(p)⁻¹` of the solved charges
through the productions. -/
theorem equalShares_iff_rootApplies (P : G.PricedGrammar) :
    (P.shares = G.equalShares ↔ ∀ (R : V) (p : G.Production R),
      ∫⁻ τ in {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch},
          ∑' u : Node τ, u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2))
          ∂P.derivationMeasure R =
        ENNReal.ofReal (P.solvedCharge R / (G.n R : ℝ))) ∧
    (P.shares = G.equalShares → ∀ R : V,
      (∀ p : G.Production R, P.shares R p / (G.n R : ℝ) = 1 / (G.n R : ℝ)) ∧
      P.solvedCharge R = (G.n R : ℝ) / ∑ p : G.Production R, (P.prodSolvedCharge R p)⁻¹) := by
  have hΓ := P.solvedCharge_pos
  have hm1 : ∀ (R : V) (p : G.Production R), G.equalShares R p = 1 := fun _ _ => rfl
  refine ⟨⟨fun h R p => ?_, fun h => ?_⟩, fun h R => ⟨fun p => by rw [h, hm1], ?_⟩⟩
  · rw [(P.rootApplies_chargePointed R p).2.1, h, hm1, one_mul]
  · funext R p
    have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
    have h1 := (P.rootApplies_chargePointed R p).2.1.symm.trans (h R p)
    rw [ENNReal.ofReal_eq_ofReal_iff
      (div_nonneg (mul_nonneg (P.isShareVector.1 R p).le (hΓ R).le) hn.le)
      (div_nonneg (hΓ R).le hn.le)] at h1
    rw [hm1]
    field_simp at h1
    nlinarith [hΓ R]
  · have hacc := isShareAccounted_prodChargeFun G P.charge_pos P.isShareVector
      P.isFixedPoint
    rw [hacc.harmonic R, h]
    simp only [hm1, one_div]
    rfl

end PricedGrammar

end Skeleton

end PricedGrammars
