/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.OffspringExchange
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.BranchingProcess.GradedStrata

/-!
# Siblings are independent under the masses of any proper rows

Let `Q` be proper rows and `μ` a measure on the derivations from `s` that gives every derivation
`τ` its mass `Q(τ)`, the product of the rows over the nodes of `τ`. Nothing else is asked of `Q`: it
may be subcritical, critical or supercritical, and the total mass of `μ`, the probability that a
derivation from `s` finishes, may be below one. Pick a node by a selection that reads only the
outside of the subtree it selects, and condition `μ` on the event that this node applies a
production `p`. Then the sub-derivations at the references of `p` are mutually independent, and the
one at a reference is distributed as the masses of `Q` from the referenced rule, normalised to total
mass one: the law of that rule given that its derivation finishes. So the sibling mutual information
of `μ` is zero, and a measure on the derivations from `s` with positive sibling mutual information
somewhere has the masses of no proper rows.

The mechanism is the exchange of the offspring of the selected node. Summed over all offspring
tuples it gives the total masses of the referenced rules, which are one when the rows finish
and are carried as factors when they do not.

## Main results

* `Skeleton.isFiniteMeasure_of_singleton_eq_prob` — a measure with the masses of proper rows is
  finite.
* `Skeleton.singleton_eq_prob_of_eq_derivationMeasure` — a nonzero measure equal to the derivation
  measure of proper rows has their masses.
* `Skeleton.measure_selectedOffspringIs_mul_mass` — fixing the offspring of the selected node
  multiplies the mass by the masses of its derivations, up to the total masses of the referenced
  rules.
* `Skeleton.map_selectedOffspring_cond_of_singleton_eq_prob` — given that the selected node applies
  `p`, its offspring is distributed as the product of the normalised masses of the referenced
  rules.
* `Skeleton.map_selectedChild_cond_of_singleton_eq_prob`,
  `Skeleton.map_selectedChild_cond_eq_map_iff_of_singleton_eq_prob`,
  `Skeleton.iIndepFun_selectedChild_cond_of_singleton_eq_prob`,
  `Skeleton.indepFun_selectedChild_cond_of_singleton_eq_prob` — the law at one reference; that
  it is the unnormalised one exactly when the masses from the referenced rule sum to one; and the
  independence at all references and at two.
* `Skeleton.siblingMutualInfo_eq_zero_of_singleton_eq_prob` — the sibling mutual information is
  zero.
* `Skeleton.not_singleton_eq_prob_of_siblingMutualInfo_pos` — positive sibling mutual information
  excludes the masses of every proper rows.
* `Skeleton.map_selectedChild_cond`, `Skeleton.indepFun_selectedChild_cond`,
  `Skeleton.siblingMutualInfo_derivationMeasure`,
  `Skeleton.ne_derivationMeasure_of_siblingMutualInfo_pos` — the same facts at the measure
  `Skeleton.derivationMeasure`, where the sub-derivation at a reference has the derivation law from
  its rule.

## Modeling decisions

* **The law of rows is read by its masses**: `μ {τ} = ENNReal.ofReal (τ.prob Q)` at every
  derivation `τ`. The derivations from a rule are countably many and every set of them is
  measurable, so this determines `μ`. At subcritical rows `μ` is `Skeleton.derivationMeasure`
  (`RootConditioning.derivationMeasure_singleton`), which is the zero measure at all other rows.
* **Normalising** a finite measure `ν` is `ProbabilityTheory.cond ν Set.univ`, which is `ν` itself
  when `ν` is a probability measure (`ProbabilityTheory.cond_univ`).
* **Conditioning** is `ProbabilityTheory.cond`. The laws and the independence are stated when the
  conditioning event has positive mass; on a null event the conditioned law is zero and the sibling
  mutual information is `0` by its junk convention, so that statement is unconditional.

## Scope

The rows are proper; rows that do not sum to one are not treated. The independence is that of the
siblings of one selected node, and the selection reads nothing below the node it selects. The
derivations are finite ones: at supercritical rows nothing is said here about the part of the
branching process that does not finish.

## Tags

sibling, independence, mutual information, supercritical, critical, finishing
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {Q : G.ProdFun}
  {μ : Measure (G.Derivation s)}

omit [DecidableEq V] in
/-- The total mass of a measure with the masses of proper rows is the total mass of the start under
the offspring law of the rows. -/
theorem measure_univ_eq_mass_of_singleton_eq_prob (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) :
    μ Set.univ = DerivationLaw.mass (G.rowsLaw Q hQ) s := by
  rw [← Measure.tsum_indicator_apply_singleton μ _ MeasurableSet.univ, DerivationLaw.mass]
  exact tsum_congr fun τ => by rw [Set.indicator_univ, hμ, weight_rowsLaw]

omit [DecidableEq V] in
/-- **A measure with the masses of proper rows is finite**: its total mass is at most one. -/
theorem isFiniteMeasure_of_singleton_eq_prob (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) : IsFiniteMeasure μ :=
  ⟨by
    rw [measure_univ_eq_mass_of_singleton_eq_prob hQ hμ]
    exact (DerivationLaw.mass_le_one _ s).trans_lt ENNReal.one_lt_top⟩

/-- **A nonzero derivation measure has the masses of its rows**: a measure `μ ≠ 0` equal to the
derivation measure of proper rows `Q` gives every derivation its mass under `Q`. The derivation
measure is the zero measure at rows that are not subcritical, hence the hypothesis `μ ≠ 0`. -/
theorem singleton_eq_prob_of_eq_derivationMeasure (hQ : G.IsProperLaw Q) (hne : μ ≠ 0)
    (h : μ = G.derivationMeasure Q hQ s) : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q) := by
  subst h
  intro τ
  rw [G.derivationMeasure_of_isSubcritical Q hQ s
      (isSubcritical_rowsLaw_of_ne_zero (Measure.measure_univ_ne_zero.2 hne)),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton τ), DerivationLaw.derivPMF_apply,
    weight_rowsLaw]

/-- **Fixing the offspring of the selected node.** Under the masses of proper rows, the event that
the selected node applies `p` with the offspring `t`, times the total masses of the rules of the
references, is the event that it applies `p`, times the masses of the derivations of `t`. -/
theorem measure_selectedOffspringIs_mul_mass (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (t : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1) :
    μ (G.selectedOffspringIs sel p t) *
        ∏ z : Σ S : V, Fin (G.mult R p S), DerivationLaw.mass (G.rowsLaw Q hQ) z.1 =
      μ (G.selectedApplies sel p) * ∏ z, DerivationLaw.derivMass (G.rowsLaw Q hQ) (t z) := by
  set L := G.rowsLaw Q hQ
  have hmass : ∀ A : Set (G.Derivation s),
      μ A = ∑' x : A, DerivationLaw.derivMass L (x : G.Derivation s) := by
    intro A
    rw [← Measure.tsum_indicator_apply_singleton μ A MeasurableSet.of_discrete, ← tsum_subtype]
    exact tsum_congr fun x => by rw [hμ, ← weight_rowsLaw Q hQ]
  have hexch : ∀ c, μ (G.selectedOffspringIs sel p c) * ∏ z, DerivationLaw.derivMass L (t z) =
      μ (G.selectedOffspringIs sel p t) * ∏ z, DerivationLaw.derivMass L (c z) := by
    intro c
    let e : G.selectedOffspringIs sel p t ≃ G.selectedOffspringIs sel p c :=
      { toFun := fun y => ⟨sel.replaceOffspring p c y, (replaceOffspring_mem sel p y.2 c).1⟩
        invFun := fun x => ⟨sel.replaceOffspring p t x, (replaceOffspring_mem sel p x.2 t).1⟩
        left_inv := fun y => Subtype.ext (replaceOffspring_mem sel p y.2 c).2
        right_inv := fun x => Subtype.ext (replaceOffspring_mem sel p x.2 t).2 }
    rw [hmass, hmass, ← e.tsum_eq (fun x => DerivationLaw.derivMass L (x : G.Derivation s)),
      ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun y => weight_replaceOffspring L sel p y.2 c
  have hU : μ (G.selectedApplies sel p) = ∑' c, μ (G.selectedOffspringIs sel p c) := by
    rw [selectedApplies_eq_iUnion, measure_iUnion (pairwise_disjoint_selectedOffspringIs sel p)
      fun _ => MeasurableSet.of_discrete]
  rw [hU, ← ENNReal.tsum_mul_right, tsum_congr hexch, ENNReal.tsum_mul_left,
    ENNReal.tsum_pi_prod (β := fun x : (Σ U : V, Fin (G.mult R p U)) => G.Derivation x.fst)
      (fun _ w => DerivationLaw.derivMass L w)]
  rfl

/-- When the selected node applies `p` with positive mass, every rule that `p` references has
positive total mass: some derivation from it has positive mass. Here `μ` has the masses of proper
rows `Q`. -/
theorem mass_ne_zero_of_measure_selectedApplies_ne_zero (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (hE : μ (G.selectedApplies sel p) ≠ 0)
    (z : Σ S : V, Fin (G.mult R p S)) : DerivationLaw.mass (G.rowsLaw Q hQ) z.1 ≠ 0 := by
  obtain ⟨τ, ⟨a, -, ch, hsub⟩, hw⟩ : ∃ τ ∈ G.selectedApplies sel p, μ {τ} ≠ 0 := by
    by_contra h
    push Not at h
    refine hE ?_
    rw [← Measure.tsum_indicator_apply_singleton μ _ MeasurableSet.of_discrete]
    refine ENNReal.tsum_eq_zero.2 fun x => ?_
    by_cases hx : x ∈ G.selectedApplies sel p
    · rw [Set.indicator_of_mem hx, h x hx]
    · rw [Set.indicator_of_notMem hx]
  obtain ⟨K, hK, -⟩ := Derivation.weight_replaceAt (G.rowsLaw Q hQ) a τ hsub
  rw [hμ, ← weight_rowsLaw Q hQ, hK, DerivationLaw.weight_node] at hw
  intro hz
  have h0 : ∏ c : Σ S : V, Fin (G.mult R p S),
      DerivationLaw.derivMass (G.rowsLaw Q hQ) (ch c.1 c.2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ z) (ENNReal.tsum_eq_zero.1 hz (ch z.1 z.2))
  exact hw (by simp [h0])

/-- **The law of the offspring of the selected node.** Let `μ` have the masses of proper rows `Q`
from `s`, and let `ν T` have those from `T` at every rule `T`. Given that the selected node applies
`p` (an event of positive mass), the offspring of that node is distributed as the product, over the
references of `p`, of the measures `ν` of the referenced rules, each normalised to total mass one.
-/
theorem map_selectedOffspring_cond_of_singleton_eq_prob (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) {ν : ∀ T, Measure (G.Derivation T)}
    (hν : ∀ T (τ : G.Derivation T), ν T {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s)
    {R : V} (p : G.Production R) (hE : μ (G.selectedApplies sel p) ≠ 0) :
    (ProbabilityTheory.cond μ (G.selectedApplies sel p)).map (G.selectedOffspring sel p) =
      Measure.pi fun z : Σ S : V, Fin (G.mult R p S) =>
        (ProbabilityTheory.cond (ν z.1) Set.univ).map (Sigma.mk z.1) := by
  have hfin := isFiniteMeasure_of_singleton_eq_prob hQ hμ
  set L := G.rowsLaw Q hQ
  let M : (Σ S : V, Fin (G.mult R p S)) → ℝ≥0∞ := fun z => DerivationLaw.mass L z.1
  have hMt : ∀ z, M z ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (DerivationLaw.mass_le_one L z.1)
  have hM0 : ∀ z, M z ≠ 0 := mass_ne_zero_of_measure_selectedApplies_ne_zero hQ hμ sel p hE
  have hνu : ∀ z : Σ S : V, Fin (G.mult R p S), ν z.1 Set.univ = M z := fun z =>
    measure_univ_eq_mass_of_singleton_eq_prob hQ (hν z.1)
  have hprob : ∀ z : Σ S : V, Fin (G.mult R p S), IsProbabilityMeasure
      ((ProbabilityTheory.cond (ν z.1) Set.univ).map
        (Sigma.mk z.1 : _ → Σ T : V, G.Derivation T)) := fun z => by
    have := isFiniteMeasure_of_singleton_eq_prob hQ (hν z.1)
    have := ProbabilityTheory.cond_isProbabilityMeasure (μ := ν z.1) (s := Set.univ)
      (by rw [hνu]; exact hM0 z)
    exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  rw [Measure.ext_iff_singleton]
  intro w
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton w),
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete, ← Set.univ_pi_singleton w,
    Measure.pi_pi, Set.univ_pi_singleton w]
  by_cases hw : ∃ t : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1,
      w = fun z => ⟨z.1, t z⟩
  · obtain ⟨t, rfl⟩ := hw
    have href : ∀ z : Σ S : V, Fin (G.mult R p S),
        ((ProbabilityTheory.cond (ν z.1) Set.univ).map (Sigma.mk z.1))
          {(⟨z.1, t z⟩ : Σ T : V, G.Derivation T)} =
            (M z)⁻¹ * DerivationLaw.derivMass L (t z) := fun z => by
      have hpre : Sigma.mk z.1 ⁻¹' {(⟨z.1, t z⟩ : Σ T : V, G.Derivation T)} = {t z} := by
        ext x
        simp
      rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _), hpre,
        ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter, hνu, hν, weight_rowsLaw]
    have hP0 : ∏ z, M z ≠ 0 := Finset.prod_ne_zero_iff.2 fun z _ => hM0 z
    have hPt : ∏ z, M z ≠ ⊤ := ENNReal.prod_ne_top fun z _ => hMt z
    have hinv : ∏ z, (M z)⁻¹ = (∏ z, M z)⁻¹ :=
      (ENNReal.prod_inv_distrib fun z _ z' _ _ => Or.inl (hM0 z)).symm
    have hex := measure_selectedOffspringIs_mul_mass hQ hμ sel p t
    rw [selectedApplies_inter_preimage_selectedOffspring, Finset.prod_congr rfl fun z _ => href z,
      Finset.prod_mul_distrib, hinv]
    calc (μ (G.selectedApplies sel p))⁻¹ * μ (G.selectedOffspringIs sel p t)
        = (μ (G.selectedApplies sel p))⁻¹ *
            (μ (G.selectedOffspringIs sel p t) * ∏ z, M z) * (∏ z, M z)⁻¹ := by
          rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hP0 hPt, mul_one]
      _ = (∏ z, M z)⁻¹ * ∏ z, DerivationLaw.derivMass L (t z) := by
          rw [hex, ← mul_assoc, ENNReal.inv_mul_cancel hE (measure_ne_top _ _), one_mul, mul_comm]
  · have hz : ∃ z : Σ S : V, Fin (G.mult R p S), ∀ x : G.Derivation z.1, w z ≠ ⟨z.1, x⟩ := by
      by_contra h
      push Not at h
      choose t ht using h
      exact hw ⟨t, funext ht⟩
    obtain ⟨z, hz⟩ := hz
    rw [selectedApplies_inter_preimage_selectedOffspring_of_not sel p hz, measure_empty, mul_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    have hpre : Sigma.mk z.1 ⁻¹' {w z} = (∅ : Set (G.Derivation z.1)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h => hz x h.symm
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton _), hpre, measure_empty]

omit [DecidableEq V] in
/-- The masses of rows from a rule are the masses of a measure on the derivations from it. -/
theorem exists_measure_singleton_eq_prob (Q : G.ProdFun) (T : V) :
    ∃ ν : Measure (G.Derivation T), ∀ τ, ν {τ} = ENNReal.ofReal (τ.prob Q) :=
  ⟨Measure.sum fun τ : G.Derivation T => ENNReal.ofReal (τ.prob Q) • Measure.dirac τ,
    fun _ => Measure.sum_smul_dirac_singleton⟩

/-- **The law of the sub-derivation at a reference of the selected node.** Let `μ` have the masses
of proper rows `Q` from `s`. Given that the selected node applies `p` (an event of positive mass),
the sub-derivation at the reference `k` is distributed as the measure `ν` with the masses of `Q`
from the referenced rule, normalised to total mass one. -/
theorem map_selectedChild_cond_of_singleton_eq_prob (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (hE : μ (G.selectedApplies sel p) ≠ 0) (k : Σ S : V, Fin (G.mult R p S))
    {ν : Measure (G.Derivation k.1)} (hν : ∀ τ, ν {τ} = ENNReal.ofReal (τ.prob Q)) :
    (ProbabilityTheory.cond μ (G.selectedApplies sel p)).map (G.selectedChild sel k) =
      (ProbabilityTheory.cond ν Set.univ).map (Sigma.mk k.1) := by
  choose ν' hν' using fun T => exists_measure_singleton_eq_prob Q T
  obtain rfl : ν = ν' k.1 := Measure.ext_of_singleton fun τ => by rw [hν, hν']
  have h1 : G.selectedChild sel k = Function.eval k ∘ G.selectedOffspring sel p := rfl
  have hprob : ∀ z : Σ S : V, Fin (G.mult R p S), IsProbabilityMeasure
      ((ProbabilityTheory.cond (ν' z.1) Set.univ).map
        (Sigma.mk z.1 : _ → Σ T : V, G.Derivation T)) := fun z => by
    have := isFiniteMeasure_of_singleton_eq_prob hQ (hν' z.1)
    have := ProbabilityTheory.cond_isProbabilityMeasure (μ := ν' z.1) (s := Set.univ) (by
      rw [measure_univ_eq_mass_of_singleton_eq_prob hQ (hν' z.1)]
      exact mass_ne_zero_of_measure_selectedApplies_ne_zero hQ hμ sel p hE z)
    exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  rw [h1, ← Measure.map_map (measurable_pi_apply k) Measurable.of_discrete,
    map_selectedOffspring_cond_of_singleton_eq_prob hQ hμ hν' sel p hE, Measure.pi_map_eval,
    Finset.prod_congr rfl fun z _ => measure_univ, Finset.prod_const_one, one_smul]

/-- **When the sub-derivation at a reference has the law of its rule.** Let `μ` have the masses of
proper rows `Q` from `s`, and `ν` those from the rule of a reference of `p`. Given that the selected
node applies `p` (an event of positive mass), the sub-derivation at that reference is distributed as
`ν` itself exactly when the masses of `ν` sum to one, that is, when a derivation from that rule
finishes almost surely. -/
theorem map_selectedChild_cond_eq_map_iff_of_singleton_eq_prob (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (hE : μ (G.selectedApplies sel p) ≠ 0) (k : Σ S : V, Fin (G.mult R p S))
    {ν : Measure (G.Derivation k.1)} (hν : ∀ τ, ν {τ} = ENNReal.ofReal (τ.prob Q)) :
    (ProbabilityTheory.cond μ (G.selectedApplies sel p)).map (G.selectedChild sel k) =
        ν.map (Sigma.mk k.1) ↔ IsProbabilityMeasure ν := by
  constructor
  · intro h
    have hfin := isFiniteMeasure_of_singleton_eq_prob hQ hμ
    have : IsProbabilityMeasure (ProbabilityTheory.cond μ (G.selectedApplies sel p)) :=
      ProbabilityTheory.cond_isProbabilityMeasure hE
    have hu := congrArg (fun m : Measure (Σ T : V, G.Derivation T) => m Set.univ) h
    simp only [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at hu
    exact ⟨hu.symm⟩
  · intro hprob
    rw [map_selectedChild_cond_of_singleton_eq_prob hQ hμ sel p hE k hν,
      ProbabilityTheory.cond_univ]

/-- **The sub-derivations hanging from the selected node are independent** under the masses of
proper rows, given that this node applies `p` (an event of positive mass). -/
theorem iIndepFun_selectedChild_cond_of_singleton_eq_prob (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (hE : μ (G.selectedApplies sel p) ≠ 0) :
    ProbabilityTheory.iIndepFun (fun z : Σ S : V, Fin (G.mult R p S) => G.selectedChild sel z)
      (ProbabilityTheory.cond μ (G.selectedApplies sel p)) := by
  have hfin := isFiniteMeasure_of_singleton_eq_prob hQ hμ
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ (G.selectedApplies sel p)) :=
    ProbabilityTheory.cond_isProbabilityMeasure hE
  choose ν hν using fun T => exists_measure_singleton_eq_prob Q T
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun _ => Measurable.of_discrete.aemeasurable]
  simp only [fun z => map_selectedChild_cond_of_singleton_eq_prob hQ hμ sel p hE z (hν z.1)]
  exact map_selectedOffspring_cond_of_singleton_eq_prob hQ hμ hν sel p hE

/-- **Two siblings are independent** under the masses of proper rows, given that the selected node
applies `p` (an event of positive mass). -/
theorem indepFun_selectedChild_cond_of_singleton_eq_prob (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (hE : μ (G.selectedApplies sel p) ≠ 0)
    {i j : Σ S : V, Fin (G.mult R p S)} (hij : i ≠ j) :
    ProbabilityTheory.IndepFun (G.selectedChild sel i) (G.selectedChild sel j)
      (ProbabilityTheory.cond μ (G.selectedApplies sel p)) :=
  (iIndepFun_selectedChild_cond_of_singleton_eq_prob hQ hμ sel p hE).indepFun hij

/-- **The sibling mutual information vanishes** under the masses of proper rows, at every selection
reading only the outside of the node it selects, every production, every two distinct references and
all real functions of the two sub-derivations. -/
theorem siblingMutualInfo_eq_zero_of_singleton_eq_prob (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) {i j : Σ S : V, Fin (G.mult R p S)} (hij : i ≠ j)
    (f g : (Σ T : V, G.Derivation T) → ℝ) : G.siblingMutualInfo μ sel p i j f g = 0 := by
  have hfin := isFiniteMeasure_of_singleton_eq_prob hQ hμ
  rw [siblingMutualInfo_eq, SiblingInformation.mutualInfo_eq]
  by_cases hE : μ (G.selectedApplies sel p) = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hE, Measure.map_zero, Measure.map_zero,
      Measure.zero_prod, InformationTheory.klDiv_zero_left, Measure.coe_zero, Pi.zero_apply]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond μ (G.selectedApplies sel p)) :=
      ProbabilityTheory.cond_isProbabilityMeasure hE
    have hind := (indepFun_selectedChild_cond_of_singleton_eq_prob hQ hμ sel p hE hij).comp
      (Measurable.of_discrete (f := f)) (Measurable.of_discrete (f := g))
    have hmap := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).mp hind
    simp only [Function.comp_def] at hmap
    rw [hmap]
    exact InformationTheory.klDiv_self _

/-- **Positive sibling mutual information excludes the masses of every proper rows.** A measure on
the derivations from `s` with positive sibling mutual information at some selection, production and
pair of distinct references gives, at every proper rows `Q`, some derivation a mass other than its
mass under `Q`. -/
theorem not_singleton_eq_prob_of_siblingMutualInfo_pos (μ : Measure (G.Derivation s))
    (hpos : ∃ (sel : G.NodeSelection s) (R : V) (p : G.Production R)
      (i j : Σ S : V, Fin (G.mult R p S)) (f g : (Σ T : V, G.Derivation T) → ℝ),
      i ≠ j ∧ 0 < G.siblingMutualInfo μ sel p i j f g)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    ¬ ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q) := by
  intro hμ
  obtain ⟨sel, R, p, i, j, f, g, hij, h⟩ := hpos
  exact h.ne' (siblingMutualInfo_eq_zero_of_singleton_eq_prob hQ hμ sel p hij f g)

/-! ### At the derivation measure -/

/-- **The law of the sub-derivation at a reference of the selected node.** Under proper rows `Q`,
given that the selected node applies `p` (an event of positive probability), the sub-derivation at
the reference `i` of that node is distributed as the derivation law from the referenced rule. -/
theorem map_selectedChild_cond (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (sel : G.NodeSelection s)
    {R : V} (p : G.Production R) (hE : G.derivationMeasure Q hQ s (G.selectedApplies sel p) ≠ 0)
    (i : Σ S : V, Fin (G.mult R p S)) :
    (ProbabilityTheory.cond (G.derivationMeasure Q hQ s) (G.selectedApplies sel p)).map
        (G.selectedChild sel i) =
      (G.derivationMeasure Q hQ i.1).map (Sigma.mk i.1) := by
  have h := isProbabilityMeasure_derivationMeasure_of_ne_zero hE
  exact (map_selectedChild_cond_eq_map_iff_of_singleton_eq_prob hQ
    (singleton_eq_prob_of_eq_derivationMeasure hQ (h s).ne_zero rfl) sel p hE i
    (singleton_eq_prob_of_eq_derivationMeasure hQ (h i.1).ne_zero rfl)).2 (h i.1)

/-- **Two siblings are independent.** Under proper rows `Q`, given that the selected node applies
`p` (an event of positive probability), the sub-derivations at two distinct references of that node
are independent. -/
theorem indepFun_selectedChild_cond (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (sel : G.NodeSelection s) {R : V} (p : G.Production R)
    (hE : G.derivationMeasure Q hQ s (G.selectedApplies sel p) ≠ 0)
    {i j : Σ S : V, Fin (G.mult R p S)} (hij : i ≠ j) :
    ProbabilityTheory.IndepFun (G.selectedChild sel i) (G.selectedChild sel j)
      (ProbabilityTheory.cond (G.derivationMeasure Q hQ s) (G.selectedApplies sel p)) := by
  have h := isProbabilityMeasure_derivationMeasure_of_ne_zero hE
  exact indepFun_selectedChild_cond_of_singleton_eq_prob hQ
    (singleton_eq_prob_of_eq_derivationMeasure hQ (h s).ne_zero rfl) sel p hE hij

/-- **The sibling mutual information of a derivation law vanishes.** Under proper rows `Q`, for
every selection reading only the outside of the node it selects, every production `p`, every two
distinct references of `p` and all real functions `f`, `g` of derivations, the sibling mutual
information of the derivation law is zero (by the junk convention when the event that the selected
node applies `p` is null). -/
theorem siblingMutualInfo_derivationMeasure (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (sel : G.NodeSelection s) {R : V} (p : G.Production R) {i j : Σ S : V, Fin (G.mult R p S)}
    (hij : i ≠ j) (f g : (Σ T : V, G.Derivation T) → ℝ) :
    G.siblingMutualInfo (G.derivationMeasure Q hQ s) sel p i j f g = 0 := by
  rcases eq_or_ne (G.derivationMeasure Q hQ s) 0 with h | h
  · rw [h, siblingMutualInfo_eq, SiblingInformation.mutualInfo_eq,
      ProbabilityTheory.cond_eq_zero_of_meas_eq_zero (by simp), Measure.map_zero, Measure.map_zero,
      Measure.zero_prod, InformationTheory.klDiv_zero_left, Measure.coe_zero, Pi.zero_apply]
  · exact siblingMutualInfo_eq_zero_of_singleton_eq_prob hQ
      (singleton_eq_prob_of_eq_derivationMeasure hQ h rfl) sel p hij f g

/-- **Positive sibling mutual information rules out every derivation law.** A law on the
derivations from `s` with positive sibling mutual information at some selection, production and
pair of distinct references is the derivation law of no proper rows. -/
theorem ne_derivationMeasure_of_siblingMutualInfo_pos (μ : Measure (G.Derivation s))
    (hμ : ∃ (sel : G.NodeSelection s) (R : V) (p : G.Production R)
      (i j : Σ S : V, Fin (G.mult R p S)) (f g : (Σ T : V, G.Derivation T) → ℝ),
      i ≠ j ∧ 0 < G.siblingMutualInfo μ sel p i j f g)
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) : μ ≠ G.derivationMeasure Q hQ s := by
  rintro rfl
  obtain ⟨sel, R, p, i, j, f, g, hij, hpos⟩ := hμ
  rw [siblingMutualInfo_derivationMeasure Q hQ sel p hij f g] at hpos
  exact lt_irrefl 0 hpos

end Skeleton

end PricedGrammars
