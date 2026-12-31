/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.PooledConsistencyInfiniteRow
import PricedGrammars.Classical.Probability.PMFMapInjective
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.IndependentDrawsPlugIn
import PricedGrammars.Countable.PooledConsistency

/-!
# The skeleton with whole subtrees as productions

To a skeleton this module adds, at each rule, one production for each finished derivation from the
rule, which references nothing. A node of a derivation is topmost for a set `U` of rules when its
rule is in `U` and no node above it has a rule in `U`; the derivation is folded at `U` when the
subtree at each topmost node becomes one such production. Where no other rule of `U` leads to a rule
`T` of `U`, the topmost nodes at `T` are its topmost visits, those with no visit to `T` above them.

Folding is injective and keeps the masses, so independent draws from a law that finishes from the
start and from the rules of `U` become independent draws from the folded law, and the solution of
their count system at a rule of `U` is an average over the topmost nodes at the rule, when no other
rule of `U` leads to it.

## Main definitions

* `CountableSkeleton.withSubtrees` — the skeleton with whole subtrees as productions.
* `CountableSkeleton.Derivation.fold` — folding a derivation at a set of rules.
* `CountableSkeleton.foldedLaw` — the law of the folded derivations.
* `CountableSkeleton.foldedCharge` — a charge of the productions together with a statistic of the
  whole subtrees.

## Main results

* `CountableSkeleton.map_fold_derivPMF` — the law of a folded derivation is the derivation law of
  the folded law, where the law finishes from the start and from every rule of `U`.
* `CountableSkeleton.countSystemSolution_fold_of_mem` — the solution of the count system of folded
  derivations of positive mass at a rule of `U`, as an average over its topmost nodes, when no other
  rule of `U` leads to it and the charge of a whole subtree from it is the node sum of a statistic
  that vanishes away from it.
* `CountableSkeleton.ae_tendsto_countSystemSolution_fold` — almost surely the solved charges of
  folded draws tend to the expected charges of the folded law, at every rule this law visits.
* `CountableSkeleton.ae_tendsto_nodeSum_div_ruleCount_fold` — averages, over its topmost nodes, of a
  finite statistic that vanishes away from a visited rule of `U`, to which no other rule of `U`
  leads, converge almost surely.

## Modeling decisions

* The added productions stand at every rule; the set `U` enters by the law and by the folding map.
* A statistic summed over the nodes of a derivation is a node sum
  `CountableSkeleton.Derivation.nodeSum`; where limits are taken its values are finite.
* The draws are jointly independent, each with the law `CountableSkeleton.derivPMF`.

## Scope

* The averages of this module are over topmost nodes only, not over all nodes of the rule.
* The folded skeleton is an instrument of proof; no pricing of it is stated.

## Tags

derivation, folding, topmost node, topmost visit, count system, independent draws
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The skeleton -/

variable (G) in
/-- **The skeleton with whole subtrees as productions**: at each rule its own productions, and
besides, for each finished derivation from the rule, one production that references nothing. -/
def withSubtrees : CountableSkeleton V where
  Production R := G.Production R ⊕ G.Derivation R
  countable _ := inferInstance
  nonempty _ := ⟨Sum.inl (Classical.arbitrary _)⟩
  mult R := Sum.elim (G.mult R) fun _ => 0

/-- A production of the skeleton as a production of the skeleton with whole subtrees. -/
def ownProduction {R : V} (p : G.Production R) : G.withSubtrees.Production R := Sum.inl p

/-- The production of a whole subtree. -/
def subtreeProduction {R : V} (σ : G.Derivation R) : G.withSubtrees.Production R := Sum.inr σ

theorem ownProduction_injective (R : V) :
    Function.Injective (ownProduction : G.Production R → G.withSubtrees.Production R) :=
  Sum.inl_injective

theorem subtreeProduction_injective (R : V) :
    Function.Injective (subtreeProduction : G.Derivation R → G.withSubtrees.Production R) :=
  Sum.inr_injective

theorem ownProduction_ne_subtreeProduction {R : V} (p : G.Production R) (σ : G.Derivation R) :
    ownProduction p ≠ subtreeProduction σ := Sum.inl_ne_inr

theorem mult_ownProduction {R : V} (p : G.Production R) :
    G.withSubtrees.mult R (ownProduction p) = G.mult R p := rfl

theorem mult_subtreeProduction {R : V} (σ : G.Derivation R) :
    G.withSubtrees.mult R (subtreeProduction σ) = 0 := rfl

open Classical in
/-- **Folding at a set of rules**: the subtree at each node whose rule is in `U`, with no such node
above it, becomes one production that references nothing. -/
def Derivation.fold (U : Set V) : ∀ {R : V}, G.Derivation R → G.withSubtrees.Derivation R
  | R, .node p ch =>
    if R ∈ U then .node (G := G.withSubtrees) (subtreeProduction (.node p ch)) fun _ i => i.elim0
    else .node (G := G.withSubtrees) (ownProduction p) fun S i => Derivation.fold U (ch S i)

theorem Derivation.fold_of_mem {U : Set V} {R : V} (hR : R ∈ U) (τ : G.Derivation R) :
    τ.fold U = .node (G := G.withSubtrees) (subtreeProduction τ) fun _ i => i.elim0 := by
  cases τ with
  | node p ch => rw [Derivation.fold, if_pos hR]

theorem Derivation.fold_node_of_notMem {U : Set V} {R : V} (hR : R ∉ U) (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).fold U =
      .node (G := G.withSubtrees) (ownProduction p) fun S i => (ch S i).fold U := by
  rw [Derivation.fold, if_neg hR]

/-- Folding loses nothing. -/
theorem Derivation.fold_injective (U : Set V) (R : V) :
    Function.Injective (Derivation.fold U : G.Derivation R → G.withSubtrees.Derivation R) := by
  intro τ
  induction τ with
  | @node R p ch ih =>
    intro τ' h
    by_cases hR : R ∈ U
    · rw [Derivation.fold_of_mem hR, Derivation.fold_of_mem hR] at h
      exact (subtreeProduction_injective _) (Derivation.node.inj h).1
    · cases τ' with
      | node p' ch' =>
        rw [Derivation.fold_node_of_notMem hR, Derivation.fold_node_of_notMem hR] at h
        obtain ⟨h1, h2⟩ := Derivation.node.inj h
        obtain rfl := (ownProduction_injective _) h1
        have h3 := eq_of_heq h2
        congr 1
        funext S i
        exact ih S i (congrFun (congrFun h3 S) i)

/-! ### The law of the folded derivations -/

open Classical in
/-- **The folded law**: for a law that finishes from every rule of `U`, at a rule of `U` the law of
the whole subtree, and at the other rules the row of the law. -/
def foldedLaw (Q : G.ProperLaw) (U : Set V) (hU : ∀ S ∈ U, G.extinctionVector Q.rows S = 1) :
    G.withSubtrees.ProperLaw where
  productionLaw R := if h : R ∈ U then (G.derivPMF Q.rows (hU R h)).map subtreeProduction
    else (Q.productionLaw R).map ownProduction

section FoldedLaw

variable (Q : G.ProperLaw) {U : Set V} (hU : ∀ S ∈ U, G.extinctionVector Q.rows S = 1)

theorem foldedLaw_rows_inr {S : V} (hS : S ∈ U) (σ : G.Derivation S) :
    (foldedLaw Q U hU).rows S (subtreeProduction σ) = G.derivMass Q.rows σ := by
  change (foldedLaw Q U hU).productionLaw S (subtreeProduction σ) = _
  simp only [foldedLaw, dif_pos hS]
  exact PMF.map_apply_of_injective (subtreeProduction_injective _) _ σ

theorem foldedLaw_rows_inl_of_mem {S : V} (hS : S ∈ U) (p : G.Production S) :
    (foldedLaw Q U hU).rows S (ownProduction p) = 0 := by
  change (foldedLaw Q U hU).productionLaw S (ownProduction p) = _
  simp only [foldedLaw, dif_pos hS]
  rw [PMF.map_apply]
  exact ENNReal.tsum_eq_zero.2 fun σ => if_neg (ownProduction_ne_subtreeProduction p σ)

theorem foldedLaw_rows_inl {R : V} (hR : R ∉ U) (p : G.Production R) :
    (foldedLaw Q U hU).rows R (ownProduction p) = Q.rows R p := by
  change (foldedLaw Q U hU).productionLaw R (ownProduction p) = _
  simp only [foldedLaw, dif_neg hR]
  exact PMF.map_apply_of_injective (ownProduction_injective _) _ p

theorem foldedLaw_rows_inr_of_notMem {R : V} (hR : R ∉ U) (σ : G.Derivation R) :
    (foldedLaw Q U hU).rows R (subtreeProduction σ) = 0 := by
  change (foldedLaw Q U hU).productionLaw R (subtreeProduction σ) = _
  simp only [foldedLaw, dif_neg hR]
  rw [PMF.map_apply]
  exact ENNReal.tsum_eq_zero.2 fun p => if_neg (ownProduction_ne_subtreeProduction p σ).symm

/-- **Folding keeps the masses**: under the folded law a folded derivation has the mass of the
derivation under the law. Here the law finishes from every rule of `U`. -/
theorem derivMass_fold {R : V} (τ : G.Derivation R) :
    G.withSubtrees.derivMass (foldedLaw Q U hU).rows (τ.fold U) = G.derivMass Q.rows τ := by
  induction τ with
  | @node R p ch ih =>
    by_cases hR : R ∈ U
    · rw [Derivation.fold_of_mem hR, derivMass_node, foldedLaw_rows_inr Q hU hR]
      exact mul_one _
    · rw [Derivation.fold_node_of_notMem hR, derivMass_node, foldedLaw_rows_inl Q hU hR,
        derivMass_node]
      exact congrArg _ (Finset.prod_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => ih S i)

/-- The folded law finishes from `s` where the law does. Here the law finishes from every rule of
`U`. -/
theorem extinctionVector_foldedLaw {s : V} (hs : G.extinctionVector Q.rows s = 1) :
    G.withSubtrees.extinctionVector (foldedLaw Q U hU).rows s = 1 := by
  refine le_antisymm (extinctionVector_le_one _ s) ?_
  rw [← hs, ← tsum_derivMass, ← tsum_derivMass]
  simp_rw [← derivMass_fold Q hU]
  exact ENNReal.tsum_comp_le_tsum_of_injective (Derivation.fold_injective U s) _

/-- **The law of a folded derivation is the derivation law of the folded law.** Here the law
finishes from the start `s` and from every rule of `U`. -/
theorem map_fold_derivPMF {s : V} (hs : G.extinctionVector Q.rows s = 1) :
    (G.derivPMF Q.rows hs).map (Derivation.fold U) =
      G.withSubtrees.derivPMF (foldedLaw Q U hU).rows (extinctionVector_foldedLaw Q hU hs) :=
  PMF.map_eq_of_injective (Derivation.fold_injective U s) _ _ fun τ => derivMass_fold Q hU τ

/-! ### Statistics of a folded derivation -/

/-- **A node sum at one folded rule**: fold a derivation of positive mass at `U`, and let a
statistic of the productions give the production of a whole subtree from `T ∈ U` the node sum of `r`
over the subtree, `r` vanishing away from `T`. Summed over the nodes of `T` in the folded derivation
it is the node sum of `r` over the derivation, when no subtree of positive mass from another rule of
`U` contributes to it. -/
theorem Derivation.statisticSumAt_fold_of_mem {T : V} (hT : T ∈ U) (r : ∀ R, G.Derivation R → ℝ≥0∞)
    (hr : ∀ R, R ≠ T → ∀ σ : G.Derivation R, r R σ = 0)
    (hflat : ∀ S ∈ U, S ≠ T → ∀ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 → σ.nodeSum r = 0)
    (f : G.withSubtrees.Production T → ℝ≥0∞)
    (hf : ∀ σ : G.Derivation T, f (subtreeProduction σ) = σ.nodeSum r) {R : V}
    (τ : G.Derivation R) (hτ : G.derivMass Q.rows τ ≠ 0) :
    (τ.fold U).statisticSumAt f = τ.nodeSum r := by
  rw [Derivation.statisticSumAt_eq_nodeSum]
  induction τ with
  | @node R p ch ih =>
    by_cases hR : R ∈ U
    · have h1 : ((Derivation.node p ch).fold U).nodeSum (statisticAt f) =
          statisticAt f R ((Derivation.node p ch).fold U) := by
        rw [Derivation.fold_of_mem hR]
        exact Derivation.nodeSum_node_of_mult_eq_zero _ (mult_subtreeProduction _) _
      rw [h1]
      by_cases hRT : R = T
      · subst hRT
        rw [statisticAt_self, Derivation.fold_of_mem hR]
        exact hf _
      · rw [statisticAt_of_ne hRT, hflat R hR hRT _ hτ]
    · have hRT : R ≠ T := fun h => hR (h ▸ hT)
      rw [Derivation.fold_node_of_notMem hR, Derivation.nodeSum_node', Derivation.nodeSum_node',
        statisticAt_of_ne hRT, hr R hRT]
      exact congrArg _ (Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun i _ =>
        ih S i (derivMass_child_ne_zero hτ hS i))

/-- **A statistic of the productions of a rule that is not folded**: in a derivation of positive
mass, folded at `U`, its sum over the nodes of `T ∉ U` is that in the derivation, when no subtree of
positive mass from a rule of `U` contributes to it. -/
theorem Derivation.statisticSumAt_fold_of_notMem {T : V} (hT : T ∉ U) (g : G.Production T → ℝ≥0∞)
    (hflat : ∀ S ∈ U, ∀ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 → σ.statisticSumAt g = 0)
    (f : G.withSubtrees.Production T → ℝ≥0∞) (hf : ∀ p, f (ownProduction p) = g p) {R : V}
    (τ : G.Derivation R) (hτ : G.derivMass Q.rows τ ≠ 0) :
    (τ.fold U).statisticSumAt f = τ.statisticSumAt g := by
  simp only [Derivation.statisticSumAt_eq_nodeSum] at hflat ⊢
  induction τ with
  | @node R p ch ih =>
    by_cases hR : R ∈ U
    · have hRT : R ≠ T := fun h => hT (h ▸ hR)
      rw [hflat R hR _ hτ, Derivation.fold_of_mem hR]
      exact (Derivation.nodeSum_node_of_mult_eq_zero _ (mult_subtreeProduction _) _).trans
        (statisticAt_of_ne hRT _ _)
    · rw [Derivation.fold_node_of_notMem hR, Derivation.nodeSum_node', Derivation.nodeSum_node']
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun i _ =>
        ih S i (derivMass_child_ne_zero hτ hS i))
      by_cases hRT : R = T
      · subst hRT
        rw [statisticAt_self, statisticAt_self]
        exact hf p
      · rw [statisticAt_of_ne hRT, statisticAt_of_ne hRT]

end FoldedLaw

/-! ### The counts of folded derivations -/

/-- The charge of the skeleton with whole subtrees made of a charge `g` of the productions and a
number `f` for each subtree. -/
def foldedCharge (g : ∀ R, G.Production R → ℝ≥0) (f : ∀ R, G.Derivation R → ℝ≥0) :
    ∀ R, G.withSubtrees.Production R → ℝ≥0 := fun R => Sum.elim (g R) (f R)

theorem prodCharge_subtreeProduction (g : ∀ R, G.Production R → ℝ≥0)
    (f : ∀ R, G.Derivation R → ℝ≥0) (x : V → ℝ≥0∞) {R : V} (σ : G.Derivation R) :
    G.withSubtrees.prodCharge (foldedCharge g f) x (subtreeProduction σ) = f R σ := by
  rw [prodCharge, mult_subtreeProduction, Finsupp.support_zero, Finset.sum_empty, add_zero]
  rfl

theorem prodCharge_ownProduction (g : ∀ R, G.Production R → ℝ≥0)
    (f : ∀ R, G.Derivation R → ℝ≥0) (x : V → ℝ≥0∞) {R : V} (p : G.Production R) :
    G.withSubtrees.prodCharge (foldedCharge g f) x (ownProduction p) = G.prodCharge g x p := rfl

/-- **The solution at a folded rule is an average over its folded nodes**: let no other rule of `U`
lead to the rule `T` of `U`, and let the charge of a whole subtree from `T` be the node sum over it
of a statistic `r` that vanishes away from `T`. The solution of the count system of folded
derivations of positive mass at `T` is the node sum of `r` over the derivations, divided by the
number of topmost nodes at `T`. -/
theorem countSystemSolution_fold_of_mem (Q : G.ProperLaw) {U : Set V} {T : V} (hT : T ∈ U)
    (hflat : ∀ S ∈ U, S ≠ T → ∀ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 →
      σ.visitCount T = 0) {r : ∀ R, G.Derivation R → ℝ≥0∞}
    (hr : ∀ R, R ≠ T → ∀ σ : G.Derivation R, r R σ = 0) (g : ∀ R, G.Production R → ℝ≥0)
    (f : ∀ R, G.Derivation R → ℝ≥0) (hf : ∀ σ : G.Derivation T, (f T σ : ℝ≥0∞) = σ.nodeSum r)
    {s : V} (σ : ℕ → G.Derivation s) (hσ : ∀ i, G.derivMass Q.rows (σ i) ≠ 0) (n : ℕ) :
    G.withSubtrees.countSystemSolution (foldedCharge g f)
        (Corpus.ofSeq (fun i => (σ i).fold U) n).count T =
      (∑ i ∈ range n, (σ i).nodeSum r) / (Corpus.ofSeq (fun i => (σ i).fold U) n).ruleCount T := by
  set c := Corpus.ofSeq (fun i => (σ i).fold U) n with hc
  set x := G.withSubtrees.countSystemSolution (foldedCharge g f) c.count with hx
  have h1 : x T = ∑' p, G.withSubtrees.countFreq c.count T p *
      G.withSubtrees.prodCharge (foldedCharge g f) x p := by
    exact expectedCharge_eq_tsum_rows_mul_prodCharge (foldedCharge g f)
      (G.withSubtrees.countFreq c.count) T
  rw [h1]
  simp_rw [countFreq_apply, div_eq_mul_inv, mul_right_comm _ (G.withSubtrees.ruleMass _ _)⁻¹]
  rw [ENNReal.tsum_mul_right, hc, tsum_ofSeq_count_mul]
  refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
  exact Derivation.statisticSumAt_fold_of_mem Q hT r hr
    (fun S hS hST σ hm => Derivation.nodeSum_eq_zero_of_visitCount_eq_zero hr σ
      (hflat S hS hST σ hm)) _
    (fun σ => (prodCharge_subtreeProduction g f x σ).trans (hf σ)) (σ i) (hσ i)

/-- The expected charge at a folded rule is the mean of the charge of a whole subtree over the
derivations from the rule. Here the law finishes from every rule of `U`. -/
theorem expectedCharge_foldedLaw_of_mem (Q : G.ProperLaw) {U : Set V}
    (hU : ∀ S ∈ U, G.extinctionVector Q.rows S = 1) {T : V} (hT : T ∈ U)
    (g : ∀ R, G.Production R → ℝ≥0) (f : ∀ R, G.Derivation R → ℝ≥0) :
    G.withSubtrees.expectedCharge (foldedCharge g f) (foldedLaw Q U hU).rows T =
      ∑' σ : G.Derivation T, G.derivMass Q.rows σ * f T σ := by
  rw [expectedCharge_eq_tsum_rows_mul_prodCharge,
    ← (subtreeProduction_injective T).tsum_eq fun p hp => ?_]
  · exact tsum_congr fun σ => by rw [foldedLaw_rows_inr Q hU hT, prodCharge_subtreeProduction]
  · rcases p with p | σ
    · exact absurd (mul_eq_zero_of_left (foldedLaw_rows_inl_of_mem Q hU hT p) _) hp
    · exact ⟨σ, rfl⟩

/-- **Folding keeps a rule visited** that is folded, when no other folded rule leads to it. Here the
law finishes from the start and from every folded rule. -/
theorem treeLawVisitation_foldedLaw_ne_zero (Q : G.ProperLaw) {U : Set V}
    (hU : ∀ S ∈ U, G.extinctionVector Q.rows S = 1) {s T : V}
    (hs : G.extinctionVector Q.rows s = 1) (hT : T ∈ U)
    (hflat : ∀ S ∈ U, S ≠ T → ∀ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 →
      σ.visitCount T = 0) (hv : G.treeLawVisitation Q.rows s T ≠ 0) :
    G.withSubtrees.treeLawVisitation (foldedLaw Q U hU).rows s T ≠ 0 := by
  classical
  intro h0
  refine hv ?_
  rw [← tsum_derivMass_mul_visitCount_eq _ (extinctionVector_foldedLaw Q hU hs) T,
    ENNReal.tsum_eq_zero] at h0
  rw [← tsum_derivMass_mul_visitCount_eq Q hs T, ENNReal.tsum_eq_zero]
  intro τ
  have h1 := h0 (τ.fold U)
  rw [derivMass_fold] at h1
  by_cases hτ : G.derivMass Q.rows τ = 0
  · rw [hτ, zero_mul]
  have h2 := (mul_eq_zero.1 h1).resolve_left hτ
  rw [← Derivation.tsum_useCount, ENNReal.tsum_eq_zero] at h2
  have h3 := Derivation.statisticSumAt_fold_of_mem Q hT (fun R _ => if R = T then 1 else 0)
    (fun R hR _ => if_neg hR) (fun S hS hST σ hm => by
      rw [← Derivation.visitCount_eq_nodeSum]; exact hflat S hS hST σ hm)
    (Sum.elim (fun _ => 0) fun σ => σ.visitCount T)
    (fun σ => Derivation.visitCount_eq_nodeSum T σ) τ hτ
  rw [Derivation.visitCount_eq_nodeSum, ← h3]
  refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun q => ?_)
  rw [h2 q, zero_mul]

/-! ### The folded draws -/

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → G.Derivation s}

variable {U : Set V} (hU : ∀ S ∈ U, G.extinctionVector Q.rows S = 1)

/-- A folded draw has the derivation law of the folded law. Here the draw has the derivation law
from `s`, and the law finishes from `s` and from every rule of `U`. -/
theorem hasLaw_fold {i : ℕ} (hlaw : HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) :
    HasLaw (fun ω => (Y i ω).fold U) (G.withSubtrees.derivPMF (foldedLaw Q U hU).rows
      (extinctionVector_foldedLaw Q hU hs)).toMeasure P := by
  have h1 : HasLaw (Derivation.fold U : G.Derivation s → G.withSubtrees.Derivation s)
      (G.withSubtrees.derivPMF (foldedLaw Q U hU).rows
        (extinctionVector_foldedLaw Q hU hs)).toMeasure (G.derivPMF Q.rows hs).toMeasure :=
    ⟨Measurable.of_discrete.aemeasurable, by
      rw [PMF.toMeasure_map _ _ Measurable.of_discrete, map_fold_derivPMF]⟩
  exact h1.comp hlaw

variable [IsProbabilityMeasure P] (hm : ∀ i, Measurable (Y i))
  (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
include hU hm hlaw hind

/-- **The solved charges of the folded draws are strongly consistent**: at any charge, almost
surely, at every rule the folded law visits from the start, the solution of the count system of the
first `n` folded draws tends to the expected charge of the folded law. Here the draws are
independent, each with the derivation law from `s`, and the law finishes from `s` and from every
rule of `U`. -/
theorem ae_tendsto_countSystemSolution_fold (γ : ∀ R, G.withSubtrees.Production R → ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ R, G.withSubtrees.treeLawVisitation (foldedLaw Q U hU).rows s R ≠ 0 →
      Tendsto (fun n : ℕ => G.withSubtrees.countSystemSolution γ
        (Corpus.ofSeq (fun i => (Y i ω).fold U) n).count R) atTop
        (𝓝 (G.withSubtrees.expectedCharge γ (foldedLaw Q U hU).rows R)) :=
  ae_tendsto_countSystemSolution_of_iIndepFun (foldedLaw Q U hU)
    (extinctionVector_foldedLaw Q hU hs) (fun i => Measurable.of_discrete.comp (hm i))
    (fun i => hasLaw_fold Q hs hU (hlaw i))
    (hind.comp (fun _ => Derivation.fold U) fun _ => Measurable.of_discrete) γ

/-- **The average over the topmost nodes of a rule**: at a visited rule `T` of `U` to which no other
rule of `U` leads, let `r` be a finite statistic that vanishes away from `T`. Almost surely the node
sums of `r` over the first `n` draws, divided by the number of topmost nodes at `T`, tend in
`[0, ∞]` to the mean of the node sum of `r` over a derivation from `T`. Here the draws are
independent, each with the derivation law from the start, and the law finishes from the start and
from every rule of `U`. -/
theorem ae_tendsto_nodeSum_div_ruleCount_fold {T : V} (hT : T ∈ U)
    (hv : G.treeLawVisitation Q.rows s T ≠ 0)
    (hflat : ∀ S ∈ U, S ≠ T → G.treeLawVisitation Q.rows S T = 0)
    {r : ∀ R, G.Derivation R → ℝ≥0∞} (hr : ∀ R, R ≠ T → ∀ σ : G.Derivation R, r R σ = 0)
    (hrt : ∀ R σ, r R σ ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, (Y i ω).nodeSum r) /
      (Corpus.ofSeq (fun i => (Y i ω).fold U) n).ruleCount T) atTop
      (𝓝 (∑' σ : G.Derivation T, G.derivMass Q.rows σ * σ.nodeSum r)) := by
  have hflat' : ∀ S ∈ U, S ≠ T → ∀ σ : G.Derivation S, G.derivMass Q.rows σ ≠ 0 →
      σ.visitCount T = 0 := fun S hS hST =>
    Derivation.visitCount_eq_zero_of_treeLawVisitation_eq_zero Q (hU S hS) (hflat S hS hST)
  have hf : ∀ σ : G.Derivation T, (((σ.nodeSum r).toNNReal : ℝ≥0) : ℝ≥0∞) = σ.nodeSum r :=
    fun σ => ENNReal.coe_toNNReal (Derivation.nodeSum_ne_top hrt σ)
  filter_upwards [ae_forall_derivMass_ne_zero Q hs hlaw,
    ae_tendsto_countSystemSolution_fold Q hs hU hm hlaw hind
      (foldedCharge (fun _ _ => 0) fun _ σ => (σ.nodeSum r).toNNReal)] with ω h0 h1
  have h2 := h1 T (treeLawVisitation_foldedLaw_ne_zero Q hU hs hT hflat' hv)
  rw [expectedCharge_foldedLaw_of_mem Q hU hT] at h2
  simp_rw [countSystemSolution_fold_of_mem Q hT hflat' hr (fun _ _ => 0)
    (fun _ σ => (σ.nodeSum r).toNNReal) hf (fun i => Y i ω) h0, hf] at h2
  exact h2

end Draws

end CountableSkeleton

end PricedGrammars
