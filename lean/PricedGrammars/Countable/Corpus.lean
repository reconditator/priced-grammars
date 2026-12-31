/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.SpineLaw
public import PricedGrammars.Countable.Visitation

/-!
# Corpora of derivations on a countable skeleton: counts, flow, and the two estimates

A *corpus* is data: finitely many finished derivations from a start rule `s`, each with a positive
provenance weight. This module reads its counts, accumulated subtree charges, pooled subtree charge
and the two share estimates on a countable skeleton, and proves the facts the count system needs:
the count vector of one derivation conserves flow with root mass one at its start and is anchored
there, a derivation visits finitely many rules, and so the counts of a corpus conserve flow with
root mass its total weight at `s`, are anchored, finite and finitely supported; hence, on the
visited rules, the count system of a corpus has at most one finite solution (that its least solution
is finite there is proved in another module, `CountableSkeleton.Corpus.countSystemSolution_ne_top`).

## Main definitions

* `CountableSkeleton.Derivation.root`, `CountableSkeleton.Derivation.subtreeCharge`,
  `CountableSkeleton.Derivation.counts` — the root production, the accumulated subtree charge at a
  rule, and the count vector (the uses `Derivation.useCount` of every production).
* `CountableSkeleton.Corpus` — a finite weighted family of finished derivations from `s`.
* `CountableSkeleton.Corpus.count`, `Corpus.ruleCount`, `Corpus.totalWeight`, `Corpus.rootMass`,
  `Corpus.subtreeCharge`, `Corpus.pooledCharge`, `Corpus.pooledProdCharge` — counts, visits, the
  root mass, `Γ^Σ`, `Γ̂ = Γ^Σ/cnt` and `Γ̂(p) = γ(p) + Σ_S c_p(S)·Γ̂(S)`.
* `CountableSkeleton.Corpus.plugInEstimate`, `Corpus.pooledEstimate` — `𝔪_{Γ̂^pl}[cnt]` and
  `𝔪_{Γ̂}[cnt]`.
* `CountableSkeleton.Corpus.ofSeq` — the unweighted corpus of the first `n` terms of a sequence.

## Main results

* `CountableSkeleton.Derivation.tsum_useCount` — the uses of the productions of a rule sum to its
  visits.
* `CountableSkeleton.Derivation.visitCount_eq_add_countInflow` — a derivation conserves flow with
  root mass one at its start.
* `CountableSkeleton.Derivation.reflTransGen_usedRefs_counts` — every rule a derivation visits is
  reached from its start along used productions.
* `CountableSkeleton.Derivation.finite_visitCount_ne_zero` — a derivation visits finitely many
  rules.
* `CountableSkeleton.Derivation.statisticSum_charge` — the accumulated charge of a derivation is the
  charge summed over its nodes.
* `CountableSkeleton.countable_treeLawVisitation_ne_zero` — a law that finishes from `s` visits
  countably many rules from `s`, whatever the rule type.
* `CountableSkeleton.Derivation.nodeSum_eq_zero_of_visitCount_eq_zero`,
  `CountableSkeleton.Derivation.visitCount_eq_zero_of_treeLawVisitation_eq_zero` — a node sum of a
  statistic that vanishes away from a rule is zero where the rule is not visited, and, where a law
  finishes from `S`, a rule it does not visit from `S` is absent from every derivation of positive
  mass from `S`.
* `CountableSkeleton.Corpus.countKernel_count_eq_div` — the count kernel of a corpus is the
  references from one rule to another over the visits to the first; no hypothesis.
* `CountableSkeleton.Corpus.conservesFlow`, `Corpus.isAnchored`, `Corpus.ruleCount_ne_top`,
  `Corpus.finite_ruleCount_ne_zero` — the corpus counts conserve flow with the corpus's root mass,
  are anchored there, are finite and visit finitely many rules; no hypothesis.
* `CountableSkeleton.Corpus.eq_countSystemSolution` — every solution of the count system of a
  corpus finite at the visited rules is its least solution there; no hypothesis on the skeleton
  or the charge.

## Modeling decisions

* **The statistics of a derivation** are node sums (`Derivation.nodeSum`); the uses and visits are
  `Derivation.useCount` and `Derivation.visitCount` of the visitation module, so that the
  expectations proved there apply to the corpus counts.
* **Counts in `[0, ∞]`**, weights in `ℝ≥0` and strictly positive, as provenance weights are
  (fixed before any score; their provenance is the caller's promise, not a hypothesis).
* **The two estimates are share vectors**: the share map at counts read at the least count-system
  solution (plug-in) or at the pooled subtree charge (pooled), base shares at unvisited rules.
  The counts enter only through the count frequencies, a statistic of the count vector and the
  coefficient of the count system (`CountableSkeleton.countFreq`), never a law and never
  installed.

## Scope

* Laws of the draws, expectations and limits are in other modules; nothing here is random.
* The pooled estimate is not shown to equal the plug-in estimate in general.

## Tags

corpus, counts, flow conservation, anchoring, count system, plug-in estimate, pooled estimate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

namespace Derivation

/-- **The root production** of a derivation. -/
def root : ∀ {R : V}, G.Derivation R → G.Production R
  | _, .node p _ => p

@[simp]
theorem root_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).root = p := rfl

theorem nodeSum_node' (r : ∀ R, G.Derivation R → ℝ≥0∞) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).nodeSum r =
      r R (.node p ch) + ∑ S ∈ (G.mult R p).support, ∑ i, (ch S i).nodeSum r := by
  rw [Derivation.nodeSum]

/-- The node sum of a series of statistics is the series of their node sums. -/
theorem nodeSum_tsum {ι : Type*} (r : ι → ∀ R, G.Derivation R → ℝ≥0∞) {R : V}
    (τ : G.Derivation R) :
    τ.nodeSum (fun T σ => ∑' j, r j T σ) = ∑' j, τ.nodeSum (r j) := by
  induction τ with
  | node p ch ih =>
    rw [nodeSum_node']
    simp_rw [nodeSum_node' (r _), ih]
    rw [ENNReal.tsum_add]
    congr 1
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact Finset.sum_congr rfl fun S _ =>
      (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm

/-- The node sum of a statistic times a constant is the node sum times the constant. -/
theorem nodeSum_mul_const (r : ∀ R, G.Derivation R → ℝ≥0∞) (c : ℝ≥0∞) {R : V}
    (τ : G.Derivation R) :
    τ.nodeSum (fun T σ => r T σ * c) = τ.nodeSum r * c := by
  induction τ with
  | node p ch ih =>
    rw [nodeSum_node', nodeSum_node' r, add_mul, Finset.sum_mul]
    simp_rw [Finset.sum_mul, ih]

/-- A node sum of a statistic finite at every derivation is finite. -/
theorem nodeSum_ne_top {r : ∀ R, G.Derivation R → ℝ≥0∞} (hr : ∀ R σ, r R σ ≠ ⊤) {R : V}
    (τ : G.Derivation R) : τ.nodeSum r ≠ ⊤ := by
  induction τ with
  | node p ch ih =>
    rw [nodeSum_node']
    exact ENNReal.add_ne_top.mpr ⟨hr _ _, ENNReal.sum_ne_top.mpr fun S _ =>
      ENNReal.sum_ne_top.mpr fun i _ => ih S i⟩

/-- The node sum of the root term at a node is at least the root term. -/
theorem le_nodeSum_node (r : ∀ R, G.Derivation R → ℝ≥0∞) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    r R (.node p ch) ≤ (Derivation.node p ch).nodeSum r := by
  rw [nodeSum_node']
  exact le_self_add

/-- The node sum over a child is at most the node sum over the derivation. -/
theorem nodeSum_child_le (r : ∀ R, G.Derivation R → ℝ≥0∞) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) {S : V} (hS : S ∈ (G.mult R p).support)
    (i : Fin (G.mult R p S)) : (ch S i).nodeSum r ≤ (Derivation.node p ch).nodeSum r := by
  rw [nodeSum_node']
  refine le_add_left ?_
  exact (Finset.single_le_sum (f := fun i => (ch S i).nodeSum r) (fun _ _ => bot_le)
    (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun S => ∑ i, (ch S i).nodeSum r)
      (fun _ _ => bot_le) hS)

/-! ### The statistics of one derivation -/

/-- A statistic sum is the node sum of the statistic of the root production. -/
theorem statisticSum_eq_nodeSum (f : ∀ R, G.Production R → ℝ≥0∞) {s : V}
    (τ : G.Derivation s) : τ.statisticSum f = τ.nodeSum fun T σ => f T σ.root := by
  rw [statisticSum]
  congr 1
  funext T σ
  cases σ
  rfl

open Classical in
/-- The uses of a production as a node sum over the root productions. -/
theorem useCount_eq_nodeSum {R : V} (p : G.Production R) {s : V} (τ : G.Derivation s) :
    τ.useCount p =
      τ.nodeSum fun T σ => if (⟨T, σ.root⟩ : Σ T, G.Production T) = ⟨R, p⟩ then 1 else 0 := by
  rw [useCount, statisticSum_eq_nodeSum]

open Classical in
/-- The visits of a rule as a node sum. -/
theorem visitCount_eq_nodeSum (R : V) {s : V} (τ : G.Derivation s) :
    τ.visitCount R = τ.nodeSum fun T _ => if T = R then 1 else 0 := by
  rw [visitCount, statisticSum_eq_nodeSum]

open Classical in
/-- **The accumulated subtree charge at `S`** of a derivation: the accumulated charge of the
subtree rooted at each node at `S`, summed over those nodes. -/
def subtreeCharge (γ : ∀ R, G.Production R → ℝ≥0) (S : V) {s : V} (τ : G.Derivation s) :
    ℝ≥0∞ :=
  τ.nodeSum fun T σ => if T = S then σ.accumulatedCharge γ else 0

/-- **The count vector of a derivation**: the uses of every production. -/
def counts {s : V} (τ : G.Derivation s) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun _ p => τ.useCount p

theorem counts_apply {s : V} (τ : G.Derivation s) (R : V) (p : G.Production R) :
    τ.counts R p = τ.useCount p := rfl

theorem useCount_ne_top {R : V} (p : G.Production R) {s : V} (τ : G.Derivation s) :
    τ.useCount p ≠ ⊤ := by
  rw [useCount_eq_nodeSum]
  exact nodeSum_ne_top (fun _ _ => by split_ifs <;> simp) τ

theorem visitCount_ne_top (R : V) {s : V} (τ : G.Derivation s) : τ.visitCount R ≠ ⊤ := by
  rw [visitCount_eq_nodeSum]
  exact nodeSum_ne_top (fun _ _ => by split_ifs <;> simp) τ

/-- **The uses of the productions of a rule sum to its visits.** -/
theorem tsum_useCount (R : V) {s : V} (τ : G.Derivation s) :
    ∑' p : G.Production R, τ.useCount p = τ.visitCount R := by
  classical
  simp only [useCount_eq_nodeSum, visitCount_eq_nodeSum]
  rw [← nodeSum_tsum]
  congr 1
  funext T σ
  by_cases h : T = R
  · subst h
    simp only [if_true]
    rw [tsum_eq_single σ.root fun b hb => if_neg (by simpa [eq_comm] using hb)]
    simp
  · rw [if_neg h]
    exact ENNReal.tsum_eq_zero.mpr fun p => if_neg fun he => h (Sigma.mk.inj_iff.mp he).1

/-- The rule mass of the count vector of a derivation is the number of visits. -/
theorem ruleMass_counts (R : V) {s : V} (τ : G.Derivation s) :
    G.ruleMass τ.counts R = τ.visitCount R :=
  tsum_useCount R τ

/-- **The counted inflow of a derivation** at `R` is the node sum of the references to `R`. -/
theorem countInflow_counts (R : V) {s : V} (τ : G.Derivation s) :
    G.countInflow τ.counts R = τ.nodeSum fun _ σ => (G.mult _ σ.root R : ℝ≥0∞) := by
  classical
  simp only [countInflow, meanMatrix_apply, counts_apply, useCount_eq_nodeSum]
  simp_rw [← nodeSum_mul_const, ← nodeSum_tsum]
  congr 1
  funext U σ
  rw [← ENNReal.tsum_sigma' (fun x : Σ T, G.Production T =>
    (if (⟨U, σ.root⟩ : Σ T, G.Production T) = x then (1 : ℝ≥0∞) else 0) *
      (G.mult x.1 x.2 R : ℝ≥0∞))]
  rw [tsum_eq_single ⟨U, σ.root⟩ fun b hb => by rw [if_neg (Ne.symm hb), zero_mul]]
  simp

open Classical in
/-- **A derivation conserves flow**: its visits at `R` are one at the start plus the references
to `R`. -/
theorem visitCount_eq_add_countInflow (R : V) {s : V} (τ : G.Derivation s) :
    τ.visitCount R = (if s = R then 1 else 0) + G.countInflow τ.counts R := by
  rw [countInflow_counts]
  simp only [visitCount_eq_nodeSum]
  induction τ with
  | @node U p ch ih =>
    rw [nodeSum_node', nodeSum_node' (fun _ σ => (G.mult _ σ.root R : ℝ≥0∞))]
    simp_rw [ih, Finset.sum_add_distrib]
    rw [← add_assoc, ← add_assoc]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, root_node,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    congr 1
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.mp h, Nat.cast_zero]

/-- The visits of a rule are nonzero only on a finite set of rules. -/
theorem finite_visitCount_ne_zero {s : V} (τ : G.Derivation s) :
    {R | τ.visitCount R ≠ 0}.Finite := by
  classical
  induction τ with
  | @node U p ch ih =>
    refine ((Set.finite_singleton U).union ((G.mult U p).support.finite_toSet.biUnion
      fun S _ => Set.finite_iUnion fun i => ih S i)).subset ?_
    intro R hR
    simp only [Set.mem_ofPred_eq, visitCount_eq_nodeSum, nodeSum_node'] at hR
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_coe,
      Set.mem_ofPred_eq, visitCount_eq_nodeSum]
    by_contra hcon
    push Not at hcon
    refine hR ?_
    rw [if_neg (Ne.symm hcon.1), zero_add]
    exact Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ => hcon.2 S hS i

/-- The count vector of a child is at most that of the derivation. -/
theorem counts_child_le {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) {S : V} (hS : S ∈ (G.mult R p).support)
    (i : Fin (G.mult R p S)) (T : V) (q : G.Production T) :
    (ch S i).counts T q ≤ (Derivation.node p ch).counts T q := by
  simp only [counts_apply, useCount_eq_nodeSum]
  exact nodeSum_child_le _ p ch hS i

/-- **A derivation is anchored at its start**: every visited rule is reached from the start along
references through used productions. -/
theorem reflTransGen_usedRefs_counts {s : V} (τ : G.Derivation s) {R : V}
    (hR : τ.visitCount R ≠ 0) : Relation.ReflTransGen (G.UsedRefs τ.counts) s R := by
  classical
  induction τ with
  | @node U p ch ih =>
    by_cases hU : U = R
    · subst hU; exact Relation.ReflTransGen.refl
    · rw [visitCount_eq_nodeSum, nodeSum_node', if_neg hU, zero_add] at hR
      obtain ⟨S, hS, hS0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
      rw [← visitCount_eq_nodeSum] at hi
      have hstep : G.UsedRefs (Derivation.node p ch).counts U S := by
        refine ⟨p, ?_, Finsupp.mem_support_iff.mp hS⟩
        rw [counts_apply, useCount_eq_nodeSum]
        have h1 := le_nodeSum_node (fun T σ => if (⟨T, σ.root⟩ : Σ T, G.Production T) = ⟨U, p⟩
          then (1 : ℝ≥0∞) else 0) p ch
        simp only [root_node, if_true] at h1
        exact ne_of_gt (lt_of_lt_of_le one_pos h1)
      refine Relation.ReflTransGen.head hstep (Relation.ReflTransGen.mono (fun A B hAB => ?_)
        S R (ih S i hi))
      obtain ⟨q, hq, hb⟩ := hAB
      exact ⟨q, fun h0 => hq (le_antisymm ((counts_child_le p ch hS i A q).trans h0.le)
        bot_le), hb⟩

end Derivation

/-- **The accumulated charge is a statistic sum**: the charge summed over the nodes. -/
theorem Derivation.statisticSum_charge (γ : ∀ R, G.Production R → ℝ≥0) {s : V}
    (σ : G.Derivation s) :
    σ.statisticSum (fun R p => (γ R p : ℝ≥0∞)) = σ.accumulatedCharge γ := by
  rw [Derivation.statisticSum_eq_nodeSum]
  induction σ with
  | node p ch ih =>
    rw [Derivation.nodeSum_node', Derivation.accumulatedCharge_node, Derivation.root_node]
    congr 1
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i

/-- **A law that finishes from `s` visits countably many rules from `s`**, whatever the rule
type. -/
theorem countable_treeLawVisitation_ne_zero (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) :
    {R | G.treeLawVisitation Q.rows s R ≠ 0}.Countable := by
  refine (Set.countable_iUnion fun σ : G.Derivation s =>
    σ.finite_visitCount_ne_zero.countable).mono fun R hR => ?_
  rw [Set.mem_ofPred_eq, ← tsum_derivMass_mul_visitCount_eq Q hs R] at hR
  obtain ⟨σ, hσ⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 hR)
  exact Set.mem_iUnion.2 ⟨σ, right_ne_zero_of_mul hσ⟩

/-- The node sum of a derivation whose root production references nothing is its root term. -/
theorem Derivation.nodeSum_node_of_mult_eq_zero (r : ∀ R, G.Derivation R → ℝ≥0∞) {R : V}
    {p : G.Production R} (hp : G.mult R p = 0) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).nodeSum r = r R (.node p ch) := by
  rw [Derivation.nodeSum_node', Finset.sum_eq_zero fun S hS =>
    absurd (by rw [hp, Finsupp.zero_apply]) (Finsupp.mem_support_iff.1 hS), add_zero]

/-- A node sum of a statistic that vanishes away from a rule is zero where the rule is not
visited. -/
theorem Derivation.nodeSum_eq_zero_of_visitCount_eq_zero {T : V} {r : ∀ R, G.Derivation R → ℝ≥0∞}
    (hr : ∀ R, R ≠ T → ∀ σ : G.Derivation R, r R σ = 0) {R : V} (τ : G.Derivation R)
    (hτ : τ.visitCount T = 0) : τ.nodeSum r = 0 := by
  classical
  rw [Derivation.visitCount_eq_nodeSum] at hτ
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.nodeSum_node', add_eq_zero] at hτ
    have hRT : R ≠ T := fun h => by simp [h] at hτ
    rw [Derivation.nodeSum_node', hr R hRT, zero_add]
    exact Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ => ih S i
      (Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 hτ.2 S hS) i (Finset.mem_univ i))

/-- A rule the law does not visit from `S` is absent from every derivation of positive mass from
`S`, where the law finishes. -/
theorem Derivation.visitCount_eq_zero_of_treeLawVisitation_eq_zero (Q : G.ProperLaw) {S T : V}
    (hS : G.extinctionVector Q.rows S = 1) (h : G.treeLawVisitation Q.rows S T = 0)
    (σ : G.Derivation S) (hσ : G.derivMass Q.rows σ ≠ 0) : σ.visitCount T = 0 := by
  rw [← tsum_derivMass_mul_visitCount_eq Q hS T, ENNReal.tsum_eq_zero] at h
  exact (mul_eq_zero.1 (h σ)).resolve_left hσ

/-! ### Corpora -/

variable (G) in
/-- **A corpus** from a start rule `s`: finitely many complete derivations from `s`, indexed by
`Fin size`, each with a strictly positive provenance weight. -/
structure Corpus (s : V) where
  /-- The number of derivations. -/
  size : ℕ
  /-- The derivations. -/
  tree : Fin size → G.Derivation s
  /-- The provenance weight of each derivation. -/
  weight : Fin size → ℝ≥0
  /-- Every provenance weight is strictly positive. -/
  weight_pos : ∀ i, 0 < weight i

namespace Corpus

variable {s : V} (c : G.Corpus s)

/-- **The production counts** of a corpus: `cnt(p) = Σ_i ω_i·#{nodes of τ_i applying p}`. -/
def count : ∀ R, G.Production R → ℝ≥0∞ :=
  fun _ p => ∑ i, (c.weight i : ℝ≥0∞) * (c.tree i).useCount p

/-- **The rule counts** `cnt(R) = Σ_{p ∈ out(R)} cnt(p)`; a rule is visited when it is nonzero. -/
def ruleCount : V → ℝ≥0∞ := G.ruleMass c.count

/-- **The total weight** `Σ_i ω_i` of a corpus. -/
def totalWeight : ℝ≥0∞ := ∑ i, (c.weight i : ℝ≥0∞)

open Classical in
/-- **The root mass** of a corpus: its total weight at the start, `0` elsewhere. -/
def rootMass : V → ℝ≥0∞ := fun R => if s = R then c.totalWeight else 0

/-- **The accumulated subtree charge** `Γ^Σ(S) = Σ_i ω_i·Σ_{S-nodes u of τ_i} X^γ(subtree at u)`. -/
def subtreeCharge (γ : ∀ R, G.Production R → ℝ≥0) : V → ℝ≥0∞ :=
  fun S => ∑ i, (c.weight i : ℝ≥0∞) * Derivation.subtreeCharge γ S (c.tree i)

/-- **The pooled subtree charge** `Γ̂(S) = Γ^Σ(S)/cnt(S)`, pooled over the whole corpus. JUNK
VALUE: `0` at an unvisited rule. -/
def pooledCharge (γ : ∀ R, G.Production R → ℝ≥0) : V → ℝ≥0∞ :=
  fun S => c.subtreeCharge γ S / c.ruleCount S

/-- **The pooled production charges** `Γ̂(p) = γ(p) + Σ_S c_p(S)·Γ̂(S)`. -/
def pooledProdCharge (γ : ∀ R, G.Production R → ℝ≥0) (R : V) (p : G.Production R) : ℝ≥0∞ :=
  G.prodCharge γ (c.pooledCharge γ) p

/-- **The plug-in estimate** `m̂^pl = 𝔪_{Γ̂^pl}[cnt]`: the share map at counts read at the least
solution of the count system of the corpus counts, base shares `m⁰` at unvisited rules. -/
def plugInEstimate (γ : ∀ R, G.Production R → ℝ≥0) (m0 : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  G.countSystemShares γ m0 c.count

/-- **The pooled estimate** `m̂^loc = 𝔪_Γ̂[cnt]`: the share map at counts read at the pooled subtree
charge, base shares `m⁰` at unvisited rules. -/
def pooledEstimate (γ : ∀ R, G.Production R → ℝ≥0) (m0 : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  G.shareAtCounts γ m0 (c.pooledCharge γ) c.count

/-- **The unweighted corpus of the first `n` terms** of a sequence of derivations. -/
def ofSeq (τ : ℕ → G.Derivation s) (n : ℕ) : G.Corpus s where
  size := n
  tree i := τ i
  weight _ := 1
  weight_pos _ := one_pos

theorem count_apply (R : V) (p : G.Production R) :
    c.count R p = ∑ i, (c.weight i : ℝ≥0∞) * (c.tree i).useCount p := rfl

/-- **The rule counts are the weighted visits.** -/
theorem ruleCount_eq (R : V) :
    c.ruleCount R = ∑ i, (c.weight i : ℝ≥0∞) * (c.tree i).visitCount R := by
  rw [ruleCount, ruleMass_apply]
  simp only [count_apply]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.tsum_mul_left, Derivation.tsum_useCount]

/-- The counted inflow of a corpus is the weighted counted inflow of its derivations. -/
theorem countInflow_count (R : V) :
    G.countInflow c.count R =
      ∑ i, (c.weight i : ℝ≥0∞) * G.countInflow (c.tree i).counts R := by
  simp only [countInflow, meanMatrix_apply, count_apply, Finset.sum_mul, Derivation.counts_apply]
  simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ← ENNReal.tsum_mul_left,
    mul_assoc]

/-- **The counts of a corpus conserve flow** with the corpus's root mass (its total weight at the
start). -/
theorem conservesFlow : G.ConservesFlow c.count c.rootMass := by
  classical
  intro R
  rw [← ruleCount, ruleCount_eq, countInflow_count, rootMass, totalWeight]
  simp_rw [Derivation.visitCount_eq_add_countInflow R, mul_add, Finset.sum_add_distrib]
  congr 1
  split_ifs <;> simp

/-- The rule counts of a corpus are finite. -/
theorem ruleCount_ne_top (R : V) : c.ruleCount R ≠ ⊤ := by
  rw [ruleCount_eq]
  exact ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Derivation.visitCount_ne_top R _)

/-- The production counts of a corpus are finite. -/
theorem count_ne_top (R : V) (p : G.Production R) : c.count R p ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Derivation.useCount_ne_top p _)

theorem count_eq_zero_of_ruleCount {R : V} (h : c.ruleCount R = 0) (p : G.Production R) :
    c.count R p = 0 := by
  have h1 : ∑' p, c.count R p = 0 := h
  exact ENNReal.tsum_eq_zero.1 h1 p

theorem exists_count_ne_zero {R : V} (h : c.ruleCount R ≠ 0) : ∃ p, c.count R p ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (ENNReal.tsum_eq_zero.2 hn)

theorem countFreq_eq_zero {R : V} {p : G.Production R} (h : c.count R p = 0) :
    G.countFreq c.count R p = 0 := by rw [countFreq_apply, h, ENNReal.zero_div]

/-- **A corpus visits finitely many rules.** -/
theorem finite_ruleCount_ne_zero : {R | c.ruleCount R ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun i => Derivation.finite_visitCount_ne_zero (c.tree i)).subset ?_
  intro R hR
  rw [Set.mem_ofPred_eq, ruleCount_eq] at hR
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
  exact Set.mem_iUnion.mpr ⟨i, right_ne_zero_of_mul hi⟩

/-- **The counts of a corpus are anchored** at its root mass. -/
theorem isAnchored : G.IsAnchored c.count c.rootMass := by
  classical
  intro R hR
  rw [← ruleCount, ruleCount_eq] at hR
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
  refine ⟨s, ?_, ?_⟩
  · rw [rootMass, if_pos rfl, totalWeight]
    refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => bot_le)
      (Finset.mem_univ i)))
    exact ENNReal.coe_pos.mpr (c.weight_pos i)
  · refine Relation.ReflTransGen.mono (fun A B hAB => ?_) s R
      (Derivation.reflTransGen_usedRefs_counts (c.tree i) (right_ne_zero_of_mul hi))
    obtain ⟨q, hq, hb⟩ := hAB
    refine ⟨q, fun h0 => hq ?_, hb⟩
    have hle : (c.weight i : ℝ≥0∞) * (c.tree i).counts A q ≤ c.count A q :=
      Finset.single_le_sum (f := fun i => (c.weight i : ℝ≥0∞) *
        (c.tree i).useCount q) (fun _ _ => bot_le) (Finset.mem_univ i)
    rw [h0, nonpos_iff_eq_zero] at hle
    exact (mul_eq_zero.mp hle).resolve_left (ENNReal.coe_ne_zero.mpr (c.weight_pos i).ne')

/-- A pairing of the rule counts with a vector finite at the visited rules is finite. -/
theorem tsum_ruleCount_mul_ne_top {x : V → ℝ≥0∞} (hx : ∀ R, c.ruleCount R ≠ 0 → x R ≠ ⊤) :
    ∑' R, c.ruleCount R * x R ≠ ⊤ := by
  classical
  rw [tsum_eq_sum (s := c.finite_ruleCount_ne_zero.toFinset) fun R hR => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hR
    rw [hR, zero_mul]]
  refine ENNReal.sum_ne_top.mpr fun R hR => ENNReal.mul_ne_top (c.ruleCount_ne_top R) ?_
  exact hx R ((Set.Finite.mem_toFinset _).mp hR)

/-- **On the visited rules the count system of a finite corpus has at most one finite solution**
(the finite-corpus clause of the plug-in estimate): every solution of the count system of the corpus
counts finite at the visited rules equals the least solution at every visited rule. -/
theorem eq_countSystemSolution {γ : ∀ R, G.Production R → ℝ≥0} {x : V → ℝ≥0∞}
    (hx : G.IsCountSystemSolution γ c.count x) (hxfin : ∀ R, c.ruleCount R ≠ 0 → x R ≠ ⊤)
    {R : V} (hR : c.ruleCount R ≠ 0) : x R = G.countSystemSolution γ c.count R :=
  eq_countSystemSolution_of_isCountSystemSolution c.conservesFlow c.isAnchored
    c.ruleCount_ne_top hx hxfin (c.tsum_ruleCount_mul_ne_top hxfin) hR

end Corpus

/-- The count kernel of a corpus at `T` and `S` is the counted references from `T` to `S` over the
visits to `T`. -/
theorem Corpus.countKernel_count_eq_div {s : V} (c : G.Corpus s) (T S : V) :
    G.countKernel c.count T S =
      (∑' q, c.count T q * (G.mult T q S : ℝ≥0∞)) / c.ruleCount T := by
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun q => by rw [countFreq_apply, div_eq_mul_inv, mul_right_comm]; rfl

end CountableSkeleton

end PricedGrammars
