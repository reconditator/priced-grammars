/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PooledConsistencyInfiniteRow
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.Countable.WholeSubtreeSkeleton

/-!
# The topmost visits to a rule and the subtrees below them

In a finished derivation the visits to a rule `S` that lie below no other visit to `S` are its
topmost visits. Under a law that finishes from `S`, the subtrees at the topmost visits are
derivations from `S` drawn afresh, whatever lies above them. This module states this as an identity
of means. Take a statistic summed over all nodes of `S` in a derivation, times any function of the
number of topmost visits and of the number of references to them from a rule `R`: its mean is that
of the number of topmost visits, times the same function, multiplied by the mean of the sum over a
derivation from `S`.

## Main definitions

* `CountableSkeleton.Derivation.topmostVisitCount` — the number of topmost visits to a rule.
* `CountableSkeleton.Derivation.topmostReferenceCount` — the number of references from `R` to the
  topmost visits to `S`, those of the nodes of `R` that are not nodes of `S` and lie below none.
* `CountableSkeleton.visitProbability` — the probability that a derivation from `s` visits a rule.
* `CountableSkeleton.topmostVisitMean` — the mean number of topmost visits to a rule of a
  derivation that visits it.

## Main results

* `CountableSkeleton.tsum_derivMass_mul_nodeSum_mul_eq` — the mean of a node sum given the topmost
  visits and the references to them, for a law that finishes from `S`.
* `CountableSkeleton.treeLawVisitation_eq_topmost_mul` — for a law that finishes from `s` and from
  `S`, the expected visits to `S` from `s` are the expected topmost visits times the expected visits
  to `S` from `S` itself.
* `CountableSkeleton.Derivation.statisticSumAt_mult_eq_topmostReferenceCount` — where the law
  finishes from `S` and `S` does not lead to `R`, the references from `R` to `S` in a derivation of
  positive mass are all references to the topmost visits.

## Modeling decisions

* Both counts are natural numbers read off the derivation; the search stops at a node of `S`, so the
  count of references is `0` when `R = S`.
* The mean of the topmost visits given a visit is a quotient in `[0, ∞]`, `0` where the rule is
  never visited.

## Scope

* The identity of means asks that the law finishes from `S`, and nothing of the start; the formula
  for the expected visits asks both.
* The statistic is a node sum that vanishes away from `S`.

## Tags

derivation, topmost visit, fresh draw, node sum, conditional mean
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open Classical in
/-- **The number of topmost visits to a rule** `S` in a derivation: the nodes of `S` that lie below
no other node of `S`. -/
def Derivation.topmostVisitCount (S : V) : ∀ {R : V}, G.Derivation R → ℕ
  | R, .node p ch =>
    if R = S then 1 else ∑ T ∈ (G.mult R p).support, ∑ i, Derivation.topmostVisitCount S (ch T i)

open Classical in
/-- **The references from `R` to the topmost visits to `S`** in a derivation: the references to `S`
of the productions at the nodes of `R` that are not nodes of `S` and lie below none. -/
def Derivation.topmostReferenceCount (R S : V) : ∀ {T : V}, G.Derivation T → ℕ
  | T, .node p ch => if T = S then 0 else (if T = R then G.mult T p S else 0) +
      ∑ T' ∈ (G.mult T p).support, ∑ i, Derivation.topmostReferenceCount R S (ch T' i)

theorem Derivation.topmostVisitCount_self {S : V} (τ : G.Derivation S) :
    τ.topmostVisitCount S = 1 := by
  cases τ
  rw [Derivation.topmostVisitCount, if_pos rfl]

theorem Derivation.topmostReferenceCount_self (R : V) {S : V} (τ : G.Derivation S) :
    τ.topmostReferenceCount R S = 0 := by
  cases τ
  rw [Derivation.topmostReferenceCount, if_pos rfl]

theorem Derivation.topmostVisitCount_node {S R : V} (hR : R ≠ S) (p : G.Production R)
    (ch : ∀ T, Fin (G.mult R p T) → G.Derivation T) :
    (Derivation.node p ch).topmostVisitCount S =
      ∑ x, (G.childrenEquiv p ch x).topmostVisitCount S := by
  rw [Derivation.topmostVisitCount, if_neg hR, Fintype.sum_sigma, ← Finset.sum_coe_sort]
  rfl

open Classical in
theorem Derivation.topmostReferenceCount_node {R S T : V} (hT : T ≠ S) (p : G.Production T)
    (ch : ∀ T', Fin (G.mult T p T') → G.Derivation T') :
    (Derivation.node p ch).topmostReferenceCount R S = (if T = R then G.mult T p S else 0) +
      ∑ x, (G.childrenEquiv p ch x).topmostReferenceCount R S := by
  rw [Derivation.topmostReferenceCount, if_neg hT, Fintype.sum_sigma, ← Finset.sum_coe_sort]
  rfl

/-- The topmost visits are visits. -/
theorem Derivation.topmostVisitCount_le_visitCount (S : V) {R : V} (τ : G.Derivation R) :
    (τ.topmostVisitCount S : ℝ≥0∞) ≤ τ.visitCount S := by
  classical
  rw [Derivation.visitCount_eq_nodeSum]
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.nodeSum_node', Derivation.topmostVisitCount]
    split_ifs with h
    · simp
    · rw [zero_add, Nat.cast_sum]
      refine Finset.sum_le_sum fun T hT => ?_
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => ih T i

/-- A derivation has no topmost visit to a rule exactly when it does not visit it. -/
theorem Derivation.topmostVisitCount_eq_zero_iff (S : V) {R : V} (τ : G.Derivation R) :
    τ.topmostVisitCount S = 0 ↔ τ.visitCount S = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Derivation.visitCount_eq_nodeSum]
    induction τ with
    | @node R p ch ih =>
      rw [Derivation.topmostVisitCount] at h
      split_ifs at h with hR
      rw [Derivation.nodeSum_node', if_neg hR, zero_add]
      refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun i _ => ih T i ?_
      exact Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 h T hT) i (Finset.mem_univ i)
  · have h1 := τ.topmostVisitCount_le_visitCount S
    rw [h] at h1
    exact_mod_cast le_antisymm h1 zero_le

/-- The references from one rule to the topmost visits to `S` are at most as many as these
visits. -/
theorem Derivation.topmostReferenceCount_le_topmostVisitCount (R S : V) {T : V}
    (τ : G.Derivation T) :
    τ.topmostReferenceCount R S ≤ τ.topmostVisitCount S := by
  classical
  induction τ with
  | @node T p ch ih =>
    rw [Derivation.topmostReferenceCount, Derivation.topmostVisitCount]
    split_ifs with hT hTR
    · exact zero_le_one
    all_goals
      have h1 : ∀ T' ∈ (G.mult T p).support, (if T' = S then G.mult T p S else 0) +
          ∑ i, (ch T' i).topmostReferenceCount R S ≤ ∑ i, (ch T' i).topmostVisitCount S := by
        intro T' _
        by_cases h : T' = S
        · subst h
          simp [Derivation.topmostReferenceCount_self, Derivation.topmostVisitCount_self]
        · rw [if_neg h, zero_add]
          exact Finset.sum_le_sum fun i _ => ih T' i
      have h2 := Finset.sum_le_sum h1
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
    · split_ifs at h2 with h3
      · exact h2
      · rwa [Finsupp.notMem_support_iff.1 h3]
    · exact (add_le_add zero_le le_rfl).trans h2

/-- In a derivation of positive mass, where the law finishes from `S` and `S` does not lead to `R`,
the references from `R` to `S` are those to the topmost visits to `S`. -/
theorem Derivation.statisticSumAt_mult_eq_topmostReferenceCount (Q : G.ProperLaw) {R S : V}
    (hS : G.extinctionVector Q.rows S = 1) (h : G.treeLawVisitation Q.rows S R = 0) {T : V}
    (τ : G.Derivation T) (hτ : G.derivMass Q.rows τ ≠ 0) :
    τ.statisticSumAt (fun q : G.Production R => (G.mult R q S : ℝ≥0∞)) =
      τ.topmostReferenceCount R S := by
  classical
  rw [Derivation.statisticSumAt_eq_nodeSum]
  induction τ with
  | @node T p ch ih =>
    by_cases hT : T = S
    · subst hT
      rw [Derivation.topmostReferenceCount_self, Nat.cast_zero]
      exact Derivation.nodeSum_eq_zero_of_visitCount_eq_zero
        (fun T hT σ => statisticAt_of_ne hT _ σ) _
        (Derivation.visitCount_eq_zero_of_treeLawVisitation_eq_zero Q hS h _ hτ)
    · rw [Derivation.nodeSum_node', Derivation.topmostReferenceCount, if_neg hT, Nat.cast_add,
        Nat.cast_sum]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun T' hT' => ?_)
      · by_cases hR : T = R
        · subst hR
          rw [statisticAt_self, if_pos rfl]
          rfl
        · rw [statisticAt_of_ne hR, if_neg hR, Nat.cast_zero]
      · rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => ih T' i (derivMass_child_ne_zero hτ hT' i)

/-- **The mean of a node sum given the topmost visits**: let the law finish from `S`, `r` be a
statistic of the subtrees that vanishes away from `S`, and `φ` any function of the number of
references from `R` to the topmost visits to `S` and of the number of these visits. The mean of the
node sum of `r` times `φ`, over the derivations from any rule `s`, is the mean of the number of
topmost visits times `φ`, multiplied by the mean of the node sum of `r` over the derivations from
`S`. -/
theorem tsum_derivMass_mul_nodeSum_mul_eq (Q : G.ProperLaw) (R : V) {S : V}
    (hS : G.extinctionVector Q.rows S = 1) {r : ∀ T, G.Derivation T → ℝ≥0∞}
    (hr : ∀ T, T ≠ S → ∀ σ : G.Derivation T, r T σ = 0) (φ : ℕ → ℕ → ℝ≥0∞) (s : V) :
    ∑' τ : G.Derivation s, G.derivMass Q.rows τ *
        (τ.nodeSum r * φ (τ.topmostReferenceCount R S) (τ.topmostVisitCount S)) =
      (∑' σ : G.Derivation S, G.derivMass Q.rows σ * σ.nodeSum r) *
        ∑' τ : G.Derivation s, G.derivMass Q.rows τ *
          (τ.topmostVisitCount S * φ (τ.topmostReferenceCount R S) (τ.topmostVisitCount S)) := by
  classical
  set g := ∑' σ : G.Derivation S, G.derivMass Q.rows σ * σ.nodeSum r with hg
  let w : ℕ → ∀ T, G.Derivation T → ℝ≥0∞ := fun n T τ =>
    if (τ.fold {S}).height ≤ n then G.derivMass Q.rows τ else 0
  have hsup : ∀ f : G.Derivation s → ℝ≥0∞, ∑' τ, G.derivMass Q.rows τ * f τ =
      ⨆ n : ℕ, ∑' τ, w n s τ * f τ := fun f => by
    rw [← ENNReal.tsum_iSup_of_monotone fun τ => ?_]
    · refine tsum_congr fun τ => le_antisymm ?_ (iSup_le fun n => ?_)
      · exact le_iSup_of_le (τ.fold {S}).height (by simp only [w, if_pos le_rfl]; exact le_rfl)
      · simp only [w]
        split_ifs <;> simp
    · intro m n hmn
      refine mul_le_mul_left ?_ _
      simp only [w]
      split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  have key : ∀ (n : ℕ) (T : V) (φ : ℕ → ℕ → ℝ≥0∞), ∑' τ : G.Derivation T, w n T τ *
      (τ.nodeSum r * φ (τ.topmostReferenceCount R S) (τ.topmostVisitCount S)) =
        g * ∑' τ : G.Derivation T, w n T τ *
          (τ.topmostVisitCount S * φ (τ.topmostReferenceCount R S) (τ.topmostVisitCount S)) := by
    intro n
    induction n with
    | zero =>
      intro T φ
      have h0 : ∀ τ : G.Derivation T, w 0 T τ = 0 := fun τ =>
        if_neg (Nat.not_le.2 (τ.fold {S}).one_le_height)
      simp [h0]
    | succ n ih =>
      intro T φ
      by_cases hT : T = S
      · subst hT
        have h1 : ∀ τ : G.Derivation T, w (n + 1) T τ = G.derivMass Q.rows τ := fun τ => by
          refine if_pos ?_
          rw [Derivation.fold_of_mem (Set.mem_singleton T), height_node_le_succ_iff]
          rintro ⟨⟨T', hT'⟩, i⟩
          exact i.elim0
        simp only [h1, Derivation.topmostReferenceCount_self, Derivation.topmostVisitCount_self,
          Nat.cast_one, one_mul, ← mul_assoc]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, tsum_derivMass, hS, one_mul]
      · have h1 : ∀ (p : G.Production T) (c : (∀ x : Σ T' : (G.mult T p).support,
            Fin (G.mult T p T'), G.Derivation x.1.1)),
            w (n + 1) T (.node p ((G.childrenEquiv p).symm c)) =
              Q.rows T p * ∏ x, w n x.1.1 (c x) := fun p c => by
          have h2 : ((Derivation.node p ((G.childrenEquiv p).symm c)).fold {S}).height ≤ n + 1 ↔
              ∀ x, ((c x).fold {S}).height ≤ n := by
            rw [Derivation.fold_node_of_notMem (by simpa using hT), height_node_le_succ_iff]
            conv_rhs => rw [← (G.childrenEquiv p).apply_symm_apply c]
            rfl
          simp only [w, h2]
          rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
          split_ifs with h
          · exact congrArg _ (Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm)
          · obtain ⟨x, hx⟩ := not_forall.1 h
            rw [Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx), mul_zero]
        rw [tsum_derivation_eq, tsum_derivation_eq, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun p => ?_
        simp only [h1, Derivation.nodeSum_node_eq_sum_ref, hr T hT, zero_add,
          Derivation.topmostReferenceCount_node hT, Derivation.topmostVisitCount_node hT,
          Equiv.apply_symm_apply, mul_assoc]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_left_comm]
        refine congrArg _ ?_
        exact ENNReal.tsum_pi_prod_mul_sum_mul_counts
          (J := Σ T' : (G.mult T p).support, Fin (G.mult T p T'))
          (X := fun x => G.Derivation x.1.1) (fun x => w n x.1.1) (fun x τ => τ.nodeSum r)
          (fun x τ => τ.topmostReferenceCount R S) (fun x τ => τ.topmostVisitCount S) g
          (fun x φ => ih x.1.1 φ)
          fun a b => φ ((if T = R then G.mult T p S else 0) + a) b
  rw [hsup, hsup, ENNReal.mul_iSup]
  exact iSup_congr fun n => key n s φ

open Classical in
/-- **The probability that a derivation from `s` visits the rule** `S`: the total mass of the finite
derivations from `s` that visit `S`. -/
def visitProbability (Q : ∀ R, G.Production R → ℝ≥0∞) (s S : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s, if τ.visitCount S = 0 then 0 else G.derivMass Q τ

/-- **The mean number of topmost visits to `S` of a derivation from `s` that visits `S`**; `0` where
no derivation of positive mass visits it. -/
def topmostVisitMean (Q : ∀ R, G.Production R → ℝ≥0∞) (s S : V) : ℝ≥0∞ :=
  (∑' τ : G.Derivation s, G.derivMass Q τ * τ.topmostVisitCount S) / G.visitProbability Q s S

/-- **The expected visits to a rule are the expected topmost visits times the expected visits to the
rule from itself**, the visit at the root counted, for a law that finishes from the start and from
the rule. -/
theorem treeLawVisitation_eq_topmost_mul (Q : G.ProperLaw) {s S : V}
    (hs : G.extinctionVector Q.rows s = 1) (hS : G.extinctionVector Q.rows S = 1) :
    G.treeLawVisitation Q.rows s S =
      (∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.topmostVisitCount S) *
        G.treeLawVisitation Q.rows S S := by
  classical
  have h := tsum_derivMass_mul_nodeSum_mul_eq Q S hS (r := fun T _ => if T = S then 1 else 0)
    (fun T hT _ => if_neg hT) (fun _ _ => 1) s
  simp only [mul_one, ← Derivation.visitCount_eq_nodeSum] at h
  rwa [tsum_derivMass_mul_visitCount_eq Q hs, tsum_derivMass_mul_visitCount_eq Q hS, mul_comm] at h

/-- For a law, the probability that a derivation visits a rule is at most one. -/
theorem visitProbability_le_one (Q : G.ProperLaw) (s S : V) :
    G.visitProbability Q.rows s S ≤ 1 := by
  refine le_trans (ENNReal.tsum_le_tsum fun τ => ?_)
    ((tsum_derivMass Q.rows s).le.trans (extinctionVector_le_one Q s))
  split_ifs <;> simp

/-- The probability of a visit is at most the expected number of topmost visits. -/
theorem visitProbability_le_tsum_topmost (Q : ∀ R, G.Production R → ℝ≥0∞) (s S : V) :
    G.visitProbability Q s S ≤
      ∑' τ : G.Derivation s, G.derivMass Q τ * τ.topmostVisitCount S := by
  refine ENNReal.tsum_le_tsum fun τ => ?_
  split_ifs with h
  · exact zero_le
  · refine le_mul_of_one_le_right' ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt (τ.topmostVisitCount_eq_zero_iff S).1 h)

/-- A rule that is expected to be visited is visited with positive probability, for a law that
finishes from the start. -/
theorem visitProbability_ne_zero (Q : G.ProperLaw) {s S : V}
    (hs : G.extinctionVector Q.rows s = 1) (hv : G.treeLawVisitation Q.rows s S ≠ 0) :
    G.visitProbability Q.rows s S ≠ 0 := by
  classical
  intro h
  rw [visitProbability, ENNReal.tsum_eq_zero] at h
  refine hv ?_
  rw [← tsum_derivMass_mul_visitCount_eq Q hs S, ENNReal.tsum_eq_zero]
  intro τ
  have h1 := h τ
  split_ifs at h1 with h2
  · rw [h2, mul_zero]
  · rw [h1, zero_mul]

end CountableSkeleton

end PricedGrammars
