/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.CorpusCountSystemFinite

/-!
# Derivations put together from a production and its subderivations

A production with no reference is a derivation by itself; one with a single reference takes one
derivation, of the rule it references, and one with two references takes two, whether the two rules
referenced are different or the same. A sum of a statistic over the nodes of the derivation is the
statistic at the production plus the sums over the subderivations.

## Main definitions

* `CountableSkeleton.Derivation.leafNode`, `CountableSkeleton.Derivation.singleNode`,
  `CountableSkeleton.Derivation.pairNode` — the derivation from a production with no, one and two
  references.

## Main results

* `CountableSkeleton.Derivation.statisticSum_leafNode`,
  `CountableSkeleton.Derivation.statisticSum_singleNode`,
  `CountableSkeleton.Derivation.statisticSum_pairNode` — the sum of a statistic over the nodes of
  each.
* `CountableSkeleton.Derivation.nodeSum_node_eq_tsum` — a node sum, with the sum over the referenced
  rules as a series over all rules.

## Modeling decisions

* The references of the production are given as an equation of `G.mult R p` with `0`, a unit vector
  or a sum of two; the two unit vectors may be equal, and then the first derivation is put at the
  first of the two references.

## Scope

Any countable skeleton; the three constructors cover productions with at most two references.

## Tags

countable skeleton, derivation, node sum, statistic
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u w

variable {V : Type u} {G : CountableSkeleton.{u, w} V}

/-- A node sum, with the sum over the referenced rules as a series over all rules. -/
theorem Derivation.nodeSum_node_eq_tsum (r : ∀ R, G.Derivation R → ℝ≥0∞) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).nodeSum r =
      r R (.node p ch) + ∑' S, ∑ i, (ch S i).nodeSum r := by
  rw [Derivation.nodeSum_node']
  congr 1
  refine (tsum_eq_sum fun S hS => ?_).symm
  have h0 : G.mult R p S = 0 := by simpa using hS
  exact Finset.sum_eq_zero fun i _ => (i.cast h0).elim0

theorem Derivation.statisticSum_zero {R : V} (τ : G.Derivation R) :
    (τ.statisticSum fun _ _ => 0) = 0 := by
  rw [← Derivation.tsum_tsum_useCount_mul]
  simp

namespace Derivation

/-- **A derivation from a production without references.** -/
def leafNode {R : V} (p : G.Production R) (hp : G.mult R p = 0) : G.Derivation R :=
  .node p fun S i => (i.cast (DFunLike.congr_fun hp S)).elim0

open scoped Classical in
/-- **A derivation from a production with one reference** and a derivation of the rule it
references. -/
def singleNode {R a : V} (p : G.Production R) (hp : G.mult R p = Finsupp.single a 1)
    (τ : G.Derivation a) : G.Derivation R :=
  .node p fun S i => if h : a = S then h ▸ τ
    else (i.cast ((DFunLike.congr_fun hp S).trans (Finsupp.single_eq_of_ne (Ne.symm h)))).elim0

theorem false_of_lt_pair {R a b S : V} {p : G.Production R} {k : ℕ}
    (hp : G.mult R p = Finsupp.single a 1 + Finsupp.single b 1) (hk : k < G.mult R p S)
    (h : ¬(a = S ∧ k = 0)) (h2 : ¬b = S) : False := by
  classical
  have hm : G.mult R p S = (if a = S then 1 else 0) + if b = S then 1 else 0 := by
    rw [hp, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  rw [if_neg h2] at hm
  by_cases h3 : a = S
  · rw [if_pos h3] at hm
    exact h ⟨h3, by omega⟩
  · rw [if_neg h3] at hm
    omega

open scoped Classical in
/-- **A derivation from a production with two references**, one rule referenced twice allowed, and a
derivation of each. -/
def pairNode {R a b : V} (p : G.Production R)
    (hp : G.mult R p = Finsupp.single a 1 + Finsupp.single b 1) (τ₁ : G.Derivation a)
    (τ₂ : G.Derivation b) : G.Derivation R :=
  .node p fun S i => if h : a = S ∧ i.1 = 0 then h.1 ▸ τ₁ else if h2 : b = S then h2 ▸ τ₂
    else (false_of_lt_pair hp i.2 h h2).elim

/-- **The sum of a statistic over the derivation from a production without references** is the
statistic at that production. -/
theorem statisticSum_leafNode (f : ∀ R, G.Production R → ℝ≥0∞) {R : V} (p : G.Production R)
    (hp : G.mult R p = 0) : (leafNode p hp).statisticSum f = f R p := by
  rw [leafNode, statisticSum, nodeSum_node_eq_tsum]
  refine (congrArg (f R p + ·) (ENNReal.tsum_eq_zero.2 fun S => Finset.sum_eq_zero fun i _ =>
    (i.cast (DFunLike.congr_fun hp S)).elim0)).trans (add_zero _)

/-- **The sum of a statistic over the derivation from a production with one reference** is the
statistic at that production plus the sum over the derivation of the referenced rule. -/
theorem statisticSum_singleNode (f : ∀ R, G.Production R → ℝ≥0∞) {R a : V} (p : G.Production R)
    (hp : G.mult R p = Finsupp.single a 1) (τ : G.Derivation a) :
    (singleNode p hp τ).statisticSum f = f R p + τ.statisticSum f := by
  classical
  rw [singleNode, statisticSum, nodeSum_node_eq_tsum]
  refine congrArg (f R p + ·) ?_
  rw [tsum_eq_single a fun S hS => Finset.sum_eq_zero fun i _ =>
    (i.cast ((DFunLike.congr_fun hp S).trans (Finsupp.single_eq_of_ne hS))).elim0]
  refine (Finset.sum_congr rfl fun j _ => ?_ : _ = ∑ _ : Fin _, τ.statisticSum f).trans
    ((Finset.sum_const _).trans ?_)
  · rw [dif_pos rfl]
    rfl
  · rw [Finset.card_univ, Fintype.card_fin, hp, Finsupp.single_eq_same, one_smul]

/-- **The sum of a statistic over the derivation from a production with two references** is the
statistic at that production plus the sums over the two derivations of the referenced rules. -/
theorem statisticSum_pairNode (f : ∀ R, G.Production R → ℝ≥0∞) {R a b : V} (p : G.Production R)
    (hp : G.mult R p = Finsupp.single a 1 + Finsupp.single b 1) (τ₁ : G.Derivation a)
    (τ₂ : G.Derivation b) :
    (pairNode p hp τ₁ τ₂).statisticSum f =
      f R p + (τ₁.statisticSum f + τ₂.statisticSum f) := by
  classical
  rw [pairNode, statisticSum, nodeSum_node_eq_tsum]
  refine congrArg (f R p + ·) ?_
  let g : V → ℕ → ℝ≥0∞ := fun S k =>
    if a = S ∧ k = 0 then τ₁.statisticSum f else if b = S then τ₂.statisticSum f else 0
  have hg : ∀ S, ∑ k ∈ Finset.range (G.mult R p S), g S k =
      (if S = a then τ₁.statisticSum f else 0) + if S = b then τ₂.statisticSum f else 0 := by
    intro S
    rw [hp, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : a = S <;> by_cases h2 : b = S
    · subst h1
      subst h2
      simp [g, Finset.sum_range_succ]
    · subst h1
      rw [if_neg h2, if_pos rfl, if_neg (Ne.symm h2), add_zero, add_zero, Finset.sum_range_one]
      simp [g]
    · subst h2
      simp [g, h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  refine (tsum_congr fun S => ?_).trans ((tsum_congr hg).trans ?_)
  · refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (g S) (G.mult R p S))
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]
    split_ifs with h1 h2
    · obtain ⟨rfl, h1⟩ := h1
      rfl
    · subst h2
      rfl
    · exact (false_of_lt_pair hp i.2 h1 h2).elim
  · rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]

end Derivation

end CountableSkeleton

end PricedGrammars
