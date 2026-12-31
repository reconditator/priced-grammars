/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.EReal.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import Mathlib.Algebra.Order.Ring.Star

/-!
# The bottleneck charge

For a real table `γ` on the productions of a skeleton (a charge, or any real exponents), the
*dearest step* of a derivation is the largest value of `γ` at a production it applies, and the
*bottleneck charge* of a rule `R` is the least dearest step of a derivation from `R`: the minimax
value `bt_γ(R) = min_{τ ∈ Der(R)} max_{u ∈ τ} γ(p_u)`. Through a production `p` of `R` it is
`bt_γ(p) = max(γ(p), max_{S ∈ dest(p)} bt_γ(S))`. This file defines both, proves that the minimum is
attained at a rule with a derivation and is a value of `γ` on a productive skeleton, that `bt_γ`
solves the min–max system `y(R) = min_p max(γ(p), max_{S ∈ dest(p)} y(S))`, and that it is the
greatest solution of that system (indeed the greatest subsolution). It also defines the largest node
count of a derivation with at most `|V|` nodes on every root-to-leaf path.

## Main definitions

* `Skeleton.Derivation.dearestStep` — the dearest step `max_{u ∈ τ} γ(p_u)` of a derivation.
* `Skeleton.bottleneckCharge` — the bottleneck charge `bt_γ(R)` of a rule.
* `Skeleton.prodBottleneckCharge` — the bottleneck charge `bt_γ(p)` through a production.
* `Skeleton.shallowNodeBound` — the largest number of nodes of a derivation of height below
  `|V|` (at most `|V|` nodes on every root-to-leaf path).

## Main results

* `Skeleton.Derivation.dearestStep_eq_sup_uses` — the dearest step is the largest value of `γ`
  over the applications of the derivation.
* `Skeleton.exists_dearestStep_eq_bottleneckCharge` — at a rule with a derivation, the minimum
  defining `bt_γ(R)` is attained.
* `Skeleton.exists_bottleneckCharge_eq_coe` — on a productive skeleton, `bt_γ(R)`
  is the value of `γ` at some production (in particular a real number).
* `Skeleton.bottleneckCharge_eq_iInf_prodBottleneckCharge` — at every rule,
  `bt_γ(R) = min_p bt_γ(p)`: the bottleneck charge solves the min–max system.
* `Skeleton.le_bottleneckCharge_of_le` — on a skeleton, every subsolution of the
  min–max system lies below `bt_γ`.
* `Skeleton.isGreatest_bottleneckCharge` — on a skeleton, `bt_γ` is the greatest
  solution of the min–max system.
* `Skeleton.nodeCount_le_shallowNodeBound` — every derivation with at most `|V|` nodes on each
  root-to-leaf path has at most `shallowNodeBound` nodes.

## Modeling decisions

* **Values in `EReal`.** The dearest step is a maximum over the application nodes of a derivation;
  the bottleneck charge is an infimum over the derivations from `R`, `⊤` at a rule with no
  derivation (a minimum over no derivation). With this convention the definitions are total and
  literal on every skeleton; on a productive skeleton the value is the real number
  `γ(q)` of some production `q` (`Skeleton.exists_bottleneckCharge_eq_coe`).
* **Any real table.** `γ` is any `G.ProdFun`; no positivity is assumed by any statement, so the
  same objects serve a charge and a table of real exponents.
* **Through a production** the maximum over the referenced rules ranges over the rules `S` with
  `c_p(S) ≠ 0`; it is `⊥` at a terminal production, so `bt_γ(p) = γ(p)` there.
* **The node bound** counts the nodes (`DerivationLaw.nodeCount`) of the derivations, from any
  rule, of height below `|V|` counted in edges: `DerivationLaw.height` counts the nodes on a
  longest root-to-leaf path (a single terminal production has height `1`), so the condition is
  `DerivationLaw.height τ ≤ |V|`; every derivation in which no path repeats a rule meets it.
  It is a natural number because there are finitely many such derivations.

## Scope

That the least solution can be smaller, the iteration from `⊤`, and every bound comparing `bt_γ`
with the solved charge or the pricing rows are not proved here.

## Tags

bottleneck charge, minimax, dearest step, derivation, greatest fixed point
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace Derivation

/-- **The dearest step** of a derivation at a real table `γ` on the productions: the largest value
`γ(p_u)` over its application nodes `u`, in `EReal`. -/
noncomputable def dearestStep (γ : G.ProdFun) : ∀ {R : V}, G.Derivation R → EReal
  | R, .node p ch =>
      (γ R p : EReal) ⊔
        Finset.univ.sup fun c : Σ S : V, Fin (G.mult R p S) => dearestStep γ (ch c.1 c.2)

/-- The dearest step at a node: the larger of the root production's value and the dearest steps
of the children. -/
lemma dearestStep_node (γ : G.ProdFun) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).dearestStep γ =
      (γ R p : EReal) ⊔
        Finset.univ.sup fun c : Σ S : V, Fin (G.mult R p S) => (ch c.1 c.2).dearestStep γ :=
  rfl

/-- **The dearest step is the largest value of `γ` over the applications** of the derivation. -/
theorem dearestStep_eq_sup_uses (γ : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.dearestStep γ = (τ.uses.map fun q => (γ q.1 q.2 : EReal)).sup := by
  induction τ with
  | @node R p ch ih =>
    rw [dearestStep_node, uses_node, Multiset.map_cons, Multiset.sup_cons]
    congr 1
    have key : ∀ s : Finset (Σ S : V, Fin (G.mult R p S)),
        ((∑ c ∈ s, (ch c.1 c.2).uses).map fun q => (γ q.1 q.2 : EReal)).sup =
          s.sup fun c => ((ch c.1 c.2).uses.map fun q => (γ q.1 q.2 : EReal)).sup := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ihs =>
        rw [Finset.sum_cons, Multiset.map_add, Multiset.sup_add, ihs, Finset.sup_cons]
    rw [key]
    exact Finset.sup_congr rfl fun c _ => ih c.1 c.2

/-- The dearest step is `⊥` or a value of `γ`. -/
lemma dearestStep_mem (γ : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.dearestStep γ ∈
      insert ⊥ (Set.range fun q : Σ T : V, G.Production T => (γ q.1 q.2 : EReal)) := by
  have hcl : ∀ x ∈ insert ⊥ (Set.range fun q : Σ T : V, G.Production T => (γ q.1 q.2 : EReal)),
      ∀ y ∈ insert ⊥ (Set.range fun q : Σ T : V, G.Production T => (γ q.1 q.2 : EReal)),
      x ⊔ y ∈ insert ⊥ (Set.range fun q : Σ T : V, G.Production T => (γ q.1 q.2 : EReal)) := by
    intro x hx y hy
    rcases le_total x y with h | h
    · rwa [sup_eq_right.2 h]
    · rwa [sup_eq_left.2 h]
  induction τ with
  | @node R p ch ih =>
    rw [dearestStep_node]
    exact hcl _ (Set.mem_insert_of_mem _ ⟨⟨R, p⟩, rfl⟩) _
      (Finset.sup_mem _ (Set.mem_insert _ _) hcl Finset.univ _ fun c _ => ih c.1 c.2)

/-- At a node the dearest step is at least the value of the root production. -/
lemma coe_le_dearestStep_node (γ : G.ProdFun) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (γ R p : EReal) ≤ (Derivation.node p ch).dearestStep γ :=
  le_sup_left

end Derivation

/-- **The bottleneck charge** `bt_γ(R) = min_{τ ∈ Der(R)} max_{u ∈ τ} γ(p_u)` of a rule at a real
table `γ` on the productions: the least dearest step of a derivation from `R`, in `EReal` (`⊤`
when `R` has no derivation). -/
noncomputable def bottleneckCharge (γ : G.ProdFun) (R : V) : EReal :=
  ⨅ τ : G.Derivation R, τ.dearestStep γ

/-- **The bottleneck charge through a production** `p` of `R`:
`bt_γ(p) = max(γ(p), max_{S ∈ dest(p)} bt_γ(S))`, the maximum over the rules `S` that `p`
references (`c_p(S) ≠ 0`). -/
noncomputable def prodBottleneckCharge (γ : G.ProdFun) {R : V} (p : G.Production R) : EReal :=
  (γ R p : EReal) ⊔ ⨆ S, ⨆ (_ : G.mult R p S ≠ 0), G.bottleneckCharge γ S

/-- Unfolding the bottleneck charge. -/
lemma bottleneckCharge_eq (γ : G.ProdFun) (R : V) :
    G.bottleneckCharge γ R = ⨅ τ : G.Derivation R, τ.dearestStep γ := rfl

/-- The bottleneck charge is at most the dearest step of every derivation. -/
lemma bottleneckCharge_le_dearestStep (γ : G.ProdFun) {R : V} (τ : G.Derivation R) :
    G.bottleneckCharge γ R ≤ τ.dearestStep γ :=
  iInf_le _ τ

/-- **The minimum is attained.** At a rule with a derivation, some derivation has dearest step
exactly `bt_γ(R)`: the dearest steps take finitely many values. -/
theorem exists_dearestStep_eq_bottleneckCharge (γ : G.ProdFun) {R : V}
    [Nonempty (G.Derivation R)] :
    ∃ τ : G.Derivation R, τ.dearestStep γ = G.bottleneckCharge γ R := by
  have hfin : (Set.range fun τ : G.Derivation R => τ.dearestStep γ).Finite :=
    ((Set.finite_range _).insert ⊥).subset fun _ ⟨τ, hτ⟩ => by
      rw [← hτ]; exact τ.dearestStep_mem γ
  exact (Set.range_nonempty _).csInf_mem hfin

/-- **The bottleneck charge is a value of the table.** On a productive skeleton,
`bt_γ(R)` is `γ(q)` for some production `q`; in particular it is a real number. -/
theorem exists_bottleneckCharge_eq_coe (hG : G.Productive) (γ : G.ProdFun)
    (R : V) : ∃ q : Σ T : V, G.Production T, G.bottleneckCharge γ R = (γ q.1 q.2 : EReal) := by
  have := G.nonempty_derivation_of_isProductive (hG R)
  obtain ⟨τ, hτ⟩ := G.exists_dearestStep_eq_bottleneckCharge γ (R := R)
  rcases τ.dearestStep_mem γ with h | ⟨q, hq⟩
  · cases τ with
    | node p ch =>
      have := Derivation.coe_le_dearestStep_node γ p ch
      rw [h, le_bot_iff] at this
      exact absurd this (EReal.coe_ne_bot _)
  · exact ⟨q, hτ ▸ hq.symm⟩

/-- **The bottleneck charge solves the min–max system** at every rule:
`bt_γ(R) = min_{p ∈ out(R)} bt_γ(p)`. -/
theorem bottleneckCharge_eq_iInf_prodBottleneckCharge (γ : G.ProdFun) {R : V}
    :
    G.bottleneckCharge γ R = ⨅ p : G.Production R, G.prodBottleneckCharge γ p := by
  refine le_antisymm (le_iInf fun p => ?_) (le_iInf fun τ => ?_)
  · by_cases hall : ∀ S, G.mult R p S ≠ 0 → Nonempty (G.Derivation S)
    · have hch : ∀ S, Fin (G.mult R p S) → ∃ σ : G.Derivation S,
          σ.dearestStep γ = G.bottleneckCharge γ S := fun S i => by
        have := hall S (Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) i.2))
        exact G.exists_dearestStep_eq_bottleneckCharge γ
      choose σ hσ using hch
      refine (G.bottleneckCharge_le_dearestStep γ (Derivation.node p σ)).trans ?_
      rw [Derivation.dearestStep_node, prodBottleneckCharge]
      refine sup_le_sup_left (Finset.sup_le fun c _ => ?_) _
      rw [hσ]
      exact le_iSup₂_of_le (f := fun S (_ : G.mult R p S ≠ 0) => G.bottleneckCharge γ S) c.1
        (Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) c.2.2)) le_rfl
    · simp only [not_forall, not_nonempty_iff] at hall
      obtain ⟨S, hS, hne⟩ := hall
      have htop : G.bottleneckCharge γ S = ⊤ := by
        rw [bottleneckCharge_eq]
        exact iInf_of_empty _
      refine le_top.trans (le_sup_of_le_right ?_)
      rw [← htop]
      exact le_iSup₂_of_le (f := fun S (_ : G.mult R p S ≠ 0) => G.bottleneckCharge γ S) S hS
        le_rfl
  · cases τ with
    | node p ch =>
      refine (iInf_le _ p).trans ?_
      rw [prodBottleneckCharge, Derivation.dearestStep_node]
      refine sup_le_sup_left (iSup₂_le fun S hS => ?_) _
      have i : Fin (G.mult R p S) := ⟨0, Nat.pos_of_ne_zero hS⟩
      exact (G.bottleneckCharge_le_dearestStep γ (ch S i)).trans
        (Finset.le_sup (f := fun c : Σ S : V, Fin (G.mult R p S) => (ch c.1 c.2).dearestStep γ)
          (Finset.mem_univ ⟨S, i⟩))

/-- **Every subsolution of the min–max system lies below the bottleneck charge**, on a skeleton:
if `y(R) ≤ min_p max(γ(p), max_{S ∈ dest(p)} y(S))` at every rule, then
`y ≤ bt_γ`. -/
theorem le_bottleneckCharge_of_le (γ : G.ProdFun) (y : V → EReal)
    (hy : ∀ R, y R ≤ ⨅ p : G.Production R, (γ R p : EReal) ⊔ ⨆ S, ⨆ (_ : G.mult R p S ≠ 0), y S)
    (R : V) : y R ≤ G.bottleneckCharge γ R := by
  refine le_iInf fun τ => ?_
  induction τ with
  | @node R p ch ih =>
    refine (hy R).trans ((iInf_le _ p).trans ?_)
    rw [Derivation.dearestStep_node]
    refine sup_le_sup_left (iSup₂_le fun S hS => ?_) _
    have i : Fin (G.mult R p S) := ⟨0, Nat.pos_of_ne_zero hS⟩
    exact (ih S i).trans
      (Finset.le_sup (f := fun c : Σ S : V, Fin (G.mult R p S) => (ch c.1 c.2).dearestStep γ)
        (Finset.mem_univ ⟨S, i⟩))

/-- **The bottleneck charge is the greatest solution of the min–max system**
`y(R) = min_{p ∈ out(R)} max(γ(p), max_{S ∈ dest(p)} y(S))`, on a skeleton. -/
theorem isGreatest_bottleneckCharge (γ : G.ProdFun) :
    IsGreatest {y : V → EReal | ∀ R,
      y R = ⨅ p : G.Production R, (γ R p : EReal) ⊔ ⨆ S, ⨆ (_ : G.mult R p S ≠ 0), y S}
      (G.bottleneckCharge γ) :=
  ⟨fun _ => G.bottleneckCharge_eq_iInf_prodBottleneckCharge γ,
    fun y hy R => G.le_bottleneckCharge_of_le γ y (fun R => (hy R).le) R⟩

/-! ### The node bound of the shallow derivations -/

/-- **The node bound** `N_G`: the largest number of nodes of a derivation, from any
rule, in which every root-to-leaf path carries at most `|V|` nodes (height below `|V|` counted
in edges). It is finite: there are finitely many such derivations. -/
noncomputable def shallowNodeBound (G : Skeleton V) : ℕ :=
  ⨆ R : V, ⨆ τ : {τ : G.Derivation R // DerivationLaw.height τ ≤ Fintype.card V},
    DerivationLaw.nodeCount τ.1

/-- **Every derivation whose paths carry at most `|V|` nodes has at most `N_G` nodes.** -/
theorem nodeCount_le_shallowNodeBound {R : V} (τ : G.Derivation R)
    (hτ : DerivationLaw.height τ ≤ Fintype.card V) :
    DerivationLaw.nodeCount τ ≤ G.shallowNodeBound := by
  have hfin : ∀ R : V, Finite {τ : G.Derivation R // DerivationLaw.height τ ≤ Fintype.card V} :=
    fun R => DerivationLaw.height_le_finite (G := G) (Fintype.card V) R
  have hbdd : ∀ R : V, BddAbove (Set.range fun τ : {τ : G.Derivation R //
      DerivationLaw.height τ ≤ Fintype.card V} => DerivationLaw.nodeCount τ.1) :=
    fun R => (Set.finite_range _).bddAbove
  refine le_trans (le_ciSup (hbdd R) ⟨τ, hτ⟩) (le_ciSup (f := fun R : V =>
    ⨆ τ : {τ : G.Derivation R // DerivationLaw.height τ ≤ Fintype.card V},
      DerivationLaw.nodeCount τ.1) (Set.finite_range _).bddAbove R)

end Skeleton

end PricedGrammars
