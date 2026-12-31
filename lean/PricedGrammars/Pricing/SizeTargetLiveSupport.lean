/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeTargetReading
import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.StructureChange.ConstrainedForget

/-!
# The live support of a weight table, carried back to the grammar at every formed live support

Let `ω ≥ 0` be a weight table on a grammar `G` with start `s`, and `G_ω` its live support
(`Skeleton.liveTableSkeleton`): the restriction along the support of the live weight at `s`,
formed under the proof that `s` derives within that support. At every rule of a formed `G_ω`,
forgetting the support is an injective map onto the derivations of positive weight that keeps the
size and the weight. So sums over derivations and the size transform agree on `G_ω` and on `G`
(`Skeleton.tsum_liveTableSkeleton_of_treeTotal_ne_zero` and
`Skeleton.sizeTransform_liveTableRead_of_treeTotal_ne_zero` of
`PricedGrammars.Pricing.SizeTargetReading`), and the size-tilt rows, at every real multiplier, are
those of `G` read on `G_ω`.

## Main results

* `Skeleton.treeTotal_ne_zero_of_liveTableWeight_pos` — at `ω ≥ 0`, a production of positive
  live weight makes its rule live.
* `Skeleton.liveTable_forget_theory` — at `ω ≥ 0`, at every rule `R` of a
  formed `G_ω`, forgetting `G_ω` is an injective map into the derivations of `G` from `R`,
  keeping the node count and the weight, with image exactly the derivations of positive
  `ω`-weight.
* `Skeleton.sizeTiltRows_liveTableSkeleton` — at `ω ≥ 0`, at every real `x`,
  the size-tilt rows of the live table on a formed `G_ω` are the size-tilt rows of `ω` on `G`,
  read on `G_ω`.

## Modeling decisions

* **Liveness is the tree total**: a rule `R` is live when `NamedLaw.treeTotal ω R ≠ 0`, i.e. some
  derivation from `R` has positive weight.
* **The live support is taken formed**: the transfers take the proof that the start derives
  within the support of the live weight, so they hold at every live support that exists.
* **Forgetting** is `GrammarCoarsening.Coarsening.forget` of the restriction along the support
  (`Skeleton.restrictToKeptCoarsening`); a derivation of `G` of positive weight
  applies only productions the restriction keeps.
* **Every real multiplier** is covered: the transform reads `ENNReal.ofReal x`, so all `x ≤ 0`
  read as `0`, and the identities hold there as well.

## Scope

* The transfers are stated at a formed live support; admissibility of `G_ω` is not claimed here.

## Tags

weight table, live support, size transform, size tilt, forgetting, mask
-/
@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

section

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A production of positive live weight has a live rule.** Here the table `ω` is nonnegative. -/
theorem treeTotal_ne_zero_of_liveTableWeight_pos {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {R : V} {p : G.Production R}
    (hp : 0 < G.liveTableWeight ω R p) : NamedLaw.treeTotal ω R ≠ 0 := by
  obtain ⟨hlive, heq⟩ := liveTableWeight_of_pos hp
  have hpos : ∀ S, NamedLaw.treeTotal ω S ≠ 0 → ∃ τ : G.Derivation S, 0 < τ.prob ω := by
    intro S hS
    rw [NamedLaw.treeTotal_eq_sizeTransform ω hω, sizeTransform_one] at hS
    obtain ⟨τ, hτ⟩ := not_forall.1 fun h => hS (ENNReal.tsum_eq_zero.2 h)
    exact ⟨τ, lt_of_le_of_ne (Derivation.prob_nonneg hω τ)
      (Ne.symm fun h0 => hτ (by rw [h0, ENNReal.ofReal_zero]))⟩
  have hch : ∀ S, Fin (G.mult R p S) → ∃ τ : G.Derivation S, 0 < τ.prob ω := fun S k =>
    hpos S (hlive S fun h0 => (Fin.cast h0 k).elim0)
  choose ch hch using hch
  have hτ : 0 < (Derivation.node p ch).prob ω := by
    rw [Derivation.prob_node]
    exact mul_pos (heq ▸ hp) (Finset.prod_pos fun c _ => hch c.1 c.2)
  rw [NamedLaw.treeTotal_eq_sizeTransform ω hω, sizeTransform_one]
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hτ)
    (ENNReal.le_tsum (f := fun τ : G.Derivation R => ENNReal.ofReal (τ.prob ω))
      (Derivation.node p ch))).ne'

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Forgetting the live support from one of its rules**: an injective map into the derivations of
`G`, keeping the node count and the weight, onto the derivations of positive weight. Here the table
`ω` is nonnegative and `s` derives within the support of its live weight. -/
theorem liveTable_forget_theory {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask (G.liveTableWeight ω)) s hk}) :
    ∃ ι : (G.liveTableSkeleton ω s hk).Derivation R → G.Derivation R.1,
      Function.Injective ι ∧
      (∀ t, (G.restrictToKeptCoarsening (G.supportMask (G.liveTableWeight ω)) s hk).forget R t =
        ι t) ∧
      (∀ t, nodeCount (ι t) = nodeCount t ∧ (ι t).prob ω = t.prob (G.liveTableRead ω ω s hk)) ∧
      Set.range ι = {τ | 0 < τ.prob ω} := by
  let A := G.supportMask (G.liveTableWeight ω)
  let c := G.restrictToKeptCoarsening A s hk
  have hw : ∀ t : (G.liveTableSkeleton ω s hk).Derivation R,
      nodeCount (c.forget R t) = nodeCount t ∧
        (c.forget R t).prob ω = t.prob (G.liveTableRead ω ω s hk) := by
    intro t
    have huses := GrammarCoarsening.Coarsening.uses_forget c R t
    refine ⟨?_, ?_⟩
    · rw [← Derivation.card_uses, ← Derivation.card_uses, huses, Multiset.card_map]
    · rw [Derivation.prob_eq, Derivation.prob_eq, huses, Multiset.map_map]
      rfl
  refine ⟨c.forget R, G.injective_restrictToKeptCoarsening_forget A s hk R, fun _ => rfl, hw, ?_⟩
  ext τ
  constructor
  · rintro ⟨t, rfl⟩
    exact lt_of_lt_of_eq (RootConditioning.prob_pos (liveTableRead_pos ω s hk) t) (hw t).2.symm
  · intro hτ
    have hτ' : τ.prob (G.liveTableWeight ω) ≠ 0 := by
      rw [prob_liveTableWeight hω]
      exact hτ.ne'
    exact G.exists_restrictToKeptCoarsening_forget_eq A s hk τ R.2
      (uses_mem_keptProductiveMask_supportMask (liveTableWeight_nonneg hω) τ hτ')

/-- **The size tilt commutes with reading on the live support**: at every real
multiplier, the size-tilt rows of the live table on the live support are those of the table on
`G`, read there. -/
theorem sizeTiltRows_liveTableSkeleton {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V)
    (hk : G.IsMaskProductive (G.supportMask (G.liveTableWeight ω)) s) (x : ℝ) :
    (G.liveTableSkeleton ω s hk).sizeTiltRows (G.liveTableRead ω ω s hk) x =
      G.liveTableRead ω (G.sizeTiltRows ω x) s hk := by
  funext R p
  rw [sizeTiltRows_apply, sizeTransform_liveTableRead_of_treeTotal_ne_zero hω s hk R]
  change _ = G.sizeTiltRows ω x R.1 p.1
  rw [sizeTiltRows_apply]
  have hprod : ∏ S, (sizeTransform (G.liveTableSkeleton ω s hk) (G.liveTableRead ω ω s hk) x
      S).toReal ^ (G.liveTableSkeleton ω s hk).mult R p S =
      ∏ S, (sizeTransform G ω x S.1).toReal ^ (G.liveTableSkeleton ω s hk).mult R p S :=
    Finset.prod_congr rfl fun S _ => by
      rw [sizeTransform_liveTableRead_of_treeTotal_ne_zero hω s hk S]
  rw [hprod, prod_pow_restrictToKept_mult G s (G.supportMask (G.liveTableWeight ω)) hk R p
    (fun y => (sizeTransform G ω x y).toReal)]
  rfl

end

end Skeleton

end PricedGrammars
