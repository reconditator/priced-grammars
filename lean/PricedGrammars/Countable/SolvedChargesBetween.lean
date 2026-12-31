/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Countable.FrozenWindowScheme
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.WindowSolutionBetween

/-!
# The solved charges between two solved charges: the values at a rule, and compactness

On a countable skeleton with a production of positive charge at every rule and unnormalised shares,
between two solved charges `x ≤ x'`, the values that the solved charges between them take at any one
rule are exactly the closed interval from `x(R₀)` to `x'(R₀)`, and the solved charges between them
form a compact set in the product topology on `[0, ∞]^V`. When the least fixed point and the
greatest fixed point of the charged operator are both solved charges, the values of the solved
charges at every rule are exactly the closed interval between the two.

## Main results

* `CountableSkeleton.exists_isSolvedCharge_apply_eq` — with a production of positive charge at
  every rule and unnormalised shares, two solved charges `x ≤ x'`: for every rule `R₀` and every
  `t` between `x(R₀)` and `x'(R₀)` there is a solved charge `y` with `x ≤ y ≤ x'` and `y(R₀) = t`.
* `CountableSkeleton.image_apply_setOf_isSolvedCharge_mem_Icc` — under the same hypotheses, the
  values at `R₀` of the solved charges between `x` and `x'` are exactly `[x(R₀), x'(R₀)]`.
* `CountableSkeleton.isCompact_setOf_isSolvedCharge_mem_Icc` — at unnormalised shares, for a
  solved charge `x` and a vector `x'` finite at every rule, the solved charges between `x` and `x'`
  form a compact set (no hypothesis on the charge).
* `CountableSkeleton.image_apply_setOf_isSolvedCharge_eq_Icc` — with a production of positive
  charge at every rule and unnormalised shares, if the least fixed point `chargedLfp` and the
  greatest fixed point are solved charges, then at every rule the values of all solved charges
  are exactly the closed interval from the least's value to the greatest's;
  `image_apply_setOf_isSolvedCharge_eq_Icc_of_hasPositiveRuleFloor` reads it on a productive
  skeleton under a positive rule floor.
* `CountableSkeleton.isCompact_setOf_isSolvedCharge` — at unnormalised shares, if the least fixed
  point is a solved charge and the greatest fixed point is finite at every rule, the set of all
  solved charges is compact.

## Modeling decisions

* Vectors live in `[0, ∞]^V` with the product topology, which is compact; the box between `x` and
  `x'` is closed in it. A solved charge between `x` and `x'` is found as a cluster point, along
  the finite sets of rules directed by inclusion, of window solutions taking the value `t` at
  `R₀` (`exists_layerPhiAtShares_segment_eq_self_apply_eq`); it is fixed at every rule because the
  charged operator at a rule is continuous above a solved charge
  (`isClosed_setOf_chargedPhiAtShares_apply_eq`).
* The charge enters only through one production of positive charge at every rule (a positive
  charge gives it), where the window solutions are used. No countability of the set of rules is
  used: the finite windows are directed, not enumerated.
* "The least" is `CountableSkeleton.chargedLfp` and "the greatest" is the greatest fixed point
  `OrderHom.gfp` of the charged operator; every solved charge lies between them
  (`chargedLfp_le_and_le_gfp`). That they are solved charges is a hypothesis of the interval
  statement, discharged on a productive skeleton under a positive rule floor.

## Scope

* The interval is per rule; nothing is claimed about the joint values at several rules.
* Connectedness of the set of solved charges between `x` and `x'`, and monotone arcs of solved
  charges from `x` to `x'`, are not proved here.
* Which solved charge takes the value `t` is not computed; the existence is by compactness.
* The interval statement for all the solved charges needs the least and the greatest fixed points to
  be solved charges; when the greatest fixed point is infinite at some rule, nothing is claimed
  about the values above the solved charges.

## Tags

countable skeleton, solved charge, charged operator, compactness, intermediate value
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology Set

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Between two solved charges, a solved charge takes every value at a rule.** With a
production of positive charge at every rule and unnormalised shares, let `x ≤ x'` be two solved
charges. For every rule `R₀` and every `t` between `x(R₀)` and `x'(R₀)` there is a solved charge
`y` with `x ≤ y ≤ x'` and `y(R₀) = t` (a cluster point of window solutions, by compactness of the
box). -/
theorem exists_isSolvedCharge_apply_eq (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hx' : G.IsSolvedCharge γ m x') (hxx : x ≤ x') (R₀ : V) {t : ℝ≥0∞}
    (ht : t ∈ Icc (x R₀) (x' R₀)) :
    ∃ y, G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x' ∧ y R₀ = t := by
  classical
  have hex : ∀ F : Finset V, ∃ y, (∀ R, R ∈ F → G.chargedPhiAtShares γ m y R = y R) ∧
      y ∈ Icc x x' ∧ y R₀ = t := fun F ↦ by
    have hZ : ((F : Set V)ᶜ)ᶜ.Finite := by rw [compl_compl]; exact F.finite_toSet
    obtain ⟨s, -, y, hy, hxy, hyx, hyt⟩ :=
      exists_layerPhiAtShares_segment_eq_self_apply_eq hγ hm hx hx' hxx hZ R₀ ht
    exact ⟨y, fun R hR ↦ layerPhiAtShares_eq_self_apply_of_notMem hy (by simpa using hR),
      ⟨hxy, hyx⟩, hyt⟩
  choose Y hYfix hYbox hYt using hex
  obtain ⟨y, hybox, hcl⟩ := (isClosed_Icc (a := x) (b := x')).isCompact.exists_mapClusterPt
    (f := atTop) (u := Y) (tendsto_principal.2 (Eventually.of_forall hYbox))
  have hyt : y R₀ = t :=
    ((isClosed_eq (continuous_apply R₀) continuous_const).mem_of_mapClusterPt hcl
      (Eventually.of_forall hYt) :)
  have hfix : ∀ R, G.chargedPhiAtShares γ m y R = y R := fun R ↦ by
    have hK := isClosed_setOf_chargedPhiAtShares_apply_eq (R := R) hm
      (by rw [hx.fixed]; exact (hx.pos R).ne') (isClosed_Icc (a := x) (b := x'))
      fun z hz ↦ hz.1
    refine (hK.mem_of_mapClusterPt hcl ?_).2
    filter_upwards [eventually_ge_atTop {R}] with F hF
    exact ⟨hYbox F, hYfix F R (hF (Finset.mem_singleton_self R))⟩
  exact ⟨y, ⟨fun R ↦ lt_of_lt_of_le (hx.pos R) (hybox.1 R),
    fun R ↦ ne_top_of_le_ne_top (hx'.ne_top R) (hybox.2 R), funext hfix⟩,
    hybox.1, hybox.2, hyt⟩

/-- With a production of positive charge at every rule and unnormalised shares, between two
solved charges `x ≤ x'` the values at a rule `R₀` of the solved charges between them are exactly
the closed interval `[x(R₀), x'(R₀)]`. -/
theorem image_apply_setOf_isSolvedCharge_mem_Icc (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hx' : G.IsSolvedCharge γ m x') (hxx : x ≤ x') (R₀ : V) :
    (fun y ↦ y R₀) '' {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'} = Icc (x R₀) (x' R₀) := by
  ext t
  constructor
  · rintro ⟨y, ⟨-, hxy, hyx⟩, rfl⟩
    exact ⟨hxy R₀, hyx R₀⟩
  · intro ht
    obtain ⟨y, hy, hxy, hyx, hyt⟩ := exists_isSolvedCharge_apply_eq hγ hm hx hx' hxx R₀ ht
    exact ⟨y, ⟨hy, hxy, hyx⟩, hyt⟩

/-- **The solved charges between two vectors form a compact set.** At unnormalised shares, for a
solved charge `x` and a vector `x'` finite at every rule, the solved charges `y` with
`x ≤ y ≤ x'` form a compact set in the product topology on `[0, ∞]^V`; no hypothesis on the
charge. -/
theorem isCompact_setOf_isSolvedCharge_mem_Icc (hm : G.IsUnnormalizedShares m)
    {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (hx't : ∀ R, x' R ≠ ⊤) :
    IsCompact {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'} := by
  have hset : {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'} =
      Icc x x' ∩ ⋂ R, {y | y ∈ Icc x x' ∧ G.chargedPhiAtShares γ m y R = y R} := by
    ext y
    simp only [mem_inter_iff, mem_iInter, mem_Icc]
    constructor
    · rintro ⟨hy, hxy, hyx⟩
      exact ⟨⟨hxy, hyx⟩, fun R ↦ ⟨⟨hxy, hyx⟩, congrFun hy.fixed R⟩⟩
    · rintro ⟨⟨hxy, hyx⟩, hfix⟩
      exact ⟨⟨fun R ↦ lt_of_lt_of_le (hx.pos R) (hxy R),
        fun R ↦ ne_top_of_le_ne_top (hx't R) (hyx R), funext fun R ↦ (hfix R).2⟩, hxy, hyx⟩
  rw [hset]
  refine (isClosed_Icc.inter (isClosed_iInter fun R ↦ ?_)).isCompact
  exact isClosed_setOf_chargedPhiAtShares_apply_eq (R := R) hm
    (by rw [hx.fixed]; exact (hx.pos R).ne') isClosed_Icc fun z hz ↦ hz.1

/-- **The values of the solved charges at a rule fill the interval from the least to the
greatest.** With a production of positive charge at every rule and unnormalised shares, if the
least fixed point `chargedLfp` and the greatest fixed point of the charged operator are solved
charges, then at every rule `R₀` the values of the solved charges are exactly the closed interval
from the least's value to the greatest's. -/
theorem image_apply_setOf_isSolvedCharge_eq_Icc (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) (hl : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hg : G.IsSolvedCharge γ m (OrderHom.gfp (G.chargedPhiAtShares γ m))) (R₀ : V) :
    (fun y ↦ y R₀) '' {y | G.IsSolvedCharge γ m y} =
      Icc (G.chargedLfp γ m R₀) (OrderHom.gfp (G.chargedPhiAtShares γ m) R₀) := by
  have hset : {y | G.IsSolvedCharge γ m y} = {y | G.IsSolvedCharge γ m y ∧
      G.chargedLfp γ m ≤ y ∧ y ≤ OrderHom.gfp (G.chargedPhiAtShares γ m)} :=
    ext fun y ↦ ⟨fun hy ↦ ⟨hy, chargedLfp_le_and_le_gfp hy.fixed⟩, fun hy ↦ hy.1⟩
  rw [hset]
  exact image_apply_setOf_isSolvedCharge_mem_Icc hγ hm hl hg
    (chargedLfp_le_and_le_gfp hg.fixed).1 R₀

/-- On a productive skeleton, with a production of positive charge at every rule, unnormalised
shares and a positive rule floor, the values of the solved charges at every rule `R₀` are exactly
the closed interval from the least fixed point's value to the greatest fixed point's. -/
theorem image_apply_setOf_isSolvedCharge_eq_Icc_of_hasPositiveRuleFloor (hG : G.Productive)
    (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q) (hm : G.IsUnnormalizedShares m)
    (hf : G.HasPositiveRuleFloor γ m) (R₀ : V) :
    (fun y ↦ y R₀) '' {y | G.IsSolvedCharge γ m y} =
      Icc (G.chargedLfp γ m R₀) (OrderHom.gfp (G.chargedPhiAtShares γ m) R₀) :=
  image_apply_setOf_isSolvedCharge_eq_Icc hγ hm (isSolvedCharge_chargedLfp hG hm hf)
    (isSolvedCharge_gfp hG hm hf) R₀

/-- **The set of solved charges is compact** when the least fixed point is a solved charge and
the greatest fixed point is finite at every rule, at unnormalised shares, in the product topology
on `[0, ∞]^V`. -/
theorem isCompact_setOf_isSolvedCharge (hm : G.IsUnnormalizedShares m)
    (hl : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hgt : ∀ R, OrderHom.gfp (G.chargedPhiAtShares γ m) R ≠ ⊤) :
    IsCompact {y | G.IsSolvedCharge γ m y} := by
  have hset : {y | G.IsSolvedCharge γ m y} = {y | G.IsSolvedCharge γ m y ∧
      G.chargedLfp γ m ≤ y ∧ y ≤ OrderHom.gfp (G.chargedPhiAtShares γ m)} :=
    ext fun y ↦ ⟨fun hy ↦ ⟨hy, chargedLfp_le_and_le_gfp hy.fixed⟩, fun hy ↦ hy.1⟩
  rw [hset]
  exact isCompact_setOf_isSolvedCharge_mem_Icc hm hl hgt

end CountableSkeleton

end PricedGrammars
