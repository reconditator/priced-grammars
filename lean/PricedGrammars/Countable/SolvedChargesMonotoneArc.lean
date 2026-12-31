/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Classical.Topology.MonotoneArc
import PricedGrammars.Countable.SolvedChargesBetween

/-!
# With countably many rules a monotone arc of solved charges joins two ordered solved charges

On a countable skeleton with countably many rules, with a production of positive charge at every
rule and unnormalised shares, two solved charges `x ≤ x'` are joined by a continuous monotone path
of solved charges from `[0, 1]`: at every rule the value is continuous and nondecreasing in the
parameter. When `x ≠ x'` the path is an arc — strictly increasing and a closed embedding of
`[0, 1]` — and in every case its range is a maximal chain of the solved charges between `x` and
`x'`.

## Main results

* `CountableSkeleton.exists_lt_lt_isSolvedCharge` — with a production of positive charge at every
  rule and unnormalised shares, between two solved charges `c₁ < c₂` lies a solved charge strictly
  between them.
* `CountableSkeleton.exists_monotone_arc_isSolvedCharge` — with countably many rules, a production
  of positive charge at every rule and unnormalised shares, two solved charges `x ≤ x'`: a
  continuous monotone path `p : [0, 1] → [0, ∞]^V` of solved charges from `x` to `x'` whose range
  is a maximal chain of the solved charges between `x` and `x'`, strictly increasing and a closed
  embedding when `x ≠ x'`.

## Modeling decisions

* Vectors live in `[0, ∞]^V` with the product topology and the pointwise order; "monotone" is for
  the pointwise order, so the path is nondecreasing at every rule, and continuity in the product
  topology is continuity at every rule.
* The arc is read as Mathlib's notion: a continuous injective map of `unitInterval`, here a closed
  embedding, strictly increasing for the pointwise order. Its range is a chain of solved charges
  that no solved charge between `x` and `x'` can be added to; the path is an order isomorphism and
  a homeomorphism from `[0, 1]` onto that chain.
* The route is general topology (`IsCompact.exists_monotone_arc`) fed by three facts on the
  skeleton: the solved charges between `x` and `x'` form a compact set
  (`isCompact_setOf_isSolvedCharge_mem_Icc`), between two of them lies a third
  (`exists_lt_lt_isSolvedCharge`, from the interval of values at a rule,
  `exists_isSolvedCharge_apply_eq`), and a continuous functional strictly increasing below `x'`
  exists on `[0, ∞]^V` for countable `V` (`ENNReal.exists_continuous_strictMonoOn_Iic`).
* Countably many rules enter as `[Countable V]`; on a skeleton whose rules are all reachable from a
  start rule it holds by `CountableSkeleton.countable_of_forall_reach`.

## Scope

* The arc is not computed here: it comes from a maximal chain chosen by Zorn's lemma. Its image is
  the only one exactly when the solved charges between the two ends form a chain
  (`CountableSkeleton.forall_range_arc_eq_iff_isChain`).
* Uncountably many rules are not treated here: the functional used to parametrise the chain is
  built from an enumeration of the rules.
* The hypotheses are those of the interval of values at a rule (a production of positive charge
  at every rule, unnormalised shares); weaker forms are not treated here.

## Tags

countable skeleton, solved charge, monotone arc, maximal chain, compactness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Set Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **No order gap between two solved charges.** With a production of positive charge at every
rule and unnormalised shares, between two solved charges `c₁ < c₂` (pointwise order) lies a solved
charge `c` with `c₁ < c < c₂`. -/
theorem exists_lt_lt_isSolvedCharge (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {c₁ c₂ : V → ℝ≥0∞} (hc₁ : G.IsSolvedCharge γ m c₁)
    (hc₂ : G.IsSolvedCharge γ m c₂) (h : c₁ < c₂) :
    ∃ c, G.IsSolvedCharge γ m c ∧ c₁ < c ∧ c < c₂ := by
  obtain ⟨hle, R, hR⟩ := Pi.lt_def.mp h
  obtain ⟨t, ht₁, ht₂⟩ := exists_between hR
  obtain ⟨c, hc, h₁c, hc₂, hcR⟩ :=
    exists_isSolvedCharge_apply_eq hγ hm hc₁ hc₂ hle R ⟨ht₁.le, ht₂.le⟩
  refine ⟨c, hc, lt_of_le_of_ne h₁c fun he ↦ ?_, lt_of_le_of_ne hc₂ fun he ↦ ?_⟩
  · rw [← he] at hcR
    exact ht₁.ne hcR
  · rw [he] at hcR
    exact ht₂.ne hcR.symm

/-- **Two ordered solved charges are joined by a monotone arc of solved charges.** On a skeleton
with countably many rules, with a production of positive charge at every rule and unnormalised
shares, let `x ≤ x'` be solved charges. There is a continuous monotone path `p` from `[0, 1]` to
`[0, ∞]^V` (product topology, pointwise order) with `p 0 = x`, `p 1 = x'`, every `p t` a solved
charge, and range a maximal chain of the solved charges between `x` and `x'`; when `x ≠ x'` it is
strictly increasing and a closed embedding. -/
theorem exists_monotone_arc_isSolvedCharge [Countable V]
    (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q) (hm : G.IsUnnormalizedShares m)
    {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x')
    (hxx : x ≤ x') :
    ∃ p : unitInterval → (V → ℝ≥0∞), Continuous p ∧ Monotone p ∧ p 0 = x ∧ p 1 = x' ∧
      (∀ t, G.IsSolvedCharge γ m (p t)) ∧
      (∀ C ⊆ {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'}, IsChain (· ≤ ·) C →
        range p ⊆ C → C ⊆ range p) ∧
      (x ≠ x' → StrictMono p ∧ IsClosedEmbedding p) := by
  set K := {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'} with hKdef
  have hK : IsCompact K := isCompact_setOf_isSolvedCharge_mem_Icc hm hx hx'.ne_top
  obtain ⟨f, hf, hfm⟩ := ENNReal.exists_continuous_strictMonoOn_Iic hx'.ne_top
  have hfK : StrictMonoOn f K := hfm.mono fun y hy ↦ hy.2.2
  have hd : ∀ c₁ ∈ K, ∀ c₂ ∈ K, c₁ < c₂ → ∃ c ∈ K, c₁ < c ∧ c < c₂ := by
    intro c₁ hc₁ c₂ hc₂ h
    obtain ⟨c, hc, h₁, h₂⟩ := exists_lt_lt_isSolvedCharge hγ hm hc₁.1 hc₂.1 h
    exact ⟨c, ⟨hc, hc₁.2.1.trans h₁.le, h₂.le.trans hc₂.2.2⟩, h₁, h₂⟩
  obtain ⟨p, hpc, hpm, hp0, hp1, hpK, hpmax, hpinj⟩ :=
    hK.exists_monotone_arc hf hfK hd ⟨hx, le_rfl, hxx⟩ ⟨hx', hxx, le_rfl⟩ hxx
  refine ⟨p, hpc, hpm, hp0, hp1, fun t ↦ (hpK t).1, fun C hC hCc hpC ↦ ?_, hpinj⟩
  exact hpmax C (fun y hy ↦ ⟨hC hy, (hC hy).2.1, (hC hy).2.2⟩) hCc hpC

end CountableSkeleton

end PricedGrammars
