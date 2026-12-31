/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.DepthUnrolled

/-!
# The components of the depth-indexed unrolling

The unrolling of a skeleton by the depth has a copy of every rule at every depth, and every
reference goes one level down. So no rule is on a cycle there, and a cycle of the skeleton becomes
an infinite descending chain of components.

## Main results

* `CountableSkeleton.depthUnrolled_component_eq_singleton_and_strictAnti` — every component is one
  rule, and a cycle gives a strictly descending chain.

## Modeling decisions

* The unrolling is `CountableSkeleton.depthUnrolled`, on pairs of a rule and a depth; components are
  ordered by reach.

## Scope

* On a skeleton with no cycle no descending chain is claimed.

## Tags

depth, unrolling, component, descending chain
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- Along references of the unrolling the depth strictly grows. -/
theorem snd_lt_of_transGen_depthUnrolled {x y : V × ℕ}
    (h : Relation.TransGen G.depthUnrolled.Refs x y) : x.2 < y.2 := by
  have h1 : ∀ a b, G.depthUnrolled.Refs a b → a.2 < b.2 := by
    rintro ⟨R, n⟩ ⟨S, m⟩ ⟨p, hp⟩
    by_contra hlt
    exact hp (depthUnrolled_mult_of_ne R n p S (by simp only at hlt; omega))
  induction h with
  | single h => exact h1 _ _ h
  | tail _ h ih => exact ih.trans (h1 _ _ h)

/-- A path of references from `R` to `S` lifts, from every depth, to a path of the unrolling that
ends at a greater depth. -/
theorem exists_transGen_depthUnrolled {R S : V} (h : Relation.TransGen G.Refs R S) (n : ℕ) :
    ∃ m, n < m ∧ Relation.TransGen G.depthUnrolled.Refs (R, n) (S, m) := by
  have h1 : ∀ {T U : V} (k : ℕ), G.Refs T U → G.depthUnrolled.Refs (T, k) (U, k + 1) :=
    fun k ⟨p, hp⟩ => ⟨p, by rw [depthUnrolled_mult_succ]; exact hp⟩
  induction h with
  | single h => exact ⟨n + 1, n.lt_succ_self, .single (h1 n h)⟩
  | tail _ h ih =>
    obtain ⟨m, hm, hr⟩ := ih
    exact ⟨m + 1, hm.trans m.lt_succ_self, hr.tail (h1 m h)⟩

/-- **The components of the unrolling**: every component is one rule; and where the skeleton has a
rule on a cycle, the unrolling has an infinite strictly descending chain of components. -/
theorem depthUnrolled_component_eq_singleton_and_strictAnti :
    (∀ x, G.depthUnrolled.component x = {x}) ∧
      ((∃ R, Relation.TransGen G.Refs R R) →
        ∃ f : ℕ → V × ℕ, StrictAnti fun n => G.depthUnrolled.toComponent (f n)) := by
  constructor
  · intro x
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨self_mem_component x, fun y hy => ?_⟩
    by_contra hne
    have h1 := snd_lt_of_transGen_depthUnrolled
      ((Relation.reflTransGen_iff_eq_or_transGen.mp hy.1).resolve_left hne)
    have h2 := snd_lt_of_transGen_depthUnrolled
      ((Relation.reflTransGen_iff_eq_or_transGen.mp hy.2).resolve_left (Ne.symm hne))
    omega
  · rintro ⟨R, hR⟩
    choose g hg hgr using exists_transGen_depthUnrolled (G := G) hR
    refine ⟨fun n => (R, g^[n] 0), strictAnti_nat_of_succ_lt fun n => ?_⟩
    change G.depthUnrolled.toComponent (R, g^[n + 1] 0) < G.depthUnrolled.toComponent (R, g^[n] 0)
    rw [Function.iterate_succ_apply']
    refine lt_of_le_of_ne (toComponent_le_toComponent_iff.mpr (hgr _).to_reflTransGen) fun h => ?_
    have h' := toComponent_eq_toComponent_iff.mp h
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h'.1 with h2 | h2
    · have := hg (g^[n] 0)
      have h3 := congrArg Prod.snd h2
      simp only at h3
      omega
    · have := snd_lt_of_transGen_depthUnrolled h2
      have h3 := hg (g^[n] 0)
      change g (g^[n] 0) < g^[n] 0 at this
      omega

end CountableSkeleton

end PricedGrammars
