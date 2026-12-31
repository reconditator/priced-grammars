/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ProductiveDepth
import PricedGrammars.ChargedOperator.Productivity

/-!
# A depth-decreasing production with productive references

At a productive rule, some production references only rules that are
productive and of strictly smaller admission depth. The generic witness lemma records only the
depth drop; this file retains productivity of the references, on an arbitrary skeleton
(productive or not).

## Main results

* `exists_witness_production_isProductive` — a productive rule has a production all of
  whose references are **productive** of strictly smaller depth (the generic
  witness lemma exposes only the depth drop).

## Modeling decisions

* Productivity is rule-level (`IsProductive`); the skeleton may have non-productive
  rules, whose depth is a junk `0` — which is why the depth drop alone does not make a
  reference productive.

## Scope

* No charge, operator, iteration, bound or convergence statement is made here; the lemma is
  structural only.

## Tags

skeleton, productive rule, depth-decreasing production, admission depth
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Skeleton

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The depth-decreasing production, with productivity retained -/

/-- **Depth-decreasing production, localized.** A productive rule has a production all of
whose references are productive *and* of strictly smaller admission depth.
The generic witness lemma records only the depth drop, which does not by
itself identify the references as productive (the depth of a non-productive
rule is a junk `0`). -/
lemma exists_witness_production_isProductive {R : V} (h : G.IsProductive R)
    :
    ∃ p : G.Production R, ∀ S, G.mult R p S ≠ 0 →
      G.IsProductive S ∧ G.depth S < G.depth R := by
  have := G.nonempty R
  obtain ⟨k, hk⟩ : ∃ k, G.depth R = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have hmem := G.mem_prodStage_depth h
      rw [h0] at hmem
      simp [prodStage] at hmem
  have hmem := G.mem_prodStage_depth h
  rw [hk] at hmem
  simp only [prodStage, Set.mem_union, Set.mem_ofPred_eq] at hmem
  rcases hmem with hmem | ⟨p, hp⟩
  · exact absurd hmem (G.not_mem_prodStage_of_lt_depth (by omega))
  · refine ⟨p, fun S hS => ⟨G.isProductive_of_mem_prodStage (hp S hS), ?_⟩⟩
    have hle := G.depth_le (hp S hS)
    omega

end Skeleton

end PricedGrammars
