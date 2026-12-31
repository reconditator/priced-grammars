/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Merge
public import PricedGrammars.Countable.SigmaStart

/-!
# Merges under a fresh start

A merge needs its start alone over the start's image. A skeleton without a distinguished start —
a walk on `ℤ`, a chain on `ℕ` read from every level — is given one by a fresh start
(`CountableSkeleton.addStart`). A surjective rule map with bijective production maps sending
the references of every production to their images is then a bisimulation merge of the fresh-start
skeleton onto the fresh start over the image skeleton, aimed at the images of the targets. The fresh
start changes no stage of productive rules: the old rules lie in the same stages as in `G`.

## Main definitions

* `CountableSkeleton.addStartMap` — the production maps of the merge under fresh starts.

## Main results

* `CountableSkeleton.isBisimulationMerge_addStart` — a surjective rule map with bijective
  production maps keeping references up to the rule map merges the fresh-start skeletons.
* `CountableSkeleton.mem_prodStage_addStart_some` — an old rule lies in the same stages under a
  fresh start.

## Modeling decisions

* The fresh start is the one of `PricedGrammars/Countable/SigmaStart.lean`, with its rules
  `Option V`.

## Scope

Only the merge and the stages are stated; pricing under a fresh start is in
`PricedGrammars/Countable/SigmaStart.lean`.

## Tags

merge, fresh start, bisimulation, productive stages
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

universe u v w

variable {V : Type u} {W : Type v} {G : CountableSkeleton.{u, w} V}
  {G' : CountableSkeleton.{v, w} W}
  {ι : Type w} [Countable ι] [Nonempty ι] {π : V → W}

/-- **The production maps under fresh starts**: the identity on the fresh productions, `f` on
the old ones. -/
def addStartMap (target : ι → V) (f : ∀ R, G.Production R → G'.Production (π R)) :
    ∀ x, (G.addStart target).Production x → (G'.addStart (π ∘ target)).Production (Option.map π x)
  | none, i => i
  | some R, p => f R p

/-- **A merge under fresh starts.** A surjective rule map `π` with bijective production maps `f`
sending the references of every production to their images under `π` is a bisimulation merge of the
fresh start over `G`, aimed at `target`, onto the fresh start over `G'`, aimed at `π ∘ target`. -/
theorem isBisimulationMerge_addStart (target : ι → V)
    {f : ∀ R, G.Production R → G'.Production (π R)} (hπ : Function.Surjective π)
    (hf : ∀ R, Function.Bijective (f R))
    (hb : ∀ R p, G'.mult (π R) (f R p) = (G.mult R p).mapDomain π) :
    (G.addStart target).IsBisimulationMerge (G'.addStart (π ∘ target)) none (Option.map π)
      (addStartMap target f) where
  surjective
    | none => ⟨none, rfl⟩
    | some a => by
      obtain ⟨R, rfl⟩ := hπ a
      exact ⟨some R, rfl⟩
  start_fiber
    | none, _ => rfl
    | some _, h => (Option.some_ne_none _ h).elim
  bijective
    | none => Function.bijective_id
    | some R => hf R
  mult_eq
    | none, i => by
      change Finsupp.single (some (π (target i))) 1 =
        (Finsupp.single (some (target i)) 1).mapDomain (Option.map π)
      rw [Finsupp.mapDomain_single]
      rfl
    | some R, p => by
      change (G'.mult (π R) (f R p)).embDomain Function.Embedding.some =
        ((G.mult R p).embDomain Function.Embedding.some).mapDomain (Option.map π)
      rw [hb, Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
        ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl

/-- **An old rule lies in the same stages under a fresh start.** -/
theorem mem_prodStage_addStart_some (target : ι → V) (k : ℕ) (R : V) :
    some R ∈ (G.addStart target).prodStage k ↔ R ∈ G.prodStage k := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    rw [mem_prodStage_succ, mem_prodStage_succ]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, fun S hS => (ih S).1 (hp (some S) (by rwa [addStart_mult_some_some]))⟩
    · rintro ⟨p, hp⟩
      refine ⟨p, fun x hx => ?_⟩
      cases x with
      | none => exact absurd (addStart_mult_some_none target R p) hx
      | some S => exact (ih S).2 (hp S (by rwa [addStart_mult_some_some] at hx))

end CountableSkeleton

end PricedGrammars
