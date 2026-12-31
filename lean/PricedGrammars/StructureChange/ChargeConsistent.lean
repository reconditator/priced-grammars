/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarCoarsening

/-!
# Charges that descend along a coarsening

A coarsening sends every fine production to a coarse production, and a merge may send
several fine productions — possibly of several fine rules lying over one coarse rule —
to the same coarse production. A charge on the productions of the fine grammar can be
read on the coarse grammar only when it does not separate productions the coarsening
identifies. This file names that condition and proves that it is exactly the condition
under which the fine charge is the pullback of a coarse one.

## Main definitions

* `GrammarCoarsening.Coarsening.ChargeConsistent` — productions with the same image
  (as elements of the coarse production type, so across fine rules) carry the same
  charge.
* `GrammarCoarsening.Coarsening.descendCharge` — the coarse charge read off a fine one
  through a chosen preimage, and `0` off the image.

## Main results

* `GrammarCoarsening.Coarsening.chargeConsistent_iff_exists` — **a charge is consistent
  exactly when it is the pullback of a charge of the coarse grammar**; the witness is
  `descendCharge` (`descendCharge_apply`).
* `GrammarCoarsening.Coarsening.chargeConsistent_pullback` — the pullback of any charge of
  the coarse grammar is consistent.

## Modeling decisions

* **A charge is any real function on productions.** No sign, positivity or bound is assumed;
  the step charge `Skeleton.stepCharge` is one instance.
* **Direction.** A `GrammarCoarsening.Coarsening G' G` maps the fine grammar `G'` into the
  coarse grammar `G` (no surjectivity is assumed); charges descend from `G'` to `G`, and
  pullbacks go the other way.

## Implementation notes

* The images are compared in the sigma type `Prods G` of all coarse productions, so the
  condition also constrains productions of different fine rules with the same coarse
  rule. Comparing only within a fine rule would be too weak for the descent: two fine
  rules merged into one block could then carry different charges on productions with a
  common image.
* No surjectivity is needed for the characterisation: off the image of the production
  map, the descended charge is set to `0`, and no statement reads it there.

## Scope

This file only names the consistency condition for a general coarsening and characterises
it. It states no consistency predicate for a quotient grammar, does not equip a quotient
grammar with a charge, and proves nothing about the charged operator of a coarse grammar.

## Tags

coarsening, merge, charge, descent, quotient grammar
-/

@[expose] public section

namespace PricedGrammars

namespace GrammarCoarsening

open PricedGrammars PricedGrammars.Skeleton

variable {V V' : Type*} [Fintype V] [Fintype V']
variable {G : Skeleton V} {G' : Skeleton V'}

namespace Coarsening

/-- A charge `γ'` on the productions of the fine grammar is **consistent** with a
coarsening when any two fine productions — of the same or of different fine rules —
with the same image production carry the same charge. -/
def ChargeConsistent (c : Coarsening G' G) (γ' : ∀ R', G'.Production R' → ℝ) : Prop :=
  ∀ (R' S' : V') (p' : G'.Production R') (q' : G'.Production S'),
    c.imgProd ⟨R', p'⟩ = c.imgProd ⟨S', q'⟩ → γ' R' p' = γ' S' q'

open scoped Classical in
/-- The **descended charge**: at a coarse production in the image of the coarsening,
the fine charge of a chosen preimage; `0` elsewhere. It is the coarse charge whose
pullback is `γ'` whenever `γ'` is consistent (`descendCharge_apply`). -/
noncomputable def descendCharge (c : Coarsening G' G) (γ' : ∀ R', G'.Production R' → ℝ)
    (R : V) (p : G.Production R) : ℝ :=
  if h : ∃ e' : Prods G', c.imgProd e' = ⟨R, p⟩ then γ' h.choose.1 h.choose.2 else 0

/-- **A consistent charge is the pullback of its descended charge.** -/
theorem descendCharge_apply (c : Coarsening G' G) {γ' : ∀ R', G'.Production R' → ℝ}
    (hγ : c.ChargeConsistent γ') (R' : V') (p' : G'.Production R') :
    c.descendCharge γ' (c.vmap R') (c.emap R' p') = γ' R' p' := by
  have h : ∃ e' : Prods G', c.imgProd e' = ⟨c.vmap R', c.emap R' p'⟩ := ⟨⟨R', p'⟩, rfl⟩
  rw [descendCharge, dif_pos h]
  exact hγ _ _ _ _ h.choose_spec

/-- **A charge is consistent with a coarsening exactly when it is the pullback of a
charge of the coarse grammar.** -/
theorem chargeConsistent_iff_exists (c : Coarsening G' G) (γ' : ∀ R', G'.Production R' → ℝ) :
    c.ChargeConsistent γ' ↔
      ∃ γ : ∀ R, G.Production R → ℝ, ∀ (R' : V') (p' : G'.Production R'),
        γ' R' p' = γ (c.vmap R') (c.emap R' p') := by
  constructor
  · intro hγ
    exact ⟨c.descendCharge γ', fun R' p' => (c.descendCharge_apply hγ R' p').symm⟩
  · rintro ⟨γ, hγ⟩ R' S' p' q' h
    rw [hγ, hγ]
    exact congrArg (fun e : Prods G => γ e.1 e.2) h

/-- The pullback of any charge of the coarse grammar is consistent. -/
theorem chargeConsistent_pullback (c : Coarsening G' G) (γ : ∀ R, G.Production R → ℝ) :
    c.ChargeConsistent fun R' p' => γ (c.vmap R') (c.emap R' p') :=
  (c.chargeConsistent_iff_exists _).mpr ⟨γ, fun _ _ => rfl⟩

end Coarsening

end GrammarCoarsening

end PricedGrammars
