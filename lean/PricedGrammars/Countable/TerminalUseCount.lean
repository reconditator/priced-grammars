/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.Corpus

/-!
# A terminal production is used at most once on a linear skeleton

On a skeleton with at most one reference per production a derivation is a single path, and a
production with no reference ends it. So every derivation uses a given terminal production at most
once.

## Main results

* `CountableSkeleton.useCount_le_one_of_isTerminal` — the bound on the number of uses.

## Modeling decisions

* Uses are counted by `CountableSkeleton.Derivation.useCount`, a number in `[0, ∞]`.

## Scope

* Nothing is claimed about the uses of a production with a reference, nor of a terminal one when
  some production has two references.

## Tags

derivation, use count, linear skeleton, terminal production
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A terminal production is used at most once** in every derivation of a skeleton with at most
one reference per production. -/
theorem useCount_le_one_of_isTerminal (hlin : G.RefsBoundedBy 1) {R : V} {p : G.Production R}
    (hp : G.IsTerminal p) {s : V} (τ : G.Derivation s) : τ.useCount p ≤ 1 := by
  classical
  rw [Derivation.useCount_eq_nodeSum]
  induction τ with
  | @node T q ch ih =>
    rw [Derivation.nodeSum_node_eq_sum_ref]
    split_ifs with h
    · have hp0 : G.mult T q = 0 := by
        have hx : ∀ x : Σ R, G.Production R, x = ⟨R, p⟩ → G.mult x.1 x.2 = 0 := by
          rintro _ rfl; exact hp
        exact hx ⟨T, q⟩ h
      have hE : IsEmpty (Σ S : (G.mult T q).support, Fin (G.mult T q S)) :=
        ⟨fun x => absurd x.2.2 (by simp [hp0])⟩
      rw [Fintype.sum_empty, add_zero]
    · rw [zero_add]
      have hcard : Fintype.card (Σ S : (G.mult T q).support, Fin (G.mult T q S)) ≤ 1 := by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        rw [Finset.sum_coe_sort (G.mult T q).support fun S => G.mult T q S]
        exact hlin T q
      have hS : Subsingleton (Σ S : (G.mult T q).support, Fin (G.mult T q S)) :=
        Fintype.card_le_one_iff_subsingleton.1 hcard
      rcases isEmpty_or_nonempty (Σ S : (G.mult T q).support, Fin (G.mult T q S)) with hE | ⟨⟨x⟩⟩
      · rw [Fintype.sum_empty]; exact zero_le
      · rw [Fintype.sum_eq_single x fun y hy => absurd (Subsingleton.elim _ _) hy]
        exact ih x.1 x.2

end CountableSkeleton

end PricedGrammars
