/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.Factoring

/-!
# Factoring can change a production's charge when the charge counts references: a witness

The one-rule grammar `L → ⟨L⟩⟨L⟩ | ℓ` (no surcharge) factored at its recursive production by moving
both references to a fresh rule `M` becomes `L → ⟨M⟩ | ℓ`, `M → ⟨L⟩⟨L⟩`. Under the charge
`1 + surcharge + (number of references)` the recursive production of `L` is charged `3` before
the factoring (two references) and `2` after it (one reference, to `M`). So a charge that counts
the references need not be kept by a factoring that moves more than one reference: the hypothesis
"one reference moved, or a charge blind to the reference count" of
`Factoring.charge_factored_eq` cannot be dropped.

## Main results

* `FactoredRefCountWitness.binarySelfLoop` — the skeleton `L → ⟨L⟩⟨L⟩ | ℓ` on `Unit`.
* `FactoredRefCountWitness.refCountFamily` — the family charging `1 + surcharge + reference count`.
* `FactoredRefCountWitness.binarySelfLoop_isAdmissibleGrammar` — `L → ⟨L⟩⟨L⟩ | ℓ` is admissible at
  the family's charge.
* `FactoredRefCountWitness.refCountFamily_charge_binaryStay`,
  `FactoredRefCountWitness.refCountFamily_charge_factored` — the charges `3` and `2`.
* `FactoredRefCountWitness.refCountWitness_theory` — the witness in one piece, with the shape of the
  grammar (two productions, the recursive one referencing the rule twice, the other a leaf, no
  surcharge) and the reference-count charge stated.

## Modeling decisions

* **Skeletons as multiplicities.** Tokens are not part of a skeleton: `L` is `()`, its recursive
  production is `0 : Fin 2` (two references to `L`) and its leaf production `1 : Fin 2`; the
  fresh rule `M` is `none`.
* **The family is a charge of the data.** `refCountFamily` charges every production of every
  skeleton `1 + surcharge + reference count`, positive at every nonnegative surcharge.

## Scope

One explicit one-rule skeleton and one family; a witness, not a general statement.

## Tags

witness, stay factoring, fresh rule, reference count, data charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace FactoredRefCountWitness

open Skeleton

/-- The **binary grammar** `L → ⟨L⟩⟨L⟩ | ℓ`: one rule, production `0` referencing the rule twice,
production `1` a leaf, no surcharge. -/
def binarySelfLoop : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ e _ := if e = 0 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The recursive production `L → ⟨L⟩⟨L⟩` of the binary grammar. -/
def binaryStay : binarySelfLoop.Production () := (0 : Fin 2)

/-- The factoring of the binary grammar's recursive production that moves both references to the
fresh rule. -/
def moveBoth : binarySelfLoop.Factoring := Factoring.moveAll () binaryStay

/-- The **reference-count charge** `φ x k = 1 + x + k` of a surcharge `x` and a reference count
`k`. -/
def refCountCharge (x : ℝ) (k : ℕ) : ℝ := 1 + x + k

/-- The reference-count charge is positive at every nonnegative surcharge. -/
theorem refCountCharge_pos (x : ℝ) (k : ℕ) (hx : 0 ≤ x) : 0 < refCountCharge x k := by
  unfold refCountCharge
  positivity

/-- The **reference-count family** on rules of type `V`: every production of every skeleton is
charged the reference-count charge of its surcharge and its number of references. -/
def refCountFamily (V : Type*) [Fintype V] : CostFamily V where
  charge H R p := refCountCharge (H.cost R p) (∑ S, H.mult R p S)

/-- The charge of the reference-count family is the reference-count charge of the production's
data. -/
theorem refCountFamily_charge {V : Type*} [Fintype V] (H : Skeleton V) (R : V) (p : H.Production
    R) :
    (refCountFamily V).charge H R p = refCountCharge (H.cost R p) (∑ S, H.mult R p S) :=
  rfl

/-- The binary grammar is admissible at the reference-count family's charge, started at its one
rule. -/
theorem binarySelfLoop_isAdmissibleGrammar :
    binarySelfLoop.IsAdmissibleGrammar () ((refCountFamily Unit).charge binarySelfLoop) := by
  refine ⟨fun R => ?_, fun R => ?_, fun R _ p => ?_⟩
  · exact CountFlow.UsedReaches.refl
  · refine IsProductive.step (G := binarySelfLoop) (R := R) (1 : Fin 2) fun S h => absurd ?_ h
    change (if (1 : Fin 2) = 0 then 2 else 0) = 0
    decide
  · exact refCountCharge_pos _ _ le_rfl

/-- The binary grammar has two productions. -/
theorem binarySelfLoop_n : binarySelfLoop.n () = 2 := Fintype.card_fin 2

/-- The binary grammar carries no surcharge. -/
theorem binarySelfLoop_cost (e : binarySelfLoop.Production ()) : binarySelfLoop.cost () e = 0 := rfl

/-- The recursive production of the binary grammar references the rule twice. -/
theorem binarySelfLoop_mult_binaryStay : binarySelfLoop.mult () binaryStay () = 2 := rfl

/-- Every production of the binary grammar other than the recursive one is a leaf. -/
theorem binarySelfLoop_mult_of_ne {e : binarySelfLoop.Production ()} (h : e ≠ binaryStay) :
    binarySelfLoop.mult () e () = 0 :=
  if_neg h

/-- Both references of the binary grammar's recursive production are moved. -/
theorem sum_moved_moveBoth : ∑ S, moveBoth.moved S = 2 :=
  (Fintype.sum_unique _).trans ((Factoring.moveAll_moved () binaryStay ()).trans
    binarySelfLoop_mult_binaryStay)

/-- The recursive production of the binary grammar is charged `3` by the reference-count family:
`1 + 0 + 2`. -/
theorem refCountFamily_charge_binaryStay :
    (refCountFamily Unit).charge binarySelfLoop moveBoth.rule moveBoth.prod = 3 := by
  have h : ∑ S, binarySelfLoop.mult moveBoth.rule moveBoth.prod S = 2 :=
    (Fintype.sum_unique _).trans binarySelfLoop_mult_binaryStay
  rw [refCountFamily_charge, h, binarySelfLoop_cost, refCountCharge]
  norm_num

/-- The factored production of the binary grammar is charged `2` by the reference-count family:
`1 + 0 + 1`. -/
theorem refCountFamily_charge_factored :
    (refCountFamily (Option Unit)).charge moveBoth.graph (some moveBoth.rule)
      (moveBoth.oldProduction moveBoth.prod) = 2 := by
  have h : ∑ S, moveBoth.kept S = 0 :=
    Finset.sum_eq_zero fun S _ => Factoring.moveAll_kept () binaryStay S
  rw [refCountFamily_charge, moveBoth.graph_cost_some, moveBoth.sum_graph_mult_factored, h,
    binarySelfLoop_cost, refCountCharge]
  norm_num

/-- **The witness in one piece.** On the binary grammar `L → ⟨L⟩⟨L⟩ | ℓ` (two productions, the
recursive one referencing the rule twice, the other a leaf, no surcharge), admissible at the
reference-count family's charge, factoring the recursive production by moving its two references
changes its charge under the reference-count family `1 + surcharge + reference count` from `3` to
`2`; the reference-count charge is positive at every nonnegative surcharge. -/
theorem refCountWitness_theory :
    ∃ (G : Skeleton Unit) (f : G.Factoring) (φ : ℝ → ℕ → ℝ)
      (F : CostFamily (Option Unit)) (F₀ : CostFamily Unit),
      (∀ (x : ℝ) (k : ℕ), φ x k = 1 + x + k) ∧ (∀ (x : ℝ) (k : ℕ), 0 ≤ x → 0 < φ x k) ∧
      (∀ (H : Skeleton (Option Unit)) (R : Option Unit) (p : H.Production R),
        F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) ∧
      (∀ (H : Skeleton Unit) (R : Unit) (p : H.Production R),
        F₀.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) ∧
      G.IsAdmissibleGrammar () (F₀.charge G) ∧
      G.n () = 2 ∧ G.mult f.rule f.prod () = 2 ∧
      (∀ e : G.Production (), e ≠ f.prod → G.mult () e () = 0) ∧ (∀ e : G.Production (), G.cost () e
          = 0) ∧
      ∑ S, f.moved S = 2 ∧
      F₀.charge G f.rule f.prod = 3 ∧
      F.charge f.graph (some f.rule) (f.oldProduction f.prod) = 2 :=
  ⟨binarySelfLoop, moveBoth, refCountCharge, refCountFamily (Option Unit), refCountFamily Unit,
    fun _ _ => rfl, refCountCharge_pos, refCountFamily_charge, refCountFamily_charge,
    binarySelfLoop_isAdmissibleGrammar, binarySelfLoop_n, binarySelfLoop_mult_binaryStay,
    fun _ h => binarySelfLoop_mult_of_ne h, binarySelfLoop_cost, sum_moved_moveBoth,
    refCountFamily_charge_binaryStay, refCountFamily_charge_factored⟩

end FactoredRefCountWitness

end PricedGrammars
