/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoarsestMerge

/-!
# Splitting for finitely many rounds does not reach the coarsest merge

`desc 0` is terminal, `desc (n+1) → ⟨desc n⟩` and `loop → ⟨loop⟩`. The rule `left` references every
`desc k`, the rule `right` references every `desc k` and `loop`. Every round of the splitting keeps
`left` and `right` together, since after `n` rounds `loop` looks like every `desc k` with `k ≥ n`.
The coarsest merge separates them. So with infinitely many productions at a rule the coarsest merge
need not be the intersection of all rounds.

## Main results

* `CountableSkeleton.SplittingRoundsWitness.iInf_splitRound_ne_coarsestMerge` — the two rules are
  together in every round and apart in the coarsest merge.

## Modeling decisions

* The rules are an inductive type; `left` and `right` have the natural numbers for productions, the
  others one production. The start `top` references `left` and `right`. The datum is the unit
  charge.

## Scope

* With finitely many productions at every rule the rounds do reach it:
  `CountableSkeleton.iInf_splitRound_eq_coarsestMerge`.
* That one more round after all the finite ones separates the two rules here is not stated.

## Tags

witness, coarsest merge, partition refinement, splitting round
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SplittingRoundsWitness

/-- **The rules**: the start, the two fans, the descents and the loop. -/
inductive Rule : Type
  | top
  | left
  | right
  | desc (n : ℕ)
  | loop
  deriving DecidableEq

open Rule

/-- **The productions**: the natural numbers at the two fans, one production at every other rule. -/
@[reducible] def Prods : Rule → Type
  | left => ℕ
  | right => ℕ
  | _ => Unit

/-- **The references**: the start to both fans, `left` to every descent, `right` to the loop
(production `0`) and to every descent, `desc (n+1)` to `desc n`, the loop to itself. -/
def refs : ∀ R : Rule, Prods R → Rule →₀ ℕ
  | top, _ => Finsupp.single left 1 + Finsupp.single right 1
  | left, k => Finsupp.single (desc k) 1
  | right, k => match (k : ℕ) with
    | 0 => Finsupp.single loop 1
    | k + 1 => Finsupp.single (desc k) 1
  | desc 0, _ => 0
  | desc (n + 1), _ => Finsupp.single (desc n) 1
  | loop, _ => Finsupp.single loop 1

/-- The rules of the two fans are countable. -/
instance : Countable Rule := by
  have : Function.Injective fun R : Rule => match R with
      | top => (0, 0)
      | left => (1, 0)
      | right => (2, 0)
      | desc n => (3, n)
      | loop => ((4, 0) : ℕ × ℕ) := by
    intro a b h; cases a <;> cases b <;> simp_all
  exact this.countable

/-- **The skeleton of the two fans**: `top → ⟨left⟩⟨right⟩`, `left → ⟨desc k⟩` for every `k`,
`right → ⟨loop⟩` or `⟨desc k⟩` for every `k`, `desc 0` terminal, `desc (n+1) → ⟨desc n⟩` and
`loop → ⟨loop⟩`. -/
abbrev twoFans : CountableSkeleton Rule where
  Production := Prods
  countable R := by cases R <;> exact inferInstance
  nonempty R := by cases R <;> exact inferInstance
  mult := refs

/-- **The unit charge of the two fans**, as the datum of the merges. -/
abbrev unitDatum : ∀ R, twoFans.Production R → ℝ≥0 := twoFans.unitCharge

/-- **The bijection of round `n`** from the productions of `left` to those of `right`: `k < n` goes
to the reference to `desc k`, `n` to the loop, and `k > n` to the reference to `desc (k−1)`. -/
def shiftEquiv (n : ℕ) : ℕ ≃ ℕ where
  toFun k := if k < n then k + 1 else if k = n then 0 else k
  invFun k := if k = 0 then n else if k ≤ n then k - 1 else k
  left_inv k := by
    dsimp only
    rcases lt_trichotomy k n with h | rfl | h
    · rw [if_pos h, if_neg (Nat.succ_ne_zero k), if_pos (by omega)]; omega
    · simp
    · rw [if_neg (show ¬ k < n by omega), if_neg (show ¬ k = n by omega),
        if_neg (show ¬ k = 0 by omega), if_neg (show ¬ k ≤ n by omega)]
  right_inv k := by
    dsimp only
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [if_neg hk.ne']
      by_cases h : k ≤ n
      · rw [if_pos h, if_pos (by omega)]; omega
      · rw [if_neg h, if_neg (by omega), if_neg (by omega)]

/-- One more round of the splitting. Here the grammar is the two fans, the datum the unit charge,
and the splitting starts at `top`. -/
theorem splitRound_succ (n : ℕ) : twoFans.splitRound unitDatum top (n + 1) =
    twoFans.twinSplitHom unitDatum top (twoFans.splitRound unitDatum top n) :=
  Function.iterate_succ_apply' _ _ _

/-- Related rules give one reference the same class count. -/
theorem mapDomain_single_eq {E : Setoid Rule} {a b : Rule} (h : E a b) :
    (Finsupp.single a 1 : Rule →₀ ℕ).mapDomain (Quotient.mk E) =
      (Finsupp.single b 1 : Rule →₀ ℕ).mapDomain (Quotient.mk E) := by
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Quotient.sound h]

/-- One reference with the same class count comes from related rules. -/
theorem rel_of_mapDomain_single {E : Setoid Rule} {a b : Rule}
    (h : (Finsupp.single a 1 : Rule →₀ ℕ).mapDomain (Quotient.mk E) =
      (Finsupp.single b 1 : Rule →₀ ℕ).mapDomain (Quotient.mk E)) : E a b := by
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single] at h
  exact Quotient.exact ((Finsupp.single_left_inj one_ne_zero).1 h)

/-- **After `n` rounds the loop is still with every descent from a level at least `n`.** Here the
grammar is the two fans, the datum the unit charge, and the splitting starts at `top`. -/
theorem splitRound_desc_loop (n : ℕ) :
    ∀ j, n ≤ j → twoFans.splitRound unitDatum top n (desc j) loop := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih =>
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    rw [splitRound_succ, twinSplitHom_apply_iff]
    exact ⟨by simp, Equiv.refl Unit, fun _ => ⟨rfl, (mapDomain_single_eq (ih j (by omega))).symm⟩⟩

/-- The bijection of round `n` of the two fans keeps the class counts of that round. Here the datum
is the unit charge, and the splitting starts at `top`. -/
theorem mapDomain_shiftEquiv (n k : ℕ) :
    (refs right (shiftEquiv n k)).mapDomain (Quotient.mk (twoFans.splitRound unitDatum top n)) =
      (Finsupp.single (desc k) 1 : Rule →₀ ℕ).mapDomain (Quotient.mk _) := by
  set E := twoFans.splitRound unitDatum top n
  rcases lt_trichotomy k n with h | h | h
  · have h1 : shiftEquiv n k = k + 1 := if_pos h
    rw [h1]; rfl
  · have h1 : shiftEquiv n k = 0 := (if_neg (not_lt.2 h.ge)).trans (if_pos h)
    rw [h1]
    exact mapDomain_single_eq (E.symm' (splitRound_desc_loop n k h.ge))
  · have h1 : shiftEquiv n k = k := (if_neg (by omega)).trans (if_neg (by omega))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    rw [h1]
    exact mapDomain_single_eq (E.trans' (splitRound_desc_loop n m (by omega))
      (E.symm' (splitRound_desc_loop n (m + 1) (by omega))))

/-- **The two fans are together after every round.** Here the grammar is the two fans, the datum the
unit charge, and the splitting starts at `top`. -/
theorem splitRound_left_right (n : ℕ) : twoFans.splitRound unitDatum top n left right := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [splitRound_succ, twinSplitHom_apply_iff]
    exact ⟨by simp, shiftEquiv n, fun k => ⟨rfl, mapDomain_shiftEquiv n k⟩⟩

/-- **An equivalence that the splitting does not refine separates the loop from every descent.**
Here the grammar is the two fans, the datum the unit charge, and the splitting starts at `top`. -/
theorem not_rel_desc_loop {E : Setoid Rule}
    (hE : E ≤ twoFans.twinSplitHom unitDatum top E) (n : ℕ) :
    ¬ E (desc n) loop := by
  induction n with
  | zero =>
    intro h
    obtain ⟨-, e, he⟩ := (twinSplitHom_apply_iff top E).1 (hE h)
    have h1 := (he ()).2
    change (Finsupp.single loop 1).mapDomain (Quotient.mk E) = (0 : Rule →₀ ℕ).mapDomain _ at h1
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_zero, Finsupp.single_eq_zero] at h1
    exact one_ne_zero h1
  | succ n ih =>
    intro h
    obtain ⟨-, e, he⟩ := (twinSplitHom_apply_iff top E).1 (hE h)
    exact ih (E.symm' (rel_of_mapDomain_single (he ()).2))

/-- **Finitely many rounds at a time never separate the two fans, and the coarsest merge does**; so
the intersection of all rounds is not the coarsest merge. Here the grammar is the two fans, the
datum the unit charge, and the splitting starts at `top`. -/
theorem iInf_splitRound_ne_coarsestMerge :
    (∀ n, twoFans.splitRound unitDatum top n left right) ∧
      ¬ twoFans.coarsestMerge unitDatum top left right ∧
      ⨅ n, twoFans.splitRound unitDatum top n ≠ twoFans.coarsestMerge unitDatum top := by
  have h2 : ¬ twoFans.coarsestMerge unitDatum top left right := fun h => by
    obtain ⟨e, he⟩ := twins_of_coarsestMerge h
    obtain ⟨k, hk⟩ := e.surjective (0 : ℕ)
    have h1 := (he k).2
    rw [hk] at h1
    exact not_rel_desc_loop (coarsestMerge_le_twinSplitHom top) k
      ((twoFans.coarsestMerge unitDatum top).symm' (rel_of_mapDomain_single h1))
  refine ⟨splitRound_left_right, h2, fun h => h2 ?_⟩
  rw [← h]
  exact (Setoid.sInf_iff).2 (Set.forall_mem_range.2 splitRound_left_right)

end SplittingRoundsWitness

end CountableSkeleton

end PricedGrammars
