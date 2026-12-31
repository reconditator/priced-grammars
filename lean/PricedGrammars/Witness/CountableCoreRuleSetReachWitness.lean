/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.InliningMeans

/-!
# A core rule set from which not every rule is reached

Finite expected size, read on a core rule set `V₀`, is the question whether the expected size is
finite at the rules of `V₀`. Where every rule is reached from `V₀` that is the question for the
grammar, and the choice of `V₀` drops out. Here is what happens otherwise: the grammar has two
rules with no path between them, `R → b` and `S → ⟨S⟩`; the expected size is one at `R` and infinite
at `S`; and a family of core rule sets that picks `{R}` or `{S}` puts any question at all.

## Main results

* `CoreRuleSetReachWitness.potential_firstEntranceKernel_ne_top_iff` — for every predicate `p` of a
  coded parameter there is a family of finite nonempty core rule sets, on one skeleton and one
  strictly positive law, on which finite expected size read on the set is `p`.
* `CoreRuleSetReachWitness.exists_not_isPi_potential_firstEntranceKernel` — so no level of the
  arithmetical hierarchy bounds the question over all such families.

## Modeling decisions

* The rules are the two truth values: `S` is `true` and `R` is `false`.

## Scope

* The families of core rule sets are arbitrary. A family given by a program is not considered.

## Tags

witness, countable skeleton, core rule set, expected size, arithmetical hierarchy
-/

@[expose] public section

noncomputable section

open ArithmeticalHierarchy
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CoreRuleSetReachWitness

/-- **Two rules apart**: `R → b`, the rule `false`, and `S → ⟨S⟩`, the rule `true`. -/
def twoRules : CountableSkeleton Bool where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R _ := bif R then Finsupp.single true 1 else 0

/-- The only law on the two rules `R → b` and `S → ⟨S⟩`. -/
def onlyLaw : twoRules.ProperLaw where
  productionLaw _ := (PMF.pure () : PMF Unit)

/-- The only law on the two rules `R → b` and `S → ⟨S⟩` is strictly positive. -/
theorem isPositiveLaw_onlyLaw : IsPositiveLaw onlyLaw := fun _ _ ↦ by
  change (0 : ℝ≥0∞) < PMF.pure () ()
  simp

theorem onlyLaw_rows (R : Bool) (p : twoRules.Production R) : onlyLaw.rows R p = 1 := by
  change PMF.pure () () = (1 : ℝ≥0∞)
  simp

/-- On the two rules `R → b` and `S → ⟨S⟩` the expected size of their only law is infinite at `S`
and finite at `R`.
-/
theorem expectedSize_ne_top_iff (R : Bool) :
    twoRules.expectedSize onlyLaw.rows R ≠ ⊤ ↔ R = false := by
  have hsum : ∀ (R : Bool) (f : twoRules.Production R → ℝ≥0∞), ∑' p, f p = f () := fun R f ↦ by
    have h : ∀ g : Unit → ℝ≥0∞, ∑' p, g p = g () := fun g ↦ by simp
    exact h f
  have h := congrFun ((twoRules.meanMatrix onlyLaw.rows).potential_eq 1)
  rcases R with _ | _
  · refine iff_of_true ?_ rfl
    have h1 := h false
    rw [Pi.add_apply, meanMatrix_smul_apply, hsum] at h1
    have h2 : twoRules.mult false () = 0 := rfl
    rw [h2] at h1
    rw [expectedSize, h1]
    simp
  · refine iff_of_false (not_not.2 ?_) (by simp)
    have h1 := h true
    rw [Pi.add_apply, meanMatrix_smul_apply, hsum] at h1
    rw [show onlyLaw.rows true () = 1 from onlyLaw_rows _ _, one_mul] at h1
    have h2 : twoRules.mult true () = Finsupp.single true 1 := rfl
    rw [h2, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton] at h1
    by_contra hne
    refine absurd h1 (ne_of_lt ?_)
    rw [Finsupp.single_eq_same, Nat.cast_one, one_mul, Pi.one_apply, add_comm]
    exact ENNReal.lt_add_right hne one_ne_zero

/-- **Any question is finite expected size read on some family of core rule sets**, on one skeleton,
the two rules `R → b` and `S → ⟨S⟩`, and one strictly positive law, their only one
(`CountableSkeleton.CoreRuleSetReachWitness.isPositiveLaw_onlyLaw`). Here the core rule sets are
finite and nonempty, and the charge is the unit charge. -/
theorem potential_firstEntranceKernel_ne_top_iff {α : Type*} (p : α → Prop) :
    ∃ V₀ : α → Set Bool, (∀ a, (V₀ a).Finite ∧ (V₀ a).Nonempty) ∧
      ∀ a, (∀ R : V₀ a, ((twoRules.meanMatrix onlyLaw.rows).firstEntranceKernel (V₀ a)).potential
        (twoRules.pieceExpectedCharge twoRules.unitCharge onlyLaw.rows (V₀ a)) R ≠ ⊤) ↔ p a := by
  classical
  refine ⟨fun a ↦ {decide (¬ p a)}, fun a ↦ ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩,
    fun a ↦ ?_⟩
  have h : ∀ R : ({decide (¬ p a)} : Set Bool),
      ((twoRules.meanMatrix onlyLaw.rows).firstEntranceKernel {decide (¬ p a)}).potential
        (twoRules.pieceExpectedCharge twoRules.unitCharge onlyLaw.rows {decide (¬ p a)}) R ≠ ⊤ ↔
          p a := fun R ↦ by
    rw [← expectedSize_eq_potential_firstEntranceKernel, expectedSize_ne_top_iff,
      Set.mem_singleton_iff.1 R.2]
    simp
  exact ⟨fun hR ↦ (h ⟨_, rfl⟩).1 (hR ⟨_, rfl⟩), fun hp R ↦ (h R).2 hp⟩

/-- **Without reaching, no level bounds the question on a core rule set**: at every `n` there is a
family of finite nonempty core rule sets over the codes of programs, on one skeleton, the two rules
`R → b` and `S → ⟨S⟩` with a computable presentation, and one strictly positive law with computable
rows, their only one, on which finite expected size read on the set is not `Π⁰ₙ`. Here the charge is
the unit charge. -/
theorem exists_not_isPi_potential_firstEntranceKernel (n : ℕ) :
    ∃ (P : ComputablePresentation fun _ : Nat.Partrec.Code ↦ twoRules)
      (V₀ : Nat.Partrec.Code → Set Bool),
      P.IsComputableRow (fun _ ↦ onlyLaw.rows) ∧ (∀ c, (V₀ c).Finite ∧ (V₀ c).Nonempty) ∧
      ¬ IsPi n fun c ↦ ∀ R : V₀ c,
        ((twoRules.meanMatrix onlyLaw.rows).firstEntranceKernel (V₀ c)).potential
          (twoRules.pieceExpectedCharge twoRules.unitCharge onlyLaw.rows (V₀ c)) R ≠ ⊤ := by
  obtain ⟨p, hp⟩ := exists_isSigmaComplete_code n
  obtain ⟨V₀, hV, h⟩ := potential_firstEntranceKernel_ne_top_iff p
  refine ⟨{ refLists := fun _ R ↦ [bif R then [true] else []]
            computable_rows := (Computable.list_cons.comp (Computable.cond Computable.snd
              (Computable.const [true]) (Computable.const [])) (Computable.const [])).to₂
            prodEquiv := fun _ _ ↦ Equiv.ofUnique Unit (Fin 1)
            mult_eq := fun _ R _ ↦ ?_ }, V₀, ?_, hV, fun hn ↦ ?_⟩
  · have h0 : ∀ i : Fin ([bif R then [true] else [] ] : List (List Bool)).length,
        ([bif R then [true] else [] ] : List (List Bool)).get i = bif R then [true] else [] :=
      fun i ↦ by
        have : i = ⟨0, by simp⟩ := Subsingleton.elim (α := Fin 1) _ _
        rw [this]; rfl
    rw [h0]
    cases R <;> simp [twoRules]
  · exact ⟨fun _ _ ↦ FracCode.ofNat 1, (Computable.const _).to₂, fun _ R q ↦
      (onlyLaw_rows R q).trans (by simp)⟩
  · exact hp.not_isPi ((hn.of_eq h).succ)

end CoreRuleSetReachWitness

end CountableSkeleton

end PricedGrammars
