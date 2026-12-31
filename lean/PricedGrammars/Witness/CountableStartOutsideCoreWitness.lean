/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.InfiniteLines
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Countable.CoreRuleSetEvents

/-!
# Proper inlined rows do not make every line from a start outside the core rule set visit it

The grammar `s → ⟨s⟩⟨s⟩ | ⟨v⟩`, `v → ε` (rules `false = s`, `true = v`), with the law choosing
`⟨s⟩⟨s⟩` with probability `3/4` and `⟨v⟩` with `1/4`, read at the core rule set `V₀ = {v}`. The
only block at `v` is the one-node block `ε`, so the rows of the grammar inlined onto `{v}` are
proper. From the start `s` the piece cut at `{v}` is a branching process of mean `3/2` that
finishes with probability at most `1/3` (`1/3` is a fixed point of `q ↦ 1/4 + 3/4 q²`), so with
probability at least `2/3` some infinite line of the derivation tree from `s` never meets `v`:
"the rows of the inlined grammar are proper iff every infinite line visits `V₀` infinitely often
almost surely" fails read from a start outside `V₀`. What holds is
`CountableSkeleton.forall_rowMass_eq_one_iff_ae_isInfiniteLine` (every infinite line that meets
`V₀` meets it again) and, from the rules of `V₀`, the sentence as worded
(`CountableSkeleton.forall_rowMass_eq_one_iff_ae_infinite_of_mem`).

## Main definitions

* `Production`, `grammar`, `law` — the grammar and the law (names in this module's witness
  namespace).

## Main results

* `isPositiveLaw_law`, `productive_grammar` — the law is strictly positive and the grammar
  productive.
* `rowMass_core` — the row mass at `v` is one: the rows of the grammar inlined onto `{v}` are
  proper.
* `two_thirds_le_productionArrayLaw` — from `s`, with probability at least `2/3` some infinite
  line never meets `v`.
* `not_ae_infinite_visits` — so it is not almost surely true that every infinite line from `s`
  visits `v` infinitely often.
* `ae_meets_again` — while almost surely every infinite line from `s` that meets `v` meets it again
  (here vacuous after a visit: `v` is terminal).

## Modeling decisions

* **Rules `Bool`**, `false` the start `s` and `true` the rule `v`; the productions of `s` are
  `Bool` (`true` the production `⟨s⟩⟨s⟩`, `false` the production `⟨v⟩`), that of `v` is `Unit`.
* **The law** is written with `NNReal` probabilities coerced, so that the arithmetic is
  decided in `ℝ`.

## Scope

This module is a witness: one hand-built grammar; nothing here is a result about every admissible
grammar. The bound `2/3` is not shown to be attained.

## Tags

witness, countable skeleton, core rule set, infinite line, unfinished mass, Kőnig's lemma
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal NNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

namespace StartOutsideCoreWitness

/-- The productions: two at the start `s = false`, one at `v = true`. -/
def Production : Bool → Type
  | false => Bool
  | true => Unit

/-- The productions of a rule are finitely many. -/
instance instFintypeProduction : ∀ b, Fintype (Production b)
  | false => inferInstanceAs (Fintype Bool)
  | true => inferInstanceAs (Fintype Unit)

/-- **The grammar** `s → ⟨s⟩⟨s⟩ | ⟨v⟩`, `v → ε`. -/
abbrev grammar : CountableSkeleton Bool where
  Production := Production
  countable := fun
    | false => (inferInstance : Countable Bool)
    | true => (inferInstance : Countable Unit)
  nonempty := fun
    | false => ⟨(true : Bool)⟩
    | true => ⟨()⟩
  mult := fun R p => match R, p with
    | false, true => Finsupp.single false 2
    | false, false => Finsupp.single true 1
    | true, _ => 0

/-- The production `⟨s⟩⟨s⟩` of `s`. -/
def split : grammar.Production false := (true : Bool)

/-- The production `⟨v⟩` of `s`. -/
def toV : grammar.Production false := (false : Bool)

/-- The production `ε` of `v`. -/
def stop : grammar.Production true := ()

theorem sum_production_false (f : grammar.Production false → ℝ≥0∞) :
    ∑ p, f p = f split + f toV :=
  Fintype.sum_bool (α := ℝ≥0∞) f

theorem sum_production_true (f : grammar.Production true → ℝ≥0∞) : ∑ p, f p = f stop :=
  Fintype.sum_unique (ι := Unit) f

theorem sum_rows_start : ((3 / 4 : ℝ≥0) : ℝ≥0∞) + ((1 / 4 : ℝ≥0) : ℝ≥0∞) = 1 := by
  rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]
  exact NNReal.eq (by push_cast; norm_num)

/-- The row of the start: `true` (`⟨s⟩⟨s⟩`) with probability `3/4`, `false` (`⟨v⟩`) with `1/4`. -/
def startRow : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else ((1 / 4 : ℝ≥0) : ℝ≥0∞))
    (by
      rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true]
      exact sum_rows_start)

/-- **The law**: `⟨s⟩⟨s⟩` with probability `3/4`, `⟨v⟩` with `1/4`; `ε` at `v`. -/
def law : grammar.ProperLaw :=
  ⟨fun
    | false => startRow
    | true => PMF.pure ()⟩

theorem law_split : law.rows false split = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [ProperLaw.rows_apply]
  rfl

theorem law_toV : law.rows false toV = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [ProperLaw.rows_apply]
  rfl

theorem law_stop : law.rows true stop = 1 := by
  rw [ProperLaw.rows_apply]
  exact PMF.pure_apply_self ()

theorem mult_split : grammar.mult false split = Finsupp.single false 2 := rfl

theorem mult_toV : grammar.mult false toV = Finsupp.single true 1 := rfl

theorem mult_stop : grammar.mult true stop = 0 := rfl

theorem killedRegion_mult_split : (grammar.killedRegion {true}).mult false split =
    Finsupp.single false 2 := by
  ext S
  rw [killedRegion_mult_apply, mult_split]
  cases S <;> simp

theorem killedRegion_mult_toV : (grammar.killedRegion {true}).mult false toV = 0 := by
  ext S
  rw [killedRegion_mult_apply, mult_toV]
  cases S <;> simp

theorem killedRegion_mult_stop : (grammar.killedRegion {true}).mult true stop = 0 := by
  ext S
  rw [killedRegion_mult_apply, mult_stop]
  simp

/-- **The law `StartOutsideCoreWitness.law` is strictly positive.** -/
theorem isPositiveLaw_law : IsPositiveLaw law := by
  intro R p
  cases R with
  | false =>
    have hp : p = split ∨ p = toV := by
      rcases Bool.eq_false_or_eq_true (show Bool from p) with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases hp with rfl | rfl
    · rw [← ProperLaw.rows_apply, law_split]
      exact ENNReal.coe_pos.2 (by norm_num)
    · rw [← ProperLaw.rows_apply, law_toV]
      exact ENNReal.coe_pos.2 (by norm_num)
  | true =>
    have : p = stop := rfl
    rw [this, ← ProperLaw.rows_apply, law_stop]
    exact one_pos

/-- **The grammar `StartOutsideCoreWitness.grammar` is productive.** -/
theorem productive_grammar : grammar.Productive := by
  have hv : grammar.IsProductive true :=
    .step stop fun S hS => absurd (by rw [mult_stop]; rfl) hS
  intro R
  cases R with
  | true => exact hv
  | false =>
    refine .step toV fun S hS => ?_
    rw [mult_toV] at hS
    cases S
    · exact absurd (by simp) hS
    · exact hv

/-- **The rows of the grammar inlined onto `{v}` are proper**: the row mass at `v` is one. Here the
grammar is `StartOutsideCoreWitness.grammar` and the law `StartOutsideCoreWitness.law`. -/
theorem rowMass_core : grammar.rowMass law.rows {true} true = 1 := by
  rw [rowMass_eq_extinctionVector, ← generatingMap_extinctionVector, generatingMap_apply,
    tsum_fintype, sum_production_true, killedRegion_mult_stop, Finsupp.prod_zero_index, mul_one,
    law_stop]

/-- The finishing probability of the piece cut at `{v}` is at most `1/3` at `s`. Here the grammar is
`StartOutsideCoreWitness.grammar` and the law `StartOutsideCoreWitness.law`. -/
theorem extinctionVector_killedRegion_le :
    (grammar.killedRegion {true}).extinctionVector law.rows false ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
  have h := extinctionVector_le_of_generatingMap_le (G := grammar.killedRegion {true})
    (Q := law.rows) (s := fun b => if b then 1 else ((1 / 3 : ℝ≥0) : ℝ≥0∞)) (fun b => by
      rw [generatingMap_apply, tsum_fintype]
      cases b with
      | true =>
        rw [sum_production_true, killedRegion_mult_stop, Finsupp.prod_zero_index, mul_one,
          law_stop]
        rfl
      | false =>
        rw [sum_production_false, killedRegion_mult_split, killedRegion_mult_toV,
          Finsupp.prod_single_index (by simp), Finsupp.prod_zero_index, law_split, law_toV,
          mul_one]
        simp only [Bool.false_eq_true, if_false]
        rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
        exact NNReal.coe_le_coe.1 (by push_cast; norm_num)) false
  simpa using h

/-- **From `s`, with probability at least `2/3` some infinite line never meets `v`.** Here the
grammar is `StartOutsideCoreWitness.grammar` and the law `StartOutsideCoreWitness.law`. -/
theorem two_thirds_le_productionArrayLaw :
    ((2 / 3 : ℝ≥0) : ℝ≥0∞) ≤ law.productionArrayLaw {ω | ∃ l,
      IsInfiniteLine grammar.mult false ω l ∧ ∀ n, typeAt false (l n) ∉ ({true} : Set Bool)} := by
  have hsub : (Extinct (grammar.killedRegion {true}).mult false)ᶜ ⊆ {ω | ∃ l,
      IsInfiniteLine grammar.mult false ω l ∧ ∀ n, typeAt false (l n) ∉ ({true} : Set Bool)} := by
    intro ω hω
    obtain ⟨l, hl, hlV⟩ :=
      (exists_isInfiniteLine_notMem_iff_notMem_extinct_killedRegion {true}).2 hω
    refine ⟨l, hl, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [List.length_eq_zero_iff.1 (hl 0).1]
      simp
    · exact hlV n hn
  refine le_trans ?_ (measure_mono hsub)
  rw [productionArrayLaw_compl_extinct_killedRegion, unfinishedMass, rowMass_eq_extinctionVector]
  have hx := extinctionVector_killedRegion_le
  have hsum : ((1 / 3 : ℝ≥0) : ℝ≥0∞) + ((2 / 3 : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]
    exact NNReal.eq (by push_cast; norm_num)
  refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.coe_ne_top hx) ?_
  exact (add_le_add hx le_rfl).trans hsum.le

/-- **Infinitely many visits to `v` fail from `s`**: it is not almost surely true that every
infinite line of the derivation tree from `s` visits `v` infinitely often, although the rows of the
inlined grammar at `{v}` are proper (`rowMass_core`). Here the grammar is
`StartOutsideCoreWitness.grammar` and the law `StartOutsideCoreWitness.law`. -/
theorem not_ae_infinite_visits :
    ¬ ∀ᵐ ω ∂law.productionArrayLaw, ∀ l, IsInfiniteLine grammar.mult false ω l →
      {n | typeAt false (l n) ∈ ({true} : Set Bool)}.Infinite := by
  intro h
  have hnull : law.productionArrayLaw {ω | ∃ l, IsInfiniteLine grammar.mult false ω l ∧
      ∀ n, typeAt false (l n) ∉ ({true} : Set Bool)} = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro ω hmem hω
    obtain ⟨l, hl, hlV⟩ := hmem
    have hinf := hω l hl
    simp only [hlV, Set.ofPred_false] at hinf
    exact Set.finite_empty.not_infinite hinf
  have h2 := two_thirds_le_productionArrayLaw
  rw [hnull, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at h2
  exact absurd (NNReal.coe_inj.2 h2) (by push_cast; norm_num)

/-- **From `s`, almost surely every infinite line that meets `v` meets it again** after each visit
(an instance of `CountableSkeleton.forall_rowMass_eq_one_iff_ae_isInfiniteLine`). Here the grammar
is `StartOutsideCoreWitness.grammar` and the law `StartOutsideCoreWitness.law`. -/
theorem ae_meets_again :
    ∀ᵐ ω ∂law.productionArrayLaw, ∀ l, IsInfiniteLine grammar.mult false ω l →
      ∀ m, typeAt false (l m) ∈ ({true} : Set Bool) →
        ∃ n, m < n ∧ typeAt false (l n) ∈ ({true} : Set Bool) :=
  (forall_rowMass_eq_one_iff_ae_isInfiniteLine law {true}).1
    (fun R hR => by rw [Set.mem_singleton_iff.1 hR]; exact rowMass_core) false

end StartOutsideCoreWitness

end CountableSkeleton

end PricedGrammars
