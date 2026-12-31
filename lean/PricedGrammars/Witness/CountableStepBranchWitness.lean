/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Star.Real

/-!
# A deterministic step doubled at every configuration

Take any deterministic step on a set of configurations, a two-counter machine for one. The grammar
refers twice to the next configuration with probability `3/4` and stops with probability `1/4`; at a
halting configuration it stops. From a configuration whose run halts it finishes with probability
one, and from any other with probability one third.

## Main results

* `CountableSkeleton.StepBranchWitness.stepLaw_finishing` — productive, strictly positive, and the
  finishing probabilities.

## Modeling decisions

* A step is a function `next : C → Option C`, with `none` at a halting configuration; the run from
  `c` halts when some iterate of the step from `c` is `none`. No machine is built.

## Scope

* The configurations may be any set. Nothing is said of what is computable.

## Tags

witness, deterministic step, halting, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace StepBranchWitness

variable {C : Type*} (next : C → Option C)

/-- The productions at a configuration: `true` the reference to the next configuration twice,
`false` the terminal one; at a halting configuration only the terminal one. -/
abbrev StepProduction (c : C) : Type := {b : Bool // next c = none → b = false}

/-- Every configuration has a production, the terminal one. -/
instance (c : C) : Nonempty (StepProduction next c) := ⟨⟨false, fun _ => rfl⟩⟩

/-- **The skeleton of a step**: `c → ⟨next c⟩⟨next c⟩ | a`, and `c → a` at a halting configuration.
-/
abbrev stepSkeleton : CountableSkeleton C where
  Production := StepProduction next
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult c p := bif p.1 then (next c).elim 0 fun d => Finsupp.single d 2 else 0

/-- The rows of the law of a step: `(3/4, 1/4)`, and `1` on the terminal production at a halting
configuration. -/
def stepRow (c : C) (p : StepProduction next c) : ℝ≥0∞ :=
  if next c = none then 1 else bif p.1 then 3 / 4 else 1 / 4

variable {next}

/-- A sum over the productions at a halting configuration has one term. -/
theorem tsum_stepProduction_of_none {c : C} (h : next c = none) (f : StepProduction next c → ℝ≥0∞) :
    ∑' p, f p = f ⟨false, fun _ => rfl⟩ :=
  tsum_eq_single _ fun p hp => absurd (Subtype.ext (p.2 h)) hp

/-- A sum over the productions at a configuration with a next one has two terms. -/
theorem tsum_stepProduction_of_some {c d : C} (h : next c = some d)
    (f : StepProduction next c → ℝ≥0∞) :
    ∑' p, f p = f ⟨true, fun h' => by simp [h] at h'⟩ + f ⟨false, fun _ => rfl⟩ := by
  let e : Bool ≃ StepProduction next c :=
    { toFun b := ⟨b, fun h' => by simp [h] at h'⟩
      invFun p := p.1
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← e.tsum_eq, tsum_fintype, Fintype.sum_bool]
  rfl

/-- **The law of a step** with the rows `stepRow`. -/
def stepLaw (next : C → Option C) : (stepSkeleton next).ProperLaw where
  productionLaw c := ⟨stepRow next c, ENNReal.summable.hasSum_iff.mpr (by
    rcases h : next c with _ | d
    · rw [tsum_stepProduction_of_none h, stepRow, if_pos h]
    · rw [tsum_stepProduction_of_some h]
      simp only [stepRow, h, reduceCtorEq, if_false, cond_true, cond_false]
      rw [ENNReal.div_add_div_same, ENNReal.div_eq_one_iff (by norm_num) (by norm_num)]
      norm_num)⟩

/-- The rows of the law of a step are `(3/4, 1/4)`, and `1` on the terminal production at a halting
configuration. -/
theorem stepLaw_rows (c : C) (p : StepProduction next c) :
    (stepLaw next).rows c p = stepRow next c p := rfl

/-- The law of a step is strictly positive. -/
theorem isPositiveLaw_stepLaw : IsPositiveLaw (stepLaw next) := fun c p => by
  change 0 < stepRow next c p
  rw [stepRow]
  split_ifs
  · exact one_pos
  · cases p.1 <;> simp

/-- The tree system of the law of a step takes the value `1` at a halting configuration. -/
theorem generatingMap_stepLaw_of_none (s : C → ℝ≥0∞) {c : C} (h : next c = none) :
    (stepSkeleton next).generatingMap (stepLaw next).rows s c = 1 := by
  rw [generatingMap_apply]
  refine (tsum_stepProduction_of_none h _).trans ?_
  change stepRow next c ⟨false, _⟩ * _ = 1
  simp [stepRow, h]

/-- The tree system of the law of a step at a vector `s`, at a configuration with next one `d`,
takes the value `3/4·s(d)² + 1/4`. -/
theorem generatingMap_stepLaw_of_some (s : C → ℝ≥0∞) {c d : C} (h : next c = some d) :
    (stepSkeleton next).generatingMap (stepLaw next).rows s c = 3 / 4 * s d ^ 2 + 1 / 4 := by
  rw [generatingMap_apply]
  refine (tsum_stepProduction_of_some h _).trans ?_
  change stepRow next c ⟨true, _⟩ * _ + stepRow next c ⟨false, _⟩ * _ = _
  simp [stepRow, h]

/-- **The equation of the finishing probabilities** `q` of the law of a step: `q(c)` is `1` at a
halting configuration and `3/4·q(d)² + 1/4` at a configuration with next one `d`. -/
theorem extinctionVector_stepLaw_eq (c : C) :
    (stepSkeleton next).extinctionVector (stepLaw next).rows c =
      match next c with
      | none => 1
      | some d =>
        3 / 4 * (stepSkeleton next).extinctionVector (stepLaw next).rows d ^ 2 + 1 / 4 := by
  conv_lhs => rw [← generatingMap_extinctionVector]
  rcases h : next c with _ | d
  · exact generatingMap_stepLaw_of_none _ h
  · exact generatingMap_stepLaw_of_some _ h

/-- A run that has halted stays halted. -/
theorem bind_iterate_none (n : ℕ) : (fun o : Option C => o.bind next)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- **From a configuration whose run halts the law of a step finishes with probability one.** -/
theorem extinctionVector_stepLaw_of_halts (n : ℕ) : ∀ {c : C},
    (fun o : Option C => o.bind next)^[n] (some c) = none →
      (stepSkeleton next).extinctionVector (stepLaw next).rows c = 1 := by
  induction n with
  | zero => intro c h; exact absurd h (Option.some_ne_none c)
  | succ n ih =>
    intro c h
    rw [Function.iterate_succ_apply] at h
    rw [extinctionVector_stepLaw_eq]
    rcases hc : next c with _ | d
    · rfl
    · rw [Option.bind_some, hc] at h
      simp only [ih h, one_pow, mul_one]
      rw [ENNReal.div_add_div_same, ENNReal.div_eq_one_iff (by norm_num) (by norm_num)]
      norm_num

/-- **From a configuration whose run does not halt the law of a step finishes with probability one
third.** -/
theorem extinctionVector_stepLaw_of_not_halts {c : C}
    (h : ∀ n, (fun o : Option C => o.bind next)^[n] (some c) ≠ none) :
    (stepSkeleton next).extinctionVector (stepLaw next).rows c = 1 / 3 := by
  classical
  set q := (stepSkeleton next).extinctionVector (stepLaw next).rows
  have hval : (3 / 4 * (1 / 3) ^ 2 + 1 / 4 : ℝ≥0∞) = 1 / 3 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_pow]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have hstep : ∀ {c d : C}, next c = some d →
      (∀ n, (fun o : Option C => o.bind next)^[n] (some c) ≠ none) →
      ∀ n, (fun o : Option C => o.bind next)^[n] (some d) ≠ none := fun {c d} hc hn n => by
    have := hn (n + 1)
    rwa [Function.iterate_succ_apply, Option.bind_some, hc] at this
  have hle : q ≤ fun c => if ∀ n, (fun o : Option C => o.bind next)^[n] (some c) ≠ none
      then 1 / 3 else 1 := by
    refine OrderHom.lfp_le _ fun c => ?_
    rcases hc : next c with _ | d
    · rw [generatingMap_stepLaw_of_none _ hc, if_neg]
      push Not
      exact ⟨1, by simp [hc]⟩
    · rw [generatingMap_stepLaw_of_some _ hc]
      by_cases hn : ∀ n, (fun o : Option C => o.bind next)^[n] (some c) ≠ none
      · rw [if_pos hn, if_pos (hstep hc hn), hval]
      · rw [if_neg hn]
        calc _ ≤ (3 / 4 * 1 ^ 2 + 1 / 4 : ℝ≥0∞) := by
              gcongr
              split_ifs
              · exact ENNReal.div_le_of_le_mul (by norm_num)
              · exact le_rfl
          _ = 1 := by
              rw [one_pow, mul_one, ENNReal.div_add_div_same,
                ENNReal.div_eq_one_iff (by norm_num) (by norm_num)]
              norm_num
  have hq1 : ∀ c, q c ≤ 1 := fun c => (hle c).trans (by
    dsimp only
    split_ifs
    · exact ENNReal.div_le_of_le_mul (by norm_num)
    · exact le_rfl)
  refine le_antisymm ((hle c).trans (by dsimp only; rw [if_pos h])) ?_
  have : Nonempty C := ⟨c⟩
  set m := ⨅ c, q c
  have hm1 : m ≤ 1 := (iInf_le _ c).trans (hq1 c)
  have hm : 3 / 4 * m ^ 2 + 1 / 4 ≤ m := le_iInf fun c => by
    rw [show q c = _ from extinctionVector_stepLaw_eq c]
    rcases next c with _ | d
    · calc 3 / 4 * m ^ 2 + 1 / 4 ≤ (3 / 4 * 1 ^ 2 + 1 / 4 : ℝ≥0∞) := by gcongr
        _ = 1 := by
            rw [one_pow, mul_one, ENNReal.div_add_div_same,
              ENNReal.div_eq_one_iff (by norm_num) (by norm_num)]
            norm_num
    · dsimp only
      gcongr
      exact iInf_le _ d
  have hmt : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hm1
  refine le_trans ?_ (iInf_le _ c)
  have hr := ENNReal.toReal_mono hmt hm
  have hr1 := ENNReal.toReal_mono ENNReal.one_ne_top hm1
  rw [← ENNReal.toReal_le_toReal (by finiteness) hmt]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_pow] at hr
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hr hr1 ⊢
  by_contra hlt
  push Not at hlt
  nlinarith

/-- **Finishing decides halting**: the skeleton of a step is productive, its law strictly positive,
and the finishing probability at a configuration is one if its run halts and one third if it does
not. -/
theorem stepLaw_finishing :
    (stepSkeleton next).Productive ∧ IsPositiveLaw (stepLaw next) ∧
      ∀ c, ((∃ n, (fun o : Option C => o.bind next)^[n] (some c) = none) →
          (stepSkeleton next).extinctionVector (stepLaw next).rows c = 1) ∧
        ((∀ n, (fun o : Option C => o.bind next)^[n] (some c) ≠ none) →
          (stepSkeleton next).extinctionVector (stepLaw next).rows c = 1 / 3) := by
  refine ⟨fun c => .step ⟨false, fun _ => rfl⟩ fun S hS => absurd rfl hS,
    isPositiveLaw_stepLaw, fun c => ⟨fun ⟨n, hn⟩ => extinctionVector_stepLaw_of_halts n hn,
      extinctionVector_stepLaw_of_not_halts⟩⟩

end StepBranchWitness

end CountableSkeleton

end PricedGrammars
