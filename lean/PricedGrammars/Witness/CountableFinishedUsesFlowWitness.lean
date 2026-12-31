/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
public import PricedGrammars.Witness.CountableExactnessTestWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ConditionedUses
import PricedGrammars.Countable.FinishedUsesFlow

/-!
# Witness: finished uses of a law that does not finish conserve flow at the finishing mass

On the one-rule skeleton `s → a | ⟨s⟩⟨s⟩` take the law `(1/3, 2/3)`. Its finishing probability is
`1/2`, the least root of `q = 1/3 + 2q²/3`. Its finished uses — the expected number of uses of
each production over the finished derivations from `s` — are `1` for `s → a` and `1/2` for
`s → ⟨s⟩⟨s⟩`: positive, with rule total `3/2`. Their count frequencies `(2/3, 1/3)` are the rows of
the law conditioned on finishing, which finishes and visits `s` three times in expectation. The
finished uses conserve flow with root mass `(1/2)·𝟙_s`, the finishing probability at the start,
and not with root mass `𝟙_s`; their rule total `3/2` is not the tree-law visitation `3` of the law
their frequencies give. So finished uses can be positive, finite and carry a finishing law's rows
while the flow condition with unit root mass fails: the reading of expected uses by finished
derivations, with flow conservation at root mass `𝟙_s`, needs the law to finish.

## Main definitions

* `PricedGrammars.CountableSkeleton.FinishedUsesFlowWitness.thirdsLaw` — the law `(1/3, 2/3)`.
* `PricedGrammars.CountableSkeleton.FinishedUsesFlowWitness.conditionedThirdsLaw` — the law
  `(2/3, 1/3)`.
* `PricedGrammars.CountableSkeleton.FinishedUsesFlowWitness.finishedUses` — the finished uses of
  `thirdsLaw` from `s`.

## Main results

* `PricedGrammars.CountableSkeleton.FinishedUsesFlowWitness.extinctionVector_thirdsLaw` — `1/2`.
* `PricedGrammars.CountableSkeleton.FinishedUsesFlowWitness.finishedUses_false`,
  `PricedGrammars.CountableSkeleton.FinishedUsesFlowWitness.finishedUses_true` — `1` and `1/2`.
* `PricedGrammars.CountableSkeleton.FinishedUsesFlowWitness.finishedUses_readings` — the whole
  entry: finishing probability, finished uses, rule total, conditioned rows, count frequencies,
  finishing of the conditioned law, its tree-law visitation `3`, flow at root mass `1/2` and not at
  `1`.

## Modeling decisions

* The skeleton is `PricedGrammars.CountableSkeleton.ExactnessTestWitness.binarySkeleton` (production
  `false` is `a`, `true` is `⟨s⟩⟨s⟩`, the rule is `()`).
* The finished uses are read from the law by summing over the finished derivations; the count
  frequencies are a statistic of them, and the law `(2/3, 1/3)` is given, not formed from them;
  that it equals the conditioned rows `extinctionDualRows` is proved.

## Scope

* Witness facts on this one skeleton and these two laws only.

## Tags

witness, finished uses, flow conservation, finishing probability, conditioned law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FinishedUsesFlowWitness

open ExactnessTestWitness

/-- **The law `(1/3, 2/3)`** on `s → a | ⟨s⟩⟨s⟩`: `1/3` on `a`, `2/3` on `⟨s⟩⟨s⟩`. -/
def thirdsLaw : binarySkeleton.ProperLaw where
  productionLaw _ := PMF.ofFintype (fun b => if b then 2 / 3 else 1 / 3) (by
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

theorem thirdsLaw_rows (b : Bool) : thirdsLaw.rows () b = if b then 2 / 3 else 1 / 3 := rfl

/-- **The law `(2/3, 1/3)`** on `s → a | ⟨s⟩⟨s⟩`: `2/3` on `a`, `1/3` on `⟨s⟩⟨s⟩`. -/
def conditionedThirdsLaw : binarySkeleton.ProperLaw where
  productionLaw _ := PMF.ofFintype (fun b => if b then 1 / 3 else 2 / 3) (by
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

theorem conditionedThirdsLaw_rows (b : Bool) :
    conditionedThirdsLaw.rows () b = if b then 1 / 3 else 2 / 3 := rfl

/-- **The finished uses** of `thirdsLaw` from `s`: `Σ_τ Q(τ)·N_p(τ)` over the finished
derivations. -/
def finishedUses : ∀ R, binarySkeleton.Production R → ℝ≥0∞ :=
  fun _ p => ∑' τ : binarySkeleton.Derivation (), binarySkeleton.derivMass thirdsLaw.rows τ
      * τ.useCount p

/-- The tree system of a row function on `s → a | ⟨s⟩⟨s⟩`: `Q(⟨s⟩⟨s⟩)·q² + Q(a)`. -/
theorem generatingMap_binarySkeleton (Q : ∀ R, binarySkeleton.Production R → ℝ≥0∞) (q : Unit → ℝ≥0∞)
    :
    binarySkeleton.generatingMap Q q () = Q () true * q () ^ 2 + Q () false := by
  rw [generatingMap_apply, tsum_bool]
  simp

/-- **The finishing probability of the law `(1/3, 2/3)` is `1/2`**, the least root of
`q = 1/3 + 2q²/3`. Here the grammar is `s → a | ⟨s⟩⟨s⟩`. -/
theorem extinctionVector_thirdsLaw : binarySkeleton.extinctionVector thirdsLaw.rows () = 2⁻¹ := by
  set q := binarySkeleton.extinctionVector thirdsLaw.rows
  have hfix : q () = 2 / 3 * q () ^ 2 + 1 / 3 := by
    have h := congrFun (generatingMap_extinctionVector thirdsLaw.rows) ()
    rw [generatingMap_binarySkeleton, thirdsLaw_rows, thirdsLaw_rows] at h
    simp only [if_true, Bool.false_eq_true, if_false] at h
    exact h.symm
  have hhalf : (2 / 3 : ℝ≥0∞) * 2⁻¹ ^ 2 + 1 / 3 = 2⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div]
    norm_num
  have hle : q () ≤ 2⁻¹ := extinctionVector_le_of_generatingMap_le (s := fun _ => 2⁻¹)
    (fun R => by
      rcases R
      rw [generatingMap_binarySkeleton, thirdsLaw_rows, thirdsLaw_rows]
      simp only [if_true, Bool.false_eq_true, if_false]
      exact hhalf.le) ()
  have hne : q () ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  have hr := congrArg ENNReal.toReal hfix
  simp [ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top,
    ENNReal.div_eq_top, hne] at hr
  have hle' : (q ()).toReal ≤ 1 / 2 := by
    have := ENNReal.toReal_mono (by simp) hle
    simpa using this
  have h2 : (q ()).toReal = 1 / 2 := by nlinarith [ENNReal.toReal_nonneg (a := q ())]
  rw [← ENNReal.ofReal_toReal hne, h2, ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- **The law `(2/3, 1/3)` finishes**: `1` is the least root of `q = 2/3 + q²/3`. Here the grammar
is `s → a | ⟨s⟩⟨s⟩`. -/
theorem isFinishing_conditionedThirdsLaw : binarySkeleton.IsFinishing conditionedThirdsLaw.rows
    := by
  funext R
  rcases R
  set q := binarySkeleton.extinctionVector conditionedThirdsLaw.rows
  have hfix : q () = 1 / 3 * q () ^ 2 + 2 / 3 := by
    have h := congrFun (generatingMap_extinctionVector conditionedThirdsLaw.rows) ()
    rw [generatingMap_binarySkeleton, conditionedThirdsLaw_rows, conditionedThirdsLaw_rows] at h
    simp only [if_true, Bool.false_eq_true, if_false] at h
    exact h.symm
  have hle : q () ≤ 1 := extinctionVector_le_one conditionedThirdsLaw ()
  have hne : q () ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  have hr := congrArg ENNReal.toReal hfix
  simp [ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top,
    ENNReal.div_eq_top, hne] at hr
  have hle' : (q ()).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp) hle
  have h1 : (q ()).toReal = 1 := by nlinarith [ENNReal.toReal_nonneg (a := q ())]
  rw [Pi.one_apply, ← ENNReal.ofReal_toReal hne, h1, ENNReal.ofReal_one]

/-- **The conditioned rows of the law `(1/3, 2/3)` are those of the law `(2/3, 1/3)`.** Here the
grammar is `s → a | ⟨s⟩⟨s⟩`. -/
theorem extinctionDualRows_thirdsLaw :
    binarySkeleton.extinctionDualRows thirdsLaw.rows = conditionedThirdsLaw.rows := by
  funext R b
  rcases R
  rw [extinctionDualRows_apply, extinctionVector_thirdsLaw, conditionedThirdsLaw_rows,
    thirdsLaw_rows]
  cases b
  · change 1 / 3 * Finsupp.prod (0 : Unit →₀ ℕ)
        (fun S k => binarySkeleton.extinctionVector thirdsLaw.rows S ^ k) / 2⁻¹ = 2 / 3
    rw [Finsupp.prod_zero_index, mul_one, div_eq_mul_inv, inv_inv]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div]
    norm_num
  · change 2 / 3 * Finsupp.prod (Finsupp.single () 2)
        (fun S k => binarySkeleton.extinctionVector thirdsLaw.rows S ^ k) / 2⁻¹ = 1 / 3
    rw [Finsupp.prod_single_index (by simp), extinctionVector_thirdsLaw, div_eq_mul_inv, inv_inv]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div]
    norm_num

/-- **The law `(2/3, 1/3)` visits `s` three times** in expectation. Here the grammar is
`s → a | ⟨s⟩⟨s⟩`. -/
theorem treeLawVisitation_conditionedThirdsLaw :
    binarySkeleton.treeLawVisitation conditionedThirdsLaw.rows () () = 3 := by
  have hM : ∀ u : Unit → ℝ≥0∞,
      ((binarySkeleton.meanMatrix conditionedThirdsLaw.rows).transpose • u) () = 2 / 3 * u () := by
    intro u
    rw [NonnegKernel.smul_apply, tsum_fintype, Fintype.sum_unique,
      NonnegKernel.transpose_apply, meanMatrix_apply, tsum_bool]
    rw [conditionedThirdsLaw_rows, conditionedThirdsLaw_rows]
    simp only [Bool.false_eq_true, if_false, Finsupp.single_apply, if_pos,
      Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]
    congr 1
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div]
    norm_num
  set v := binarySkeleton.treeLawVisitation conditionedThirdsLaw.rows ()
  have hle : v () ≤ 3 := by
    refine treeLawVisitation_le_of_le (u := fun _ => 3) (fun R => ?_) ()
    rcases R
    rw [Pi.add_apply, hM, Pi.single_eq_same]
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div]
    norm_num
  have hne : v () ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  have hfix : v () = 1 + 2 / 3 * v () := by
    have h := congrFun (treeLawVisitation_eq_single_add conditionedThirdsLaw.rows ()) ()
    rw [Pi.add_apply, hM, Pi.single_eq_same] at h
    exact h
  have hr := congrArg ENNReal.toReal hfix
  rw [ENNReal.toReal_add (by simp) (by finiteness), ENNReal.toReal_mul] at hr
  simp [ENNReal.toReal_div] at hr
  have h3 : (v ()).toReal = 3 := by linarith
  rw [← ENNReal.ofReal_toReal hne, h3]
  simp

/-- The finished uses as the finishing probability times the expected uses of the conditioned law.
Here the finished uses are those of the law `(1/3, 2/3)`, and the conditioned law is `(2/3, 1/3)`,
both on `s → a | ⟨s⟩⟨s⟩`.
-/
theorem finishedUses_eq (b : Bool) :
    finishedUses () b = 2⁻¹ * (3 * conditionedThirdsLaw.rows () b) := by
  have h := (tsum_derivMass_mul_useCount_eq_extinctionVector_mul thirdsLaw () (R := ()) b).1
  rw [extinctionVector_thirdsLaw, extinctionDualRows_thirdsLaw,
    tsum_derivMass_mul_useCount_eq conditionedThirdsLaw
      (congrFun isFinishing_conditionedThirdsLaw ()) b,
    treeLawExpectedUses_apply, treeLawVisitation_conditionedThirdsLaw] at h
  exact h

/-- **The finished uses of `a` under the law `(1/3, 2/3)` are `1`.** -/
theorem finishedUses_false : finishedUses () false = 1 := by
  rw [finishedUses_eq, conditionedThirdsLaw_rows]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_div]
  norm_num

/-- **The finished uses of `⟨s⟩⟨s⟩` under the law `(1/3, 2/3)` are `1/2`.** -/
theorem finishedUses_true : finishedUses () true = 2⁻¹ := by
  rw [finishedUses_eq, conditionedThirdsLaw_rows]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp

/-- **The rule total of the finished uses under the law `(1/3, 2/3)` is `3/2`.** Here the grammar is
`s → a | ⟨s⟩⟨s⟩`. -/
theorem ruleMass_finishedUses : binarySkeleton.ruleMass finishedUses () = 3 / 2 := by
  rw [ruleMass_apply, tsum_bool, finishedUses_true, finishedUses_false]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_div, ENNReal.toReal_add]
  norm_num

/-- **The count frequencies of the finished uses under the law `(1/3, 2/3)` are `(2/3, 1/3)`.** Here
the grammar is `s → a | ⟨s⟩⟨s⟩`. -/
theorem countFreq_finishedUses : binarySkeleton.countFreq finishedUses = conditionedThirdsLaw.rows
    := by
  funext R b
  rcases R
  rw [countFreq_apply, ruleMass_finishedUses, conditionedThirdsLaw_rows]
  cases b
  · rw [finishedUses_false]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness)]
    simp [ENNReal.toReal_div]
  · rw [finishedUses_true]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.div_eq_top]) (by finiteness)]
    simp [ENNReal.toReal_div]
    norm_num

/-- **The finished uses under the law `(1/3, 2/3)` conserve flow with root mass `(1/2)·𝟙_s`**, the
finishing probability at the start. Here the grammar is `s → a | ⟨s⟩⟨s⟩`. -/
theorem conservesFlow_finishedUses : binarySkeleton.ConservesFlow finishedUses (Pi.single () 2⁻¹)
    := by
  have h := conservesFlow_tsum_derivMass_mul_useCount thirdsLaw.rows ()
  intro R
  rcases R
  rw [Pi.single_eq_same]
  convert h () using 2 <;> first | rfl | simp [tsum_derivMass, extinctionVector_thirdsLaw]

/-- **The finished uses under the law `(1/3, 2/3)` do not conserve flow with root mass `𝟙_s`.** Here
the grammar is `s → a | ⟨s⟩⟨s⟩`. -/
theorem not_conservesFlow_finishedUses :
    ¬ binarySkeleton.ConservesFlow finishedUses (Pi.single () 1) :=
  not_conservesFlow_tsum_derivMass_mul_useCount (Q := thirdsLaw) (s := ())
    (by rw [extinctionVector_thirdsLaw]; exact ENNReal.inv_lt_one.mpr (by norm_num))
    (fun _ _ => rfl) (by rw [ruleMass_finishedUses]; finiteness)

/-- **Finished uses of a law that does not finish** (the whole entry): on `s → a | ⟨s⟩⟨s⟩` the
law `(1/3, 2/3)` finishes with probability `1/2`; its finished uses are `1` at `a` and `1/2` at
`⟨s⟩⟨s⟩`, of rule total `3/2`; its conditioned rows and their count frequencies are `(2/3, 1/3)`,
a law that finishes and visits `s` three times; the finished uses conserve flow with root mass
`(1/2)·𝟙_s` and not with root mass `𝟙_s`. -/
theorem finishedUses_readings :
    binarySkeleton.extinctionVector thirdsLaw.rows () = 2⁻¹ ∧
      finishedUses () false = 1 ∧ finishedUses () true = 2⁻¹ ∧
      binarySkeleton.ruleMass finishedUses () = 3 / 2 ∧
      binarySkeleton.extinctionDualRows thirdsLaw.rows = conditionedThirdsLaw.rows ∧
      binarySkeleton.countFreq finishedUses = conditionedThirdsLaw.rows ∧
      binarySkeleton.IsFinishing conditionedThirdsLaw.rows ∧
      binarySkeleton.treeLawVisitation conditionedThirdsLaw.rows () () = 3 ∧
      binarySkeleton.ConservesFlow finishedUses (Pi.single () 2⁻¹) ∧
      ¬ binarySkeleton.ConservesFlow finishedUses (Pi.single () 1) :=
  ⟨extinctionVector_thirdsLaw, finishedUses_false, finishedUses_true, ruleMass_finishedUses,
    extinctionDualRows_thirdsLaw, countFreq_finishedUses, isFinishing_conditionedThirdsLaw,
    treeLawVisitation_conditionedThirdsLaw, conservesFlow_finishedUses,
        not_conservesFlow_finishedUses⟩

end FinishedUsesFlowWitness

end CountableSkeleton

end PricedGrammars
