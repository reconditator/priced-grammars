/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PricedGrammars.Countable.LapBlocks
public import PricedGrammars.Countable.LapsDecoratedCopy
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.ValueRefinement

/-!
# Laps' forced law of infinite expected size

The countable skeleton
`H → h | ⟨T_0⟩`, `T_d → ⟨E_d⟩ | ⟨T_{d+1}⟩`, `E_d → e | ⟨V_{d,0}⟩`,
`V_{d,i} → ⟨V_{d,i+1}⟩` (`i + 1 < 2^d`), `V_{d,2^d−1} → ⟨H⟩` (`d ≥ 0`), with the law
`(1/2, 1/2)` at `H` and at every `T_d`, `(1 − 4^{−(d+1)}, 4^{−(d+1)})` at `E_d` and `1` at every
`V_{d,i}`. Every rule lies in one component, which is linear; its exit rules are `H` and every
`E_d`, infinitely many.

* The law is strictly positive where every rule has finitely many productions, of finite expected
  size (at most `3` from `H`), so of finite expected charge at the unit charge, and it finishes.
* At the setting of minimum `2`, width `1` and switch off, Laps' forced law from `H` finishes (its
  total mass is one) and has infinite expected size: a forced stay at `H`, the caller's walk down
  the `T_d` to `E_D` (`D = d` with probability `2^{−(d+1)}`), a forced stay at `E_D`, then the
  `2^D` nodes `V_{D,i}`, so the expected size is at least `Σ_d 2^{−(d+1)}2^d = ∞`.
* Hence no share profile of the rooted labelled copy prices the decorated law at any charge with a
  floor: a pricing output under a floor has finite expected size.

## Main definitions

* `CountableSkeleton.LapsInfiniteSizeWitness.skeleton` — the skeleton on the rules `Rule`.
* `CountableSkeleton.LapsInfiniteSizeWitness.law` — the caller's law.
* `CountableSkeleton.LapsInfiniteSizeWitness.setting` — minimum `2`, width `1`, switch off.

## Main results

* `CountableSkeleton.LapsInfiniteSizeWitness.expectedSize_le` — the law's expected size is at most
  `3` from `H`, `4` from `T_d`, `2` from `E_d` and `2^d − i + 3` from `V_{d,i}`.
* `CountableSkeleton.LapsInfiniteSizeWitness.law_mem_lawsOfFiniteExpectedCharge` — the law is in
  `Lfc` at the unit charge.
* `CountableSkeleton.LapsInfiniteSizeWitness.exitRuleSet_infinite` — the component has infinitely
  many exit rules.
* `CountableSkeleton.LapsInfiniteSizeWitness.tsum_forcedLaw` — the forced law finishes.
* `CountableSkeleton.LapsInfiniteSizeWitness.tsum_forcedLaw_mul_nodeCount` — its expected node
  count is infinite.
* `CountableSkeleton.LapsInfiniteSizeWitness.pricingOutput_ne_decoratedLaw` — no share profile
  prices the decorated law under a charge floor.
* `CountableSkeleton.LapsInfiniteSizeWitness.forcedLaw_finishes_at_infinite_size` — the
  statement whole.

## Modeling decisions

* Productions are `Bool` at `H`, `T_d`, `E_d` (`false` the first listed) and `Unit` at `V_{d,i}`;
  the ladder index `i` runs over `Fin (2^d)` from `0`.
* The forced law is `CountableSkeleton.Laps.DecoratedSkeleton.forcedLaw` at the caller's law; its
  finishing and its size are read through the decorated table on the rooted labelled copy, by
  lower bounds along the forced chain and the caller's ladder.

## Scope

This module is a witness: one hand-built grammar with infinitely many rules; nothing here is a
result about every grammar. The base law's return probability to `H`, its expected node count per
pass and its exact expected size (`1/14`, `31/12` and `217/78`) are not stated here: they are
`CountableSkeleton.LapsInfiniteSizeWitness.law_values`. Here only the upper bound `3` on the
expected size from `H` is proved.

## Tags

witness, Laps, forced law, exit rule, expected size, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LapsInfiniteSizeWitness

/-- The rules: `H`, `T_d`, `E_d` and `V_{d,i}`. -/
inductive Rule : Type
  | hub : Rule
  | walk : ℕ → Rule
  | gate : ℕ → Rule
  | ladder : (d : ℕ) → Fin (2 ^ d) → Rule

open Rule

/-- The productions of a rule: two at `H`, `T_d`, `E_d`, one at `V_{d,i}`. -/
abbrev Choice : Rule → Type
  | ladder _ _ => Unit
  | _ => Bool

/-- The first rung `V_{d,0}` of the ladder `d`. -/
def ladderStart (d : ℕ) : Fin (2 ^ d) := ⟨0, Nat.two_pow_pos d⟩

/-- The reference multisets: `H → h | ⟨T_0⟩`, `T_d → ⟨E_d⟩ | ⟨T_{d+1}⟩`, `E_d → e | ⟨V_{d,0}⟩`,
`V_{d,i} → ⟨V_{d,i+1}⟩` below the top rung and `⟨H⟩` at it. -/
def mult : ∀ R, Choice R → Rule →₀ ℕ
  | hub, b => if b then Finsupp.single (walk 0) 1 else 0
  | walk d, b => if b then Finsupp.single (walk (d + 1)) 1 else Finsupp.single (gate d) 1
  | gate d, b => if b then Finsupp.single (ladder d (ladderStart d)) 1 else 0
  | ladder d i, _ => if h : i.1 + 1 < 2 ^ d then Finsupp.single (ladder d ⟨i.1 + 1, h⟩) 1
      else Finsupp.single hub 1

/-- **The skeleton of the witness**: `H → h | ⟨T_0⟩`, `T_d → ⟨E_d⟩ | ⟨T_{d+1}⟩`, `E_d → e |
⟨V_{d,0}⟩`, `V_{d,i} → ⟨V_{d,i+1}⟩` below the top rung and `V_{d,i} → ⟨H⟩` at it. -/
abbrev skeleton : CountableSkeleton Rule where
  Production := Choice
  countable R := by cases R <;> infer_instance
  nonempty R := by cases R <;> infer_instance
  mult := mult

theorem mult_hub_true : skeleton.mult hub true = Finsupp.single (walk 0) 1 := rfl
theorem mult_hub_false : skeleton.mult hub false = 0 := rfl
theorem mult_walk_true (d : ℕ) : skeleton.mult (walk d) true = Finsupp.single (walk (d + 1)) 1 :=
  rfl
theorem mult_walk_false (d : ℕ) : skeleton.mult (walk d) false = Finsupp.single (gate d) 1 := rfl
theorem mult_gate_true (d : ℕ) :
    skeleton.mult (gate d) true = Finsupp.single (ladder d (ladderStart d)) 1 := rfl
theorem mult_gate_false (d : ℕ) : skeleton.mult (gate d) false = 0 := rfl

theorem mult_ladder_of_lt {d : ℕ} {i : Fin (2 ^ d)} (h : i.1 + 1 < 2 ^ d) (u : Unit) :
    skeleton.mult (ladder d i) u = Finsupp.single (ladder d ⟨i.1 + 1, h⟩) 1 := by
  change (if h : i.1 + 1 < 2 ^ d then _ else _) = _
  rw [dif_pos h]

theorem mult_ladder_of_not_lt {d : ℕ} {i : Fin (2 ^ d)} (h : ¬ i.1 + 1 < 2 ^ d) (u : Unit) :
    skeleton.mult (ladder d i) u = Finsupp.single hub 1 := by
  change (if h : i.1 + 1 < 2 ^ d then _ else _) = _
  rw [dif_neg h]

/-! ### One component -/

theorem refs_of_mult {R S : Rule} {p : skeleton.Production R}
    (h : skeleton.mult R p = Finsupp.single S 1) : skeleton.Refs R S :=
  ⟨p, by rw [h, Finsupp.single_eq_same]; exact one_ne_zero⟩

theorem ladder_reach_hub (k d : ℕ) (i : Fin (2 ^ d)) (hi : i.1 + k + 1 = 2 ^ d) :
    skeleton.Reach (ladder d i) hub := by
  induction k generalizing i with
  | zero =>
    exact Relation.ReflTransGen.single (refs_of_mult (mult_ladder_of_not_lt (by omega) ()))
  | succ k ih =>
    have h : i.1 + 1 < 2 ^ d := by omega
    exact Relation.ReflTransGen.head (refs_of_mult (mult_ladder_of_lt h ()))
      (ih ⟨i.1 + 1, h⟩ (by simp only; omega))

theorem reach_hub (R : Rule) : skeleton.Reach R hub := by
  have hgate : ∀ d, skeleton.Reach (gate d) hub := fun d =>
    Relation.ReflTransGen.head (refs_of_mult (mult_gate_true d))
      (ladder_reach_hub (2 ^ d - 1) d (ladderStart d)
        (by have := Nat.two_pow_pos d; simp [ladderStart]; omega))
  cases R with
  | hub => exact Relation.ReflTransGen.refl
  | walk d => exact Relation.ReflTransGen.head (refs_of_mult (mult_walk_false d)) (hgate d)
  | gate d => exact hgate d
  | ladder d i => exact ladder_reach_hub (2 ^ d - 1 - i.1) d i (by omega)

theorem hub_reach_walk (d : ℕ) : skeleton.Reach hub (walk d) := by
  induction d with
  | zero => exact Relation.ReflTransGen.single (refs_of_mult mult_hub_true)
  | succ d ih => exact ih.tail (refs_of_mult (mult_walk_true d))

theorem hub_reach (R : Rule) : skeleton.Reach hub R := by
  have hgate : ∀ d, skeleton.Reach hub (gate d) := fun d =>
    (hub_reach_walk d).tail (refs_of_mult (mult_walk_false d))
  cases R with
  | hub => exact Relation.ReflTransGen.refl
  | walk d => exact hub_reach_walk d
  | gate d => exact hgate d
  | ladder d i =>
    have key : ∀ k (hk : k < 2 ^ d), skeleton.Reach hub (ladder d ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => (hgate d).tail (refs_of_mult (mult_gate_true d))
      | succ k ih =>
        intro hk
        exact (ih (by omega)).tail (refs_of_mult (mult_ladder_of_lt (i := ⟨k, by omega⟩) hk ()))
    exact key i.1 i.2

/-- **Every rule lies in one component.** Here the skeleton is `LapsInfiniteSizeWitness.skeleton`.
-/
theorem mem_component (R S : Rule) : S ∈ skeleton.component R :=
  ⟨(reach_hub R).trans (hub_reach S), (reach_hub S).trans (hub_reach R)⟩

theorem isStay_of_mult {R S : Rule} {p : skeleton.Production R}
    (h : skeleton.mult R p = Finsupp.single S 1) : skeleton.IsStay p :=
  ⟨S, by rw [h, Finsupp.single_eq_same]; exact one_ne_zero, (mem_component R S).2⟩

theorem not_isStay_of_mult {R : Rule} {p : skeleton.Production R} (h : skeleton.mult R p = 0) :
    ¬ skeleton.IsStay p :=
  fun ⟨_, hS, _⟩ => hS (by rw [h]; rfl)

theorem isCyclicRule (R : Rule) : skeleton.IsCyclicRule R := by
  cases R with
  | hub => exact ⟨true, isStay_of_mult mult_hub_true⟩
  | walk d => exact ⟨true, isStay_of_mult (mult_walk_true d)⟩
  | gate d => exact ⟨true, isStay_of_mult (mult_gate_true d)⟩
  | ladder d i =>
    by_cases h : i.1 + 1 < 2 ^ d
    · exact ⟨(), isStay_of_mult (mult_ladder_of_lt h ())⟩
    · exact ⟨(), isStay_of_mult (mult_ladder_of_not_lt h ())⟩

theorem isExitRule_hub : skeleton.IsExitRule hub := ⟨false, not_isStay_of_mult mult_hub_false⟩

theorem isExitRule_gate (d : ℕ) : skeleton.IsExitRule (gate d) :=
  ⟨false, not_isStay_of_mult (mult_gate_false d)⟩

theorem not_isExitRule_walk (d : ℕ) : ¬ skeleton.IsExitRule (walk d) := by
  rintro ⟨b, hb⟩
  cases b
  · exact hb (isStay_of_mult (mult_walk_false d))
  · exact hb (isStay_of_mult (mult_walk_true d))

/-- **The component of `H` has infinitely many exit rules**: `H` and every `E_d`. Here the skeleton
is `LapsInfiniteSizeWitness.skeleton`. -/
theorem exitRuleSet_infinite : (skeleton.exitRuleSet hub).Infinite :=
  Set.infinite_of_injective_forall_mem (f := gate) (fun _ _ h => Rule.gate.inj h)
    fun d => ⟨mem_component hub (gate d), isExitRule_gate d⟩

/-! ### The caller's law -/

/-- The probability `4^{−(d+1)}` of the stay at `E_d`. -/
def gateProb (d : ℕ) : ℝ≥0∞ := ((4 : ℝ≥0∞) ^ (d + 1))⁻¹

theorem gateProb_lt_one (d : ℕ) : gateProb d < 1 :=
  ENNReal.inv_lt_one.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero d))

theorem gateProb_pos (d : ℕ) : 0 < gateProb d :=
  ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by norm_num))

/-- The two-point row `(1 − x, x)` on `Bool` (`false` first), for `x ≤ 1`. -/
def boolRow (x : ℝ≥0∞) (hx : x ≤ 1) : PMF Bool :=
  ⟨fun b => bif b then x else 1 - x, ENNReal.summable.hasSum_iff.mpr (by
    rw [tsum_fintype, Fintype.sum_bool]
    exact add_tsub_cancel_of_le hx)⟩

/-- **The caller's law**: `(1/2, 1/2)` at `H` and every `T_d`, `(1 − 4^{−(d+1)}, 4^{−(d+1)})` at
`E_d`, `1` at every `V_{d,i}`. -/
def law : skeleton.ProperLaw where
  productionLaw
    | hub => boolRow 2⁻¹ (ENNReal.inv_le_one.mpr (by norm_num))
    | walk _ => boolRow 2⁻¹ (ENNReal.inv_le_one.mpr (by norm_num))
    | gate d => boolRow (gateProb d) (gateProb_lt_one d).le
    | ladder _ _ => PMF.pure ()

theorem rows_hub (b : Bool) : law.rows hub b = 2⁻¹ := by
  change (bif b then (2⁻¹ : ℝ≥0∞) else 1 - 2⁻¹) = _
  cases b <;> simp [ENNReal.one_sub_inv_two]

theorem rows_walk (d : ℕ) (b : Bool) : law.rows (walk d) b = 2⁻¹ := by
  change (bif b then (2⁻¹ : ℝ≥0∞) else 1 - 2⁻¹) = _
  cases b <;> simp [ENNReal.one_sub_inv_two]

theorem rows_gate_true (d : ℕ) : law.rows (gate d) true = gateProb d := rfl

theorem rows_gate_false (d : ℕ) : law.rows (gate d) false = 1 - gateProb d := rfl

theorem rows_ladder (d : ℕ) (i : Fin (2 ^ d)) (u : Unit) : law.rows (ladder d i) u = 1 := by
  change PMF.pure () u = _
  rw [PMF.pure_apply, if_pos rfl]

/-- **The caller's law is strictly positive.** -/
theorem isPositiveLaw_law : IsPositiveLaw law := by
  intro R p
  change 0 < law.rows R p
  cases R with
  | hub => rw [rows_hub]; simp
  | walk d => rw [rows_walk]; simp
  | gate d =>
    cases p
    · rw [rows_gate_false]
      exact tsub_pos_of_lt (gateProb_lt_one d)
    · rw [rows_gate_true]
      exact gateProb_pos d
  | ladder d i => rw [rows_ladder]; exact one_pos

/-- Every rule has finitely many productions. Here the skeleton is
`LapsInfiniteSizeWitness.skeleton`. -/
theorem finite_production (R : Rule) : Finite (skeleton.Production R) := by
  cases R <;> infer_instance

/-! ### Finite expected size of the caller's law -/

/-- The supersolution: `3` at `H`, `4` at `T_d`, `2` at `E_d`, `2^d − i + 3` at `V_{d,i}`. -/
def sizeBound : Rule → ℝ≥0∞
  | hub => 3
  | walk _ => 4
  | gate _ => 2
  | ladder d i => ((2 ^ d - i.1 + 3 : ℕ) : ℝ≥0∞)

theorem sum_mult_single {R S : Rule} {p : skeleton.Production R}
    (h : skeleton.mult R p = Finsupp.single S 1) (y : Rule → ℝ≥0∞) :
    ∑ T ∈ (skeleton.mult R p).support, (skeleton.mult R p T : ℝ≥0∞) * y T = y S := by
  rw [h, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
    Nat.cast_one, one_mul]

theorem sum_mult_zero {R : Rule} {p : skeleton.Production R} (h : skeleton.mult R p = 0)
    (y : Rule → ℝ≥0∞) :
    ∑ T ∈ (skeleton.mult R p).support, (skeleton.mult R p T : ℝ≥0∞) * y T = 0 := by
  rw [h, Finsupp.support_zero, Finset.sum_empty]

theorem half_add_half (a b : ℝ≥0∞) : 2 * (2⁻¹ * a + 2⁻¹ * b) = a + b := by
  rw [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul, one_mul]

theorem one_add_meanMatrix_le_sizeBound :
    1 + skeleton.meanMatrix law.rows • sizeBound ≤ sizeBound := by
  intro R
  simp only [Pi.add_apply, Pi.one_apply]
  rw [meanMatrix_smul_apply]
  cases R with
  | hub =>
    rw [tsum_fintype, Fintype.sum_bool, sum_mult_single mult_hub_true, sum_mult_zero mult_hub_false,
      rows_hub, rows_hub, mul_zero, add_zero]
    have : (2 : ℝ≥0∞)⁻¹ * 4 = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    change 1 + 2⁻¹ * 4 ≤ 3
    rw [this]
    norm_num
  | walk d =>
    rw [tsum_fintype, Fintype.sum_bool, sum_mult_single (mult_walk_true d),
      sum_mult_single (mult_walk_false d), rows_walk, rows_walk]
    change 1 + (2⁻¹ * 4 + 2⁻¹ * 2) ≤ 4
    have h := half_add_half 4 2
    have h2 : 2⁻¹ * (4 : ℝ≥0∞) + 2⁻¹ * 2 = 3 := by
      have hne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
      rw [← ENNReal.mul_right_inj hne ENNReal.ofNat_ne_top, h]
      norm_num
    rw [h2]
    norm_num
  | gate d =>
    rw [tsum_fintype, Fintype.sum_bool, sum_mult_single (mult_gate_true d),
      sum_mult_zero (mult_gate_false d), mul_zero, add_zero, rows_gate_true]
    change 1 + gateProb d * ((2 ^ d - 0 + 3 : ℕ) : ℝ≥0∞) ≤ 2
    have h4 : (4 : ℝ≥0∞) ^ (d + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4' : (4 : ℝ≥0∞) ^ (d + 1) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have hle : gateProb d * ((2 ^ d - 0 + 3 : ℕ) : ℝ≥0∞) ≤ 1 := by
      rw [gateProb, ENNReal.inv_mul_le_iff h4 h4', mul_one]
      have hnat : 2 ^ d - 0 + 3 ≤ 4 ^ (d + 1) := by
        have h1 : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
        have h2 : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ]
        omega
      exact_mod_cast hnat
    calc 1 + gateProb d * ((2 ^ d - 0 + 3 : ℕ) : ℝ≥0∞) ≤ 1 + 1 := add_le_add le_rfl hle
      _ = 2 := by norm_num
  | ladder d i =>
    rw [tsum_fintype, Fintype.sum_unique, rows_ladder, one_mul]
    by_cases h : i.1 + 1 < 2 ^ d
    · rw [sum_mult_single (mult_ladder_of_lt h _)]
      change 1 + ((2 ^ d - (i.1 + 1) + 3 : ℕ) : ℝ≥0∞) ≤ ((2 ^ d - i.1 + 3 : ℕ) : ℝ≥0∞)
      have : 1 + (2 ^ d - (i.1 + 1) + 3) = 2 ^ d - i.1 + 3 := by omega
      exact_mod_cast this.le
    · rw [sum_mult_single (mult_ladder_of_not_lt h _)]
      change 1 + 3 ≤ ((2 ^ d - i.1 + 3 : ℕ) : ℝ≥0∞)
      have : 1 + 3 ≤ 2 ^ d - i.1 + 3 := by have := i.2; omega
      exact_mod_cast this

/-- **The caller's law has finite expected size**, bounded by `sizeBound`. Here the skeleton is
`LapsInfiniteSizeWitness.skeleton`. -/
theorem expectedSize_le (R : Rule) : skeleton.expectedSize law.rows R ≤ sizeBound R :=
  NonnegKernel.potential_le_of_le _ one_add_meanMatrix_le_sizeBound R

theorem sizeBound_ne_top (R : Rule) : sizeBound R ≠ ⊤ := by
  cases R <;> simp [sizeBound]

theorem hasFiniteExpectedSize_law : skeleton.HasFiniteExpectedSize law.rows := fun R =>
  ne_top_of_le_ne_top (sizeBound_ne_top R) (expectedSize_le R)

/-- **The caller's law is in `Lfc` at the unit charge**: strictly positive, of finite expected
charge. Here the skeleton is `LapsInfiniteSizeWitness.skeleton`. -/
theorem law_mem_lawsOfFiniteExpectedCharge :
    law ∈ skeleton.lawsOfFiniteExpectedCharge skeleton.unitCharge :=
  ⟨isPositiveLaw_law, fun R => by
    rw [expectedCharge_unitCharge]
    exact hasFiniteExpectedSize_law R⟩

theorem isFinishing_law : skeleton.IsFinishing law.rows :=
  isFinishing_of_hasFiniteExpectedSize law hasFiniteExpectedSize_law

theorem productive_skeleton : skeleton.Productive := by
  intro R
  have h : ∑' τ : skeleton.Derivation R, skeleton.derivMass law.rows τ ≠ 0 := by
    rw [tsum_derivMass, congrFun isFinishing_law R]
    exact one_ne_zero
  obtain ⟨τ⟩ : Nonempty (skeleton.Derivation R) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h (by rw [tsum_empty])
  exact isProductive_of_derivation _ τ

/-! ### The forced law at minimum `2`, width `1` -/

/-- **The setting**: minimum `2` and width `1` on every component, switch off. -/
def setting : Laps.DecoratedSkeleton skeleton where
  minimum _ := 2
  width _ := 1
  width_pos _ := Nat.one_pos
  switch := false

/-- The decorated table of the setting at the caller's law, from `H`. -/
abbrev ω := setting.table law.rows hub

/-- The rooted labelled copy by the labels, rooted at `H`. -/
abbrev copy := LabeledCopy.rootedCopy skeleton (fun _ => Laps.Label) hub

/-- The stay mass of the caller's law is nonzero at every cyclic rule. Here the skeleton is
`LapsInfiniteSizeWitness.skeleton`. -/
theorem hstay : ∀ R, skeleton.IsCyclicRule R → skeleton.stayMass law.rows R ≠ 0 :=
  fun _ h => Laps.DecoratedSkeleton.stayMass_ne_zero_of_isPositiveLaw isPositiveLaw_law h

/-- The decorated law of the setting. -/
abbrev decorated := setting.decoratedLaw law (fun R h _ => hstay R h) hub

theorem stayMass_hub : skeleton.stayMass law.rows hub = law.rows hub true := by
  have h1 : skeleton.IsStay (R := hub) true := isStay_of_mult mult_hub_true
  have h2 : ¬ skeleton.IsStay (R := hub) false := not_isStay_of_mult mult_hub_false
  rw [stayMass, tsum_fintype, Fintype.sum_bool]
  simp [Set.indicator, h1, h2]

theorem stayMass_gate (d : ℕ) : skeleton.stayMass law.rows (gate d) = law.rows (gate d) true := by
  have h1 : skeleton.IsStay (R := gate d) true := isStay_of_mult (mult_gate_true d)
  have h2 : ¬ skeleton.IsStay (R := gate d) false := not_isStay_of_mult (mult_gate_false d)
  rw [stayMass, tsum_fintype, Fintype.sum_bool]
  simp [Set.indicator, h1, h2]

theorem stayRow_self {R : Rule} {p : skeleton.Production R} (hp : skeleton.IsStay p)
    (hm : skeleton.stayMass law.rows R = law.rows R p) : skeleton.stayRow law.rows R p = 1 := by
  rw [stayRow_of_isStay _ hp, hm]
  have hpos := isPositiveLaw_law R p
  exact ENNReal.div_self hpos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((law.productionLaw R).coe_le_one p))

theorem one_le_ω_hub : 1 ≤ ω (some ⟨hub, (2, false)⟩) (Laps.constProduction (G := skeleton)
    (R := hub) true (1, false)) := by
  rw [show ω = setting.table law.rows hub from rfl, Laps.DecoratedSkeleton.table_some]
  have hk : Laps.DecoratedSkeleton.keptRow law.rows hub (2, false) true = 1 := by
    unfold Laps.DecoratedSkeleton.keptRow
    rw [if_pos ⟨by norm_num, isCyclicRule hub, isExitRule_hub⟩]
    exact stayRow_self (isStay_of_mult mult_hub_true) stayMass_hub
  have ht : Laps.DecoratedSkeleton.target (G := skeleton) hub (2, false) = 1 := by
    unfold Laps.DecoratedSkeleton.target
    rw [if_pos isExitRule_hub]
    rfl
  rw [hk, one_mul]
  have := setting.one_le_labelFactor_target mult_hub_true (isCyclicRule hub)
    (mem_component hub (walk 0)) (j := (2, false)) (by norm_num)
  rwa [ht] at this

theorem half_le_ω_walk (d : ℕ) (b : Bool) {S : Rule} (hb : skeleton.mult (walk d) b =
    Finsupp.single S 1) : 2⁻¹ ≤ ω (some ⟨walk d, (1, false)⟩)
      (Laps.constProduction (G := skeleton) (R := walk d) b (1, false)) := by
  rw [show ω = setting.table law.rows hub from rfl, Laps.DecoratedSkeleton.table_some]
  have hk : Laps.DecoratedSkeleton.keptRow law.rows (walk d) (1, false) b = 2⁻¹ := by
    unfold Laps.DecoratedSkeleton.keptRow
    rw [if_neg fun h => not_isExitRule_walk d h.2.2,
      if_neg fun h => h.1 (isCyclicRule (walk d)), rows_walk]
  have ht : Laps.DecoratedSkeleton.target (G := skeleton) (walk d) (1, false) = 1 := by
    unfold Laps.DecoratedSkeleton.target
    rw [if_neg (not_isExitRule_walk d)]
  rw [hk]
  have := setting.one_le_labelFactor_target hb (isCyclicRule (walk d))
    (mem_component (walk d) S) (j := (1, false)) (by norm_num)
  rw [ht] at this
  exact le_mul_of_one_le_right zero_le this

theorem one_le_ω_gate (d : ℕ) : 1 ≤ ω (some ⟨gate d, (1, false)⟩)
    (Laps.constProduction (G := skeleton) (R := gate d) true (0, false)) := by
  rw [show ω = setting.table law.rows hub from rfl, Laps.DecoratedSkeleton.table_some]
  have hk : Laps.DecoratedSkeleton.keptRow law.rows (gate d) (1, false) true = 1 := by
    unfold Laps.DecoratedSkeleton.keptRow
    rw [if_pos ⟨by norm_num, isCyclicRule (gate d), isExitRule_gate d⟩]
    exact stayRow_self (isStay_of_mult (mult_gate_true d)) (stayMass_gate d)
  have ht : Laps.DecoratedSkeleton.target (G := skeleton) (gate d) (1, false) = 0 := by
    unfold Laps.DecoratedSkeleton.target
    rw [if_pos (isExitRule_gate d)]
    rfl
  rw [hk, one_mul]
  have := setting.one_le_labelFactor_target (mult_gate_true d) (isCyclicRule (gate d))
    (mem_component (gate d) _) (j := (1, false)) (by norm_num)
  rwa [ht] at this

theorem one_le_ω_ladder (d : ℕ) (i : Fin (2 ^ d)) {S : Rule}
    (hb : skeleton.mult (ladder d i) () = Finsupp.single S 1) :
    1 ≤ ω (some ⟨ladder d i, (0, false)⟩)
      (Laps.constProduction (G := skeleton) (R := ladder d i) () (0, false)) := by
  rw [show ω = setting.table law.rows hub from rfl, Laps.DecoratedSkeleton.table_some,
    Laps.DecoratedSkeleton.keptRow_spent, rows_ladder,
    one_mul]
  exact setting.one_le_labelFactor_spent hb (isCyclicRule _) (mem_component _ S)

/-! ### The forced law finishes -/

/-- The tree total of the table at a spent copy is the caller's finishing mass, `1`. -/
theorem extinctionVector_spent (R : Rule) :
    copy.extinctionVector ω (some ⟨R, (0, false)⟩) = 1 := by
  rw [LabeledCopy.extinctionVector_rootedCopy_some]
  simp_rw [setting.fiberMass_spent law.rows hub
    (fun R _ S _ hS => absurd (mem_component R S) hS)]
  rw [tsum_derivMass, congrFun isFinishing_law R, Pi.one_apply]

theorem one_le_extinctionVector_gate (d : ℕ) :
    1 ≤ copy.extinctionVector ω (some ⟨gate d, (1, false)⟩) := by
  have h := Laps.le_extinctionVector_of_mult_eq_single hub ω (mult_gate_true d) (1, false)
    (0, false)
  rw [extinctionVector_spent, mul_one] at h
  exact (one_le_ω_gate d).trans h

theorem sum_le_extinctionVector_walk (N d : ℕ) :
    ∑ k ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤
      copy.extinctionVector ω (some ⟨walk d, (1, false)⟩) := by
  induction N generalizing d with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hstep := Laps.add_le_extinctionVector_of_mult_eq_single hub ω (mult_walk_false d)
      (mult_walk_true d) Bool.false_ne_true (1, false) (1, false) (1, false)
    refine le_trans ?_ hstep
    rw [add_comm]
    refine add_le_add ?_ ?_
    · rw [zero_add, pow_one]
      calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul' (half_le_ω_walk d false (mult_walk_false d))
            (one_le_extinctionVector_gate d)
    · calc ∑ k ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ (k + 1 + 1)
          = 2⁻¹ * ∑ k ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by rw [pow_succ, mul_comm]
        _ ≤ _ := mul_le_mul' (half_le_ω_walk d true (mult_walk_true d)) (ih (d + 1))

theorem one_le_extinctionVector_hub :
    1 ≤ copy.extinctionVector ω (some ⟨hub, (2, false)⟩) := by
  have hw : 1 ≤ copy.extinctionVector ω (some ⟨walk 0, (1, false)⟩) := by
    rw [← ENNReal.tsum_inv_two_pow_add_one]
    exact ENNReal.tsum_le_of_sum_range_le fun N => sum_le_extinctionVector_walk N 0
  have h := Laps.le_extinctionVector_of_mult_eq_single hub ω mult_hub_true (2, false) (1, false)
  exact le_trans (by simpa using mul_le_mul' one_le_ω_hub hw) h

theorem ω_root : ω none (ULift.up ((2 : ℕ), false)) = 1 := by
  change setting.startLaw hub (2, false) = 1
  unfold Laps.DecoratedSkeleton.startLaw Laps.DecoratedSkeleton.entryFactor
    Laps.DecoratedSkeleton.entryMin Laps.DecoratedSkeleton.entryWidth
  rw [if_pos (isCyclicRule hub), if_pos (isCyclicRule hub), if_pos (isCyclicRule hub)]
  change Laps.labelWindow false 2 1 (2, false) = 1
  rw [Laps.labelWindow_one, if_pos rfl]

/-- The decorated table finishes from the root. -/
theorem extinctionVector_root : copy.extinctionVector ω none = 1 := by
  refine le_antisymm (extinctionVector_le_one decorated none) ?_
  rw [LabeledCopy.extinctionVector_rootedCopy_none]
  refine le_trans ?_ (ENNReal.le_tsum ((2 : ℕ), false))
  rw [ω_root, one_mul]
  exact one_le_extinctionVector_hub

/-- **The forced law finishes**: its total mass is one. Here it is read from `H`, at the caller's
law, minimum `2`, width `1` and the switch off. -/
theorem tsum_forcedLaw : ∑' τ, setting.forcedLaw law.rows hub τ = 1 := by
  rw [Laps.DecoratedSkeleton.tsum_forcedLaw, extinctionVector_root]

/-! ### The forced law has infinite expected size -/

/-- The expected size of the decorated law on the copy. -/
abbrev E := copy.expectedSize decorated.rows

theorem E_eq (x : Option (Σ _ : Rule, Laps.Label)) :
    E x = 1 + (copy.meanMatrix ω • E) x :=
  congrFun (NonnegKernel.potential_eq (copy.meanMatrix decorated.rows) 1) x

theorem E_ladder (k d : ℕ) (i : Fin (2 ^ d)) (hi : i.1 + k + 1 = 2 ^ d) :
    ((k + 1 : ℕ) : ℝ≥0∞) ≤ E (some ⟨ladder d i, (0, false)⟩) := by
  induction k generalizing i with
  | zero =>
    rw [E_eq]
    simp
  | succ k ih =>
    have h : i.1 + 1 < 2 ^ d := by omega
    have hk := ih ⟨i.1 + 1, h⟩ (by simp only; omega)
    have hm := Laps.le_meanMatrix_smul_of_mult_eq_single hub ω (mult_ladder_of_lt h ()) (0, false)
      (0, false) E
    rw [E_eq]
    calc ((k + 1 + 1 : ℕ) : ℝ≥0∞) = 1 + ((k + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ 1 + 1 * E (some ⟨ladder d ⟨i.1 + 1, h⟩, (0, false)⟩) := by rw [one_mul]; gcongr
      _ ≤ 1 + (copy.meanMatrix ω • E) (some ⟨ladder d i, (0, false)⟩) :=
          add_le_add le_rfl (le_trans (mul_le_mul' (one_le_ω_ladder d i (mult_ladder_of_lt h ()))
            le_rfl) hm)

theorem E_gate (d : ℕ) : (2 : ℝ≥0∞) ^ d ≤ E (some ⟨gate d, (1, false)⟩) := by
  have hl := E_ladder (2 ^ d - 1) d (ladderStart d)
    (by have := Nat.two_pow_pos d; simp [ladderStart]; omega)
  rw [show 2 ^ d - 1 + 1 = 2 ^ d from Nat.sub_add_cancel (Nat.one_le_two_pow), Nat.cast_pow,
    Nat.cast_ofNat] at hl
  have hm := Laps.le_meanMatrix_smul_of_mult_eq_single hub ω (mult_gate_true d) (1, false)
    (0, false) E
  rw [E_eq]
  exact le_trans hl (le_trans (by simpa using mul_le_mul' (one_le_ω_gate d) le_rfl)
    (le_trans hm le_add_self))

theorem E_walk (N d : ℕ) : (N : ℝ≥0∞) * 2 ^ d ≤ 2 * E (some ⟨walk d, (1, false)⟩) := by
  induction N generalizing d with
  | zero => simp
  | succ N ih =>
    have hm := Laps.add_le_meanMatrix_smul_of_mult_eq_single hub ω (mult_walk_false d)
      (mult_walk_true d) Bool.false_ne_true (1, false) (1, false) (1, false) E
    have hge : 2⁻¹ * E (some ⟨gate d, (1, false)⟩) + 2⁻¹ * E (some ⟨walk (d + 1), (1, false)⟩) ≤
        E (some ⟨walk d, (1, false)⟩) := by
      rw [E_eq (some ⟨walk d, (1, false)⟩)]
      refine le_trans ?_ (le_trans hm le_add_self)
      exact add_le_add (mul_le_mul' (half_le_ω_walk d false (mult_walk_false d)) le_rfl)
        (mul_le_mul' (half_le_ω_walk d true (mult_walk_true d)) le_rfl)
    have h2 : E (some ⟨gate d, (1, false)⟩) + E (some ⟨walk (d + 1), (1, false)⟩) ≤
        2 * E (some ⟨walk d, (1, false)⟩) := by
      rw [← half_add_half]
      exact mul_le_mul' le_rfl hge
    have hih : (N : ℝ≥0∞) * 2 ^ d ≤ E (some ⟨walk (d + 1), (1, false)⟩) := by
      have := ih (d + 1)
      rw [pow_succ, mul_comm ((2 : ℝ≥0∞) ^ d) 2, ← mul_assoc, mul_comm (N : ℝ≥0∞) 2,
        mul_assoc] at this
      exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp this
    calc ((N + 1 : ℕ) : ℝ≥0∞) * 2 ^ d = 2 ^ d + (N : ℝ≥0∞) * 2 ^ d := by push_cast; ring
      _ ≤ E (some ⟨gate d, (1, false)⟩) + E (some ⟨walk (d + 1), (1, false)⟩) :=
          add_le_add (E_gate d) hih
      _ ≤ _ := h2

theorem E_walk_zero : E (some ⟨walk 0, (1, false)⟩) = ⊤ := by
  have h2 : 2 * E (some ⟨walk 0, (1, false)⟩) = ⊤ := by
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
    have := E_walk n 0
    rw [pow_zero, mul_one] at this
    exact absurd hn (not_lt.mpr this)
  rcases ENNReal.mul_eq_top.mp h2 with h | h
  · exact h.2
  · exact absurd h.1 ENNReal.ofNat_ne_top

theorem E_root : E none = ⊤ := by
  have hhub : E (some ⟨hub, (2, false)⟩) = ⊤ := by
    have hm := Laps.le_meanMatrix_smul_of_mult_eq_single hub ω mult_hub_true (2, false) (1, false) E
    rw [E_walk_zero] at hm
    rw [E_eq, eq_top_iff]
    refine le_trans ?_ le_add_self
    refine le_trans ?_ hm
    rw [ENNReal.mul_top (ne_of_gt (lt_of_lt_of_le one_pos one_le_ω_hub))]
  rw [E_eq, eq_top_iff]
  refine le_trans ?_ le_add_self
  rw [meanMatrix_smul_apply]
  refine le_trans ?_ (ENNReal.le_tsum (ULift.up ((2 : ℕ), false)))
  rw [LabeledCopy.rootedCopy_mult_none, ω_root, one_mul, Finsupp.support_single _ one_ne_zero,
    Finset.sum_singleton, Finsupp.single_eq_same, Nat.cast_one, one_mul]
  exact hhub.ge

/-- **The forced law has infinite expected size.** Here it is read from `H`, at the caller's law,
minimum `2`, width `1` and the switch off. -/
theorem tsum_forcedLaw_mul_nodeCount :
    ∑' τ, setting.forcedLaw law.rows hub τ * (τ.nodeCount : ℝ≥0∞) = ⊤ := by
  have h := setting.tsum_forcedLaw_mul_nodeCount_add law.rows hub
  have hq : copy.extinctionVector decorated.rows none = 1 := extinctionVector_root
  have he := tsum_derivMass_mul_nodeCount_eq decorated hq
  change _ + copy.extinctionVector ω none = ∑' τ', copy.derivMass decorated.rows τ' * _ at h
  rw [he, extinctionVector_root] at h
  have h' : ∑' τ, setting.forcedLaw law.rows hub τ * (τ.nodeCount : ℝ≥0∞) + 1 = ⊤ := by
    rw [h]
    exact E_root
  rcases ENNReal.add_eq_top.mp h' with h1 | h1
  · exact h1
  · exact absurd h1 ENNReal.one_ne_top

/-- **No share profile prices the decorated law under a charge floor**: at every charge of the
rooted labelled copy with a floor and every share profile, the pricing output at the solved charge
is not the decorated law's rows (a pricing output under a floor has finite expected size). -/
theorem pricingOutput_ne_decoratedLaw {γ : ∀ x, copy.Production x → ℝ≥0}
    (hfl : copy.HasChargeFloor γ) {m : ∀ x, copy.Production x → ℝ≥0∞} (hm : copy.IsShareProfile m) :
    copy.pricingOutput γ m (copy.chargedLfp γ m) ≠ decorated.rows := by
  intro h
  have hfin := (safe_pricing_finishing_of_hasChargeFloor
    (LabeledCopy.productive_rootedCopy (Φ := fun _ => Laps.Label) productive_skeleton hub) hm
    hfl).2.2.2.1 none
  rw [h] at hfin
  exact hfin E_root

/-- **Laps' forced law can finish at infinite expected size**: the witness law is strictly positive
where every rule has finitely many productions and of finite expected charge at the unit charge; the
component has infinitely many exit rules; at minimum `2`, width `1` and the switch off the forced
law from `H` finishes, its expected node count is infinite, and no share profile of the rooted
labelled copy prices the decorated law under a charge floor. -/
theorem forcedLaw_finishes_at_infinite_size :
    (∀ R, Finite (skeleton.Production R)) ∧ IsPositiveLaw law ∧
      law ∈ skeleton.lawsOfFiniteExpectedCharge skeleton.unitCharge ∧
      (skeleton.exitRuleSet hub).Infinite ∧
      ∑' τ, setting.forcedLaw law.rows hub τ = 1 ∧
      ∑' τ, setting.forcedLaw law.rows hub τ * (τ.nodeCount : ℝ≥0∞) = ⊤ ∧
      ∀ (γ : ∀ x, copy.Production x → ℝ≥0), copy.HasChargeFloor γ →
        ∀ m, copy.IsShareProfile m →
          copy.pricingOutput γ m (copy.chargedLfp γ m) ≠ decorated.rows :=
  ⟨finite_production, isPositiveLaw_law, law_mem_lawsOfFiniteExpectedCharge,
    exitRuleSet_infinite, tsum_forcedLaw, tsum_forcedLaw_mul_nodeCount,
    fun _ hfl _ hm => pricingOutput_ne_decoratedLaw hfl hm⟩

end LapsInfiniteSizeWitness

end CountableSkeleton

end PricedGrammars

end
