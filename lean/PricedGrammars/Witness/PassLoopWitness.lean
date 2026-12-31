/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStayBound
public import PricedGrammars.Sweep.StageDrawRepeats
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Sweep.Laps.ForcedStayDensity
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# Witness: an exit-free cycle through a branching production

On the grammar `X → ⟨X⟩⟨Y⟩ | ⟨Y⟩`, `Y → ⟨X⟩ | e` (rules `X = 0`, `Y = 1`) take rows `P` equal to
`(3/10, 7/10)` at `X` and `(1/2, 1/2)` at `Y`, and the Laps setting with minimum `L` on
the one cyclic component `{X, Y}`, width one and the switch off. This file proves the structure of
the grammar (one cyclic component, entered once from `X`; `X` exit-free, `Y` its exit rule; the
branching production of `X` lies on the exit-free cycle through `X`), that at every minimum `L ≥ 2`
the forced stays of a labelled derivation of positive likelihood are unbounded, and the value of the
base law's exponent.

## Main definitions

* `PassLoopWitness.skeleton` — the grammar; `PassLoopWitness.setting` — the setting at minimum
  `L`.
* `PassLoopWitness.theComponent` — the one cyclic component; `PassLoopWitness.lab` — the label `(m,
  off)` of a count `m ≤ L`; `PassLoopWitness.branchProduction` — the production `X → ⟨X⟩⟨Y⟩`.

## Main results

All results take the two rows above as hypotheses on `P`; properness, strict positivity and
subcriticality of these rows are proved (`PassLoopWitness.isProperLaw`,
`PassLoopWitness.isPositiveLaw`, `PassLoopWitness.isSubcriticalLaw`).

* `PassLoopWitness.pass_loop` — the cyclic components are `{{X, Y}}`; every derivation from `X`
  enters the component exactly once (`Skeleton.entryCount` summed over the component); `X` is
  exit-free; `Laps.NoFreshOnPassLoop` (no fresh reference on an exit-free cycle) fails at every
  cyclic component; and at every minimum `L ≥ 2` no `R` is a forced-stay bound
  (`Laps.IsForcedStayBound`) at these rows.
* `PassLoopWitness.base_value` — the law-level critical order of the base law from `X` lies in
  `[0.9692, 0.9693)`.
* On the way: `PassLoopWitness.poweredSum_eqs` (the powered system of the base law at every
  order `β ≥ 0`), `PassLoopWitness.poweredSum_eq_top_low` (divergence at the order `0.9692`) and
  `PassLoopWitness.poweredSum_ne_top_high` (finiteness at the order `0.96928`).

## Modeling decisions

* **The grammar is a literal.** Rules are `Fin 2`, each with two productions numbered in the
  order written; terminals are not modelled; the cost field is zero. The setting is a literal
  instance of `Laps.DecoratedSkeleton`, minimum `L` on the component containing `X`.
* **The rows are an argument.** The statements read the two rows of `P`; nothing here edits a
  row or a law. The base law is `Skeleton.derivationMeasure`, its exponent the law-level
  critical order `StageClock.lawCriticalOrder`, equal to the rows' critical order
  (`Skeleton.lawCriticalOrder_derivationMeasure`).
* **The base's exponent through the quadratic powered system.** The branching production
  `X → ⟨X⟩⟨Y⟩` makes the fixed-point system of the powered sums quadratic in `Y_β(X)`; at the
  lower endpoint a finite powered sum would be a real root of a quadratic whose discriminant is
  certified negative, at the upper one a real supersolution bounds the powered sum
  (`BatchCollision.poweredSum_le_of_poweredStep_le`). Powers `x^{p/q}` are bracketed through the
  integer powers `u^q` and `x^p` (`Real.le_rpow_div_natCast_of_pow_le`,
  `Real.rpow_div_natCast_le_of_pow_le`); the decimal endpoints are written as `k / 10000`.
* **Unbounded forced stays by construction.** At count `L ≥ 2` the production `X → ⟨X⟩⟨Y⟩` may hand
  the count `L` to `X` and the count `1` to `Y`, and a copy of the exit rule `Y` at a positive
  count makes one forced stay; repeating the production `n` times gives a labelled derivation of
  positive likelihood with at least `n` forced stays.

## Scope

This module is a witness: a hand-built grammar showing that the bounded forced-stay count of
`Laps.DecoratedSkeleton.exists_isForcedStayBound` fails, at every minimum `L ≥ 2`, without its
hypothesis `Laps.NoFreshOnPassLoop` (no fresh reference on an exit-free cycle); nothing here is a
result about every admissible grammar.

This is one grammar at one row assignment and one family of settings (width one, minimum on the one
component, switch off). The base value is a truncation interval, not the exact root. The forced-stay
statement is read at minimum `L ≥ 2`; at `L ≤ 1` it is not claimed. Nothing here says which settings
a search over settings installs on this grammar; the forced law's exponent is treated in
`PricedGrammars.Witness.PassLoopForcedOrderWitness`.

## Tags

forced law, decorated skeleton, forced stay, exit-free cycle, powered sum, critical order, witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter

namespace PricedGrammars

namespace PassLoopWitness

open Skeleton Condensation Laps

/-- **The pass-loop witness grammar** `X → ⟨X⟩⟨Y⟩ | ⟨Y⟩`, `Y → ⟨X⟩ | e`: rules `X = 0`, `Y = 1`,
productions numbered in the order written, terminals not modelled. -/
abbrev skeleton : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (R = 0 ∧ p.val = 0) ∨ (R = 0 ∧ p.val = 1 ∧ S = 1) ∨
      (R = 1 ∧ p.val = 0 ∧ S = 0) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The setting at minimum `L`** of the pass-loop witness grammar: minimum `L` on the component
containing `X`, `0` on every other component, width one everywhere, switch off. -/
def setting (L : ℕ) : DecoratedSkeleton skeleton :=
  ⟨fun C => if (0 : Fin 2) ∈ C.1 then L else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩

theorem refs_zero_zero : Refs skeleton 0 0 := ⟨0, by decide⟩

theorem refs_zero_one : Refs skeleton 0 1 := ⟨0, by decide⟩

theorem refs_one_zero : Refs skeleton 1 0 := ⟨0, by decide⟩

theorem reach_all (R S : Fin 2) : Condensation.ReachByStep skeleton R S := by
  have h01 : Condensation.ReachByStep skeleton 0 1 := Relation.TransGen.single refs_zero_one
  have h10 : Condensation.ReachByStep skeleton 1 0 := Relation.TransGen.single refs_one_zero
  fin_cases R <;> fin_cases S
  · exact Relation.TransGen.single refs_zero_zero
  · exact h01
  · exact h10
  · exact h10.trans h01

theorem component_eq (R : Fin 2) : component skeleton R = {0, 1} := by
  ext S
  rw [mem_component_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun _ => by fin_cases S <;> simp, fun _ => Or.inr ⟨reach_all _ _, reach_all _ _⟩⟩

theorem not_isAcyclicComponent (R : Fin 2) : ¬ IsAcyclicComponent skeleton R := by
  intro h
  have h2 := h.1
  rw [component_eq] at h2
  fin_cases R <;> revert h2 <;> decide

theorem cycComponents_eq : cycComponents skeleton = {{0, 1}} := by
  ext C
  rw [mem_cycComponents, Finset.mem_singleton]
  constructor
  · rintro ⟨R, -, rfl⟩
    exact component_eq R
  · rintro rfl
    exact ⟨0, not_isAcyclicComponent 0, component_eq 0⟩

theorem cycComponent_val (C : skeleton.CycComponent) : C.1 = {0, 1} := by
  have h := C.2
  simp only [cycComponents_eq, Finset.mem_singleton] at h
  exact h

theorem isStay (R : Fin 2) (p : skeleton.Production R) (h : ∃ S, skeleton.mult R p S ≠ 0) :
    IsStay skeleton R p := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, by rw [component_eq]; fin_cases S <;> simp, hS⟩

theorem isExitFree_zero : IsExitFree skeleton 0 := by
  refine ⟨not_isAcyclicComponent 0, fun ⟨p, hp⟩ => hp (isStay 0 p ⟨1, ?_⟩)⟩
  fin_cases p <;> decide

theorem not_isStay_one_one : ¬ IsStay skeleton 1 ⟨1, by decide⟩ := by
  rintro ⟨S, -, hS⟩
  fin_cases S <;> exact hS (by decide)

theorem isCyclicExitRule_one : IsCyclicExitRule skeleton 1 :=
  ⟨not_isAcyclicComponent 1, ⟨⟨1, by decide⟩, not_isStay_one_one⟩⟩

theorem mem_pair (S : Fin 2) : S ∈ ({0, 1} : Finset (Fin 2)) := by
  fin_cases S <;> simp

/-- The rows `(3/10, 7/10)` at `X` and `(1/2, 1/2)` at `Y` of the pass-loop witness grammar are
proper. -/
theorem isProperLaw {P : skeleton.ProdFun}
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) : skeleton.IsProperLaw P := by
  have hX' : ∀ e : Fin 2, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10 := hX
  have hY' : ∀ e : Fin 2, P 1 e = 1 / 2 := hY
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R
    · change 0 ≤ P 0 p; rw [hX']; split_ifs <;> norm_num
    · change 0 ≤ P 1 p; rw [hY']; norm_num
  · fin_cases R
    · change ∑ p : Fin 2, P 0 p = 1; simp [Fin.sum_univ_two, hX']; norm_num
    · change ∑ p : Fin 2, P 1 p = 1; simp [hY']

/-- **The rows are subcritical**: at `(3/10, 7/10)` and `(1/2, 1/2)` the vector `(10, 6)` is
strictly excessive for the mean matrix. -/
theorem isSubcriticalLaw {P : skeleton.ProdFun}
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) : skeleton.IsSubcriticalLaw P := by
  have hX' : ∀ e : Fin 2, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10 := hX
  have hY' : ∀ e : Fin 2, P 1 e = 1 / 2 := hY
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (d := ![10, 6]) (isProperLaw hX hY).1
    (fun R => by fin_cases R <;> norm_num) fun R => ?_
  simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Fin.sum_univ_two]
  fin_cases R <;> simp [hX', hY'] <;> norm_num

theorem entryCount_sum {R : Fin 2} (hR : R = 0) (τ : skeleton.Derivation R) :
    ∑ T ∈ ({0, 1} : Finset (Fin 2)), skeleton.entryCount {0, 1} T τ = 1 := by
  subst hR
  have hf : τ.uses.filter (fun q => ¬ q.1 = 0 ∧ ¬ q.1 = 1) = 0 :=
    Multiset.filter_eq_nil.2 fun q _ h => by
      obtain ⟨⟨S, hS⟩, _⟩ := q; interval_cases S <;> simp_all
  simp [entryCount, hf]

theorem not_noFreshOnPassLoop (C : skeleton.CycComponent) : ¬ NoFreshOnPassLoop skeleton C := by
  intro h
  have hC := cycComponent_val C
  refine h 0 (by rw [hC]; exact mem_pair 0) isExitFree_zero ⟨0, by decide⟩ ?_ 0 (by decide)
    isExitFree_zero Relation.ReflTransGen.refl
  rw [inComponentChildren, hC]
  decide

/-! ### The base law's powered system -/

theorem poweredStep_zero {P : skeleton.ProdFun}
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (β : ℝ) (Y : Fin 2 → ℝ≥0∞) :
    skeleton.poweredStep P β Y 0 =
      ENNReal.ofReal (3 / 10) ^ β * (Y 0 * Y 1) + ENNReal.ofReal (7 / 10) ^ β * Y 1 := by
  have hX' : ∀ e : Fin 2, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10 := hX
  rw [poweredStep_apply _ _ _ _]
  change ∑ p : Fin 2, _ = _
  simp [Fin.sum_univ_two, Fin.prod_univ_two, hX']

theorem poweredStep_one {P : skeleton.ProdFun} (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2)
    (β : ℝ) (Y : Fin 2 → ℝ≥0∞) :
    skeleton.poweredStep P β Y 1 =
      ENNReal.ofReal (1 / 2) ^ β * Y 0 + ENNReal.ofReal (1 / 2) ^ β := by
  have hY' : ∀ e : Fin 2, P 1 e = 1 / 2 := hY
  rw [poweredStep_apply _ _ _ _]
  change ∑ p : Fin 2, _ = _
  simp [Fin.sum_univ_two, Fin.prod_univ_two, hY']

/-- **The powered system of the base law.** On the pass-loop witness grammar `X → ⟨X⟩⟨Y⟩ | ⟨Y⟩`,
`Y → ⟨X⟩ | e`, with the rows `(3/10, 7/10)` at `X` and `(1/2, 1/2)` at `Y`, at every
order `β ≥ 0` the powered sums `s` from `X` and `t` from `Y` satisfy `s = (3/10)^β·s·t + (7/10)^β·t`
and `t = (1/2)^β·s + (1/2)^β` in `[0, ∞]`. -/
theorem poweredSum_eqs {P : skeleton.ProdFun}
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) {β : ℝ} (hβ : 0 ≤ β) :
    skeleton.poweredSum P β 0 = ENNReal.ofReal (3 / 10) ^ β *
        (skeleton.poweredSum P β 0 * skeleton.poweredSum P β 1) +
      ENNReal.ofReal (7 / 10) ^ β * skeleton.poweredSum P β 1 ∧
    skeleton.poweredSum P β 1 = ENNReal.ofReal (1 / 2) ^ β * skeleton.poweredSum P β 0 +
      ENNReal.ofReal (1 / 2) ^ β := by
  have h := BatchCollision.poweredStep_poweredSum P (isProperLaw hX hY) hβ
  exact ⟨by rw [← poweredStep_zero hX, h], by rw [← poweredStep_one hY, h]⟩

set_option exponentiation.threshold 30000 in
/-- At the rows `(3/10, 7/10)` of `X` and `(1/2, 1/2)` of `Y`, the powered sum from `X` diverges at
the order `0.9692`. -/
theorem poweredSum_eq_top_low {P : skeleton.ProdFun}
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) :
    skeleton.poweredSum P (9692 / 10000) 0 = ⊤ := by
  set β : ℝ := 9692 / 10000 with hβ
  obtain ⟨h0, h1⟩ := poweredSum_eqs hX hY (β := β) (by norm_num)
  by_contra htop
  have hb0 : ENNReal.ofReal (7 / 10) ^ β ≠ 0 := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have htop1 : skeleton.poweredSum P β 1 ≠ ⊤ := by
    intro h
    refine htop (eq_top_iff.2 ?_)
    calc ⊤ = ENNReal.ofReal (7 / 10) ^ β * skeleton.poweredSum P β 1 := by
          rw [h, ENNReal.mul_top hb0]
      _ ≤ _ := by rw [h0]; exact le_add_self
  set t := (skeleton.poweredSum P β 0).toReal with ht
  set u := (skeleton.poweredSum P β 1).toReal with hu
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have e0 : skeleton.poweredSum P β 0 = ENNReal.ofReal t := (ENNReal.ofReal_toReal htop).symm
  have e1 : skeleton.poweredSum P β 1 = ENNReal.ofReal u := (ENNReal.ofReal_toReal htop1).symm
  set A := (3 / 10 : ℝ) ^ β with hA
  set B := (7 / 10 : ℝ) ^ β with hB
  set C := (1 / 2 : ℝ) ^ β with hC
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  rw [e0, e1, ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num),
    ← ENNReal.ofReal_mul ht0,
    ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul hB0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_eq_ofReal_iff ht0 (by positivity)] at h0
  rw [e0, e1, ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_mul hC0,
    ← ENNReal.ofReal_add (by positivity) hC0,
    ENNReal.ofReal_eq_ofReal_iff hu0 (by positivity)] at h1
  have hβq : β = ((2423 : ℕ) : ℝ) / ((2500 : ℕ) : ℝ) := by rw [hβ]; norm_num
  have ha : 31133353 / 10 ^ 8 ≤ A := by
    rw [hA, hβq]
    exact Real.le_rpow_div_natCast_of_pow_le (by norm_num) (by norm_num) 2423
      (by norm_num : (2500 : ℕ) ≠ 0) (by norm_num)
  have hb : 70773229 / 10 ^ 8 ≤ B := by
    rw [hB, hβq]
    exact Real.le_rpow_div_natCast_of_pow_le (by norm_num) (by norm_num) 2423
      (by norm_num : (2500 : ℕ) ≠ 0) (by norm_num)
  have hc : 51078921 / 10 ^ 8 ≤ C := by
    rw [hC, hβq]
    exact Real.le_rpow_div_natCast_of_pow_le (by norm_num) (by norm_num) 2423
      (by norm_num : (2500 : ℕ) ≠ 0) (by norm_num)
  -- the quadratic `A C t² − s t + B C = 0` with `s = 1 − C (A + B)`
  set s := 1 - C * (A + B) with hs
  have hq : A * C * t ^ 2 - s * t + B * C = 0 := by
    rw [hs]; rw [h1] at h0; linear_combination (-1 : ℝ) * h0
  have hsle : s ≤ 1 - 51078921 / 10 ^ 8 * (31133353 / 10 ^ 8 + 70773229 / 10 ^ 8) := by
    rw [hs]; nlinarith
  have hBC : 0 < B * C := by
    have : 0 < B := by positivity
    have : 0 < C := by positivity
    positivity
  have hs0 : 0 < s := by
    by_contra hneg'
    have hneg := not_lt.1 hneg'
    nlinarith [mul_nonneg (mul_nonneg hA0 hC0) (sq_nonneg t), mul_nonneg ht0 (neg_nonneg.2 hneg)]
  have hdisc : 4 * (A * C) * (B * C) ≤ s ^ 2 := by
    nlinarith [sq_nonneg (2 * (A * C) * t - s)]
  have hlow : 4 * (31133353 / 10 ^ 8 * (51078921 / 10 ^ 8)) * (70773229 / 10 ^ 8 *
      (51078921 / 10 ^ 8)) ≤ 4 * (A * C) * (B * C) := by
    have h1' : 31133353 / 10 ^ 8 * (51078921 / 10 ^ 8) ≤ A * C :=
      mul_le_mul ha hc (by norm_num) hA0
    have h2' : 70773229 / 10 ^ 8 * (51078921 / 10 ^ 8) ≤ B * C :=
      mul_le_mul hb hc (by norm_num) hB0
    have := mul_le_mul h1' h2' (by norm_num) (by positivity)
    linarith
  have hs2 : s ^ 2 ≤ (1 - 51078921 / 10 ^ 8 * (31133353 / 10 ^ 8 + 70773229 / 10 ^ 8)) ^ 2 :=
    pow_le_pow_left₀ hs0.le hsle 2
  norm_num at hlow hs2
  linarith

set_option exponentiation.threshold 30000 in
/-- The powered sum from `X` is finite at the order `0.96928`. Here `P` has the rows `(3/10,
7/10)` at `X` and `(1/2, 1/2)` at `Y`. -/
theorem poweredSum_ne_top_high {P : skeleton.ProdFun}
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) :
    skeleton.poweredSum P (3029 / 3125) 0 ≠ ⊤ := by
  set β : ℝ := 3029 / 3125 with hβ
  have hβq : β = ((3029 : ℕ) : ℝ) / ((3125 : ℕ) : ℝ) := by rw [hβ]; norm_num
  set A := (3 / 10 : ℝ) ^ β with hA
  set B := (7 / 10 : ℝ) ^ β with hB
  set C := (1 / 2 : ℝ) ^ β with hC
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  have ha : A ≤ 31130358 / 10 ^ 8 := by
    rw [hA, hβq]
    exact Real.rpow_div_natCast_le_of_pow_le (by norm_num) (by norm_num) 3029
      (by norm_num : (3125 : ℕ) ≠ 0) (by norm_num)
  have hb : B ≤ 70771213 / 10 ^ 8 := by
    rw [hB, hβq]
    exact Real.rpow_div_natCast_le_of_pow_le (by norm_num) (by norm_num) 3029
      (by norm_num : (3125 : ℕ) ≠ 0) (by norm_num)
  have hc : C ≤ 51076092 / 10 ^ 8 := by
    rw [hC, hβq]
    exact Real.rpow_div_natCast_le_of_pow_le (by norm_num) (by norm_num) 3029
      (by norm_num : (3125 : ℕ) ≠ 0) (by norm_num)
  set t : ℝ := 15079 / 10000 with ht
  set u : ℝ := 51076092 / 10 ^ 8 * (t + 1) with hu
  have hle : skeleton.poweredSum P β ≤ ![ENNReal.ofReal t, ENNReal.ofReal u] := by
    refine BatchCollision.poweredSum_le_of_poweredStep_le P (isProperLaw hX hY)
      (by norm_num) fun R => ?_
    fin_cases R
    · change skeleton.poweredStep P β _ 0 ≤ ENNReal.ofReal t
      rw [poweredStep_zero hX]
      change ENNReal.ofReal (3 / 10) ^ β * (ENNReal.ofReal t * ENNReal.ofReal u) +
        ENNReal.ofReal (7 / 10) ^ β * ENNReal.ofReal u ≤ ENNReal.ofReal t
      rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul hB0,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hu0 : 0 ≤ u := by positivity
      have htu : 0 ≤ t * u := by positivity
      calc A * (t * u) + B * u ≤ 31130358 / 10 ^ 8 * (t * u) + 70771213 / 10 ^ 8 * u :=
            add_le_add (mul_le_mul_of_nonneg_right ha htu) (mul_le_mul_of_nonneg_right hb hu0)
        _ ≤ t := by rw [hu, ht]; norm_num
    · change skeleton.poweredStep P β _ 1 ≤ ENNReal.ofReal u
      rw [poweredStep_one hY]
      change ENNReal.ofReal (1 / 2) ^ β * ENNReal.ofReal t + ENNReal.ofReal (1 / 2) ^ β ≤
        ENNReal.ofReal u
      rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_mul hC0,
        ← ENNReal.ofReal_add (by positivity) hC0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hu]
      nlinarith
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle 0)

/-- **The base's exponent**: on the pass-loop witness grammar, for the rows `(3/10, 7/10)` at `X`
and `(1/2, 1/2)` at `Y`, the law-level critical order of the base law from `X` lies in
`[0.9692, 0.9693)`. -/
theorem base_value (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) :
    ((9692 / 10000 : ℝ) : EReal) ≤
        StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) ∧
      StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) <
        ((9693 / 10000 : ℝ) : EReal) := by
  rw [lawCriticalOrder_derivationMeasure hPp (isSubcriticalLaw hX hY), criticalOrder_eq]
  have hmem : ((3029 / 3125 : ℝ) : EReal) ∈
      (fun k : ℝ => (k : EReal)) '' {k : ℝ | skeleton.poweredSum P k 0 ≠ ⊤} :=
    ⟨3029 / 3125, poweredSum_ne_top_high hX hY, rfl⟩
  refine ⟨le_sInf ?_, (sInf_le hmem).trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))⟩
  rintro _ ⟨β, hβ, rfl⟩
  refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun h => hβ (eq_top_iff.2 ?_))
  rw [← poweredSum_eq_top_low hX hY]
  exact poweredSum_antitone_of_isProperLaw hPp 0 h.le

/-! ### The rows and the setting -/

/-- The rows `(3/10, 7/10)` at `X` and `(1/2, 1/2)` at `Y` of the pass-loop witness grammar are
strictly positive. -/
theorem isPositiveLaw {P : skeleton.ProdFun}
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) : skeleton.IsPositiveLaw P := by
  have hX' : ∀ e : Fin 2, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10 := hX
  have hY' : ∀ e : Fin 2, P 1 e = 1 / 2 := hY
  intro R p
  fin_cases R
  · change 0 < P 0 p; rw [hX']; split_ifs <;> norm_num
  · change 0 < P 1 p; rw [hY']; norm_num

/-- The one cyclic component of the pass-loop witness grammar, as an element of
`Skeleton.CycComponent`. -/
def theComponent : skeleton.CycComponent := ⟨{0, 1}, by
    rw [cycComponents_eq]; exact Finset.mem_singleton_self _⟩

theorem cycComponent_eq (C : skeleton.CycComponent) : C = theComponent := Subtype.ext
    (cycComponent_val
    C)

variable (L : ℕ)

theorem minimum_eq (C : skeleton.CycComponent) : (setting L).minimum C = L := by
  simp [setting, cycComponent_val C]

theorem bound_eq : (setting L).bound = L := by
  refine le_antisymm (Finset.sup_le fun C _ => ?_) ?_
  · rw [minimum_eq]; simp [setting]
  · refine le_trans ?_ (Finset.le_sup (f := fun C : skeleton.CycComponent =>
      (setting L).minimum C + (setting L).width C - 1) (Finset.mem_univ theComponent))
    rw [minimum_eq]
    simp [setting]

theorem entryMin_eq (S : Fin 2) : (setting L).entryMin S = L := by
  unfold DecoratedSkeleton.entryMin
  rw [dif_neg (not_isAcyclicComponent S), minimum_eq]

theorem lt_bound {m : ℕ} (hm : m ≤ L) : m < (setting L).bound + 1 := by
  rw [bound_eq]; omega

/-- The label `(m, off)` at the setting of minimum `L` of the pass-loop witness grammar, for a count
`m ≤ L`. -/
def lab {m : ℕ} (hm : m ≤ L) : (setting L).Label := (⟨m, lt_bound L hm⟩, false)

theorem entryFactor_ne_zero (S : Fin 2) : (setting L).entryFactor S (lab L le_rfl) ≠ 0 := by
  unfold DecoratedSkeleton.entryFactor
  rw [labelWindow_ne_zero_iff, entryMin_eq, DecoratedSkeleton.entryWidth_eq_one (fun _ => rfl)]
  simp [lab]

theorem not_hasExit_zero : ¬ HasExit skeleton 0 := isExitFree_zero.2

theorem keptSet_zero (j : (setting L).Label) : (setting L).keptSet 0 j = Finset.univ := by
  rw [DecoratedSkeleton.keptSet_eq_ite_keptCandidates]
  unfold DecoratedSkeleton.keptCandidates
  simp [not_hasExit_zero, not_isAcyclicComponent]

/-! ### Forced stays without bound -/

theorem exists_prob_ne_zero {P : skeleton.ProdFun}
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) (x : Σ _ : Fin 2, (setting L).Label) :
    ∃ u : (setting L).replicate.Derivation x, u.prob ((setting L).rows P) ≠ 0 := by
  have hPp := isProperLaw hX hY
  obtain ⟨u, hu⟩ := exists_prob_pos (DecoratedSkeleton.isProperLaw_rows (σ := setting L) hPp.1)
    (DecoratedSkeleton.isSubcriticalLaw_rows hPp (isSubcriticalLaw hX hY)) x
  exact ⟨u, hu.ne'⟩

theorem one_le_forcedStayCount_one (j : (setting L).Label) (hj : (j.1 : ℕ) ≠ 0)
    (w : (setting L).replicate.Derivation ⟨1, j⟩) :
    1 ≤ forcedStayCount (setting L) {0, 1} w := by
  cases w with
  | node e ch =>
    rw [DecoratedSkeleton.forcedStayCount_node, if_pos ⟨mem_pair 1, isCyclicExitRule_one, hj⟩]
    omega

/-- The production `X → ⟨X⟩⟨Y⟩` of the pass-loop witness grammar. -/
def branchProduction : skeleton.Production 0 := ⟨0, by decide⟩

theorem exists_forcedStayCount_ge {P : skeleton.ProdFun} (hL : 2 ≤ L)
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) (n : ℕ) :
    ∃ u : (setting L).replicate.Derivation ⟨0, lab L le_rfl⟩,
      u.prob ((setting L).rows P) ≠ 0 ∧ n ≤ forcedStayCount (setting L) {0, 1} u := by
  induction n with
  | zero =>
    obtain ⟨u, hu⟩ := exists_prob_ne_zero L hX hY ⟨0, lab L le_rfl⟩
    exact ⟨u, hu, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨u, hu, hn⟩ := ih
    obtain ⟨w, hw⟩ := exists_prob_ne_zero L hX hY ⟨1, lab L (by omega : 1 ≤ L)⟩
    have hw1 : 1 ≤ forcedStayCount (setting L) {0, 1} w :=
      one_le_forcedStayCount_one L _ (by simp [lab]) w
    let c : ReplicatingDuplication.ValueTuple skeleton (fun _ => (setting L).Label) branchProduction
        :=
      fun o => if o.1 = 0 then lab L le_rfl else lab L (by omega : 1 ≤ L)
    have key : ∀ o : Σ S, Fin (skeleton.mult 0 branchProduction S),
        ∃ v : (setting L).replicate.Derivation ⟨o.1, c o⟩,
          v.prob ((setting L).rows P) ≠ 0 ∧ (o.1 = 0 → n ≤ forcedStayCount (setting L) {0, 1} v) ∧
            (o.1 = 1 → 1 ≤ forcedStayCount (setting L) {0, 1} v) := by
      rintro ⟨S, i⟩
      fin_cases S
      · exact ⟨u, hu, fun _ => hn, fun h => absurd h (by simp)⟩
      · exact ⟨w, hw, fun h => absurd h (by simp), fun _ => hw1⟩
    choose g hg using key
    let c' := (Equiv.piCongrLeft (fun z : (Σ y, Fin ((setting L).replicate.mult
      ⟨0, lab L le_rfl⟩ ⟨branchProduction, c⟩ y)) => (setting L).replicate.Derivation z.1)
      (ReplicatingAnnotation.occEquiv (Φ := fun _ => (setting L).Label) (lab L le_rfl) c)) g
    have hc' : ∀ o, c' (ReplicatingAnnotation.occEquiv (Φ := fun _ => (setting L).Label)
        (lab L le_rfl) c o) = g o := fun o => Equiv.piCongrLeft_apply_apply _ _ _ _
    refine ⟨Derivation.node (⟨branchProduction, c⟩ : (setting L).replicate.Production ⟨0, lab L
        le_rfl⟩)
      fun y k => c' ⟨y, k⟩, ?_, ?_⟩
    · rw [ReplicatingAnnotation.prob_node_eq_mul_prod_occEquiv]
      simp only [hc']
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun o _ => (hg o).1)
      refine ((DecoratedSkeleton.rows_pos_iff (isPositiveLaw hX hY) _ _).2 ⟨?_, ?_⟩).ne'
      · rw [keptSet_zero]; exact Finset.mem_univ _
      · refine ⟨some (⟨0, ⟨0, by decide⟩⟩ : Σ S, Fin (skeleton.mult 0 branchProduction S)),
          (setting L).mem_designations_some.2
          (Or.inr ⟨not_isAcyclicComponent 0, by simp [lab]; omega, by
              rw [component_eq]; exact mem_pair 0⟩),
          fun o => ?_⟩
        obtain ⟨S, i⟩ := o
        have hi : (i : ℕ) = 0 := by
          have := i.2; fin_cases S <;> simp [branchProduction] at this <;> omega
        have htarget : (setting L).target 0 (lab L le_rfl) = L := by
          simp [DecoratedSkeleton.target, not_hasExit_zero, lab]
        unfold DecoratedSkeleton.occFactor
        rw [if_neg (not_isAcyclicComponent 0), if_pos (by rw [component_eq]; exact mem_pair S),
          if_neg (by simp [lab]; omega)]
        fin_cases S
        · obtain rfl : i = ⟨0, by simp [branchProduction]⟩ := Fin.ext hi
          split_ifs with h
          · change labelWindow false ((setting L).target 0 (lab L le_rfl)) 1 (lab L le_rfl) ≠ 0
            rw [htarget, labelWindow_ne_zero_iff]
            simp [lab]
          · exact (h rfl).elim
        · rw [if_neg (by simp)]
          change labelWindow false 0 L (lab L (by omega : 1 ≤ L)) ≠ 0
          rw [labelWindow_ne_zero_iff]
          simp [lab]
          omega
    · rw [DecoratedSkeleton.forcedStayCount_node (σ := setting L) {0, 1}
        (⟨branchProduction, c⟩ : (setting L).replicate.Production ⟨0, lab L le_rfl⟩) (fun y k => c'
            ⟨y, k⟩)]
      rw [← (ReplicatingAnnotation.occEquiv (Φ := fun _ => (setting L).Label)
        (lab L le_rfl) c).sum_comp]
      simp only [hc']
      rw [show (Finset.univ : Finset (Σ S, Fin (skeleton.mult 0 branchProduction S))) =
        {⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩} by decide, Finset.sum_pair (by decide)]
      have h0 := (hg ⟨0, ⟨0, by decide⟩⟩).2.1 rfl
      have h1 := (hg ⟨1, ⟨0, by decide⟩⟩).2.2 rfl
      exact (Nat.add_le_add h0 h1).trans le_add_self

/-- **The grammar breaks the exit-free-cycle clause.** One cyclic component `{X, Y}`, entered
exactly once on every derivation from `X`; `X` is exit-free; the condition of no fresh reference on
an exit-free cycle (`Laps.NoFreshOnPassLoop`) fails at the component; and at every minimum `L ≥ 2`
no forced-stay bound holds at the stated rows: labelled derivations of positive likelihood carry
arbitrarily many forced stays. Here the grammar is the pass-loop witness grammar `X → ⟨X⟩⟨Y⟩ | ⟨Y⟩`,
`Y → ⟨X⟩ | e`, the rows of `P` are `(3/10, 7/10)` at `X` and `(1/2, 1/2)` at `Y`, and the setting
has minimum `L`, width one and the switch off. -/
theorem pass_loop (P : skeleton.ProdFun)
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) :
    cycComponents skeleton = {{0, 1}} ∧
    (∀ τ : skeleton.Derivation 0,
      ∑ T ∈ ({0, 1} : Finset (Fin 2)), skeleton.entryCount {0, 1} T τ = 1) ∧
    IsExitFree skeleton 0 ∧
    (∀ C : skeleton.CycComponent, ¬ NoFreshOnPassLoop skeleton C) ∧
    ∀ L : ℕ, 2 ≤ L → ∀ R : skeleton.CycComponent → ℕ, ¬ IsForcedStayBound (setting L) P R := by
  refine ⟨cycComponents_eq, entryCount_sum rfl, isExitFree_zero, not_noFreshOnPassLoop,
    fun L hL R hR => ?_⟩
  obtain ⟨u, hu, hn⟩ := exists_forcedStayCount_ge L hL hX hY (R theComponent + 1)
  have := hR theComponent 0 (mem_pair 0) (lab L le_rfl) (entryFactor_ne_zero L 0) u hu
  change forcedStayCount (setting L) {0, 1} u ≤ R theComponent at this
  omega

end PassLoopWitness

end PricedGrammars
