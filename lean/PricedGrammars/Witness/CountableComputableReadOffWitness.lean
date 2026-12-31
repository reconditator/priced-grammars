/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Witness.CountableComputablePresentationWitness
import Mathlib.Computability.Halting
import PricedGrammars.Countable.ChainCoreRuleSet
import PricedGrammars.Countable.ComputableReadOff
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Witness.CountableExactnessHaltingWitness
import PricedGrammars.Witness.CountableHarmonicPartHaltingWitness

/-!
# Witness: on a computable presentation the read-off is not computable, even at the unit charge

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩` (the skeleton `passStop`, productive
and with finitely many productions at every rule) is presented over the codes `c` of partial
recursive functions, at the unit charge. The law at the code `c` stops at `R_n` with probability
`1/2` while `c` has not halted on input `0` by step `n`; from the first halting step `T` on it
stops with probability `2^{-(T+2)}`. Its rows are named by fraction codes computable in the code
and the rule, it is strictly positive, and its expected charge is finite at every rule: `2` at
every rule where the code never halts, and at least `4` at `R_0` where it halts, since from `R_T`
the expected charge is `2^{T+2}` and `R_T` is reached with probability `2^{-T}`. The two laws agree
up to the halting step, so no finite reading of the presentation separates them.

The exact read-off at the stop production of `R_0` is `Q(a)·γ(a)/Γ̄(R_0)`: `1/4` where the code
never halts and at most `1/8` where it halts. It is upper semicomputable (as at every terminal
production, `CountableSkeleton.ComputablePresentation.isUpperSemicomputable_chartInv_of_isTerminal`)
and not lower semicomputable in the code; the read-off at the pass production, one minus it, is
lower and not upper semicomputable. So no computable modulus for the partial sums of the expected
charge exists on this family.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.ComputableReadOffWitness`.

* `stepsBeforeHalt` — the number of steps before the halt, counted up to `n`.
* `stopExponent`, `stopProb` — the stop exponent `e` and the stop probability `2^{-e}` at `R_n`.
* `law` — the law on the pass/stop chain at a code.

## Main results

* `readOff_not_isLowerSemicomputable` — the witness in one statement: the unit charge and the law
  are computable rows of the presented chain; the chain is productive; the law is strictly
  positive and of finite expected charge at every code; the expected charge at `R_0` is `2` where
  the code never halts and at least `4` where it halts; the read-off at the stop production of
  `R_0` is `1/4`, resp. at most `1/8`; the read-off at the stop production is upper and not lower
  semicomputable; the read-off at the pass production is lower and not upper semicomputable; no
  computable modulus for the partial sums of the expected charge exists.
* `expectedCharge_of_not_dom`, `four_le_expectedCharge_of_dom` — the two expected charges.
* `chartInv_false_add_chartInv_true` — the two read-offs at a rule sum to one.

## Modeling decisions

* **A family over the codes** on input `0`, as in
  `PricedGrammars.CountableSkeleton.EnumeratedFloorCodeWitness`; the reduction is to the
  complement of the halting problem, which is not recursively enumerable. The first halting step
  is at least `1` (`HarmonicPartHaltingWitness.exists_firstHalt`), so the row at `R_0` is the same
  at every code.
* **The read-off is `CountableSkeleton.chartInv`**, the exact read-off of the law at its own
  expected charge. The unit charge is a charge floor and the skeleton is productive: neither a
  floor nor productivity makes the read-off computable.
* **The rows read the halting step.** The stop probability at `R_n` after the halt depends on the
  first halting step `T`, which `stepsBeforeHalt` computes from the steps up to `n`.

## Scope

This module is a witness: one hand-built chain grammar and one family of laws; nothing here is a
result about every admissible grammar. The positive half, under a computable modulus for the
partial sums of the expected charge, is
`CountableSkeleton.ComputablePresentation.isComputable_chartInv_of_modulus`. No level of the
arithmetical hierarchy is stated.

## Tags

witness, countable skeleton, computable presentation, pass/stop chain, read-off, expected charge,
halting problem, lower semicomputable, upper semicomputable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Finset

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputableReadOffWitness

open Nat.Partrec

open HaltingChainWitness (halted)


open ComputablePresentationWitness (passStopComputablePresentation)

/-- **The steps before the halt** of the code `c` on input `0`, counted up to `n`: the number of
steps `t < n` by which `c` has not halted. -/
def stepsBeforeHalt (c : Code) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0 (fun t s ↦ bif halted c 0 t then s else t + 1) n

/-- **The stop exponent** at `R_n`: `1` while the code `c` has not halted on input `0` by step
`n`, and `T + 2` from its first halting step `T` on. -/
def stopExponent (c : Code) (n : ℕ) : ℕ :=
  bif halted c 0 n then stepsBeforeHalt c n + 2 else 1

/-- **The stop probability** `2^{-e}` at `R_n`, `e` the stop exponent. -/
def stopProb (c : Code) (n : ℕ) : ℝ≥0∞ := 2⁻¹ ^ stopExponent c n

/-- Every stop probability is at most one. -/
theorem stopProb_le_one (c : Code) (n : ℕ) : stopProb c n ≤ 1 :=
  pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two)

/-- **The law** on the pass/stop chain at the code `c`: at `R_n` it stops (`a`) with the stop
probability and passes with the rest. -/
def law (c : Code) : passStop.ProperLaw where
  productionLaw n := ⟨fun b ↦ if b then 1 - stopProb c n else stopProb c n,
    ENNReal.summable.hasSum_iff.mpr (by
      rw [tsum_bool]
      simp only [Bool.false_eq_true, if_false, if_true]
      exact add_tsub_cancel_of_le (stopProb_le_one c n))⟩

/-- The rows of the law at `R_n`: the pass probability `1 − 2^{-e}` and the stop probability
`2^{-e}`, `e` the stop exponent. Here, on the pass/stop chain, the law at the code `c` is `law c`.
-/
theorem law_rows (c : Code) (n : ℕ) (b : passStop.Production n) :
    (law c).rows n b = if b then 1 - stopProb c n else stopProb c n := rfl

/-! ### The rows are a computable row -/

/-- The steps before the halt are computable in the code and the stage. -/
theorem computable₂_stepsBeforeHalt : Computable₂ stepsBeforeHalt := by
  have hh := ExactnessHaltingWitness.computable₂_halted 0
  have := Computable.nat_rec (σ := ℕ) (f := fun q : Code × ℕ ↦ q.2) (g := fun _ ↦ 0)
    (h := fun q (ts : ℕ × ℕ) ↦ bif halted q.1 0 ts.1 then ts.2 else ts.1 + 1) Computable.snd
    (Computable.const 0) (Computable.cond (hh.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd)
      (Computable.succ.comp (Computable.fst.comp Computable.snd))).to₂
  exact this

/-- The stop exponent is computable in the code and the rule. -/
theorem computable₂_stopExponent : Computable₂ stopExponent :=
  (Computable.cond ((ExactnessHaltingWitness.computable₂_halted 0).comp Computable.fst
    Computable.snd) (Computable.succ.comp (Computable.succ.comp computable₂_stepsBeforeHalt))
    (Computable.const 1)).to₂

/-- **The rows of the law are a computable row** of the presented pass/stop chain over the codes:
the stop probability `2^{-e}` and the pass probability `1 − 2^{-e}`, `e` the stop exponent, are
named by fraction codes computable in the code and the rule. Here the law at the code `c` is
`law c`. -/
theorem isComputableRow_law :
    (passStopComputablePresentation Code).IsComputableRow fun c ↦ (law c).rows := by
  refine ⟨fun c q ↦ bif decide (q.2 = 0) then FracCode.pow (some (1, 1)) (stopExponent c q.1)
    else FracCode.sub (FracCode.ofNat 1) (FracCode.pow (some (1, 1)) (stopExponent c q.1)),
    ?_, fun c n b ↦ ?_⟩
  · have he : Computable fun x : Code × ℕ × ℕ ↦ stopExponent x.1 x.2.1 :=
      computable₂_stopExponent.comp Computable.fst (Computable.fst.comp Computable.snd)
    exact (Computable.cond
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
      (FracCode.primrec₂_pow.to_comp.comp (Computable.const _) he)
      (FracCode.primrec₂_sub.to_comp.comp (Computable.const _)
        (FracCode.primrec₂_pow.to_comp.comp (Computable.const _) he))).to₂
  · cases b
    · change stopProb c n = ENNReal.ofFracCode (FracCode.pow (some (1, 1)) (stopExponent c n))
      rw [stopProb, ENNReal.ofFracCode_pow_half]
    · change 1 - stopProb c n = ENNReal.ofFracCode
        (FracCode.sub (FracCode.ofNat 1) (FracCode.pow (some (1, 1)) (stopExponent c n)))
      rw [stopProb, ENNReal.ofFracCode_sub, ENNReal.ofFracCode_ofNat, ENNReal.ofFracCode_pow_half,
        Nat.cast_one]

/-! ### The stop exponent before and after the halt -/

/-- Where the code halts on input `0` first at step `T`, the steps before the halt up to `n` are
`min T n`. -/
theorem stepsBeforeHalt_eq_min {c : Code} {T : ℕ} (hT : ∀ n, halted c 0 n = true ↔ T ≤ n)
    (n : ℕ) : stepsBeforeHalt c n = min T n := by
  induction n with
  | zero => simp [stepsBeforeHalt]
  | succ n ih =>
    change (bif halted c 0 n then stepsBeforeHalt c n else n + 1) = min T (n + 1)
    by_cases h : T ≤ n
    · rw [(hT n).2 h, cond_true, ih, min_eq_left h, min_eq_left (by omega)]
    · have hf : halted c 0 n = false := by simpa using mt (hT n).1 h
      rw [hf, cond_false, min_eq_right (by omega)]

/-- A code that never halts on input `0` has not halted by any step. -/
theorem halted_eq_false {c : Code} (hc : ¬ (c.eval 0).Dom) (n : ℕ) : halted c 0 n = false := by
  simpa using fun h ↦ hc ((HaltingChainWitness.exists_halted_iff c 0).1 ⟨n, h⟩)

/-- Where the code never halts on input `0`, every stop probability is `1/2`. -/
theorem stopProb_of_not_dom {c : Code} (hc : ¬ (c.eval 0).Dom) (n : ℕ) : stopProb c n = 2⁻¹ := by
  rw [stopProb, stopExponent, halted_eq_false hc, cond_false, pow_one]

/-- Before the first step at which the code has halted on input `0` the stop probability is `1/2`.
-/
theorem stopProb_of_lt {c : Code} {T : ℕ} (hT : ∀ n, halted c 0 n = true ↔ T ≤ n) {n : ℕ}
    (hn : n < T) : stopProb c n = 2⁻¹ := by
  have hf : halted c 0 n = false := by simpa using mt (hT n).1 (by omega)
  rw [stopProb, stopExponent, hf, cond_false, pow_one]

/-- From the first halting step `T` on input `0` on, the stop probability is `2^{-(T+2)}`. -/
theorem stopProb_of_le {c : Code} {T : ℕ} (hT : ∀ n, halted c 0 n = true ↔ T ≤ n) {n : ℕ}
    (hn : T ≤ n) : stopProb c n = 2⁻¹ ^ (T + 2) := by
  rw [stopProb, stopExponent, (hT n).2 hn, cond_true, stepsBeforeHalt_eq_min hT, min_eq_left hn]

/-- The code never halts at step `0`, so the stop probability at `R_0` is `1/2`. -/
theorem stopProb_zero (c : Code) : stopProb c 0 = 2⁻¹ := by
  by_cases hc : (c.eval 0).Dom
  · obtain ⟨T, hT1, hT⟩ := HarmonicPartHaltingWitness.exists_firstHalt hc
    exact stopProb_of_lt hT (by omega)
  · exact stopProb_of_not_dom hc 0

/-! ### The expected charge -/

/-- The expected charge of the law at `R_n` is the series of the products of its pass probabilities
from `R_n` on. Here, on the pass/stop chain, the charge is the unit charge and the law at the code
`c` is `law c`. -/
theorem expectedCharge_law (c : Code) (n : ℕ) :
    passStop.expectedCharge passStop.unitCharge (law c).rows n =
      ∑' j, ∏ i ∈ range j, (1 - stopProb c (n + i)) := by
  rw [chain_expectedCharge_apply, chargePerNode_unitCharge]
  simp [chainMean_passStop]
  rfl

/-- **Where the code `c` never halts on input `0`, the expected charge of the law `law c` at the
unit charge is `2`** at every rule. -/
theorem expectedCharge_of_not_dom {c : Code} (hc : ¬ (c.eval 0).Dom) (n : ℕ) :
    passStop.expectedCharge passStop.unitCharge (law c).rows n = 2 := by
  simp only [expectedCharge_law, stopProb_of_not_dom hc, ENNReal.one_sub_inv_two, prod_const,
    card_range]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- **Where the code `c` halts on input `0`, the expected charge of the law `law c` at `R_0`, at the
unit charge, is at least `4`**: from the first halting step `T` on, the pass probability
`1 − 2^{-(T+2)}` carries an expected charge `2^{T+2}`, reached with probability `2^{-T}`. -/
theorem four_le_expectedCharge_of_dom {c : Code} (hc : (c.eval 0).Dom) :
    4 ≤ passStop.expectedCharge passStop.unitCharge (law c).rows 0 := by
  obtain ⟨T, -, hT⟩ := HarmonicPartHaltingWitness.exists_firstHalt hc
  rw [expectedCharge_law]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective T) _)
  have hprod : ∀ m, ∏ i ∈ range (T + m), (1 - stopProb c (0 + i)) =
      2⁻¹ ^ T * (1 - 2⁻¹ ^ (T + 2)) ^ m := by
    intro m
    rw [prod_range_add]
    congr 1
    · refine (prod_congr rfl fun i hi ↦ ?_).trans (by rw [prod_const, card_range])
      rw [zero_add, stopProb_of_lt hT (mem_range.1 hi), ENNReal.one_sub_inv_two]
    · refine (prod_congr rfl fun i _ ↦ ?_).trans (by rw [prod_const, card_range])
      rw [zero_add, stopProb_of_le hT (by omega)]
  simp only [hprod, ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top
    (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two)), ← ENNReal.inv_pow,
    ← ENNReal.inv_pow, inv_inv, pow_add, ← mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]
  norm_num

/-- Every stop probability is at least `2^{-(T+2)}` where the code halts on input `0` first at step
`T`. -/
theorem le_stopProb {c : Code} {T : ℕ} (hT : ∀ n, halted c 0 n = true ↔ T ≤ n) (n : ℕ) :
    2⁻¹ ^ (T + 2) ≤ stopProb c n := by
  rcases lt_or_ge n T with hn | hn
  · rw [stopProb_of_lt hT hn]
    exact (pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two)
      (by omega : 1 ≤ T + 2)).trans_eq (pow_one _)
  · rw [stopProb_of_le hT hn]

/-- **The law is of finite expected charge** at every rule and every code. Here, on the pass/stop
chain, the charge is the unit charge and the law at the code `c` is `law c`. -/
theorem hasFiniteExpectedCharge (c : Code) :
    passStop.HasFiniteExpectedCharge passStop.unitCharge (law c).rows := by
  intro n
  by_cases hc : (c.eval 0).Dom
  · obtain ⟨T, -, hT⟩ := HarmonicPartHaltingWitness.exists_firstHalt hc
    refine ne_top_of_le_ne_top ?_ ((expectedCharge_law c n).trans_le (ENNReal.tsum_le_tsum
      fun j ↦ (prod_le_pow_card _ _ (1 - 2⁻¹ ^ (T + 2)) fun i _ ↦
        tsub_le_tsub_left (le_stopProb hT _) 1).trans_eq (by rw [card_range])))
    rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top
      (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two))]
    exact ENNReal.inv_ne_top.2 (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
  · rw [expectedCharge_of_not_dom hc]
    exact ENNReal.ofNat_ne_top

/-- The stop exponent is at least one, so the pass probability is positive. -/
theorem one_le_stopExponent (c : Code) (n : ℕ) : 1 ≤ stopExponent c n := by
  unfold stopExponent
  cases halted c 0 n <;> simp

/-- **The law is strictly positive** at every code. Here, on the pass/stop chain, the law at the
code `c` is `law c`. -/
theorem isPositiveLaw (c : Code) : IsPositiveLaw (law c) := by
  intro n b
  change 0 < (law c).rows n b
  rw [law_rows]
  cases b
  · exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
  · refine tsub_pos_of_lt ((pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two)
      (one_le_stopExponent c n)).trans_lt ?_)
    rw [pow_one]
    exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two

/-- The stop production `a` of every rule is terminal. -/
theorem isTerminal_false (n : ℕ) : passStop.IsTerminal (R := n) false :=
  Finsupp.ext fun S ↦ by simp

/-! ### The read-off -/

/-- The read-off at the stop production is the stop probability over the expected charge. Here, on
the pass/stop chain, the charge is the unit charge and the law at the code `c` is `law c`. -/
theorem chartInv_false (c : Code) (n : ℕ) :
    passStop.chartInv passStop.unitCharge (law c) n false =
      stopProb c n * (passStop.expectedCharge passStop.unitCharge (law c).rows n)⁻¹ := by
  rw [chartInv_eq_mul_inv_of_isTerminal _ _ (isTerminal_false n), law_rows]
  simp [unitCharge]

/-- **Where the code `c` never halts on input `0`, the read-off at the stop production of `R_0` is
`1/4`.** Here, on the pass/stop chain, the charge is the unit charge and the law at the code `c` is
`law c`. -/
theorem chartInv_zero_of_not_dom {c : Code} (hc : ¬ (c.eval 0).Dom) :
    passStop.chartInv passStop.unitCharge (law c) 0 false = 4⁻¹ := by
  rw [chartInv_false, stopProb_zero, expectedCharge_of_not_dom hc,
    ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-- **Where the code `c` halts on input `0`, the read-off at the stop production of `R_0` is at most
`1/8`.** Here, on the pass/stop chain, the charge is the unit charge and the law at the code `c` is
`law c`. -/
theorem chartInv_zero_le_of_dom {c : Code} (hc : (c.eval 0).Dom) :
    passStop.chartInv passStop.unitCharge (law c) 0 false ≤ 8⁻¹ := by
  rw [chartInv_false, stopProb_zero]
  calc 2⁻¹ * (passStop.expectedCharge passStop.unitCharge (law c).rows 0)⁻¹ ≤ 2⁻¹ * 4⁻¹ :=
        by gcongr; exact four_le_expectedCharge_of_dom hc
    _ = 8⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
        norm_num

/-- **The two read-offs at a rule sum to one.** Here, on the pass/stop chain, the charge is the unit
charge and the law at the code `c` is `law c`. -/
theorem chartInv_false_add_chartInv_true (c : Code) (n : ℕ) :
    passStop.chartInv passStop.unitCharge (law c) n false +
      passStop.chartInv passStop.unitCharge (law c) n true = 1 := by
  have hy := chain_expectedCharge_eq (P := fun _ ↦ Bool) (k := fun _ b ↦ b.toNat)
    passStop.unitCharge (law c).rows n
  rw [chargePerNode_unitCharge, chainMean_passStop] at hy
  have hne : passStop.expectedCharge passStop.unitCharge (law c).rows n ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (hy ▸ le_self_add))
  rw [chartInv_apply, chartInv_apply, ENNReal.div_add_div_same, prodChargeAtExpected,
    prodChargeAtExpected, chain_prodCharge, chain_prodCharge]
  refine (ENNReal.div_eq_one_iff hne (hasFiniteExpectedCharge c n)).2 ?_
  conv_rhs => rw [hy]
  simp only [unitCharge, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
    zero_mul, add_zero, one_mul, ENNReal.coe_one, mul_one, Pi.one_apply]
  change stopProb c n + (1 - stopProb c n) * (1 + _) = 1 + (1 - stopProb c n) * _
  rw [mul_add, mul_one, ← add_assoc, add_tsub_cancel_of_le (stopProb_le_one c n)]

/-! ### Which side the read-off is approached from -/

/-- **The read-off at the stop production is upper semicomputable**, uniformly in the code and the
rule: that production is terminal. Here, on the pass/stop chain, the charge is the unit charge and
the law at the code `c` is `law c`. -/
theorem isUpperSemicomputable_chartInv_false :
    ENNReal.IsUpperSemicomputable fun q : Code × ℕ ↦
      passStop.chartInv passStop.unitCharge (law q.1) q.2 false :=
  (passStopComputablePresentation Code).isUpperSemicomputable_chartInv_of_isTerminal
    (passStopComputablePresentation Code).isComputableRow_unitCharge isComputableRow_law
    (e := fun _ _ ↦ false) (Computable.const 0) fun _ n ↦ isTerminal_false n

/-- **The read-off at the stop production of `R_0` is not lower semicomputable** in the code: a
fraction strictly below it at the code `c` would certify that `c` never halts on input `0`. Here, on
the pass/stop chain, the charge is the unit charge and the law at the code `c` is `law c`. -/
theorem not_isLowerSemicomputable_chartInv_false :
    ¬ ENNReal.IsLowerSemicomputable fun c : Code ↦
      passStop.chartInv passStop.unitCharge (law c) 0 false := by
  intro h
  rw [ENNReal.isLowerSemicomputable_iff_rePred] at h
  have h1 : REPred fun c : Code ↦ ENNReal.ofFracCode (some (1, 4)) <
      passStop.chartInv passStop.unitCharge (law c) 0 false :=
    Partrec.comp h (g := fun c : Code ↦ (c, ((1, 4) : ℕ × ℕ)))
      (Computable.id.pair (Computable.const _))
  have h2 : ENNReal.ofFracCode (some (1, 4)) = 5⁻¹ := by
    rw [ENNReal.ofFracCode_some]
    norm_num
  refine ComputablePred.halting_problem_not_re 0 (h1.of_eq fun c ↦ ?_)
  rw [h2]
  by_cases hc : (c.eval 0).Dom
  · refine ⟨fun hlt ↦ absurd ((chartInv_zero_le_of_dom hc).trans ?_) (not_le.2 hlt),
      fun h' ↦ absurd hc h'⟩
    exact ENNReal.inv_le_inv.2 (by norm_num)
  · simp only [hc, not_false_eq_true, iff_true, chartInv_zero_of_not_dom hc]
    exact ENNReal.inv_lt_inv.2 (by norm_num)

/-- **The read-off at the pass production is lower semicomputable**, uniformly in the code and the
rule: it is one minus the read-off at the stop production. Here, on the pass/stop chain, the charge
is the unit charge and the law at the code `c` is `law c`. -/
theorem isLowerSemicomputable_chartInv_true :
    ENNReal.IsLowerSemicomputable fun q : Code × ℕ ↦
      passStop.chartInv passStop.unitCharge (law q.1) q.2 true := by
  have h := (ENNReal.isComputable_ofFracCode (Computable.const (FracCode.ofNat 1)) :
    ENNReal.IsComputable fun _ : Code × ℕ ↦ _).1.sub isUpperSemicomputable_chartInv_false
  convert h using 2 with q
  rw [ENNReal.ofFracCode_ofNat, Nat.cast_one, ← chartInv_false_add_chartInv_true q.1 q.2,
    ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((le_self_add).trans_eq (chartInv_false_add_chartInv_true q.1 q.2)))]

/-- **The read-off at the pass production of `R_0` is not upper semicomputable** in the code. Here,
on the pass/stop chain, the charge is the unit charge and the law at the code `c` is `law c`. -/
theorem not_isUpperSemicomputable_chartInv_true :
    ¬ ENNReal.IsUpperSemicomputable fun c : Code ↦
      passStop.chartInv passStop.unitCharge (law c) 0 true := by
  intro h
  refine not_isLowerSemicomputable_chartInv_false ?_
  have h' := (ENNReal.isComputable_ofFracCode (Computable.const (FracCode.ofNat 1)) :
    ENNReal.IsComputable fun _ : Code ↦ _).1.sub h
  convert h' using 2 with c
  rw [ENNReal.ofFracCode_ofNat, Nat.cast_one, ← chartInv_false_add_chartInv_true c 0,
    ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((le_add_self).trans_eq (chartInv_false_add_chartInv_true c 0)))]

/-- **No computable modulus** for the partial sums of the expected charge exists on this family: it
would make the read-off at the stop production computable, and that read-off is not lower
semicomputable (`not_isLowerSemicomputable_chartInv_false`). Here, on the pass/stop chain, the
charge is the unit charge and the law at the code `c` is `law c`. -/
theorem not_exists_modulus :
    ¬ ∃ N : Code × ℕ → ℕ → ℕ, Computable₂ N ∧ ∀ q k,
      passStop.expectedCharge passStop.unitCharge (law q.1).rows q.2 ≤
        (∑ j ∈ range (N q k), passStop.meanMatrix (law q.1).rows ^ j •
          passStop.chargePerNode passStop.unitCharge (law q.1).rows) q.2 + 2⁻¹ ^ k := by
  rintro ⟨N, hN, hmod⟩
  have h := (passStopComputablePresentation Code).isComputable_chartInv_of_modulus
    (passStopComputablePresentation Code).isComputableRow_unitCharge isComputableRow_law
    (e := fun _ _ ↦ false) (Computable.const 0) (fun _ n ↦ isTerminal_false n) hN hmod
  exact not_isLowerSemicomputable_chartInv_false
    (h.1.comp (f := fun c : Code ↦ (c, 0)) (Computable.id.pair (Computable.const 0)))

/-! ### The witness in one statement -/

/-- **On a computable presentation the read-off is not computable, even at the unit charge.** On the
pass/stop chain presented over the codes, at the unit charge: the charge and the law `law c` at the
code `c` are computable rows; the skeleton is productive; the law is strictly positive and of finite
expected charge at every code; the expected charge at `R_0` is `2` where the code never halts and at
least `4` where it halts; the read-off at the stop production of `R_0` is `1/4` and at most `1/8` in
the two cases; the read-off at the stop production is upper semicomputable and not lower
semicomputable; the read-off at the pass production is lower semicomputable and not upper
semicomputable; and no computable modulus for the partial sums of the expected charge exists. -/
theorem readOff_not_isLowerSemicomputable :
    (passStopComputablePresentation Code).IsComputableRow
        (fun _ R p ↦ (passStop.unitCharge R p : ℝ≥0∞)) ∧
      (passStopComputablePresentation Code).IsComputableRow (fun c ↦ (law c).rows) ∧
      passStop.Productive ∧ (∀ c, IsPositiveLaw (law c)) ∧
      (∀ c, passStop.HasFiniteExpectedCharge passStop.unitCharge (law c).rows) ∧
      (∀ c, ¬ (c.eval 0).Dom →
        passStop.expectedCharge passStop.unitCharge (law c).rows 0 = 2) ∧
      (∀ c, (c.eval 0).Dom →
        4 ≤ passStop.expectedCharge passStop.unitCharge (law c).rows 0) ∧
      (∀ c, ¬ (c.eval 0).Dom → passStop.chartInv passStop.unitCharge (law c) 0 false = 4⁻¹) ∧
      (∀ c, (c.eval 0).Dom → passStop.chartInv passStop.unitCharge (law c) 0 false ≤ 8⁻¹) ∧
      ENNReal.IsUpperSemicomputable (fun q : Code × ℕ ↦
        passStop.chartInv passStop.unitCharge (law q.1) q.2 false) ∧
      ¬ ENNReal.IsLowerSemicomputable (fun c : Code ↦
        passStop.chartInv passStop.unitCharge (law c) 0 false) ∧
      ENNReal.IsLowerSemicomputable (fun q : Code × ℕ ↦
        passStop.chartInv passStop.unitCharge (law q.1) q.2 true) ∧
      ¬ ENNReal.IsUpperSemicomputable (fun c : Code ↦
        passStop.chartInv passStop.unitCharge (law c) 0 true) ∧
      ¬ ∃ N : Code × ℕ → ℕ → ℕ, Computable₂ N ∧ ∀ q k,
        passStop.expectedCharge passStop.unitCharge (law q.1).rows q.2 ≤
          (∑ j ∈ range (N q k), passStop.meanMatrix (law q.1).rows ^ j •
            passStop.chargePerNode passStop.unitCharge (law q.1).rows) q.2 + 2⁻¹ ^ k :=
  ⟨(passStopComputablePresentation Code).isComputableRow_unitCharge, isComputableRow_law,
    passStop_productive, isPositiveLaw, hasFiniteExpectedCharge,
    fun _ hc ↦ expectedCharge_of_not_dom hc 0, fun _ hc ↦ four_le_expectedCharge_of_dom hc,
    fun _ hc ↦ chartInv_zero_of_not_dom hc, fun _ hc ↦ chartInv_zero_le_of_dom hc,
    isUpperSemicomputable_chartInv_false, not_isLowerSemicomputable_chartInv_false,
    isLowerSemicomputable_chartInv_true, not_isUpperSemicomputable_chartInv_true,
    not_exists_modulus⟩

end ComputableReadOffWitness

end CountableSkeleton

end PricedGrammars
