/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Witness.CountableEnumeratedFloorCodeWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Computability.Halting
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.Finishing

/-!
# Witness: on an enumerated presentation the read-off is not computable, even with a floor code

One rule with infinitely many terminal productions, `R → a_0 | a_1 | a_2 | …`, presented by
enumeration over the codes `c` of partial recursive functions. The law is the same at every code,
`Q(a_k) = 2^{-(k+1)}`, a strictly positive law. The charge at `c` is `1` on every production
except one: if `c` halts on input `0`, first by step `t`, the production `a_{t+1}` carries the
charge `1 + 2^{t+2}`. Every charge is at least `1`, so the constant fraction `1` is a computable
floor code. The expected charge is `1` where the code never halts and `2` where it halts, and the
exact read-off of the law at `a_0` is `Q(a_0)·γ(a_0)/Γ̄ = 1/2` or `1/4`, so the read-off is not
lower semicomputable uniformly in the code, and the expected charge is not upper semicomputable.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.EnumeratedReadOffWitness`.

* `charge` — the charge on `R → a_0 | a_1 | …` at a code.
* `law` — the law `Q(a_k) = 2^{-(k+1)}`.

## Main results

* `readOff_not_isLowerSemicomputable` — on the enumerated presentation over the codes, the charge
  and the law are computable rows; the constant fraction `1` is a computable code of a floor at most
  every charge at every code; the charge is positive on every production; the law is strictly
  positive and of finite expected charge; the expected charge is `1` where the code never halts and
  `2` where it halts; the read-off at `a_0` is `1/2` where the code never halts and `1/4` where it
  halts; the read-off at `a_0` is not lower semicomputable uniformly in the code, and the expected
  charge is not upper semicomputable.

## Modeling decisions

* **A family over the codes**, as in
  `PricedGrammars.CountableSkeleton.EnumeratedFloorCodeWitness`, whose presentation and halting
  step `EnumeratedFloorCodeWitness.firstHalt` are reused: the reduction is to the complement of
  the halting problem on input `0`, which is not recursively enumerable.
* **The read-off is `CountableSkeleton.chartInv`**, the exact read-off of the law at its own
  expected charge; one production, `a_0`, whose charge is `1` at every code, suffices to refute
  lower semicomputability of the whole row.
* **One large charge.** Only `a_{t+1}` carries a charge above `1`, and its term
  `Q(a_{t+1})·γ(a_{t+1}) = 2^{-(t+2)} + 1` lifts the expected charge by exactly `1`. The charges
  are not bounded uniformly over the productions; the floor is.

## Scope

This module is a witness: one hand-built rule with infinitely many productions; nothing here is a
result about every admissible grammar. It shows that on an enumerated presentation the computable
rows of the charge and the law, a floor given as a computable code, a positive charge and a
strictly positive law of finite expected charge do not make the read-off computable
(`CountableSkeleton.EnumeratedReadOffWitness.readOff_not_isLowerSemicomputable`). The positive
half, under a computable tail bound on the expected charge, is
`PricedGrammars.CountableSkeleton.EnumeratedPresentation.isComputable_chartInv_of_tailBound`.

## Tags

witness, countable skeleton, enumerated presentation, infinitely many productions, read-off,
expected charge, halting problem, lower semicomputable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EnumeratedReadOffWitness

open Nat.Partrec

open HaltingChainWitness (halted)

open EnumeratedShareScaleWitness (manyTerminals)

open EnumeratedFloorCodeWitness (firstHalt presentation shares)

/-- **The charge** on `R → a_0 | a_1 | …` at the code `c`: `1 + 2^{k+1}` on `a_k` for `k ≥ 1`
when `k − 1` is the first halting step of `c` on input `0`, and `1` elsewhere. -/
def charge (c : Code) : ∀ R, manyTerminals.Production R → ℝ≥0 := fun _ k ↦
  if k = 0 then 1 else if firstHalt c (k - 1) then 1 + 2 ^ (k + 1) else 1

/-- **The law** `Q(a_k) = 2^{-(k+1)}` on `R → a_0 | a_1 | …`, the same at every code. -/
def law : manyTerminals.ProperLaw where
  productionLaw R := ⟨shares R, by
    rw [← EnumeratedFloorCodeWitness.tsum_shares R]
    exact ENNReal.summable.hasSum⟩

/-- The rows of the law on `R → a_0 | a_1 | …`: `Q(a_k) = 2^{-(k+1)}`. -/
theorem law_rows (R : Unit) (k : ℕ) : law.rows R k = 2⁻¹ ^ (k + 1) := rfl

/-- The charge read in `[0, ∞]`. -/
theorem coe_charge (c : Code) (R : Unit) (k : ℕ) :
    (charge c R k : ℝ≥0∞) =
      if k = 0 then 1 else if firstHalt c (k - 1) then 1 + 2 ^ (k + 1) else 1 := by
  unfold charge
  split_ifs <;> simp

/-- Every charge is at least `1`. -/
theorem one_le_charge (c : Code) (R : Unit) (k : ℕ) : 1 ≤ charge c R k := by
  unfold charge
  split_ifs <;> simp

/-- The charge is a computable row of the presentation over the codes. -/
theorem isComputableRow_charge :
    presentation.IsComputableRow fun c R p ↦ (charge c R p : ℝ≥0∞) := by
  refine ⟨fun c Rk ↦ bif decide (Rk.2 = 0) then FracCode.ofNat 1 else
    bif firstHalt c (Rk.2 - 1) then
      FracCode.add (FracCode.ofNat 1) (FracCode.pow (FracCode.ofNat 2) (Rk.2 + 1))
    else FracCode.ofNat 1, ?_, fun c R k ↦ ?_⟩
  · have hk : Computable fun q : Code × (Unit × ℕ) ↦ q.2.2 := Computable.snd.comp Computable.snd
    exact (Computable.cond (Primrec.eq.decide.to_comp.comp hk (Computable.const 0))
      (Computable.const _)
      (Computable.cond (EnumeratedFloorCodeWitness.computable₂_firstHalt.comp Computable.fst
        (Primrec.nat_sub.to_comp.comp hk (Computable.const 1)))
        (FracCode.primrec₂_add.to_comp.comp (Computable.const _)
          (FracCode.primrec₂_pow.to_comp.comp (Computable.const _) (Computable.succ.comp hk)))
        (Computable.const _))).to₂
  · change (charge c R k : ℝ≥0∞) = ENNReal.ofFracCode (bif decide (k = 0) then FracCode.ofNat 1
      else bif firstHalt c (k - 1) then
        FracCode.add (FracCode.ofNat 1) (FracCode.pow (FracCode.ofNat 2) (k + 1))
      else FracCode.ofNat 1)
    rw [coe_charge]
    by_cases hk : k = 0
    · simp [hk, ENNReal.ofFracCode_ofNat]
    · cases firstHalt c (k - 1) <;>
        simp [hk, ENNReal.ofFracCode_ofNat, ENNReal.ofFracCode_add, ENNReal.ofFracCode_pow]

/-- The law is a computable row of the presentation over the codes. Here the law is
`Q(a_k) = 2^{-(k+1)}` on `R → a_0 | a_1 | …`. -/
theorem isComputableRow_law : presentation.IsComputableRow fun _ ↦ law.rows :=
  EnumeratedFloorCodeWitness.isComputableRow_shares

/-- The charge is positive on every production. Here the charge is that of the code `c` on
`R → a_0 | a_1 | …`. -/
theorem isPositiveCharge (c : Code) : manyTerminals.IsPositiveCharge (charge c) :=
  fun R k ↦ lt_of_lt_of_le one_pos (one_le_charge c R k)

/-- The law is strictly positive. Here the law is `Q(a_k) = 2^{-(k+1)}` on `R → a_0 | a_1 | …`. -/
theorem isPositiveLaw : IsPositiveLaw law := fun R k ↦ by
  change 0 < shares R k
  exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _

/-- On a rule of terminal productions the expected charge is the series `Σ_k Q(a_k)·γ(a_k)`. Here
the law is `Q(a_k) = 2^{-(k+1)}` on `R → a_0 | a_1 | …` and the charge is that of the code `c`. -/
theorem expectedCharge_eq_tsum (c : Code) (R : Unit) :
    manyTerminals.expectedCharge (charge c) law.rows R =
      ∑' k : ℕ, 2⁻¹ ^ (k + 1) * (charge c R k : ℝ≥0∞) := by
  rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
  simp only [prodCharge, ProperLaw.rows_apply]
  simp
  rfl

/-- A code has at most one first halting step. -/
theorem firstHalt_unique {c : Code} {j k : ℕ} (hj : firstHalt c j = true)
    (hk : firstHalt c k = true) : j = k := by
  have hhalt : ∀ {i}, firstHalt c i = true → halted c 0 i = true := fun {i} hi ↦ by
    unfold firstHalt at hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simpa using hi
    · simp only [hpos.ne', decide_false, cond_false, Bool.and_eq_true] at hi
      exact hi.1
  exact le_antisymm (EnumeratedFloorCodeWitness.le_of_firstHalt (hhalt hk) hj)
    (EnumeratedFloorCodeWitness.le_of_firstHalt (hhalt hj) hk)

/-- Where the code never halts on input `0`, the expected charge is `1`. Here the law is
`Q(a_k) = 2^{-(k+1)}` on `R → a_0 | a_1 | …` and the charge is that of the code `c`. -/
theorem expectedCharge_eq_one {c : Code} (hc : ¬ (c.eval 0).Dom) (R : Unit) :
    manyTerminals.expectedCharge (charge c) law.rows R = 1 := by
  rw [expectedCharge_eq_tsum]
  simp only [coe_charge, EnumeratedFloorCodeWitness.firstHalt_eq_false hc, Bool.false_eq_true,
    if_false, ite_self, mul_one]
  exact ENNReal.tsum_inv_two_pow_add_one

/-- Where the code halts on input `0`, the expected charge is `2`. Here the law is
`Q(a_k) = 2^{-(k+1)}` on `R → a_0 | a_1 | …` and the charge is that of the code `c`. -/
theorem expectedCharge_eq_two {c : Code} (hc : (c.eval 0).Dom) (R : Unit) :
    manyTerminals.expectedCharge (charge c) law.rows R = 2 := by
  obtain ⟨t, ht⟩ := EnumeratedFloorCodeWitness.exists_firstHalt hc
  have hsplit : ∀ k : ℕ, 2⁻¹ ^ (k + 1) * (charge c R k : ℝ≥0∞) =
      2⁻¹ ^ (k + 1) + if k = t + 1 then 1 else 0 := fun k ↦ by
    rw [coe_charge]
    by_cases hk : k = t + 1
    · subst hk
      have h2 : (2⁻¹ : ℝ≥0∞) ^ (t + 1 + 1) * 2 ^ (t + 1 + 1) = 1 := by
        rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
      simp [ht, mul_add, h2]
    · have hne : ¬ (k ≠ 0 ∧ firstHalt c (k - 1) = true) := fun ⟨hk0, hfk⟩ ↦
        hk (by have := firstHalt_unique hfk ht; omega)
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hf : firstHalt c (k - 1) = false := by simpa [hk0] using hne
        simp [hk0, hk, hf]
  rw [expectedCharge_eq_tsum]
  simp_rw [hsplit]
  rw [ENNReal.tsum_add, ENNReal.tsum_inv_two_pow_add_one,
    tsum_ite_eq, one_add_one_eq_two]

/-- The law is of finite expected charge at every code. Here the law is `Q(a_k) = 2^{-(k+1)}` on
`R → a_0 | a_1 | …` and the charge is that of the code `c`. -/
theorem hasFiniteExpectedCharge (c : Code) :
    manyTerminals.HasFiniteExpectedCharge (charge c) law.rows := fun R ↦ by
  by_cases hc : (c.eval 0).Dom
  · rw [expectedCharge_eq_two hc]
    exact ENNReal.ofNat_ne_top
  · rw [expectedCharge_eq_one hc]
    exact ENNReal.one_ne_top

/-- The read-off at `a_0` is `Q(a_0)·γ(a_0)/Γ̄ = 2⁻¹/Γ̄`. Here the law is `Q(a_k) = 2^{-(k+1)}` on
`R → a_0 | a_1 | …` and the charge is that of the code `c`. -/
theorem chartInv_zero (c : Code) (R : Unit) :
    manyTerminals.chartInv (charge c) law R 0 =
      2⁻¹ / manyTerminals.expectedCharge (charge c) law.rows R := by
  rw [chartInv_apply]
  change shares R 0 * prodCharge manyTerminals (charge c) _ (0 : ℕ) / _ = _
  simp [shares, prodCharge, charge]

/-- Where the code never halts on input `0`, the read-off at `a_0` is `1/2`. Here the law is
`Q(a_k) = 2^{-(k+1)}` on `R → a_0 | a_1 | …` and the charge is that of the code `c`. -/
theorem chartInv_zero_of_not_dom {c : Code} (hc : ¬ (c.eval 0).Dom) (R : Unit) :
    manyTerminals.chartInv (charge c) law R 0 = 2⁻¹ := by
  rw [chartInv_zero, expectedCharge_eq_one hc, div_one]

/-- Where the code halts on input `0`, the read-off at `a_0` is `1/4`. Here the law is
`Q(a_k) = 2^{-(k+1)}` on `R → a_0 | a_1 | …` and the charge is that of the code `c`. -/
theorem chartInv_zero_of_dom {c : Code} (hc : (c.eval 0).Dom) (R : Unit) :
    manyTerminals.chartInv (charge c) law R 0 = 4⁻¹ := by
  rw [chartInv_zero, expectedCharge_eq_two hc, ENNReal.div_eq_inv_mul,
    ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-- The read-off at `a_0` is not lower semicomputable uniformly in the code: the codes at which it
exceeds `1/3` are those that never halt on input `0`. Here the law is `Q(a_k) = 2^{-(k+1)}` on
`R → a_0 | a_1 | …` and the charge is that of the code. -/
theorem not_isLowerSemicomputable_chartInv :
    ¬ ENNReal.IsLowerSemicomputable fun c : Code ↦ manyTerminals.chartInv (charge c) law () 0 := by
  intro h0
  rw [ENNReal.isLowerSemicomputable_iff_rePred] at h0
  have h1 : REPred fun c : Code ↦
      ENNReal.ofFracCode (some (1, 2)) < manyTerminals.chartInv (charge c) law () 0 :=
    Partrec.comp h0 (g := fun c : Code ↦ (c, ((1, 2) : ℕ × ℕ)))
      (Computable.id.pair (Computable.const _))
  have h2 : ENNReal.ofFracCode (some (1, 2)) = 3⁻¹ := by
    rw [ENNReal.ofFracCode_some]
    norm_num
  refine ComputablePred.halting_problem_not_re 0 (h1.of_eq fun c ↦ ?_)
  rw [h2]
  by_cases hc : (c.eval 0).Dom
  · rw [chartInv_zero_of_dom hc]
    refine ⟨fun hlt ↦ absurd hlt (not_lt.2 ?_), fun h' ↦ absurd hc h'⟩
    exact ENNReal.inv_le_inv.2 (by norm_num)
  · rw [chartInv_zero_of_not_dom hc]
    simp only [hc, not_false_eq_true, iff_true]
    exact ENNReal.inv_lt_inv.2 (by norm_num)

/-- The expected charge is not upper semicomputable uniformly in the code: otherwise the read-off at
`a_0`, which is `1/2` divided by it, would be lower semicomputable. Here the law is
`Q(a_k) = 2^{-(k+1)}` on `R → a_0 | a_1 | …` and the charge is that of the code. -/
theorem not_isUpperSemicomputable_expectedCharge :
    ¬ ENNReal.IsUpperSemicomputable fun q : Code × Unit ↦
      manyTerminals.expectedCharge (charge q.1) law.rows q.2 := by
  intro h
  have hinv := (h.comp (f := fun c : Code ↦ (c, ())) (Computable.id.pair
    (Computable.const ()))).inv.ofFracCode_mul (q := fun _ ↦ some (1, 1)) (Computable.const _)
  refine not_isLowerSemicomputable_chartInv ?_
  convert hinv using 2 with c
  rw [chartInv_zero, ENNReal.ofFracCode_some, div_eq_mul_inv]
  norm_num

/-- **On an enumerated presentation the read-off is not computable, even with a floor code**: on
`R → a_0 | a_1 | …`, presented by enumeration over the codes of partial recursive functions, the
charge and the law are computable rows; the constant fraction `1` is a computable, positive, finite
code at most every charge at every code; the charge is positive on every production; the law is
strictly positive and of finite expected charge at every code; the expected charge is `1` where the
code never halts on input `0` and `2` where it halts; the read-off at `a_0` is `1/2` where the code
never halts and `1/4` where it halts; it is not lower semicomputable uniformly in the code, and the
expected charge is not upper semicomputable. Here the law is `Q(a_k) = 2^{-(k+1)}`, and the charge
at the code `c` is `1` on every production except `a_{t+1}`, which carries `1 + 2^{t+2}` when `c`
halts on input `0` first by step `t`. -/
theorem readOff_not_isLowerSemicomputable :
    presentation.IsComputableRow (fun c R p ↦ (charge c R p : ℝ≥0∞)) ∧
      presentation.IsComputableRow (fun _ ↦ law.rows) ∧
      (∀ c R p, ENNReal.ofFracCode (FracCode.ofNat 1) ≤ charge c R p) ∧
      (∀ c, manyTerminals.IsPositiveCharge (charge c)) ∧ IsPositiveLaw law ∧
      (∀ c, manyTerminals.HasFiniteExpectedCharge (charge c) law.rows) ∧
      (∀ c, ¬ (c.eval 0).Dom → ∀ R, manyTerminals.expectedCharge (charge c) law.rows R = 1) ∧
      (∀ c, (c.eval 0).Dom → ∀ R, manyTerminals.expectedCharge (charge c) law.rows R = 2) ∧
      (∀ c, ¬ (c.eval 0).Dom → ∀ R, manyTerminals.chartInv (charge c) law R 0 = 2⁻¹) ∧
      (∀ c, (c.eval 0).Dom → ∀ R, manyTerminals.chartInv (charge c) law R 0 = 4⁻¹) ∧
      ¬ ENNReal.IsLowerSemicomputable
        (fun c : Code ↦ manyTerminals.chartInv (charge c) law () 0) ∧
      ¬ ENNReal.IsUpperSemicomputable fun q : Code × Unit ↦
        manyTerminals.expectedCharge (charge q.1) law.rows q.2 :=
  ⟨isComputableRow_charge, isComputableRow_law, fun c R p ↦ by
      rw [ENNReal.ofFracCode_ofNat, Nat.cast_one]
      exact_mod_cast one_le_charge c R p,
    isPositiveCharge, isPositiveLaw, hasFiniteExpectedCharge, fun _ hc ↦ expectedCharge_eq_one hc,
    fun _ hc ↦ expectedCharge_eq_two hc, fun _ hc ↦ chartInv_zero_of_not_dom hc,
    fun _ hc ↦ chartInv_zero_of_dom hc, not_isLowerSemicomputable_chartInv,
    not_isUpperSemicomputable_expectedCharge⟩

end EnumeratedReadOffWitness

end CountableSkeleton

end PricedGrammars
