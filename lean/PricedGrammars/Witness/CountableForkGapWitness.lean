/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableEnumeratedFloorCodeWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FixedPointZeroShares
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Witness.CountableShareScaleAboveOneHaltingWitness

/-!
# The gap to the expected charge on an enumerated presentation

On an enumerated presentation the least fixed point minus the expected charge of the pricing output
is upper semicomputable where the charge and the unnormalised shares are computable rows, the charge
floor is given as a computable code and the share scale, at most one at every rule, is upper
semicomputable. One fork shows that neither the code for the floor nor the semicomputability of the
share scale can be dropped. The start `S → a | ⟨U⟩⟨T_0⟩` references a rule `U` with countably many
terminal productions and the head of an inexact chain `T_n → a | ⟨T_{n+1}⟩`, whose least fixed point
`2 + 14·2^n` exceeds the output's expected charge `2`. With `u` the least fixed point at `U` and `σ`
its share scale, the gap at `S` is `(u(1 − σ) + 14)/(18 + u)`: a dearer `U` is chosen less often and
carries the chain's gap down with it. So for the data of the two witnesses below, where `u` can only
be approximated from above, or the share scale at `U` only from below, the gap has no upper
approximation.

## Main definitions

* `CountableSkeleton.ForkGapWitness.fork` — the skeleton on the rules `ℕ`: `0` the start, `1` the
  rule `U`, `n + 2` the rule `T_n`; every rule has the productions `ℕ`, `0` terminal.
* `CountableSkeleton.ForkGapWitness.forkCharge`, `CountableSkeleton.ForkGapWitness.forkShares` —
  the charge and the shares, with a given row at `U`.

## Main results

* `CountableSkeleton.ForkGapWitness.chargedLfp_sub_expectedCharge_zero` — the gap at the start.
* `CountableSkeleton.ForkGapWitness.gap_not_isUpperSemicomputable_without_floorCode` — a share
  profile, a charge floor at every code and no computable code for it: the gap is not upper
  semicomputable.
* `CountableSkeleton.ForkGapWitness.gap_not_isUpperSemicomputable_shareScale` — every charge at
  least one, share scale at most one at every rule: the gap is not upper semicomputable. The share
  scale is not upper semicomputable there.

## Modeling decisions

* **The passing productions** `1, 2, …` of a rule other than `U` are copies of one production,
  sharing its share as `2^{-1}, 2^{-2}, …`, so that every rule has the productions `ℕ`.

## Scope

* The gap is read at the least fixed point.

## Tags

countable skeleton, enumerated presentation, expected charge, share scale, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ForkGapWitness

open HaltingChainWitness (halted)

open EnumeratedFloorCodeWitness (firstHalt computable₂_firstHalt)

/-- **The reference lists**: the production `0` of every rule and every production of the rule `1`
are terminal; the other productions of the start reference `1` and `2`, those of `n ≥ 2` reference
`n + 1`. -/
def refs (q : ℕ × ℕ) : List ℕ :=
  if q.2 = 0 then [] else if q.1 = 0 then [1, 2] else if q.1 = 1 then [] else [q.1 + 1]

/-- The reference lists of the fork are primitive recursive. -/
theorem primrec_refs : Primrec refs :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const _)
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 1)) (Primrec.const _)
        (Primrec.list_cons.comp (Primrec.succ.comp Primrec.fst) (Primrec.const _))))

/-- **The fork** `S → a | ⟨U⟩⟨T_0⟩`, `U → a_0 | a_1 | …`, `T_n → a | ⟨T_{n+1}⟩`, on the rules
`S = 0`, `U = 1`, `T_n = n + 2`, the passing productions in countably many copies. -/
abbrev fork : CountableSkeleton ℕ where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n i := ((refs (n, i)).map fun S ↦ Finsupp.single S 1).sum

/-- The enumerated presentation of the fork, the same at every code. -/
def presentation : EnumeratedPresentation fun _ : Code ↦ fork where
  enum _ q := some (refs q)
  computable_enum := (Primrec.option_some.to_comp.comp
    (primrec_refs.to_comp.comp Computable.snd)).to₂
  prodEquiv _ _ := (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm
  mult_eq _ _ _ := rfl

/-- **The charge**: `c` at the rule `U`, `1` elsewhere. -/
def forkCharge (c : ℕ → ℝ≥0) : ∀ n, fork.Production n → ℝ≥0 := fun n i => if n = 1 then c i else 1

/-- The share of the terminal production of a rule other than `U`. -/
def stopShare (n : ℕ) : ℝ≥0 := if n = 0 then 2⁻¹ else 1 / (4 + 7 * 2 ^ n)

/-- The share of the passing productions together, of a rule other than `U`. -/
def passShare (n : ℕ) : ℝ≥0 := if n = 0 then 2⁻¹ else (3 + 7 * 2 ^ n) / (4 + 7 * 2 ^ n)

/-- **The shares**: `s` at the rule `U`; elsewhere `stopShare` on the terminal production and
`passShare` split as `2^{-1}, 2^{-2}, …` over the others. -/
def forkShares (s : ℕ → ℝ≥0∞) : ∀ n, fork.Production n → ℝ≥0∞ := fun n i =>
  if n = 1 then s i else if i = 0 then stopShare n else passShare n * 2⁻¹ ^ i

/-- What a passing production of a rule references, at a vector: `z(U) + z(T_0)` at the start,
`z(n + 1)` at `n ≥ 2`. -/
def next (z : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := if n = 0 then z 1 + z 2 else z (n + 1)

/-- The stop share and the pass share of a rule sum to one. -/
theorem stopShare_add_passShare (n : ℕ) : stopShare n + passShare n = 1 := by
  unfold stopShare passShare
  split_ifs
  · rw [← NNReal.coe_inj]
    norm_num
  · rw [← add_div, div_eq_one_iff_eq (by positivity)]
    ring

/-- The stop share is positive. -/
theorem stopShare_pos (n : ℕ) : 0 < stopShare n := by
  unfold stopShare
  split_ifs <;> positivity

/-- The pass share is positive. -/
theorem passShare_pos (n : ℕ) : 0 < passShare n := by
  unfold passShare
  split_ifs <;> positivity

/-- Every production of rule `1` is terminal: its production charge is its charge. -/
theorem prodCharge_one (c : ℕ → ℝ≥0) (z : ℕ → ℝ≥0∞) (i : ℕ) :
    fork.prodCharge (forkCharge c) z (R := 1) i = c i := by
  rw [prodCharge_eq_tsum]
  simp [forkCharge, refs]

/-- Production `0` of a rule other than `1` is terminal, charged one. -/
theorem prodCharge_zero (c : ℕ → ℝ≥0) (z : ℕ → ℝ≥0∞) {n : ℕ} (hn : n ≠ 1) :
    fork.prodCharge (forkCharge c) z (R := n) 0 = 1 := by
  rw [prodCharge_eq_tsum]
  simp [forkCharge, refs, hn]

/-- A passing production of a rule other than `1` is charged one plus the value at the
next rules. -/
theorem prodCharge_succ (c : ℕ → ℝ≥0) (z : ℕ → ℝ≥0∞) {n : ℕ} (hn : n ≠ 1) (i : ℕ) :
    fork.prodCharge (forkCharge c) z (R := n) (i + 1) = 1 + next z n := by
  have hs : ∀ T : ℕ, ∑' S, ((Finsupp.single T 1 : ℕ →₀ ℕ) S : ℝ≥0∞) * z S = z T := fun T => by
    rw [tsum_eq_single T fun S hS => by rw [Finsupp.single_eq_of_ne hS]; simp]
    simp
  rw [prodCharge_eq_tsum]
  have h1 : (forkCharge c n (i + 1) : ℝ≥0∞) = 1 := by simp [forkCharge, hn]
  rw [h1]
  refine congrArg _ ?_
  by_cases h0 : n = 0
  · subst h0
    have hm : fork.mult 0 (i + 1) = Finsupp.single 1 1 + Finsupp.single 2 1 := by simp [refs]
    rw [hm]
    simp only [Finsupp.add_apply, Nat.cast_add, add_mul]
    rw [ENNReal.tsum_add, hs, hs]
    simp [next]
  · have hm : fork.mult n (i + 1) = Finsupp.single (n + 1) 1 := by simp [refs, h0, hn]
    rw [hm, hs, next, if_neg h0]

/-- The sum of the row of the shares at a rule other than `U`, against a function constant on the
passing productions, over the terminal production and the copies of the passing one. Here, on the
fork, the shares are `forkShares s`, `s` their row at `U`. -/
theorem tsum_forkShares_mul (s : ℕ → ℝ≥0∞) {n : ℕ} (hn : n ≠ 1) (g : ℕ → ℝ≥0∞) {b : ℝ≥0∞}
    (hg : ∀ i, g (i + 1) = b) :
    ∑' i : ℕ, forkShares s n i * g i = stopShare n * g 0 + passShare n * b := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  have h0 : forkShares s n (0 : ℕ) = stopShare n := by simp [forkShares, hn]
  have h1 : ∀ i : ℕ, forkShares s n (i + 1) * g (i + 1) =
      (passShare n : ℝ≥0∞) * b * 2⁻¹ ^ (i + 1) := fun i => by
    rw [hg]
    simp only [forkShares, hn, if_false, Nat.succ_ne_zero]
    ring
  simp only [h0, h1]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_inv_two_pow_add_one, mul_one]

/-- The share scale: one at every rule other than `U`, the sum of `s` at `U`. Here, on the fork, the
shares are `forkShares s`, `s` their row at `U`. -/
theorem shareScale_forkShares (s : ℕ → ℝ≥0∞) (n : ℕ) :
    fork.shareScale (forkShares s) n = if n = 1 then ∑' i, s i else 1 := by
  rw [shareScale_apply]
  change ∑' i : ℕ, forkShares s n i = _
  split_ifs with hn
  · exact tsum_congr fun i => by simp [forkShares, hn]
  · have h := tsum_forkShares_mul s hn (fun _ => 1) (b := 1) fun _ => rfl
    simp only [mul_one] at h
    rw [h, ← ENNReal.coe_add, stopShare_add_passShare, ENNReal.coe_one]

/-- The shares are unnormalised where the row at `U` is positive and finite. -/
theorem isUnnormalizedShares_forkShares {s : ℕ → ℝ≥0∞} (hs : ∀ i, 0 < s i ∧ s i ≠ ⊤) :
    fork.IsUnnormalizedShares (forkShares s) := fun n i => by
  have hp : (0 : ℝ≥0∞) < 2⁻¹ ^ (i : ℕ) := ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
  have ht : (2⁻¹ : ℝ≥0∞) ^ (i : ℕ) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
  unfold forkShares
  split_ifs
  · exact hs i
  · exact ⟨ENNReal.coe_pos.mpr (stopShare_pos n), ENNReal.coe_ne_top⟩
  · exact ⟨ENNReal.mul_pos (ENNReal.coe_pos.mpr (passShare_pos n)).ne' hp.ne',
      ENNReal.mul_ne_top ENNReal.coe_ne_top ht⟩

/-- The charged operator at a rule other than `U`. Here, on the fork, the charge is `forkCharge c`
and the shares are `forkShares s`, `c` and `s` their rows at `U`. -/
theorem chargedPhiAtShares_of_ne_one (c : ℕ → ℝ≥0) (s : ℕ → ℝ≥0∞) (z : ℕ → ℝ≥0∞) {n : ℕ}
    (hn : n ≠ 1) : fork.chargedPhiAtShares (forkCharge c) (forkShares s) z n =
      (stopShare n + passShare n * (1 + next z n)⁻¹)⁻¹ := by
  rw [chargedPhiAtShares_apply]
  refine congrArg _ ?_
  simp only [div_eq_mul_inv]
  refine (tsum_forkShares_mul s hn
    (fun i => (fork.prodCharge (forkCharge c) z (R := n) i)⁻¹) (b := (1 + next z n)⁻¹)
    fun i => by rw [prodCharge_succ c z hn]).trans ?_
  rw [prodCharge_zero c z hn, inv_one, mul_one]

/-- The charged operator at `U` does not read the vector. Here, on the fork, the charge is
`forkCharge c` and the shares are `forkShares s`, `c` and `s` their rows at `U`. -/
theorem chargedPhiAtShares_one (c : ℕ → ℝ≥0) (s : ℕ → ℝ≥0∞) (z : ℕ → ℝ≥0∞) :
    fork.chargedPhiAtShares (forkCharge c) (forkShares s) z 1 = (∑' i, s i / c i)⁻¹ := by
  rw [chargedPhiAtShares_apply]
  refine congrArg _ (tsum_congr fun i => ?_)
  rw [prodCharge_one]
  simp [forkShares]

/-- **The solved vector**, `u` its value at `U`: `2(17 + u)/(18 + u)` at the start and
`2 + 14·2^k` at `T_k`. -/
def solution (u : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  if n = 0 then 2 * (17 + u) / (18 + u) else if n = 1 then u else (4 + 7 * 2 ^ n) / 2

/-- One plus the value of the solution at the next rules of rule `0` is `17 + u`. -/
theorem next_solution_zero (u : ℝ≥0) : 1 + next (fun k => (solution u k : ℝ≥0∞)) 0 =
    ((17 + u : ℝ≥0) : ℝ≥0∞) := by
  have h2 : solution u 2 = 16 := by
    simp only [solution]
    rw [← NNReal.coe_inj]
    norm_num
  have h1 : solution u 1 = u := by simp [solution]
  rw [next, if_pos rfl, h1, h2, ← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.coe_add,
    ENNReal.coe_inj]
  rw [← NNReal.coe_inj]
  push_cast
  ring

/-- One plus the value of the solution at the next rule of a rule `n ≥ 2` is `3 + 7·2^n`. -/
theorem next_solution_of_two_le (u : ℝ≥0) {n : ℕ} (hn : 2 ≤ n) :
    1 + next (fun k => (solution u k : ℝ≥0∞)) n = ((3 + 7 * 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have h1 : solution u (n + 1) = 2 + 7 * 2 ^ n := by
    simp only [solution]
    rw [if_neg (by omega), if_neg (by omega), ← NNReal.coe_inj]
    push_cast
    ring
  rw [next, if_neg (by omega), h1, ← ENNReal.coe_one, ← ENNReal.coe_add, ENNReal.coe_inj]
  ring

/-- **The solved vector `solution u` is the least fixed point** under a charge floor at share scale
at most one, where `Σ_i s_i/c_i = 1/u` with `u` positive. Here, on the fork, the charge is
`forkCharge c` and the shares are `forkShares s`, `c` and `s` their rows at `U`. -/
theorem chargedLfp_eq_solution {c : ℕ → ℝ≥0} {s : ℕ → ℝ≥0∞} {u : ℝ≥0} (hu : 0 < u)
    (hc : fork.HasChargeFloor (forkCharge c)) (hs1 : ∑' i, s i ≤ 1)
    (hsu : ∑' i, s i / c i = (u : ℝ≥0∞)⁻¹) :
    fork.chargedLfp (forkCharge c) (forkShares s) = fun n => (solution u n : ℝ≥0∞) := by
  refine (eq_chargedLfp_of_isFixedPt_of_shareScale_le_one hc (fun n => ?_)
    (funext fun n => ?_)).symm
  · rw [shareScale_forkShares]
    split_ifs
    · exact hs1
    · exact le_rfl
  by_cases h1 : n = 1
  · subst h1
    rw [chargedPhiAtShares_one, hsu, inv_inv]
    simp [solution]
  rw [chargedPhiAtShares_of_ne_one c s _ h1]
  have hu' : (0 : ℝ) < u := hu
  by_cases h0 : n = 0
  · subst h0
    rw [next_solution_zero, ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_mul,
      ← ENNReal.coe_add, ← ENNReal.coe_inv (add_pos_of_pos_of_nonneg (stopShare_pos 0) zero_le).ne',
      ENNReal.coe_inj, ← NNReal.coe_inj]
    simp only [stopShare, passShare, solution, if_true]
    push_cast
    field_simp
    ring
  · rw [next_solution_of_two_le u (by omega), ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_mul,
      ← ENNReal.coe_add, ← ENNReal.coe_inv (add_pos_of_pos_of_nonneg (stopShare_pos n) zero_le).ne',
      ENNReal.coe_inj, ← NNReal.coe_inj]
    simp only [stopShare, passShare, solution, h0, h1, if_false]
    push_cast
    field_simp
    ring

/-- One step of the expected charge of the pricing output at a rule other than `U`, at any vector
`x`. Here, on the fork, the charge is `forkCharge c` and the shares are `forkShares s`, `c` and `s`
their rows at `U`. -/
theorem chargePerNode_add_smul_of_ne_one (c : ℕ → ℝ≥0) (s : ℕ → ℝ≥0∞) (x z : ℕ → ℝ≥0∞) {n : ℕ}
    (hn : n ≠ 1) :
    (fork.chargePerNode (forkCharge c) (fork.pricingOutput (forkCharge c) (forkShares s) x) +
      fork.meanMatrix (fork.pricingOutput (forkCharge c) (forkShares s) x) • z) n =
      stopShare n * x n + passShare n * (x n * (1 + next x n)⁻¹ * (1 + next z n)) := by
  rw [chargePerNode_add_meanMatrix_smul_apply]
  have h : ∀ i : ℕ, fork.pricingOutput (forkCharge c) (forkShares s) x n i *
      fork.prodCharge (forkCharge c) z (R := n) i = forkShares s n i * (x n *
        (fork.prodCharge (forkCharge c) x (R := n) i)⁻¹ *
          fork.prodCharge (forkCharge c) z (R := n) i) := fun i => by
    rw [pricingOutput_apply, div_eq_mul_inv]
    ring
  refine (tsum_congr h).trans ((tsum_forkShares_mul s hn _
    (b := x n * (1 + next x n)⁻¹ * (1 + next z n)) fun i => ?_).trans ?_)
  · rw [prodCharge_succ c x hn, prodCharge_succ c z hn]
  · rw [prodCharge_zero c x hn, prodCharge_zero c z hn, inv_one, mul_one, mul_one]

section Gap

variable {c : ℕ → ℝ≥0} {s : ℕ → ℝ≥0∞} {u σ : ℝ≥0}

/-- The expected charge of the pricing output at the solved vector. -/
def outputCharge (c : ℕ → ℝ≥0) (s : ℕ → ℝ≥0∞) (u : ℝ≥0) : ℕ → ℝ≥0∞ :=
  fork.expectedCharge (forkCharge c) (fork.pricingOutput (forkCharge c) (forkShares s)
    fun n => (solution u n : ℝ≥0∞))

/-- At `T_k` the output takes either production with probability `1/2`. -/
theorem outputCharge_step (c : ℕ → ℝ≥0) (s : ℕ → ℝ≥0∞) (u : ℝ≥0) {n : ℕ} (hn : 2 ≤ n) :
    outputCharge c s u n = 1 + 2⁻¹ * outputCharge c s u (n + 1) := by
  have h2 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_inv two_ne_zero]; rfl
  have e1 : (stopShare n : ℝ≥0∞) * solution u n = 2⁻¹ := by
    rw [h2, ← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj]
    simp only [stopShare, solution, show n ≠ 0 by omega, show n ≠ 1 by omega, if_false]
    push_cast
    field_simp
  have e2 : (passShare n : ℝ≥0∞) * (solution u n * ((3 + 7 * 2 ^ n : ℝ≥0) : ℝ≥0∞)⁻¹) = 2⁻¹ := by
    rw [h2, ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ENNReal.coe_inj, ← NNReal.coe_inj]
    simp only [passShare, solution, show n ≠ 0 by omega, show n ≠ 1 by omega, if_false]
    push_cast
    field_simp
  conv_lhs => rw [outputCharge, expectedCharge_eq]
  rw [chargePerNode_add_smul_of_ne_one c s _ _ (by omega), next_solution_of_two_le u hn, e1,
    ← mul_assoc, e2, mul_add, mul_one, ← add_assoc, ENNReal.inv_two_add_inv_two]
  rw [next, if_neg (by omega)]
  rfl

/-- At `U` the output's expected charge is `u·σ`, `σ` the finite share scale there and `u` the value
of the solved vector at `U`, at a positive charge at `U`. -/
theorem outputCharge_one (hc : ∀ i, 0 < c i) (hσ : ∑' i, s i = σ) :
    outputCharge c s u 1 = u * σ := by
  rw [outputCharge, expectedCharge_eq_tsum_rows_mul_prodCharge]
  have h : ∀ i : ℕ, fork.pricingOutput (forkCharge c) (forkShares s)
      (fun n => (solution u n : ℝ≥0∞)) 1 i * fork.prodCharge (forkCharge c)
        (fork.expectedCharge (forkCharge c) (fork.pricingOutput (forkCharge c) (forkShares s)
          fun n => (solution u n : ℝ≥0∞))) (R := 1) i = u * s i := fun i => by
    rw [pricingOutput_apply, prodCharge_one, prodCharge_one,
      ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.mpr (hc i).ne') ENNReal.coe_ne_top, mul_comm]
    simp [solution, forkShares]
  refine (tsum_congr h).trans ?_
  rw [ENNReal.tsum_mul_left, hσ]

/-- At `T_k` the output's expected charge is `2`, at a positive charge and a finite share scale at
`U`. -/
theorem outputCharge_of_two_le (hc : ∀ i, 0 < c i) (hσ : ∑' i, s i = σ) {n : ℕ} (hn : 2 ≤ n) :
    outputCharge c s u n = 2 := by
  have h22 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  refine le_antisymm ?_ ?_
  · -- the vector `(⊤, u·σ, 2, 2, …)` is a supersolution
    have hle : outputCharge c s u ≤ fun k => if k = 0 then (⊤ : ℝ≥0∞) else
        if k = 1 then (u : ℝ≥0∞) * σ else 2 := by
      refine expectedCharge_le_of_le fun k => ?_
      by_cases h0 : k = 0
      · simp [h0]
      by_cases h1 : k = 1
      · subst h1
        have hone := outputCharge_one (u := u) hc hσ
        rw [outputCharge, expectedCharge_eq_tsum_rows_mul_prodCharge] at hone
        rw [chargePerNode_add_meanMatrix_smul_apply]
        simp only [one_ne_zero, if_false, if_true]
        refine le_trans (le_of_eq (tsum_congr fun i => ?_)) hone.le
        rw [prodCharge_one, prodCharge_one]
      · have hk : 2 ≤ k := by omega
        have h2 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_inv two_ne_zero]; rfl
        have e1 : (stopShare k : ℝ≥0∞) * solution u k = 2⁻¹ := by
          rw [h2, ← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj]
          simp only [stopShare, solution, h0, h1, if_false]
          push_cast
          field_simp
        have e2 : (passShare k : ℝ≥0∞) *
            (solution u k * ((3 + 7 * 2 ^ k : ℝ≥0) : ℝ≥0∞)⁻¹) = 2⁻¹ := by
          rw [h2, ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_mul, ← ENNReal.coe_mul,
            ENNReal.coe_inj, ← NNReal.coe_inj]
          simp only [passShare, solution, h0, h1, if_false]
          push_cast
          field_simp
        rw [chargePerNode_add_smul_of_ne_one c s _ _ h1, next_solution_of_two_le u hk, e1,
          ← mul_assoc, e2, next, if_neg h0]
        simp only [h0, h1, if_false, show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega]
        rw [mul_add, mul_one, ← add_assoc, ENNReal.inv_two_add_inv_two, h22, one_add_one_eq_two]
    refine (hle n).trans (le_of_eq ?_)
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, if_false]
  · have hk : ∀ k n, 2 ≤ n → 2 ≤ outputCharge c s u n + 2 * 2⁻¹ ^ k := by
      intro k
      induction k with
      | zero => exact fun n _ => by simp
      | succ k ih =>
        intro n hn
        rw [outputCharge_step c s u hn, pow_succ, ← mul_assoc, mul_comm (2 * 2⁻¹ ^ k), add_assoc,
          ← mul_add]
        calc (2 : ℝ≥0∞) = 1 + 2⁻¹ * 2 := by rw [h22, one_add_one_eq_two]
          _ ≤ _ := by gcongr; exact ih (n + 1) (by omega)
    have hlim : Tendsto (fun k : ℕ => outputCharge c s u n + 2 * (2⁻¹ : ℝ≥0∞) ^ k) atTop
        (𝓝 (outputCharge c s u n + 2 * 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two))
        (Or.inr ENNReal.ofNat_ne_top))
    rw [mul_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim fun k => hk k n hn

/-- **The gap at the start of the fork**: under a charge floor, with share scale `σ ≤ 1` at `U` and
a positive least fixed point `u` there, the least fixed point at the start minus the expected charge
of the pricing output is `(u(1 − σ) + 14)/(18 + u)`. Here, on the fork, the charge is `forkCharge c`
and the shares are `forkShares s`, `c` and `s` their rows at `U`. -/
theorem chargedLfp_sub_expectedCharge_zero (hu : 0 < u) (hσ1 : σ ≤ 1)
    (hc : fork.HasChargeFloor (forkCharge c)) (hσ : ∑' i, s i = σ)
    (hsu : ∑' i, s i / c i = (u : ℝ≥0∞)⁻¹) :
    fork.chargedLfp (forkCharge c) (forkShares s) 0 -
      fork.expectedCharge (forkCharge c) (fork.pricingOutput (forkCharge c) (forkShares s)
        (fork.chargedLfp (forkCharge c) (forkShares s))) 0 =
      (((u * (1 - σ) + 14) / (18 + u) : ℝ≥0) : ℝ≥0∞) := by
  have hcpos : ∀ i, 0 < c i := fun i => by
    obtain ⟨g, hg, hle⟩ := hc
    have h := hle 1 i
    simp only [forkCharge, if_true] at h
    exact hg.trans_le h
  rw [chargedLfp_eq_solution hu hc (hσ ▸ ENNReal.coe_le_one_iff.mpr hσ1) hsu]
  have hy : outputCharge c s u 0 = (((20 + u + u * σ) / (18 + u) : ℝ≥0) : ℝ≥0∞) := by
    rw [outputCharge, expectedCharge_eq, chargePerNode_add_smul_of_ne_one c s _ _ zero_ne_one,
      next_solution_zero]
    change (stopShare 0 : ℝ≥0∞) * _ + _ * (_ * (1 + next (outputCharge c s u) 0)) = _
    rw [next, if_pos rfl, outputCharge_one hcpos hσ, outputCharge_of_two_le hcpos hσ le_rfl]
    rw [show (1 : ℝ≥0∞) + ((u : ℝ≥0∞) * σ + 2) = ((1 + (u * σ + 2) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
      ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_inj, ← NNReal.coe_inj]
    have hu' : (0 : ℝ) < u := hu
    simp only [stopShare, passShare, solution, if_true]
    push_cast
    field_simp
    ring
  have hx : solution u 0 = (u * (1 - σ) + 14) / (18 + u) + (20 + u + u * σ) / (18 + u) := by
    rw [← NNReal.coe_inj]
    simp only [solution, if_true]
    push_cast [NNReal.coe_sub hσ1]
    rw [← add_div]
    congr 1
    ring
  change (solution u 0 : ℝ≥0∞) - outputCharge c s u 0 = _
  rw [hy, hx, ENNReal.coe_add, ENNReal.add_sub_cancel_right ENNReal.coe_ne_top]

end Gap

/-! ### Computable rows -/

/-- The charge of the fork is a computable row where the row at `U` is computable jointly in the
code and the number of the production. -/
theorem isComputableRow_forkCharge {c : Code → ℕ → ℝ≥0} {k : Code → ℕ → FracCode}
    (hk : Computable₂ k) (h : ∀ e i, (c e i : ℝ≥0∞) = ENNReal.ofFracCode (k e i)) :
    presentation.IsComputableRow fun e n i => (forkCharge (c e) n i : ℝ≥0∞) := by
  refine ⟨fun e q => bif decide (q.1 = 1) then k e q.2 else FracCode.ofNat 1, ?_, fun e n i => ?_⟩
  · exact (Computable.cond (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.const 1)) (hk.comp Computable.fst (Computable.snd.comp Computable.snd))
      (Computable.const _)).to₂
  · change (forkCharge (c e) n i : ℝ≥0∞) =
      ENNReal.ofFracCode (bif decide (n = 1) then k e i else FracCode.ofNat 1)
    by_cases hn : n = 1
    · simp only [forkCharge, hn, if_true, decide_true, cond_true]
      exact h e i
    · simp [forkCharge, hn]

/-- The code of `a + 7·2^n`. -/
def towerCode (a n : ℕ) : FracCode :=
  FracCode.add (FracCode.ofNat a) (FracCode.natMul 7 (FracCode.pow (FracCode.ofNat 2) n))

/-- The code `towerCode a n` names `a + 7·2^n`. -/
theorem ofFracCode_towerCode (a n : ℕ) :
    ENNReal.ofFracCode (towerCode a n) = (a : ℝ≥0∞) + 7 * 2 ^ n := by
  simp [towerCode]

/-- The code `towerCode a` is primitive recursive. -/
theorem primrec_towerCode (a : ℕ) : Primrec (towerCode a) :=
  FracCode.primrec₂_add.comp (Primrec.const _) (FracCode.primrec₂_natMul.comp (Primrec.const _)
    (FracCode.primrec₂_pow.comp (Primrec.const _) Primrec.id))

/-- The codes of the shares away from `U`. -/
def plainShareCode (q : ℕ × ℕ) : FracCode :=
  bif decide (q.2 = 0) then
    bif decide (q.1 = 0) then some (1, 1) else FracCode.div (FracCode.ofNat 1) (towerCode 4 q.1)
  else FracCode.mul (bif decide (q.1 = 0) then some (1, 1)
    else FracCode.div (towerCode 3 q.1) (towerCode 4 q.1)) (FracCode.pow (some (1, 1)) q.2)

/-- The code of the plain shares is primitive recursive. -/
theorem primrec_plainShareCode : Primrec plainShareCode :=
  Primrec.cond (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0))
    (Primrec.cond (Primrec.eq.decide.comp Primrec.fst (Primrec.const 0)) (Primrec.const _)
      (FracCode.primrec₂_div.comp (Primrec.const _) ((primrec_towerCode 4).comp Primrec.fst)))
    (FracCode.primrec₂_mul.comp
      (Primrec.cond (Primrec.eq.decide.comp Primrec.fst (Primrec.const 0)) (Primrec.const _)
        (FracCode.primrec₂_div.comp ((primrec_towerCode 3).comp Primrec.fst)
          ((primrec_towerCode 4).comp Primrec.fst)))
      (FracCode.primrec₂_pow.comp (Primrec.const _) Primrec.snd))

/-- The shares of the fork are a computable row where the row at `U` is computable jointly in the
code and the number of the production. -/
theorem isComputableRow_forkShares {s : Code → ℕ → ℝ≥0∞} {k : Code → ℕ → FracCode}
    (hk : Computable₂ k) (h : ∀ e i, s e i = ENNReal.ofFracCode (k e i)) :
    presentation.IsComputableRow fun e => forkShares (s e) := by
  have h2 : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
    have := ENNReal.ofFracCode_pow_half 1
    simpa [ENNReal.ofFracCode_pow] using this
  refine ⟨fun e q => bif decide (q.1 = 1) then k e q.2 else plainShareCode q, ?_, fun e n i => ?_⟩
  · exact (Computable.cond (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.const 1)) (hk.comp Computable.fst (Computable.snd.comp Computable.snd))
      (primrec_plainShareCode.to_comp.comp Computable.snd)).to₂
  · change forkShares (s e) n i =
      ENNReal.ofFracCode (bif decide (n = 1) then k e i else plainShareCode (n, i))
    by_cases hn : n = 1
    · simp only [forkShares, hn, if_true, decide_true, cond_true]
      exact h e i
    · have h4 : (4 + 7 * 2 ^ n : ℝ≥0) ≠ 0 := by positivity
      simp only [forkShares, hn, if_false, decide_false, cond_false, plainShareCode]
      by_cases hi : i = 0 <;> by_cases h0 : n = 0 <;>
        simp [hi, h0, stopShare, passShare, ENNReal.ofFracCode_pow, h2, ofFracCode_towerCode,
          ENNReal.coe_div h4]

/-! ### No code for the floor -/

/-- The charge at `U` at the code `e`: `2^{-(i+2)}` at the first halting step `i` of `e` on input
`0`, `1` elsewhere. -/
def haltingCharge (e : Code) (i : ℕ) : ℝ≥0 := EnumeratedFloorCodeWitness.charge e () i

/-- The shares `2^{-(i+1)}` at `U`. -/
def halvingShares (i : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (i + 1)

/-- The least fixed point at `U` is finite and positive, `1` where the code never halts on `0` and
at most `1/2` where it halts. -/
theorem exists_value_haltingCharge (e : Code) : ∃ u : ℝ≥0, 0 < u ∧
    ∑' i, halvingShares i / haltingCharge e i = (u : ℝ≥0∞)⁻¹ ∧
      ((e.eval 0).Dom → u ≤ 2⁻¹) ∧ (¬ (e.eval 0).Dom → u = 1) := by
  have hx := EnumeratedFloorCodeWitness.chargedLfp_eq e ()
  have hsol := isSolvedCharge_chargedLfp_of_hasChargeFloor
    (G := EnumeratedShareScaleWitness.manyTerminals)
    (fun R => IsProductive.step (0 : ℕ) fun S hS => absurd rfl hS)
    EnumeratedFloorCodeWitness.isShareProfile
    (EnumeratedFloorCodeWitness.hasChargeFloor e)
  refine ⟨(EnumeratedShareScaleWitness.manyTerminals.chargedLfp
    (EnumeratedFloorCodeWitness.charge e) EnumeratedFloorCodeWitness.shares ()).toNNReal,
    ENNReal.toNNReal_pos (hsol.pos ()).ne' (hsol.ne_top ()), ?_, fun he => ?_, fun he => ?_⟩
  · rw [ENNReal.coe_toNNReal (hsol.ne_top ()), hx, inv_inv]
    rfl
  · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hsol.ne_top ()), ENNReal.coe_inv two_ne_zero]
    exact EnumeratedFloorCodeWitness.chargedLfp_le_half he ()
  · rw [EnumeratedFloorCodeWitness.chargedLfp_eq_one he, ENNReal.toNNReal_one]

/-- **With no computable code for the floor the gap to the expected charge need not be upper
semicomputable.** On the fork presented by enumeration over the codes, at a charge with a floor at
every code and one share profile, both computable rows, the skeleton productive: no positive finite
fraction code computable in the code lies below every charge at every code, and the least fixed
point minus the expected charge of the pricing output, over the code and the rule, is not upper
semicomputable. Here the charge at the code `e` is `forkCharge (haltingCharge e)` and the share
profile is `forkShares halvingShares`. -/
theorem gap_not_isUpperSemicomputable_without_floorCode :
    fork.Productive ∧
      presentation.IsComputableRow (fun e n i => (forkCharge (haltingCharge e) n i : ℝ≥0∞)) ∧
      presentation.IsComputableRow (fun _ => forkShares halvingShares) ∧
      (∀ e, fork.HasChargeFloor (forkCharge (haltingCharge e))) ∧
      (¬ ∃ cf : Code → FracCode, Computable cf ∧ (∀ e, ENNReal.ofFracCode (cf e) ≠ 0) ∧
        (∀ e, ENNReal.ofFracCode (cf e) ≠ ⊤) ∧
        ∀ e n i, ENNReal.ofFracCode (cf e) ≤ forkCharge (haltingCharge e) n i) ∧
      fork.IsShareProfile (forkShares halvingShares) ∧
      ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ =>
        fork.chargedLfp (forkCharge (haltingCharge q.1)) (forkShares halvingShares) q.2 -
          fork.expectedCharge (forkCharge (haltingCharge q.1))
            (fork.pricingOutput (forkCharge (haltingCharge q.1)) (forkShares halvingShares)
              (fork.chargedLfp (forkCharge (haltingCharge q.1))
                (forkShares halvingShares))) q.2 := by
  have hsum : ∑' i, halvingShares i = 1 := ENNReal.tsum_inv_two_pow_add_one
  have hfl : ∀ e, fork.HasChargeFloor (forkCharge (haltingCharge e)) := fun e => by
    obtain ⟨g, hg, hle⟩ := EnumeratedFloorCodeWitness.hasChargeFloor e
    refine ⟨min g 1, lt_min hg one_pos, fun n i => ?_⟩
    unfold forkCharge
    split_ifs
    · exact (min_le_left _ _).trans (hle () i)
    · exact min_le_right _ _
  refine ⟨fun n => IsProductive.step (0 : ℕ) fun S hS => absurd (by simp [refs]) hS,
    ?_, ?_, hfl, fun ⟨cf, hcf, h0, ht, hle⟩ => EnumeratedFloorCodeWitness.not_exists_floorCode
      ⟨cf, hcf, h0, ht, fun e _ i => by simpa [forkCharge, haltingCharge] using hle e 1 i⟩,
    ⟨isUnnormalizedShares_forkShares fun i =>
      ⟨ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _, by simp [halvingShares]⟩,
      fun n => ?_⟩, fun h => ?_⟩
  · obtain ⟨k, hk, hkv⟩ := EnumeratedFloorCodeWitness.isComputableRow_charge
    exact isComputableRow_forkCharge (k := fun e i => k e ((), i))
      (hk.comp Computable.fst ((Computable.const ()).pair Computable.snd)) fun e i => hkv e () i
  · obtain ⟨k, hk, hkv⟩ := EnumeratedFloorCodeWitness.isComputableRow_shares
    exact isComputableRow_forkShares (k := fun e i => k e ((), i))
      (hk.comp Computable.fst ((Computable.const ()).pair Computable.snd)) fun e i => hkv e () i
  · rw [shareScale_forkShares]
    split_ifs
    · exact hsum
    · rfl
  have hgap : ∀ (e : Code) (u : ℝ≥0), 0 < u →
      ∑' i, halvingShares i / haltingCharge e i = (u : ℝ≥0∞)⁻¹ →
      fork.chargedLfp (forkCharge (haltingCharge e)) (forkShares halvingShares) 0 -
        fork.expectedCharge (forkCharge (haltingCharge e))
          (fork.pricingOutput (forkCharge (haltingCharge e)) (forkShares halvingShares)
            (fork.chargedLfp (forkCharge (haltingCharge e)) (forkShares halvingShares))) 0 =
        ((14 / (18 + u) : ℝ≥0) : ℝ≥0∞) := fun e u hu hsu => by
    rw [chargedLfp_sub_expectedCharge_zero hu (σ := 1) le_rfl (hfl e)
      (by rw [hsum, ENNReal.coe_one]) hsu, tsub_self, mul_zero, zero_add]
  refine ShareScaleAboveOneHaltingWitness.not_isUpperSemicomputable_of_dom_ge_of_not_dom_le
    (n := 0) (a := ((14 / 19 : ℝ≥0) : ℝ≥0∞)) (b := ((14 / (18 + 2⁻¹) : ℝ≥0) : ℝ≥0∞)) ?_
    (fun e he => ?_) (fun e he => ?_)
    (h.comp (f := fun e : Code => (e, 0)) (Computable.id.pair (Computable.const 0)))
  · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    push_cast
    norm_num
  · obtain ⟨u, hu, hsu, h1, -⟩ := exists_value_haltingCharge e
    refine le_trans ?_ (hgap e u hu hsu).ge
    rw [ENNReal.coe_le_coe]
    gcongr
    exact h1 he
  · obtain ⟨u, hu, hsu, -, h1⟩ := exists_value_haltingCharge e
    refine (hgap e u hu hsu).le.trans ?_
    rw [h1 he, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    norm_num

/-! ### A share scale read only from below -/

/-- The charge at `U`: `10` on the production `0`, `1` elsewhere. -/
def dearFirst (i : ℕ) : ℝ≥0 := if i = 0 then 10 else 1

/-- The shares at `U` at the code `e`: `1/2` on the production `0` and, on the production `i + 1`,
`2^{-(i+1)}/4`, with `1/4` more at the first halting step `i` of `e` on input `0`. -/
def risingShares (e : Code) : ℕ → ℝ≥0∞
  | 0 => 2⁻¹
  | i + 1 => 4⁻¹ * 2⁻¹ ^ (i + 1) + if firstHalt e i then 4⁻¹ else 0

/-- The first halting step is met once where the code halts and never where it does not. -/
theorem tsum_firstHalt (e : Code) [Decidable (e.eval 0).Dom] :
    ∑' i, (if firstHalt e i then (4⁻¹ : ℝ≥0∞) else 0) = if (e.eval 0).Dom then 4⁻¹ else 0 := by
  split_ifs with he
  · obtain ⟨t, ht⟩ := EnumeratedFloorCodeWitness.exists_firstHalt he
    have hhalt : ∀ k, firstHalt e k = true → halted e 0 k = true := fun k hk => by
      unfold firstHalt at hk
      by_cases h0 : k = 0
      · subst h0
        simpa using hk
      · simp only [h0, decide_false, cond_false, Bool.and_eq_true] at hk
        exact hk.1
    rw [tsum_eq_single t fun k hk => ?_, if_pos ht]
    refine if_neg fun h => hk (le_antisymm ?_ ?_)
    · exact EnumeratedFloorCodeWitness.le_of_firstHalt (hhalt t ht) h
    · exact EnumeratedFloorCodeWitness.le_of_firstHalt (hhalt k h) ht
  · simp [EnumeratedFloorCodeWitness.firstHalt_eq_false he]

/-- The share scale at `U` and the least fixed point there: `σ = 1` and `u = 20/11` where the code
halts on `0`, `σ = 3/4` and `u = 10/3` where it does not. -/
theorem tsum_risingShares (e : Code) [Decidable (e.eval 0).Dom] :
    ∑' i, risingShares e i = (((if (e.eval 0).Dom then 1 else 3 / 4 : ℝ≥0)) : ℝ≥0∞) ∧
      ∑' i, risingShares e i / dearFirst i =
        (((if (e.eval 0).Dom then 20 / 11 else 10 / 3 : ℝ≥0)) : ℝ≥0∞)⁻¹ := by
  have htail : ∑' i, risingShares e (i + 1) =
      4⁻¹ + if (e.eval 0).Dom then (4⁻¹ : ℝ≥0∞) else 0 := by
    simp only [risingShares]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left,
      ENNReal.tsum_inv_two_pow_add_one, mul_one, tsum_firstHalt]
  have hd : ∀ i, risingShares e (i + 1) / dearFirst (i + 1) = risingShares e (i + 1) := fun i => by
    simp [dearFirst]
  constructor
  · rw [tsum_eq_zero_add' ENNReal.summable, htail]
    simp only [risingShares]
    split_ifs <;> rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    · rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    · rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
  · rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [hd]
    rw [htail]
    simp only [risingShares, dearFirst, if_true]
    split_ifs <;> rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    · rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    · rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num

/-- The fraction codes of `risingShares`. -/
def risingCode (e : Code) (i : ℕ) : FracCode :=
  bif decide (i = 0) then some (1, 1) else FracCode.add
    (FracCode.mul (some (1, 3)) (FracCode.pow (some (1, 1)) i))
    (bif firstHalt e (i - 1) then some (1, 3) else FracCode.ofNat 0)

/-- The code of the rising shares is computable. -/
theorem computable₂_risingCode : Computable₂ risingCode :=
  (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0))
    (Computable.const _) (FracCode.primrec₂_add.to_comp.comp
      (FracCode.primrec₂_mul.to_comp.comp (Computable.const _)
        (FracCode.primrec₂_pow.to_comp.comp (Computable.const _) Computable.snd))
      (Computable.cond (computable₂_firstHalt.comp Computable.fst
        (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1)))
        (Computable.const _) (Computable.const _)))).to₂

/-- The code `risingCode` names the rising shares. -/
theorem ofFracCode_risingCode (e : Code) (i : ℕ) :
    risingShares e i = ENNReal.ofFracCode (risingCode e i) := by
  have h2 : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
    have := ENNReal.ofFracCode_pow_half 1
    simpa [ENNReal.ofFracCode_pow] using this
  have h4 : ENNReal.ofFracCode (some (1, 3)) = 4⁻¹ := by
    rw [ENNReal.ofFracCode_some]
    norm_num
  cases i with
  | zero => simp [risingShares, risingCode, h2]
  | succ i =>
    simp only [risingShares, risingCode, Nat.succ_ne_zero, decide_false, cond_false,
      Nat.add_sub_cancel, ENNReal.ofFracCode_add, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_pow,
      h2, h4]
    cases firstHalt e i <;> simp [h4]

/-- **At a share scale that is not upper semicomputable the gap to the expected charge need not be
upper semicomputable.** On the fork presented by enumeration over the codes, at one charge at least
`1` on every production and unnormalised shares of share scale at most one at every rule, both
computable rows, the skeleton productive: the share scale, over the code and the rule, is not upper
semicomputable, and neither is the least fixed point minus the expected charge of the pricing
output. -/
theorem gap_not_isUpperSemicomputable_shareScale :
    fork.Productive ∧
      presentation.IsComputableRow (fun _ n i => (forkCharge dearFirst n i : ℝ≥0∞)) ∧
      presentation.IsComputableRow (fun e => forkShares (risingShares e)) ∧
      (∀ n i, 1 ≤ forkCharge dearFirst n i) ∧
      (∀ e, fork.IsUnnormalizedShares (forkShares (risingShares e))) ∧
      (∀ e n, fork.shareScale (forkShares (risingShares e)) n ≤ 1) ∧
      (¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ =>
        fork.shareScale (forkShares (risingShares q.1)) q.2) ∧
      ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ =>
        fork.chargedLfp (forkCharge dearFirst) (forkShares (risingShares q.1)) q.2 -
          fork.expectedCharge (forkCharge dearFirst)
            (fork.pricingOutput (forkCharge dearFirst) (forkShares (risingShares q.1))
              (fork.chargedLfp (forkCharge dearFirst) (forkShares (risingShares q.1)))) q.2 := by
  classical
  have h10 : ∀ n i, 1 ≤ forkCharge dearFirst n i := fun n i => by
    unfold forkCharge dearFirst
    split_ifs
    · norm_num
    · exact le_rfl
    · exact le_rfl
  have hfl : fork.HasChargeFloor (forkCharge dearFirst) := ⟨1, one_pos, h10⟩
  have h34 : (3 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have hσ1 : ∀ e : Code, (if (e.eval 0).Dom then 1 else 3 / 4 : ℝ≥0) ≤ 1 := fun e => by
    split_ifs
    · exact le_rfl
    · exact h34
  refine ⟨fun n => IsProductive.step (0 : ℕ) fun S hS => absurd (by simp [refs]) hS,
    ?_, isComputableRow_forkShares computable₂_risingCode ofFracCode_risingCode, h10,
    fun e => isUnnormalizedShares_forkShares fun i => ?_, fun e n => ?_, fun h => ?_, fun h => ?_⟩
  · refine isComputableRow_forkCharge (c := fun _ => dearFirst)
      (k := fun _ i => bif decide (i = 0) then FracCode.ofNat 10 else FracCode.ofNat 1) ?_
      fun e i => ?_
    · exact (Computable.cond (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0))
        (Computable.const _) (Computable.const _)).to₂
    · by_cases hi : i = 0 <;> simp [dearFirst, hi]
  · cases i with
    | zero => simp [risingShares]
    | succ i =>
      have hp : (0 : ℝ≥0∞) < 2⁻¹ ^ (i + 1) :=
        ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
      refine ⟨lt_of_lt_of_le (ENNReal.mul_pos (by simp) hp.ne') le_self_add, ?_⟩
      simp only [risingShares]
      split_ifs <;> finiteness
  · rw [shareScale_forkShares]
    split_ifs
    · rw [(tsum_risingShares e).1]
      exact ENNReal.coe_le_one_iff.mpr (hσ1 e)
    · exact le_rfl
  · refine ShareScaleAboveOneHaltingWitness.not_isUpperSemicomputable_of_dom_ge_of_not_dom_le
      (n := 0) (a := ((3 / 4 : ℝ≥0) : ℝ≥0∞)) (b := 1) ?_ (fun e he => ?_) (fun e he => ?_)
      (h.comp (f := fun e : Code => (e, 1)) (Computable.id.pair (Computable.const 1)))
    · rw [ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe]
      norm_num
    · dsimp only
      rw [shareScale_forkShares, if_pos rfl, (tsum_risingShares e).1, if_pos he, ENNReal.coe_one]
    · dsimp only
      rw [shareScale_forkShares, if_pos rfl, (tsum_risingShares e).1, if_neg he]
  have hgap := fun e : Code => chargedLfp_sub_expectedCharge_zero
    (u := if (e.eval 0).Dom then 20 / 11 else 10 / 3) (by split_ifs <;> positivity) (hσ1 e) hfl
    (tsum_risingShares e).1 (tsum_risingShares e).2
  refine ShareScaleAboveOneHaltingWitness.not_isUpperSemicomputable_of_dom_ge_of_not_dom_le
    (n := 0) (a := ((89 / 128 : ℝ≥0) : ℝ≥0∞)) (b := ((77 / 109 : ℝ≥0) : ℝ≥0∞)) ?_
    (fun e he => ?_) (fun e he => ?_)
    (h.comp (f := fun e : Code => (e, 0)) (Computable.id.pair (Computable.const 0)))
  · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    push_cast
    norm_num
  · refine le_trans (le_of_eq ?_) (hgap e).ge
    rw [if_pos he, if_pos he, tsub_self, mul_zero, zero_add, ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast
    norm_num
  · refine (hgap e).le.trans (le_of_eq ?_)
    rw [if_neg he, if_neg he, ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast [NNReal.coe_sub h34]
    norm_num

end ForkGapWitness

end CountableSkeleton

end PricedGrammars

end

end
