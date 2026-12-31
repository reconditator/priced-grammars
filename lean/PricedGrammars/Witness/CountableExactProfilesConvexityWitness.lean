/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.Basic
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ExactnessTest
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The exact profiles are neither convex nor closed under per-rule assembly

The skeleton is `R_n → a | ⟨R_n⟩ | ⟨R_{n+1}⟩` over the rules `n ≥ 0`, at the unit charge. Three
rows of shares are used at the rule `R_n`, all over `D_n = 16 + 4·2^n` and all with the share
`1/D_n` on the terminal `a`:

* *mixed*: `(1, 10 + 2·2^n, 5 + 2·2^n)/D_n`;
* *stuck*: `(1, 14 + 4·2^n, 1)/D_n`, which repeats `R_n` and passes on as seldom as it stops;
* *passing*: `(1, 6, 9 + 4·2^n)/D_n`.

A profile whose row is stuck at one of every two consecutive rules has a root-choice law that
finishes: at a stuck rule a tree that does not repeat stops as often as it passes on, so the
probability of surviving halves over every two rules. Hence it is exact. The profile whose rows are
all mixed has the solved charge `4 + 2^n`, the pricing output `(1/4, 1/2, 1/4)` and a harmonic part
at least `2^n`, so it is not exact. It is the average of the two profiles that are stuck and passing
at alternate rules, and it is assembled rule by rule from the two that are stuck and mixed at
alternate rules.

## Main definitions

* `CountableSkeleton.ExactConvexityWitness.lazyChain` — the skeleton.
* `CountableSkeleton.ExactConvexityWitness.rowShares` — the three rows, by their numerators.
* `CountableSkeleton.ExactConvexityWitness.kindProfile` — the profile with a kind of row chosen at
  each rule.

## Main results

* `CountableSkeleton.ExactConvexityWitness.isExactProfile_kindProfile` — exact when one of every two
  consecutive rules has the stuck row.
* `CountableSkeleton.ExactConvexityWitness.not_isExactProfile_mixed` — the mixed profile is not.
* `CountableSkeleton.ExactConvexityWitness.mixed_values` — its solved charge, its pricing output and
  the lower bound `2^n` of its harmonic part at `R_n`.
* `CountableSkeleton.ExactConvexityWitness.kindProfile_rows`,
  `CountableSkeleton.ExactConvexityWitness.half_smul_add_half_smul` — the rows of the two exact
  profiles and of their average, written out.
* `CountableSkeleton.ExactConvexityWitness.not_convex_isExactProfile` — the exact profiles are not
  convex.
* `CountableSkeleton.ExactConvexityWitness.not_isExactProfile_assembly` — nor closed under per-rule
  assembly.

## Modeling decisions

* The productions of every rule are `Fin 3`: `0` is `a`, `1` is `⟨R_n⟩`, `2` is `⟨R_{n+1}⟩`. Shares
  have values in `[0, ∞]`; convexity is `Convex` over `[0, ∞]` in the functions on productions, as
  for the certified share sets.

## Scope

* A witness: one skeleton, with finitely many productions at every rule and at most one reference in
  each. The charge is the unit charge, so the bounded-charge profiles are not what fails here.

## Tags

witness, countable skeleton, exact profile, convexity, assembly
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ExactConvexityWitness

/-- **The lazy chain** `R_n → a | ⟨R_n⟩ | ⟨R_{n+1}⟩`. -/
abbrev lazyChain : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n p := ![0, Finsupp.single n 1, Finsupp.single (n + 1) 1] p

/-- The numerators of the rows at `R_n`: kind `0` is mixed, `1` is stuck, `2` is passing. -/
def num (i : Fin 3) (n : ℕ) : Fin 3 → ℕ :=
  ![![1, 10 + 2 * 2 ^ n, 5 + 2 * 2 ^ n], ![1, 14 + 4 * 2 ^ n, 1], ![1, 6, 9 + 4 * 2 ^ n]] i

/-- **The rows of shares** at `R_n`, over `16 + 4·2^n`. -/
def rowShares (i : Fin 3) (n : ℕ) (p : Fin 3) : ℝ≥0∞ := (num i n p : ℝ≥0∞) / (16 + 4 * 2 ^ n : ℕ)

/-- **The profile** with the row of kind `c n` at `R_n`. -/
def kindProfile (c : ℕ → Fin 3) : ∀ n, lazyChain.Production n → ℝ≥0∞ :=
  fun n p => rowShares (c n) n p

private theorem den_ne_zero (n : ℕ) : ((16 + 4 * 2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast (by positivity : 16 + 4 * 2 ^ n ≠ 0)

/-- Every choice, rule by rule, among the three rows of shares of the lazy chain is a share profile.
-/
theorem isShareProfile_kindProfile (c : ℕ → Fin 3) : lazyChain.IsShareProfile (kindProfile c) := by
  refine ⟨fun n p => ⟨ENNReal.div_pos ?_ (ENNReal.natCast_ne_top _),
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (den_ne_zero n)⟩, fun n => ?_⟩
  · have h : num (c n) n p ≠ 0 := by
      generalize c n = i
      fin_cases i <;> fin_cases p <;> simp [num]
    exact_mod_cast h
  · have h : ∑ p, num (c n) n p = 16 + 4 * 2 ^ n := by
      generalize c n = i
      fin_cases i <;> simp [num, Fin.sum_univ_three] <;> ring
    change ∑' p : Fin 3, rowShares (c n) n p = 1
    rw [tsum_fintype]
    simp only [rowShares, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, h]
    exact ENNReal.mul_inv_cancel (den_ne_zero n) (ENNReal.natCast_ne_top _)

/-- The lazy chain is productive. -/
theorem productive_lazyChain : lazyChain.Productive := fun _ =>
  .step (0 : Fin 3) fun _ hS => absurd hS (by simp)

/-- The tree system of the lazy chain at any rows. -/
theorem generatingMap_eq (Q : ∀ n, lazyChain.Production n → ℝ≥0∞) (s : ℕ → ℝ≥0∞) (n : ℕ) :
    lazyChain.generatingMap Q s n =
      Q n (0 : Fin 3) + Q n (1 : Fin 3) * s n + Q n (2 : Fin 3) * s (n + 1) := by
  rw [generatingMap_apply]
  change ∑' p : Fin 3, _ = _
  rw [tsum_fintype, Fin.sum_univ_three]
  simp [Finsupp.prod_single_index]

/-- **The root-choice law finishes** for a profile of the lazy chain chosen rule by rule among its
three rows, when one of every two consecutive rules has the stuck row. -/
theorem isFinishing_kindProfile {c : ℕ → Fin 3} (hc : ∀ n, c n = 1 ∨ c (n + 1) = 1) :
    lazyChain.IsFinishing (kindProfile c) := by
  set q := lazyChain.extinctionVector (kindProfile c) with hq
  have hfix : lazyChain.generatingMap (kindProfile c) q = q := generatingMap_extinctionVector _
  have hle : ∀ n, q n ≤ 1 := fun n =>
    extinctionVector_le_one (isShareProfile_kindProfile c).rootChoiceLaw n
  set w : ℕ → ℝ := fun n => 1 - (q n).toReal with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n =>
    sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle n))
  have hw1 : ∀ n, w n ≤ 1 := fun n => sub_le_self _ ENNReal.toReal_nonneg
  have hqt : ∀ n, q n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (hle n)
  have heq : ∀ n, (16 + 4 * 2 ^ n : ℝ) * (q n).toReal =
      num (c n) n 0 + num (c n) n 1 * (q n).toReal + num (c n) n 2 * (q (n + 1)).toReal := by
    intro n
    have h := congrArg ENNReal.toReal (congrFun hfix n)
    have ht : ∀ p, kindProfile c n p ≠ ⊤ := fun p => ((isShareProfile_kindProfile c).1 n p).2
    rw [generatingMap_eq, ENNReal.toReal_add (by finiteness [ht 0, ht 1, hqt n])
      (by finiteness [ht 2, hqt (n + 1)]), ENNReal.toReal_add (ht 0) (by finiteness [ht 1, hqt n]),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    simp only [kindProfile, rowShares, ENNReal.toReal_div, ENNReal.toReal_natCast] at h
    have hD : ((16 + 4 * 2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp at h
    push_cast at h
    linarith
  have hmono : ∀ n, w n ≤ w (n + 1) := by
    intro n
    have h := heq n
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have h1 := hw0 (n + 1)
    simp only [hw] at h1 ⊢
    generalize c n = i at h
    fin_cases i <;> simp [num] at h ⊢ <;> nlinarith
  have hstuck : ∀ n, c n = 1 → w n ≤ w (n + 1) / 2 := by
    intro n hn
    have h := heq n
    rw [hn] at h
    simp only [hw]
    simp [num] at h
    linarith
  have hhalf : ∀ n, w n ≤ w (n + 2) / 2 := by
    intro n
    rcases hc n with h | h
    · exact (hstuck n h).trans (by linarith [hmono (n + 1)])
    · exact (hmono n).trans (hstuck (n + 1) h)
  have hpow : ∀ k n, w n ≤ (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simpa using hw1
    | succ k ih =>
      intro n
      calc w n ≤ w (n + 2) / 2 := hhalf n
        _ ≤ (1 / 2) ^ k / 2 := by linarith [ih (n + 2)]
        _ = (1 / 2) ^ (k + 1) := by ring
  have hzero : ∀ n, w n = 0 := fun n => le_antisymm
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      fun k => hpow k n) (hw0 n)
  refine funext fun n => ?_
  have h : (q n).toReal = 1 := by linarith [hzero n, show w n = 1 - (q n).toReal from rfl]
  exact (ENNReal.toReal_eq_one_iff _).1 h

/-- **A profile of the lazy chain chosen rule by rule among its three rows, with the stuck row at
one of every two consecutive rules, is exact** at the unit charge. -/
theorem isExactProfile_kindProfile {c : ℕ → Fin 3} (hc : ∀ n, c n = 1 ∨ c (n + 1) = 1) :
    lazyChain.IsExactProfile lazyChain.unitCharge (kindProfile c) := by
  have hsp := isShareProfile_kindProfile c
  exact (isSolvedCharge_chargedLfp_of_hasChargeFloor productive_lazyChain hsp
    lazyChain.hasChargeFloor_unitCharge).isExactAt_of_isFinishing hsp.isClosedShareProfile
      (isFinishing_kindProfile hc)

/-! ### The mixed profile -/

/-- The solved charge `4 + 2^n` of the mixed profile. -/
def mixedCharge (n : ℕ) : ℝ≥0∞ := 4 + 2 ^ n

private theorem den_eq (n : ℕ) : ((16 + 4 * 2 ^ n : ℕ) : ℝ≥0∞) = 4 * mixedCharge n := by
  push_cast [mixedCharge]
  ring

private theorem mixedCharge_ne_zero (n : ℕ) : mixedCharge n ≠ 0 := by simp [mixedCharge]

private theorem mixedCharge_ne_top (n : ℕ) : mixedCharge n ≠ ⊤ := by
  unfold mixedCharge
  finiteness

private theorem prodCharge_mixed (n : ℕ) (p : Fin 3) :
    lazyChain.prodCharge lazyChain.unitCharge mixedCharge (R := n) p =
      ![1, 1 + mixedCharge n, 1 + mixedCharge (n + 1)] p := by
  rw [prodCharge_eq_tsum]
  fin_cases p
  · simp [unitCharge]
  · rw [tsum_eq_single n fun S hS => by simp [Ne.symm hS]]
    simp [unitCharge]
  · rw [tsum_eq_single (n + 1) fun S hS => by simp [Ne.symm hS]]
    simp [unitCharge]

/-- Each mixed share of the lazy chain over its production charge, at the unit charge and `4 + 2^n`:
`1/D`, `2/D`, `1/D` with `D = 16 + 4·2^n`. -/
private theorem rowShares_div (n : ℕ) (p : Fin 3) :
    kindProfile (fun _ => 0) n p /
        lazyChain.prodCharge lazyChain.unitCharge mixedCharge (R := n) p =
      ![1, 2, 1] p / (4 * mixedCharge n) := by
  have h1 : ((10 + 2 * 2 ^ n : ℕ) : ℝ≥0∞) = 2 * (1 + mixedCharge n) := by
    push_cast [mixedCharge]
    ring
  have h2 : ((5 + 2 * 2 ^ n : ℕ) : ℝ≥0∞) = 1 + mixedCharge (n + 1) := by
    push_cast [mixedCharge]
    ring
  have hc : ∀ k, (1 + mixedCharge k) * (1 + mixedCharge k)⁻¹ = 1 := fun k =>
    ENNReal.mul_inv_cancel (by simp) (by finiteness [mixedCharge_ne_top k])
  rw [prodCharge_mixed]
  simp only [kindProfile, rowShares, den_eq, div_eq_mul_inv]
  fin_cases p
  · simp [num]
  · simp only [num, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
    rw [h1, mul_right_comm, mul_assoc 2, hc, mul_one]
  · simp only [num, Matrix.cons_val_zero, Matrix.cons_val, Fin.reduceFinMk]
    rw [h2, mul_right_comm, hc]

/-- `4 + 2^n` at `R_n` is a solved charge of the mixed profile of the lazy chain at the unit charge.
-/
theorem isSolvedCharge_mixedCharge :
    lazyChain.IsSolvedCharge lazyChain.unitCharge (kindProfile fun _ => 0) mixedCharge := by
  refine ⟨fun n => pos_iff_ne_zero.2 (mixedCharge_ne_zero n), mixedCharge_ne_top,
    funext fun n => ?_⟩
  rw [chargedPhiAtShares_apply]
  change (∑' p : Fin 3, _)⁻¹ = _
  simp only [rowShares_div]
  rw [tsum_fintype, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_eq_mul_inv]
  have h4 : (4 : ℝ≥0∞) * (4 * mixedCharge n)⁻¹ = (mixedCharge n)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [← add_mul, ← add_mul, show (1 + 2 + 1 : ℝ≥0∞) = 4 by norm_num, h4, inv_inv]

/-- The pricing output of the mixed profile of the lazy chain at the unit charge and the solved
charge `4 + 2^n` is `(1/4, 1/2, 1/4)` at every rule.
-/
theorem pricingOutput_mixedCharge (n : ℕ) (p : Fin 3) :
    lazyChain.pricingOutput lazyChain.unitCharge (kindProfile fun _ => 0) mixedCharge n p =
      ![1, 2, 1] p / 4 := by
  rw [pricingOutput_apply]
  have h := rowShares_div n p
  rw [div_eq_mul_inv] at h ⊢
  rw [mul_right_comm, h, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num))
    (Or.inl (by norm_num)), mul_assoc, mul_assoc,
    ENNReal.inv_mul_cancel (mixedCharge_ne_zero n) (mixedCharge_ne_top n), mul_one, div_eq_mul_inv]

/-- `2^n` is harmonic for the mean matrix of the pricing output of the mixed profile of the lazy
chain at the unit charge and the solved charge `4 + 2^n`. -/
theorem isHarmonic_two_pow :
    (lazyChain.meanMatrix (lazyChain.pricingOutput lazyChain.unitCharge (kindProfile fun _ => 0)
      mixedCharge)).IsHarmonic fun n => 2 ^ n := by
  refine funext fun n => ?_
  rw [meanMatrix_smul_apply]
  change ∑' p : Fin 3, _ = _
  rw [tsum_fintype, Fin.sum_univ_three]
  simp only [pricingOutput_mixedCharge]
  have h2 : (2 : ℝ≥0∞) / 4 = 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h4 : (4 : ℝ≥0∞)⁻¹ * (2 ^ n * 2) = 2⁻¹ * 2 ^ n := by
    rw [mul_comm ((2 : ℝ≥0∞) ^ n), ← mul_assoc, mul_comm (4 : ℝ≥0∞)⁻¹, ← div_eq_mul_inv, h2]
  have h5 : (2 : ℝ≥0∞)⁻¹ * 2 ^ n + 2⁻¹ * 2 ^ n = 2 ^ n := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  simpa [h2, pow_succ, h4] using h5

/-- **The mixed profile of the lazy chain is not exact at the unit charge**: its harmonic part is at
least `2^n`. -/
theorem not_isExactProfile_mixed :
    ¬ lazyChain.IsExactProfile lazyChain.unitCharge (kindProfile fun _ => 0) := by
  have hx : lazyChain.chargedLfp lazyChain.unitCharge (kindProfile fun _ => 0) = mixedCharge :=
    (eq_chargedLfp_of_hasChargeFloor lazyChain.hasChargeFloor_unitCharge
      (fun n => ((isShareProfile_kindProfile _).2 n).le) isSolvedCharge_mixedCharge).symm
  intro h
  rw [isExactProfile_iff, hx] at h
  have h0 := congrFun h 0
  rw [harmonicPart_apply] at h0
  have hle : ∀ n, (1 : ℝ≥0∞) ≤ ((lazyChain.meanMatrix (lazyChain.pricingOutput
      lazyChain.unitCharge (kindProfile fun _ => 0) mixedCharge)) ^ n • mixedCharge) 0 := by
    intro n
    have hh := congrFun (isHarmonic_two_pow.pow_smul n) 0
    refine le_trans (by simpa using hh.ge) (NonnegKernel.smul_mono_right _ (fun k => ?_) 0)
    exact le_add_self
  exact absurd ((le_iInf hle).trans_eq h0) (by simp)

/-- **The mixed profile, its solved charge, its law and its harmonic part**: on the lazy chain, the
least fixed point at the unit charge is `4 + 2^n`, the pricing output there is `(1/4, 1/2, 1/4)` at
every rule, and the harmonic part at `R_n` is at least `2^n`. -/
theorem mixed_values :
    lazyChain.chargedLfp lazyChain.unitCharge (kindProfile fun _ => 0) = (fun n => 4 + 2 ^ n) ∧
      (∀ n p, lazyChain.pricingOutput lazyChain.unitCharge (kindProfile fun _ => 0)
        (lazyChain.chargedLfp lazyChain.unitCharge (kindProfile fun _ => 0)) n p =
          ![1, 2, 1] p / 4) ∧
      ∀ n, 2 ^ n ≤ lazyChain.harmonicPart lazyChain.unitCharge (kindProfile fun _ => 0)
        (lazyChain.chargedLfp lazyChain.unitCharge (kindProfile fun _ => 0)) n := by
  have hx : lazyChain.chargedLfp lazyChain.unitCharge (kindProfile fun _ => 0) = mixedCharge :=
    (eq_chargedLfp_of_hasChargeFloor lazyChain.hasChargeFloor_unitCharge
      (fun n => ((isShareProfile_kindProfile _).2 n).le) isSolvedCharge_mixedCharge).symm
  rw [hx]
  refine ⟨rfl, pricingOutput_mixedCharge, fun n => ?_⟩
  rw [harmonicPart_apply]
  refine le_iInf fun k => ?_
  have hh := congrFun (isHarmonic_two_pow.pow_smul k) n
  exact hh.ge.trans (NonnegKernel.smul_mono_right _ (fun j => le_add_self) n)

/-! ### The two failures -/

/-- The kinds that are stuck at the even rules and `i` at the odd ones. -/
def evenStuck (i : Fin 3) (n : ℕ) : Fin 3 := if Even n then 1 else i

/-- The kinds that are stuck at the odd rules and `i` at the even ones. -/
def oddStuck (i : Fin 3) (n : ℕ) : Fin 3 := if Even n then i else 1

theorem evenStuck_or (i : Fin 3) (n : ℕ) : evenStuck i n = 1 ∨ evenStuck i (n + 1) = 1 := by
  by_cases h : Even n
  · exact Or.inl (if_pos h)
  · exact Or.inr (if_pos (by simpa [Nat.even_add_one] using h))

theorem oddStuck_or (i : Fin 3) (n : ℕ) : oddStuck i n = 1 ∨ oddStuck i (n + 1) = 1 := by
  by_cases h : Even n
  · exact Or.inr (if_neg (by simpa [Nat.even_add_one] using h))
  · exact Or.inl (if_neg h)

/-- **The mixed profile is the average** of the two profiles stuck and passing at alternate
rules. -/
theorem half_smul_add_half_smul :
    (2⁻¹ : ℝ≥0∞) • kindProfile (evenStuck 2) + (2⁻¹ : ℝ≥0∞) • kindProfile (oddStuck 2) =
      kindProfile fun _ => 0 := by
  funext n p
  have key : (2⁻¹ : ℝ≥0∞) * rowShares 1 n p + 2⁻¹ * rowShares 2 n p = rowShares 0 n p := by
    have h : num 1 n p + num 2 n p = 2 * num 0 n p := by
      fin_cases p <;> simp [num] <;> ring
    simp only [rowShares, div_eq_mul_inv]
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← mul_add, ← Nat.cast_add, h, Nat.cast_mul,
      ← mul_assoc, Nat.cast_ofNat, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  by_cases h : Even n
  · simpa [kindProfile, evenStuck, oddStuck, h] using key
  · simpa [kindProfile, evenStuck, oddStuck, h, add_comm] using key

/-- **The rows written out**, over `4(4 + 2^n)`: the profile stuck at the even rules and passing at
the odd ones, the profile the other way round, and their average. -/
theorem kindProfile_rows (n : ℕ) (p : Fin 3) :
    kindProfile (evenStuck 2) n p =
        ((if Even n then ![1, 14 + 4 * 2 ^ n, 1] p else ![1, 6, 9 + 4 * 2 ^ n] p : ℕ) : ℝ≥0∞) /
          (4 * (4 + 2 ^ n)) ∧
      kindProfile (oddStuck 2) n p =
        ((if Even n then ![1, 6, 9 + 4 * 2 ^ n] p else ![1, 14 + 4 * 2 ^ n, 1] p : ℕ) : ℝ≥0∞) /
          (4 * (4 + 2 ^ n)) ∧
      kindProfile (fun _ => 0) n p =
        ((![1, 10 + 2 * 2 ^ n, 5 + 2 * 2 ^ n] p : ℕ) : ℝ≥0∞) / (4 * (4 + 2 ^ n)) := by
  have hd : ((16 + 4 * 2 ^ n : ℕ) : ℝ≥0∞) = 4 * (4 + 2 ^ n) := den_eq n
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : Even n <;> simp only [kindProfile, rowShares, evenStuck, h, if_true, if_false, hd,
      num, Matrix.cons_val_one, Matrix.cons_val]
  · by_cases h : Even n <;> simp only [kindProfile, rowShares, oddStuck, h, if_true, if_false, hd,
      num, Matrix.cons_val_one, Matrix.cons_val]
  · simp only [kindProfile, rowShares, hd, num, Matrix.cons_val_zero]

/-- **The share profiles of the lazy chain exact at the unit charge are not convex.** -/
theorem not_convex_isExactProfile :
    ¬ Convex ℝ≥0∞ {sp : ∀ n, lazyChain.Production n → ℝ≥0∞ |
      lazyChain.IsShareProfile sp ∧ lazyChain.IsExactProfile lazyChain.unitCharge sp} := by
  intro h
  have h2 := h ⟨isShareProfile_kindProfile _, isExactProfile_kindProfile (evenStuck_or 2)⟩
    ⟨isShareProfile_kindProfile _, isExactProfile_kindProfile (oddStuck_or 2)⟩
    (zero_le : (0 : ℝ≥0∞) ≤ 2⁻¹) (zero_le : (0 : ℝ≥0∞) ≤ 2⁻¹) ENNReal.inv_two_add_inv_two
  rw [half_smul_add_half_smul] at h2
  exact not_isExactProfile_mixed h2.2

/-- **The profiles of the lazy chain exact at the unit charge are not closed under per-rule
assembly**: the mixed profile takes its rows at the even rules from an exact profile and at the odd
rules from another. -/
theorem not_isExactProfile_assembly :
    ∃ (sps : Bool → ∀ n, lazyChain.Production n → ℝ≥0∞) (a : ℕ → Bool),
      (∀ b, lazyChain.IsShareProfile (sps b) ∧
        lazyChain.IsExactProfile lazyChain.unitCharge (sps b)) ∧
      ¬ lazyChain.IsExactProfile lazyChain.unitCharge fun n p => sps (a n) n p := by
  refine ⟨fun b => kindProfile (if b then evenStuck 0 else oddStuck 0), fun n => decide ¬ Even n,
    fun b => ⟨isShareProfile_kindProfile _, ?_⟩, ?_⟩
  · cases b
    · exact isExactProfile_kindProfile (oddStuck_or 0)
    · exact isExactProfile_kindProfile (evenStuck_or 0)
  · refine fun h => not_isExactProfile_mixed
      ((congrArg _ (funext fun n => funext fun p => ?_)).mp h)
    by_cases hn : Even n <;> simp [kindProfile, evenStuck, oddStuck, hn]

end ExactConvexityWitness

end CountableSkeleton

end PricedGrammars
