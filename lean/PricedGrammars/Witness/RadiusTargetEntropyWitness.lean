/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy

/-!
# Witness: at a radius target the law of greatest entropy may have a zero and need not be unique

Among the proper laws whose mean matrix has a given spectral radius `r < 1`, if there are any, there
is one of greatest derivation entropy from a given rule
(`Skeleton.exists_maxEntropy_of_realRadius_eq`). On the skeleton `S → ⟨A⟩ | ⟨B⟩ | s`,
`A → a⟨A⟩ | ⟨B⟩ | e`, `B → b⟨B⟩ | ⟨A⟩ | e`, at `r = 1/2`, both of the following happen.

* **A zero.** From `A` the greatest entropy is `ln 20`, and every law that attains it has the rows
  `(1/2, 2/5, 1/10)` at `A` and `(1/2, 0, 1/2)` at `B`: the reference from `B` back to `A` has
  probability zero.
* **Two laws.** From `S` two laws of greatest entropy exist that give some derivation different
  probabilities.

The mechanism is the same in both. The two self-references are tied at the target, and the radius is
`1/2` exactly when neither exceeds `1/2` and `(1/2 − a)(1/2 − d) = b·f`, where `a`, `d` are the
probabilities of the self-references and `b`, `f` those of the crossings `A → ⟨B⟩`, `B → ⟨A⟩`. One
crossing may be opened at no cost. Opening both costs a part of the self-references that is worth
more entropy than the second crossing brings. The skeleton is symmetric in `A` and `B`, and the two
laws from `S` are a law of greatest entropy and its mirror image.

## Main definitions

* `RadiusTargetEntropyWitness.crossedLoops` — the skeleton.
* `RadiusTargetEntropyWitness.oneWayLaw` — the law with `S → ⟨A⟩` surely and the rows above.
* `RadiusTargetEntropyWitness.mirror` — the exchange of `A` and `B` in a table of rows.

## Main results

* `RadiusTargetEntropyWitness.realRadius_eq_half_iff` — the radius constraint in closed form.
* `RadiusTargetEntropyWitness.derivationEntropy_loop_le` — from `A`, a proper law of radius `1/2`
  has entropy at most `ln 20`.
* `RadiusTargetEntropyWitness.derivationEntropy_loop_eq_iff` — with equality exactly at the rows
  above.
* `RadiusTargetEntropyWitness.isGreatest_loop_iff` — so the laws of greatest entropy from `A` are
  exactly those with these rows, and each gives the reference from `B` to `A` probability zero.
* `RadiusTargetEntropyWitness.exists_two_laws_of_greatest_entropy` — from `S`, two proper laws of
  radius `1/2`, both of greatest entropy, and a derivation to which they give different
  probabilities.

## Modeling decisions

* The rules are `0 = S`, `1 = A`, `2 = B`. At `S` the productions are the reference to `A`, the
  reference to `B` and the exit; at `A` and at `B` they are the self-reference, the crossing to the
  other and the exit.
* The radius is `Matrix.realRadius` of the mean matrix of the whole skeleton, and the entropy is
  `Skeleton.derivationEntropy`.
* The rule `S` is not reached from `A`, so the rows at `S` are free in the results on `A`.

## Scope

One skeleton at one target. The two laws from `S` are given by existence: one is a law of greatest
entropy and the other its mirror image.

## Tags

witness, maximum entropy, spectral radius, uniqueness, zero probability
-/

@[expose] public section

open Matrix Real

namespace PricedGrammars

namespace RadiusTargetEntropyWitness

open Skeleton

/-! ### The skeleton and its laws -/

/-- The rule that a production references, for the productions `0` and `1` of each rule: from `S`
and `A`, `0` references `A` and `1` references `B`; from `B`, `0` references `B` and `1` references
`A`. At the exit `2` the value is `0`, which `crossedLoops` does not read. -/
def target : Fin 3 → Fin 3 → Fin 3 := ![![1, 2, 0], ![1, 2, 0], ![2, 1, 0]]

/-- The skeleton `S → ⟨A⟩ | ⟨B⟩ | s`, `A → a⟨A⟩ | ⟨B⟩ | e`, `B → b⟨B⟩ | ⟨A⟩ | e`, with
`S, A, B` the rules `0, 1, 2`; the production `2` is the exit at every rule. -/
abbrev crossedLoops : Skeleton (Fin 3) where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R (p : Fin 3) T := if p ≠ 2 ∧ T = target R p then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The one-way law** on `crossedLoops`: `S: (1, 0, 0)`, `A: (1/2, 2/5, 1/10)`,
`B: (1/2, 0, 1/2)`. -/
noncomputable def oneWayLaw : crossedLoops.ProdFun :=
  ![![1, 0, 0], ![1 / 2, 2 / 5, 1 / 10], ![1 / 2, 0, 1 / 2]]

/-- The exchange of `A` and `B` in a table of rows of `crossedLoops`. -/
def mirror (Q : crossedLoops.ProdFun) : crossedLoops.ProdFun :=
  ![![Q 0 (1 : Fin 3), Q 0 (0 : Fin 3), Q 0 (2 : Fin 3)], Q 2, Q 1]

/-- The row sum at a rule, written out. -/
lemma sum_production (f : Fin 3 → ℝ) : ∑ p : Fin 3, f p = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- A law of `crossedLoops` is proper iff its rows are nonnegative and sum to one, written out. -/
lemma isProperLaw_iff (Q : crossedLoops.ProdFun) : crossedLoops.IsProperLaw Q ↔
    (∀ R p : Fin 3, 0 ≤ Q R p) ∧
      ∀ R : Fin 3, Q R (0 : Fin 3) + Q R (1 : Fin 3) + Q R (2 : Fin 3) = 1 := by
  refine and_congr Iff.rfl (forall_congr' fun R => ?_)
  rw [← sum_production (Q R)]

/-- The mean matrix of a table of rows of `crossedLoops`. -/
theorem meanMatrix_crossedLoops (Q : crossedLoops.ProdFun) :
    crossedLoops.meanMatrix Q =
      !![0, Q 0 (0 : Fin 3), Q 0 (1 : Fin 3);
        0, Q 1 (0 : Fin 3), Q 1 (1 : Fin 3);
        0, Q 2 (1 : Fin 3), Q 2 (0 : Fin 3)] := by
  ext R T
  rw [meanMatrix_apply]
  refine (Fin.sum_univ_three _).trans ?_
  fin_cases R <;> fin_cases T <;> simp [target]

/-- The one-way law is proper on `crossedLoops`. -/
theorem isProperLaw_oneWayLaw : crossedLoops.IsProperLaw oneWayLaw := by
  rw [isProperLaw_iff]
  constructor
  · intro R p
    fin_cases R <;> fin_cases p <;> norm_num [oneWayLaw]
  · intro R
    fin_cases R
    · change (1 : ℝ) + 0 + 0 = 1
      norm_num
    · change (1 / 2 : ℝ) + 2 / 5 + 1 / 10 = 1
      norm_num
    · change (1 / 2 : ℝ) + 0 + 1 / 2 = 1
      norm_num

/-- The mirror image of a proper law of `crossedLoops` is proper. -/
theorem isProperLaw_mirror {Q : crossedLoops.ProdFun} (hQ : crossedLoops.IsProperLaw Q) :
    crossedLoops.IsProperLaw (mirror Q) := by
  rw [isProperLaw_iff] at hQ ⊢
  obtain ⟨h0, h1⟩ := hQ
  constructor
  · intro R p
    fin_cases R
    · fin_cases p
      exacts [h0 0 1, h0 0 0, h0 0 2]
    · exact h0 2 p
    · exact h0 1 p
  · intro R
    fin_cases R
    · have := h1 0
      change Q 0 (1 : Fin 3) + Q 0 (0 : Fin 3) + Q 0 (2 : Fin 3) = 1
      linarith
    · exact h1 2
    · exact h1 1

/-! ### The radius constraint -/

/-- Under a proper law of `crossedLoops`, a self-reference is no more probable than the radius. -/
lemma diag_le_realRadius {Q : crossedLoops.ProdFun} (hQ : crossedLoops.IsProperLaw Q)
    (R : Fin 3) :
    crossedLoops.meanMatrix Q R R ≤ Matrix.realRadius (crossedLoops.meanMatrix Q) := by
  have h := Matrix.le_spectralRadius_apply_diag
    (fun i j => crossedLoops.meanMatrix_nonneg hQ.1 i j) R
  exact (ENNReal.ofReal_le_iff_le_toReal (Matrix.spectralRadius_map_ofReal_ne_top _)).1 h

/-- Under a proper law of `crossedLoops` of positive radius `r`, the two self-references `a`, `d`
and the two crossings `b`, `f` satisfy `(r − a)(r − d) = b·f`. -/
lemma realRadius_equation {Q : crossedLoops.ProdFun} (hQ : crossedLoops.IsProperLaw Q)
    (hr : 0 < Matrix.realRadius (crossedLoops.meanMatrix Q)) :
    (Matrix.realRadius (crossedLoops.meanMatrix Q) - Q 1 (0 : Fin 3)) *
      (Matrix.realRadius (crossedLoops.meanMatrix Q) - Q 2 (0 : Fin 3)) =
        Q 1 (1 : Fin 3) * Q 2 (1 : Fin 3) := by
  obtain ⟨y, hy, he⟩ := Matrix.exists_mem_stdSimplex_vecMul_eq_realRadius_mul
    fun i j => crossedLoops.meanMatrix_nonneg hQ.1 i j
  set r := Matrix.realRadius (crossedLoops.meanMatrix Q)
  have hsum : y 0 + y 1 + y 2 = 1 := by rw [← Fin.sum_univ_three]; exact hy.2
  have hv : ∀ j, (y ᵥ* crossedLoops.meanMatrix Q) j = y 0 * crossedLoops.meanMatrix Q 0 j +
      y 1 * crossedLoops.meanMatrix Q 1 j + y 2 * crossedLoops.meanMatrix Q 2 j := fun j => by
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h0 : y 0 * 0 + y 1 * 0 + y 2 * 0 = r * y 0 := by
    rw [← he 0, hv, meanMatrix_crossedLoops]; rfl
  have h1 : y 0 * Q 0 (0 : Fin 3) + y 1 * Q 1 (0 : Fin 3) + y 2 * Q 2 (1 : Fin 3) = r * y 1 := by
    rw [← he 1, hv, meanMatrix_crossedLoops]; rfl
  have h2 : y 0 * Q 0 (1 : Fin 3) + y 1 * Q 1 (1 : Fin 3) + y 2 * Q 2 (0 : Fin 3) = r * y 2 := by
    rw [← he 2, hv, meanMatrix_crossedLoops]; rfl
  have hy0 : y 0 = 0 := (mul_eq_zero.1 (by linarith : r * y 0 = 0)).resolve_left hr.ne'
  rw [hy0] at h1 h2 hsum
  have e1 : y 1 * (r - Q 1 (0 : Fin 3)) = y 2 * Q 2 (1 : Fin 3) := by linarith
  have e2 : y 2 * (r - Q 2 (0 : Fin 3)) = y 1 * Q 1 (1 : Fin 3) := by linarith
  by_cases hy1 : y 1 = 0
  · have hy2 : y 2 = 1 := by linarith
    rw [hy1, hy2] at e1 e2
    have a1 : Q 2 (1 : Fin 3) = 0 := by linarith
    have a2 : r - Q 2 (0 : Fin 3) = 0 := by linarith
    rw [a1, a2, mul_zero, mul_zero]
  · refine mul_left_cancel₀ hy1 ?_
    linear_combination (r - Q 2 (0 : Fin 3)) * e1 + Q 2 (1 : Fin 3) * e2

/-- **The laws of radius one half.** A proper law of `crossedLoops` has radius `1/2` iff neither
self-reference exceeds `1/2` and `(1/2 − a)(1/2 − d) = b·f`, with `a`, `d` the probabilities of the
self-references and `b`, `f` those of the crossings. -/
theorem realRadius_eq_half_iff {Q : crossedLoops.ProdFun} (hQ : crossedLoops.IsProperLaw Q) :
    Matrix.realRadius (crossedLoops.meanMatrix Q) = 1 / 2 ↔
      Q 1 (0 : Fin 3) ≤ 1 / 2 ∧ Q 2 (0 : Fin 3) ≤ 1 / 2 ∧
        (1 / 2 - Q 1 (0 : Fin 3)) * (1 / 2 - Q 2 (0 : Fin 3)) =
          Q 1 (1 : Fin 3) * Q 2 (1 : Fin 3) := by
  have h1 := diag_le_realRadius hQ 1
  have h2 := diag_le_realRadius hQ 2
  rw [show crossedLoops.meanMatrix Q 1 1 = Q 1 (0 : Fin 3) by rw [meanMatrix_crossedLoops]; rfl]
    at h1
  rw [show crossedLoops.meanMatrix Q 2 2 = Q 2 (0 : Fin 3) by rw [meanMatrix_crossedLoops]; rfl]
    at h2
  constructor
  · intro hr
    have he := realRadius_equation hQ (by rw [hr]; norm_num)
    rw [hr] at h1 h2 he
    exact ⟨h1, h2, he⟩
  · rintro ⟨ha, hd, h⟩
    have h0 := hQ.1
    have hpos : 0 < Matrix.realRadius (crossedLoops.meanMatrix Q) := by
      rcases (h0 1 (0 : Fin 3)).lt_or_eq with ha0 | ha0
      · exact ha0.trans_le h1
      rcases (h0 2 (0 : Fin 3)).lt_or_eq with hd0 | hd0
      · exact hd0.trans_le h2
      rw [← ha0, ← hd0] at h
      have hf : 0 < Q 2 (1 : Fin 3) := by
        refine lt_of_le_of_ne (h0 2 (1 : Fin 3)) fun hf => ?_
        rw [← hf] at h
        norm_num at h
      have hle := Matrix.le_spectralRadius_of_le_vecMul (A := crossedLoops.meanMatrix Q)
        (v := ![0, Q 2 (1 : Fin 3), 1 / 2]) (i₀ := 1) (c := 1 / 2)
        (fun i j => crossedLoops.meanMatrix_nonneg hQ.1 i j)
        (fun k => by fin_cases k <;> simp [hf.le]) hf (by norm_num) (fun j => by
          have hv : (![0, Q 2 (1 : Fin 3), 1 / 2] ᵥ* crossedLoops.meanMatrix Q) j =
              0 * crossedLoops.meanMatrix Q 0 j +
                Q 2 (1 : Fin 3) * crossedLoops.meanMatrix Q 1 j +
                  1 / 2 * crossedLoops.meanMatrix Q 2 j := by
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
            rfl
          rw [hv, meanMatrix_crossedLoops]
          fin_cases j
          · change 1 / 2 * (0 : ℝ) ≤ 0 * 0 + Q 2 (1 : Fin 3) * 0 + 1 / 2 * 0
            norm_num
          · change 1 / 2 * Q 2 (1 : Fin 3) ≤ 0 * Q 0 (0 : Fin 3) +
              Q 2 (1 : Fin 3) * Q 1 (0 : Fin 3) + 1 / 2 * Q 2 (1 : Fin 3)
            rw [← ha0]
            linarith
          · change 1 / 2 * (1 / 2 : ℝ) ≤ 0 * Q 0 (1 : Fin 3) +
              Q 2 (1 : Fin 3) * Q 1 (1 : Fin 3) + 1 / 2 * Q 2 (0 : Fin 3)
            rw [← hd0]
            linarith)
      have := (ENNReal.ofReal_le_iff_le_toReal (Matrix.spectralRadius_map_ofReal_ne_top _)).1 hle
      exact lt_of_lt_of_le (by norm_num) this
    have he := realRadius_equation hQ hpos
    set r := Matrix.realRadius (crossedLoops.meanMatrix Q)
    rw [← he] at h
    rcases lt_trichotomy r (1 / 2) with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith

/-- The mirror image of a proper law of `crossedLoops` of radius `1/2` has radius `1/2`. -/
theorem realRadius_mirror {Q : crossedLoops.ProdFun} (hQ : crossedLoops.IsProperLaw Q)
    (hr : Matrix.realRadius (crossedLoops.meanMatrix Q) = 1 / 2) :
    Matrix.realRadius (crossedLoops.meanMatrix (mirror Q)) = 1 / 2 := by
  obtain ⟨ha, hd, h⟩ := (realRadius_eq_half_iff hQ).1 hr
  refine (realRadius_eq_half_iff (isProperLaw_mirror hQ)).2 ⟨hd, ha, ?_⟩
  change (1 / 2 - Q 2 (0 : Fin 3)) * (1 / 2 - Q 1 (0 : Fin 3)) = Q 2 (1 : Fin 3) * Q 1 (1 : Fin 3)
  linarith

/-- The one-way law on `crossedLoops` has radius `1/2`. -/
theorem realRadius_oneWayLaw :
    Matrix.realRadius (crossedLoops.meanMatrix oneWayLaw) = 1 / 2 := by
  refine (realRadius_eq_half_iff isProperLaw_oneWayLaw).2 ⟨le_rfl, le_rfl, ?_⟩
  change (1 / 2 - 1 / 2 : ℝ) * (1 / 2 - 1 / 2) = 2 / 5 * 0
  norm_num

/-! ### The entropies -/

/-- **The entropy system.** At a proper law of `crossedLoops` of radius `1/2` the entropy from a
rule is the entropy of its row plus the expected entropy below. -/
theorem derivationEntropy_system {Q : crossedLoops.ProdFun} (hQ : crossedLoops.IsProperLaw Q)
    (hr : Matrix.realRadius (crossedLoops.meanMatrix Q) = 1 / 2) :
    crossedLoops.derivationEntropy Q 0 =
        negMulLog (Q 0 (0 : Fin 3)) + negMulLog (Q 0 (1 : Fin 3)) + negMulLog (Q 0 (2 : Fin 3)) +
          (Q 0 (0 : Fin 3) * crossedLoops.derivationEntropy Q 1 +
            Q 0 (1 : Fin 3) * crossedLoops.derivationEntropy Q 2) ∧
      crossedLoops.derivationEntropy Q 1 =
        negMulLog (Q 1 (0 : Fin 3)) + negMulLog (Q 1 (1 : Fin 3)) + negMulLog (Q 1 (2 : Fin 3)) +
          (Q 1 (0 : Fin 3) * crossedLoops.derivationEntropy Q 1 +
            Q 1 (1 : Fin 3) * crossedLoops.derivationEntropy Q 2) ∧
      crossedLoops.derivationEntropy Q 2 =
        negMulLog (Q 2 (0 : Fin 3)) + negMulLog (Q 2 (1 : Fin 3)) + negMulLog (Q 2 (2 : Fin 3)) +
          (Q 2 (0 : Fin 3) * crossedLoops.derivationEntropy Q 2 +
            Q 2 (1 : Fin 3) * crossedLoops.derivationEntropy Q 1) := by
  have hsub : crossedLoops.IsSubcriticalLaw Q :=
    (Matrix.realRadius_lt_one_iff _).1 (by rw [hr]; norm_num)
  have h : ∀ R : Fin 3, crossedLoops.derivationEntropy Q R =
      negMulLog (Q R (0 : Fin 3)) + negMulLog (Q R (1 : Fin 3)) + negMulLog (Q R (2 : Fin 3)) +
        (crossedLoops.meanMatrix Q R 0 * crossedLoops.derivationEntropy Q 0 +
          crossedLoops.meanMatrix Q R 1 * crossedLoops.derivationEntropy Q 1 +
            crossedLoops.meanMatrix Q R 2 * crossedLoops.derivationEntropy Q 2) := by
    intro R
    have e := DerivationLaw.logDiversity_apply_eq_add_sum crossedLoops Q hsub R
    simp only [← EntropyLedger.derivationEntropy_eq_logDiversity crossedLoops hQ hsub] at e
    rw [e, DerivationLaw.ruleEntropy_def]
    exact congrArg₂ (· + ·) (Fin.sum_univ_three _) (Fin.sum_univ_three _)
  refine ⟨(h 0).trans ?_, (h 1).trans ?_, (h 2).trans ?_⟩ <;>
    rw [meanMatrix_crossedLoops]
  · change _ + (0 * _ + Q 0 (0 : Fin 3) * _ + Q 0 (1 : Fin 3) * _) = _
    ring
  · change _ + (0 * _ + Q 1 (0 : Fin 3) * _ + Q 1 (1 : Fin 3) * _) = _
    ring
  · change _ + (0 * _ + Q 2 (1 : Fin 3) * _ + Q 2 (0 : Fin 3) * _) = _
    ring

/-- At a proper law of `crossedLoops` of radius `1/2`, the mirror image has the same entropy from
`S` as the law. -/
theorem derivationEntropy_mirror {Q : crossedLoops.ProdFun} (hQ : crossedLoops.IsProperLaw Q)
    (hr : Matrix.realRadius (crossedLoops.meanMatrix Q) = 1 / 2) :
    crossedLoops.derivationEntropy (mirror Q) 0 = crossedLoops.derivationEntropy Q 0 := by
  obtain ⟨h0, h1, h2⟩ := derivationEntropy_system hQ hr
  obtain ⟨k0, k1, k2⟩ := derivationEntropy_system (isProperLaw_mirror hQ) (realRadius_mirror hQ hr)
  obtain ⟨ha, hd, hbf⟩ := (realRadius_eq_half_iff hQ).1 hr
  change _ = negMulLog (Q 0 (1 : Fin 3)) + negMulLog (Q 0 (0 : Fin 3)) +
    negMulLog (Q 0 (2 : Fin 3)) + (Q 0 (1 : Fin 3) * _ + Q 0 (0 : Fin 3) * _) at k0
  change _ = negMulLog (Q 2 (0 : Fin 3)) + negMulLog (Q 2 (1 : Fin 3)) +
    negMulLog (Q 2 (2 : Fin 3)) + (Q 2 (0 : Fin 3) * _ + Q 2 (1 : Fin 3) * _) at k1
  change _ = negMulLog (Q 1 (0 : Fin 3)) + negMulLog (Q 1 (1 : Fin 3)) +
    negMulLog (Q 1 (2 : Fin 3)) + (Q 1 (0 : Fin 3) * _ + Q 1 (1 : Fin 3) * _) at k2
  set x := crossedLoops.derivationEntropy (mirror Q) 1
  set y := crossedLoops.derivationEntropy (mirror Q) 2
  set x' := crossedLoops.derivationEntropy Q 1
  set y' := crossedLoops.derivationEntropy Q 2
  set a := Q 1 (0 : Fin 3)
  set d := Q 2 (0 : Fin 3)
  set b := Q 1 (1 : Fin 3)
  set f := Q 2 (1 : Fin 3)
  have e1 : (1 - a) * (y - x') = b * (x - y') := by linarith
  have e2 : (1 - d) * (x - y') = f * (y - x') := by linarith
  have hD : (1 - a) * (1 - d) - b * f ≠ 0 := by
    rw [← hbf]
    nlinarith
  have hy : y = x' := by
    have : ((1 - a) * (1 - d) - b * f) * (y - x') = 0 := by
      linear_combination (1 - d) * e1 + b * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD)
  have hx : x = y' := by
    have : ((1 - a) * (1 - d) - b * f) * (x - y') = 0 := by
      linear_combination f * e1 + (1 - a) * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD)
  rw [k0, h0, hy, hx]
  ring

/-! ### Three bounds on row entropies -/

/-- For `q > 0` and `x ≥ 0`, the entropy term `−x ln x` lies under its tangent at `q`. -/
lemma negMulLog_le_tangent {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    negMulLog x ≤ x * -log q + (q - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hq.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hx)
    rw [Real.log_div hq.ne' hx.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hx.le
    have h3 : x * (q / x - 1) = q - x := by field_simp
    rw [h3] at h2
    rw [negMulLog]
    linarith

/-- For `q > 0` and `x ≥ 0`, the entropy term `−x ln x` lies strictly under its tangent at `q`, off
`q`. -/
lemma negMulLog_lt_tangent {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hne : x ≠ q) :
    negMulLog x < x * -log q + (q - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hq]
  · have h := Real.log_lt_sub_one_of_pos (div_pos hq hx) fun h =>
      hne ((div_eq_one_iff_eq hx.ne').1 h).symm
    rw [Real.log_div hq.ne' hx.ne'] at h
    have h2 := mul_lt_mul_of_pos_left h hx
    have h3 : x * (q / x - 1) = q - x := by field_simp
    rw [h3] at h2
    rw [negMulLog]
    linarith

/-- `−ln (1/2) = ln 2`. -/
lemma neg_log_half : -log (1 / 2 : ℝ) = log 2 := by
  rw [one_div, Real.log_inv, neg_neg]

/-- Splitting a mass in two adds at most `ln 2` per unit. -/
lemma negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog x + negMulLog y ≤ negMulLog (x + y) + (x + y) * log 2 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · have h2 : 0 < (x + y) / 2 := by linarith
    have e1 := negMulLog_le_tangent h2 hx
    have e2 := negMulLog_le_tangent h2 hy
    rw [Real.log_div h.ne' two_ne_zero] at e1 e2
    rw [negMulLog.eq_1 (x + y)]
    linarith

/-- The entropy of a two-point law is at most `ln 2`. -/
lemma binary_le_log_two {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    negMulLog f + negMulLog (1 - f) ≤ log 2 := by
  have h := negMulLog_add_le h0 (sub_nonneg.2 h1)
  rw [add_sub_cancel, negMulLog_one, zero_add, one_mul] at h
  exact h

/-- The entropy of a two-point law `(f, 1 − f)` is at most `2·ln 2·√f`; here `f = t²` with
`0 < t ≤ 1`. -/
lemma binary_le_sqrt {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    negMulLog (t ^ 2) + negMulLog (1 - t ^ 2) ≤ 2 * log 2 * t := by
  have hL : 1 / 2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos two_pos
    linarith
  have hsq : t ^ 2 ≤ 1 := by nlinarith
  have e1 := negMulLog_le_tangent one_pos (sub_nonneg.2 hsq)
  rw [Real.log_one, neg_zero, mul_zero, zero_add] at e1
  have e2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * t) by positivity)
  rw [one_div, Real.log_inv, Real.log_mul two_ne_zero h0.ne'] at e2
  have e3 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 2 * t ^ 2 by positivity)
  have e4 : 2 * t ^ 2 * ((2 * t)⁻¹ - 1) = t - 2 * t ^ 2 := by field_simp
  rw [e4] at e3
  have e5 : negMulLog (t ^ 2) = -(2 * t ^ 2 * log t) := by
    rw [negMulLog, Real.log_pow]
    push_cast
    ring
  rw [e5]
  nlinarith [mul_nonneg (sub_nonneg.2 hL) (mul_nonneg h0.le (sub_nonneg.2 h1))]

/-- `ln (5/2) ≤ (4/3)·ln 2`. -/
lemma log_five_halves_le : log (5 / 2 : ℝ) ≤ 4 / 3 * log 2 := by
  have h : log ((5 / 2 : ℝ) ^ 3) ≤ log ((2 : ℝ) ^ 4) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- **The price of the second crossing.** With `b > 0` and `f` (`0 ≤ f ≤ 1`) the probabilities of
the two crossings and `u, v ≥ 0` the parts of the target that the two self-references leave unused,
`u·v = b·f`, the entropy brought by a second crossing of probability `f` is worth less than what the
unused parts cost, unless nothing is left unused. -/
lemma second_crossing_lt {b f u v : ℝ} (hb : 0 < b) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : u * v = b * f) (hne : u ≠ 0 ∨ v ≠ 0) :
    b * (negMulLog f + negMulLog (1 - f)) + b * f * log (5 / 2) <
      log 2 * (u + 2 * b * v) := by
  have hL : 0 < log 2 := Real.log_pos one_lt_two
  rcases hf0.eq_or_lt with rfl | hf
  · have hpos : 0 < u + 2 * b * v := by
      rcases hne with hu' | hv'
      · exact add_pos_of_pos_of_nonneg (hu.lt_of_ne hu'.symm) (by positivity)
      · exact add_pos_of_nonneg_of_pos hu (mul_pos (by positivity) (hv.lt_of_ne hv'.symm))
    simpa using mul_pos hL hpos
  · set t := √f with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 hf
    have ht2 : t ^ 2 = f := Real.sq_sqrt hf0
    have ht1 : t ≤ 1 := Real.sqrt_le_one.2 hf1
    have hcost : 14 / 5 * (b * t) ≤ u + 2 * b * v := by
      by_contra hlt
      push Not at hlt
      have hs : 0 ≤ u + 2 * b * v := by positivity
      have h1 : (u + 2 * b * v) ^ 2 < (14 / 5 * (b * t)) ^ 2 := pow_lt_pow_left₀ hlt hs two_ne_zero
      have h2 : 8 * (b * t) ^ 2 ≤ (u + 2 * b * v) ^ 2 := by
        have : (b * t) ^ 2 = b * (u * v) := by rw [h, mul_pow, ht2]; ring
        rw [this]
        nlinarith [sq_nonneg (u - 2 * b * v)]
      nlinarith [pow_pos (mul_pos hb ht0) 2]
    have hgain : negMulLog f + negMulLog (1 - f) + f * log (5 / 2) < log 2 * (14 / 5 * t) := by
      have hM : f * log (5 / 2) ≤ f * (4 / 3 * log 2) :=
        mul_le_mul_of_nonneg_left log_five_halves_le hf0
      rcases le_total t (1 / 2) with hle | hge
      · have h1 := binary_le_sqrt ht0 ht1
        rw [ht2] at h1
        have h2 : 0 ≤ log 2 * (t * (1 / 2 - t)) :=
          mul_nonneg hL.le (mul_nonneg ht0.le (by linarith))
        have h3 : 0 < log 2 * t := mul_pos hL ht0
        rw [← ht2] at hM h1 ⊢
        nlinarith
      · have h1 := binary_le_log_two hf0 hf1
        have h2 : 0 ≤ log 2 * ((t - 1 / 2) * (1 - t)) :=
          mul_nonneg hL.le (mul_nonneg (by linarith) (by linarith))
        have h3 : 0 ≤ log 2 * (t - 1 / 2) := mul_nonneg hL.le (by linarith)
        rw [← ht2] at hM h1 ⊢
        nlinarith
    calc _ = b * (negMulLog f + negMulLog (1 - f) + f * log (5 / 2)) := by ring
      _ < b * (log 2 * (14 / 5 * t)) := mul_lt_mul_of_pos_left hgain hb
      _ = log 2 * (14 / 5 * (b * t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost hL.le

/-! ### The greatest entropy from `A` -/

/-- `ln 20 = ln (5/2) + 3·ln 2`. -/
lemma log_twenty : log (20 : ℝ) = log (5 / 2) + 3 * log 2 := by
  rw [show (20 : ℝ) = 5 / 2 * 2 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast
  ring

/-- `−ln (2/5) = ln (5/2)`. -/
lemma neg_log_two_fifths : -log (2 / 5 : ℝ) = log (5 / 2) := by
  rw [← Real.log_inv]
  norm_num

/-- `−ln (1/10) = ln (5/2) + 2·ln 2`. -/
lemma neg_log_tenth : -log (1 / 10 : ℝ) = log (5 / 2) + 2 * log 2 := by
  rw [← Real.log_inv, show ((1 / 10 : ℝ))⁻¹ = 5 / 2 * 2 ^ 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  ring

/-- **The gap to `ln 20`, as a sum of three costs**: for numbers `a, b, e` (the row at `A`, summing
to one) and `d, f, g` (the row at `B`) with `(1/2 − a)(1/2 − d) = b·f`, and `x`, `y` (the entropies
from `A` and `B`) solving the two entropy equations of `derivationEntropy_system`,
`(1 − a)(1 − d) − b·f` times `ln 20 − x` is a weighted sum of three terms: the cost of the row at
`A` against `(1/2, 2/5, 1/10)`, plus the cost of the row at `B` against an even split, plus what
opening the second crossing loses. -/
lemma gap_identity {a b e d f g x y : ℝ} (hA : a + b + e = 1)
    (hbf : (1 / 2 - a) * (1 / 2 - d) = b * f)
    (hx : x = negMulLog a + negMulLog b + negMulLog e + (a * x + b * y))
    (hy : y = negMulLog d + negMulLog f + negMulLog g + (d * y + f * x)) :
    ((1 - a) * (1 - d) - b * f) * (log 20 - x) =
      (1 - d) * (a * log 2 + b * log (5 / 2) + e * (log (5 / 2) + 2 * log 2) -
          (negMulLog a + negMulLog b + negMulLog e)) +
        b * (negMulLog f + negMulLog (1 - f) + (1 - f) * log 2 -
          (negMulLog d + negMulLog f + negMulLog g)) +
        (log 2 * ((1 / 2 - a) + 2 * b * (1 / 2 - d)) -
          (b * (negMulLog f + negMulLog (1 - f)) + b * f * log (5 / 2))) := by
  obtain rfl : e = 1 - a - b := by linarith
  rw [log_twenty]
  linear_combination -(1 - d) * hx - b * hy + 2 * log 2 * hbf

/-- For numbers `a, b, e ≥ 0` (the row at `A`) and `d, f, g ≥ 0` (the row at `B`), each row summing
to one, with `a, d ≤ 1/2` and `(1/2 − a)(1/2 − d) = b·f`, and `x`, `y` (the entropies from `A` and
`B`) solving the two entropy equations of `derivationEntropy_system`: `x` is at most `ln 20`, with
equality only at the rows `(1/2, 2/5, 1/10)` and `(1/2, 0, 1/2)`. -/
lemma entropy_le_and_rows {a b e d f g x y : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (he0 : 0 ≤ e)
    (hd0 : 0 ≤ d) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hA : a + b + e = 1) (hB : d + f + g = 1)
    (ha : a ≤ 1 / 2) (hd : d ≤ 1 / 2) (hbf : (1 / 2 - a) * (1 / 2 - d) = b * f)
    (hx : x = negMulLog a + negMulLog b + negMulLog e + (a * x + b * y))
    (hy : y = negMulLog d + negMulLog f + negMulLog g + (d * y + f * x)) :
    x ≤ log 20 ∧ (x = log 20 →
      (a = 1 / 2 ∧ b = 2 / 5 ∧ e = 1 / 10) ∧ d = 1 / 2 ∧ f = 0 ∧ g = 1 / 2) := by
  have hid := gap_identity hA hbf hx hy
  have hL : 0 < log 2 := Real.log_pos one_lt_two
  have hD : 0 < (1 - a) * (1 - d) - b * f := by
    rw [← hbf]
    nlinarith
  have hga := negMulLog_le_tangent (show (0 : ℝ) < 1 / 2 by norm_num) ha0
  have hgb := negMulLog_le_tangent (show (0 : ℝ) < 2 / 5 by norm_num) hb0
  have hge := negMulLog_le_tangent (show (0 : ℝ) < 1 / 10 by norm_num) he0
  rw [neg_log_half] at hga
  rw [neg_log_two_fifths] at hgb
  rw [neg_log_tenth] at hge
  have h1 : 0 ≤ a * log 2 + b * log (5 / 2) + e * (log (5 / 2) + 2 * log 2) -
      (negMulLog a + negMulLog b + negMulLog e) := by linarith
  have h2 : 0 ≤ negMulLog f + negMulLog (1 - f) + (1 - f) * log 2 -
      (negMulLog d + negMulLog f + negMulLog g) := by
    have h := negMulLog_add_le hd0 hg0
    rw [show d + g = 1 - f by linarith] at h
    linarith
  have h3 : b ≠ 0 → (1 / 2 - a ≠ 0 ∨ 1 / 2 - d ≠ 0) →
      0 < log 2 * ((1 / 2 - a) + 2 * b * (1 / 2 - d)) -
        (b * (negMulLog f + negMulLog (1 - f)) + b * f * log (5 / 2)) := fun hb hne =>
    sub_pos.2 (second_crossing_lt (hb0.lt_of_ne hb.symm) hf0 (by linarith) (by linarith)
      (by linarith) hbf hne)
  have h3' : 0 ≤ log 2 * ((1 / 2 - a) + 2 * b * (1 / 2 - d)) -
      (b * (negMulLog f + negMulLog (1 - f)) + b * f * log (5 / 2)) := by
    by_cases hb : b = 0
    · rw [hb]
      have : 0 ≤ log 2 * (1 / 2 - a) := mul_nonneg hL.le (by linarith)
      linarith
    by_cases hne : 1 / 2 - a ≠ 0 ∨ 1 / 2 - d ≠ 0
    · exact (h3 hb hne).le
    · push Not at hne
      rw [hne.1, zero_mul] at hbf
      have hf : f = 0 := (mul_eq_zero.1 hbf.symm).resolve_left hb
      rw [hne.1, hne.2, hf]
      simp
  have hd1 : 0 < 1 - d := by linarith
  have t1 := mul_nonneg hd1.le h1
  have t2 := mul_nonneg hb0 h2
  constructor
  · by_contra hlt
    push Not at hlt
    have := mul_neg_of_pos_of_neg hD (sub_neg.2 hlt)
    linarith
  · intro heq
    rw [heq, sub_self, mul_zero] at hid
    have z1 := (mul_eq_zero.1 (by linarith : (1 - d) * (a * log 2 + b * log (5 / 2) +
      e * (log (5 / 2) + 2 * log 2) - (negMulLog a + negMulLog b + negMulLog e)) = 0)).resolve_left
        hd1.ne'
    have za : a = 1 / 2 := by
      by_contra hne
      have := negMulLog_lt_tangent (show (0 : ℝ) < 1 / 2 by norm_num) ha0 hne
      rw [neg_log_half] at this
      linarith
    have zb : b = 2 / 5 := by
      by_contra hne
      have := negMulLog_lt_tangent (show (0 : ℝ) < 2 / 5 by norm_num) hb0 hne
      rw [neg_log_two_fifths] at this
      linarith
    have zd : 1 / 2 - d = 0 := by
      by_contra hne
      have := h3 (by rw [zb]; norm_num) (Or.inr hne)
      linarith
    have zf : f = 0 := by
      rw [zd, mul_zero, zb] at hbf
      linarith
    exact ⟨⟨za, zb, by linarith⟩, by linarith, zf, by linarith⟩

/-- **The greatest entropy from `A` is at most `ln 20`**, among the proper laws of `crossedLoops` of
radius `1/2`. -/
theorem derivationEntropy_loop_le {Q : crossedLoops.ProdFun} (hQ : crossedLoops.IsProperLaw Q)
    (hr : Matrix.realRadius (crossedLoops.meanMatrix Q) = 1 / 2) :
    crossedLoops.derivationEntropy Q 1 ≤ log 20 := by
  obtain ⟨h0, h1⟩ := (isProperLaw_iff Q).1 hQ
  obtain ⟨ha, hd, hbf⟩ := (realRadius_eq_half_iff hQ).1 hr
  obtain ⟨-, e1, e2⟩ := derivationEntropy_system hQ hr
  exact (entropy_le_and_rows (h0 1 0) (h0 1 1) (h0 1 2) (h0 2 0) (h0 2 1) (h0 2 2) (h1 1) (h1 2)
    ha hd hbf e1 e2).1

/-- **The proper laws of `crossedLoops` of radius `1/2` with entropy `ln 20` from `A`** are those
with the rows `(1/2, 2/5, 1/10)` at `A` and `(1/2, 0, 1/2)` at `B`. -/
theorem derivationEntropy_loop_eq_iff {Q : crossedLoops.ProdFun}
    (hQ : crossedLoops.IsProperLaw Q)
    (hr : Matrix.realRadius (crossedLoops.meanMatrix Q) = 1 / 2) :
    crossedLoops.derivationEntropy Q 1 = log 20 ↔
      Q 1 = ![1 / 2, 2 / 5, 1 / 10] ∧ Q 2 = ![1 / 2, 0, 1 / 2] := by
  obtain ⟨h0, h1⟩ := (isProperLaw_iff Q).1 hQ
  obtain ⟨ha, hd, hbf⟩ := (realRadius_eq_half_iff hQ).1 hr
  obtain ⟨-, e1, e2⟩ := derivationEntropy_system hQ hr
  constructor
  · intro h
    obtain ⟨⟨r1, r2, r3⟩, r4, r5, r6⟩ := (entropy_le_and_rows (h0 1 0) (h0 1 1) (h0 1 2) (h0 2 0)
      (h0 2 1) (h0 2 2) (h1 1) (h1 2) ha hd hbf e1 e2).2 h
    constructor
    · funext p
      fin_cases p
      exacts [r1, r2, r3]
    · funext p
      fin_cases p
      exacts [r4, r5, r6]
  · rintro ⟨hA, hB⟩
    have r1 : Q 1 (0 : Fin 3) = 1 / 2 := congrFun hA (0 : Fin 3)
    have r2 : Q 1 (1 : Fin 3) = 2 / 5 := congrFun hA (1 : Fin 3)
    have r3 : Q 1 (2 : Fin 3) = 1 / 10 := congrFun hA (2 : Fin 3)
    have r4 : Q 2 (0 : Fin 3) = 1 / 2 := congrFun hB (0 : Fin 3)
    have r5 : Q 2 (1 : Fin 3) = 0 := congrFun hB (1 : Fin 3)
    have r6 : Q 2 (2 : Fin 3) = 1 / 2 := congrFun hB (2 : Fin 3)
    rw [r1, r2, r3] at e1
    rw [r4, r5, r6, negMulLog_zero] at e2
    have n1 : negMulLog (1 / 2 : ℝ) = 1 / 2 * log 2 := by
      rw [negMulLog, neg_mul, ← mul_neg, neg_log_half]
    have n2 : negMulLog (2 / 5 : ℝ) = 2 / 5 * log (5 / 2) := by
      rw [negMulLog, neg_mul, ← mul_neg, neg_log_two_fifths]
    have n3 : negMulLog (1 / 10 : ℝ) = 1 / 10 * (log (5 / 2) + 2 * log 2) := by
      rw [negMulLog, neg_mul, ← mul_neg, neg_log_tenth]
    rw [n1, n2, n3] at e1
    rw [n1] at e2
    rw [log_twenty]
    linarith

/-- **The law of greatest entropy from `A` has a zero, and its rows are unique.** Among the proper
laws of `crossedLoops` of radius `1/2`, those of greatest entropy from `A` are exactly those with
the rows `(1/2, 2/5, 1/10)` at `A` and `(1/2, 0, 1/2)` at `B`: the reference from `B` to `A` has
probability zero. The rule `S` is not reached from `A`, and its row is free. -/
theorem isGreatest_loop_iff {Q : crossedLoops.ProdFun} (hQ : crossedLoops.IsProperLaw Q)
    (hr : Matrix.realRadius (crossedLoops.meanMatrix Q) = 1 / 2) :
    (∀ Q' : crossedLoops.ProdFun, crossedLoops.IsProperLaw Q' →
        Matrix.realRadius (crossedLoops.meanMatrix Q') = 1 / 2 →
          crossedLoops.derivationEntropy Q' 1 ≤ crossedLoops.derivationEntropy Q 1) ↔
      Q 1 = ![1 / 2, 2 / 5, 1 / 10] ∧ Q 2 = ![1 / 2, 0, 1 / 2] := by
  rw [← derivationEntropy_loop_eq_iff hQ hr]
  constructor
  · intro h
    refine le_antisymm (derivationEntropy_loop_le hQ hr) ?_
    have h1 := h _ isProperLaw_oneWayLaw realRadius_oneWayLaw
    rwa [(derivationEntropy_loop_eq_iff isProperLaw_oneWayLaw realRadius_oneWayLaw).2
      ⟨rfl, rfl⟩] at h1
  · intro h Q' hQ' hr'
    rw [h]
    exact derivationEntropy_loop_le hQ' hr'

/-! ### Two laws of greatest entropy from `S` -/

/-- The one-way law on `crossedLoops` has entropy `ln 20` from `S`. -/
theorem derivationEntropy_oneWayLaw_start :
    crossedLoops.derivationEntropy oneWayLaw 0 = log 20 := by
  have h1 := (derivationEntropy_loop_eq_iff isProperLaw_oneWayLaw realRadius_oneWayLaw).2
    ⟨rfl, rfl⟩
  obtain ⟨e0, -, -⟩ := derivationEntropy_system isProperLaw_oneWayLaw realRadius_oneWayLaw
  rw [h1] at e0
  change _ = negMulLog (1 : ℝ) + negMulLog (0 : ℝ) + negMulLog (0 : ℝ) +
    ((1 : ℝ) * log 20 + (0 : ℝ) * _) at e0
  rw [e0]
  simp

/-- A proper law of `crossedLoops` of radius `1/2` with equal rows at `A` and `B` has entropy below
`ln 20` from `S`. -/
lemma derivationEntropy_start_lt_of_eq {Q : crossedLoops.ProdFun}
    (hQ : crossedLoops.IsProperLaw Q)
    (hr : Matrix.realRadius (crossedLoops.meanMatrix Q) = 1 / 2)
    (had : Q 1 (0 : Fin 3) = Q 2 (0 : Fin 3)) (hbf' : Q 1 (1 : Fin 3) = Q 2 (1 : Fin 3))
    (heg : Q 1 (2 : Fin 3) = Q 2 (2 : Fin 3)) :
    crossedLoops.derivationEntropy Q 0 < log 20 := by
  obtain ⟨h0, h1⟩ := (isProperLaw_iff Q).1 hQ
  obtain ⟨ha, hd, hbf⟩ := (realRadius_eq_half_iff hQ).1 hr
  obtain ⟨e0, e1, e2⟩ := derivationEntropy_system hQ hr
  rw [← had, ← hbf', ← heg] at e2
  rw [← had, ← hbf'] at hbf
  have s1 := h1 1
  have s0 := h1 0
  have p1 := h0 1 0
  have p2 := h0 1 1
  have p3 := h0 1 2
  have q1 := h0 0 0
  have q2 := h0 0 1
  have q3 := h0 0 2
  set a := Q 1 (0 : Fin 3)
  set b := Q 1 (1 : Fin 3)
  set e := Q 1 (2 : Fin 3)
  set x := crossedLoops.derivationEntropy Q 1
  set y := crossedLoops.derivationEntropy Q 2
  have hb : b = 1 / 2 - a :=
    ((sq_eq_sq₀ (by linarith) p2).1 (by rw [sq, sq]; exact hbf)).symm
  have he : e = 1 / 2 := by linarith
  have hxy : x = y := by
    have : (1 - a + b) * (x - y) = 0 := by linear_combination e1 - e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by linarith))
  have hL : 0 < log 2 := Real.log_pos one_lt_two
  have hq : -log (1 / 4 : ℝ) = 2 * log 2 := by
    rw [← Real.log_inv, show ((1 / 4 : ℝ))⁻¹ = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hx3 : x ≤ 3 * log 2 := by
    have g1 := negMulLog_le_tangent (show (0 : ℝ) < 1 / 4 by norm_num) p1
    have g2 := negMulLog_le_tangent (show (0 : ℝ) < 1 / 4 by norm_num) p2
    have g3 := negMulLog_le_tangent (show (0 : ℝ) < 1 / 2 by norm_num) p3
    rw [hq] at g1 g2
    rw [neg_log_half] at g3
    rw [← hxy] at e1
    rw [hb] at g2 e1
    rw [he] at g3 e1
    linarith
  have h18 : log (9 / 4 : ℝ) + 3 * log 2 < log 20 := by
    rw [log_twenty]
    have : log (9 / 4 : ℝ) < log (5 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have h9 : log (9 : ℝ) < log 20 := Real.log_lt_log (by norm_num) (by norm_num)
  have n1 : -log (4 / 9 : ℝ) = log (9 / 4) := by rw [← Real.log_inv]; norm_num
  have n2 : -log (1 / 9 : ℝ) = log 9 := by rw [← Real.log_inv]; norm_num
  have k1 := negMulLog_le_tangent (show (0 : ℝ) < 4 / 9 by norm_num) q1
  have k2 := negMulLog_le_tangent (show (0 : ℝ) < 4 / 9 by norm_num) q2
  have k3 := negMulLog_le_tangent (show (0 : ℝ) < 1 / 9 by norm_num) q3
  rw [n1] at k1 k2
  rw [n2] at k3
  rw [← hxy] at e0
  have m1 := mul_le_mul_of_nonneg_left hx3 q1
  have m2 := mul_le_mul_of_nonneg_left hx3 q2
  set q := Q 0 (0 : Fin 3)
  set q' := Q 0 (1 : Fin 3)
  set q'' := Q 0 (2 : Fin 3)
  rcases q3.eq_or_lt with hz | hz
  · have hs : q + q' = 1 := by linarith
    have : (q + q') * (log (9 / 4) + 3 * log 2) < log 20 := by rw [hs, one_mul]; exact h18
    rw [← hz] at e0 k3
    linarith
  · have m3 := mul_lt_mul_of_pos_left h9 hz
    have m4 := mul_le_mul_of_nonneg_left h18.le (add_nonneg q1 q2)
    have m5 : (q + q') * log 20 + q'' * log 20 = log 20 := by rw [← add_mul, s0, one_mul]
    linarith

/-- The exit of a rule of `crossedLoops` references nothing. -/
lemma mult_exit (R S : Fin 3) : crossedLoops.mult R (2 : Fin 3) S = 0 := by
  simp

/-- The derivation of `crossedLoops` that leaves a rule at once. -/
def exitAt (R : Fin 3) : crossedLoops.Derivation R :=
  .node (2 : Fin 3) fun S k => (Fin.cast (mult_exit R S) k).elim0

/-- The derivation of `crossedLoops` that applies a production and continues below it with the given
derivations. -/
def step (R p : Fin 3) (t : ∀ S : Fin 3, crossedLoops.Derivation S) : crossedLoops.Derivation R :=
  .node p fun S _ => t S

/-- The probability of a one-step continuation on `crossedLoops`. -/
lemma prob_step (Q : crossedLoops.ProdFun) (R p : Fin 3)
    (t : ∀ S : Fin 3, crossedLoops.Derivation S) :
    (step R p t).prob Q = Q R p * ∏ S : Fin 3, (t S).prob Q ^ crossedLoops.mult R p S := by
  refine (Skeleton.Derivation.prob_node (G := crossedLoops) Q _ _).trans ?_
  rw [Fintype.prod_sigma]
  simp

/-- The probability of leaving a rule of `crossedLoops` at once. -/
lemma prob_exitAt (Q : crossedLoops.ProdFun) (R : Fin 3) :
    (exitAt R).prob Q = Q R (2 : Fin 3) := by
  refine (Skeleton.Derivation.prob_node (G := crossedLoops) Q (R := R) (2 : Fin 3) _).trans ?_
  have : IsEmpty (Σ S : Fin 3, Fin (crossedLoops.mult R (2 : Fin 3) S)) :=
    ⟨fun c => (Fin.cast (mult_exit R c.1) c.2).elim0⟩
  rw [Fintype.prod_empty, mul_one]

/-- The probability of a continuation on `crossedLoops` that references a rule. -/
lemma prob_step_target (Q : crossedLoops.ProdFun) (R p : Fin 3) (hp : p ≠ 2)
    (t : ∀ S : Fin 3, crossedLoops.Derivation S) :
    (step R p t).prob Q = Q R p * (t (target R p)).prob Q := by
  rw [prob_step, Finset.prod_eq_single (target R p)]
  · simp [hp]
  · intro S _ hS
    simp [hS]
  · simp

/-- Let `a + b + e = 1` and `d + f + g = 1` with `b, e, f, g ≥ 0`, `a, d ≤ 1/2` and
`(1/2 − a)(1/2 − d) = b·f`, and let `q·e = q'·g`, `q·a·e = q'·d·g` and `q·b·g = q'·f·e` (the
equalities that three derivations from `S` give when a law and its mirror image agree on them). Then
`q = q' = 0`, or `a = d`, `b = f` and `e = g`. -/
lemma rows_eq_of_mirror {q q' a b e d f g : ℝ} (hb0 : 0 ≤ b) (he0 : 0 ≤ e)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hA : a + b + e = 1)
    (hB : d + f + g = 1) (ha : a ≤ 1 / 2) (hd : d ≤ 1 / 2)
    (hbf : (1 / 2 - a) * (1 / 2 - d) = b * f) (h1 : q * e = q' * g)
    (h2 : q * (a * e) = q' * (d * g)) (h3 : q * (b * g) = q' * (f * e)) :
    (q = 0 ∧ q' = 0) ∨ (a = d ∧ b = f ∧ e = g) := by
  have hexit : ¬ (e = 0 ∧ g = 0) := by
    rintro ⟨rfl, rfl⟩
    have hb : b = 1 - a := by linarith
    have hf : f = 1 - d := by linarith
    rw [hb, hf] at hbf
    nlinarith
  by_cases hq : q = 0
  · by_cases hq' : q' = 0
    · exact Or.inl ⟨hq, hq'⟩
    · exfalso
      rw [hq, zero_mul] at h1 h3
      have hg : g = 0 := (mul_eq_zero.1 h1.symm).resolve_left hq'
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left hq') with h | h
      · linarith
      · exact hexit ⟨h, hg⟩
  by_cases hq' : q' = 0
  · exfalso
    rw [hq', zero_mul] at h1 h3
    have he : e = 0 := (mul_eq_zero.1 h1).resolve_left hq
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hq) with h | h
    · linarith
    · exact hexit ⟨he, h⟩
  have he : e ≠ 0 := fun h => by
    rw [h, mul_zero] at h1
    exact hexit ⟨h, (mul_eq_zero.1 h1.symm).resolve_left hq'⟩
  have hg : g ≠ 0 := fun h => by
    rw [h, mul_zero] at h1
    exact hexit ⟨(mul_eq_zero.1 h1).resolve_left hq, h⟩
  have had : a = d := by
    have : q * e * (a - d) = 0 := by linear_combination h2 - d * h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hq he))
  have hsq : b * g ^ 2 = f * e ^ 2 := by
    have : q' * (b * g ^ 2 - f * e ^ 2) = 0 := by linear_combination e * h3 - b * g * h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hq')
  have he' : 0 < e := he0.lt_of_ne he.symm
  have hg' : 0 < g := hg0.lt_of_ne hg.symm
  refine Or.inr ⟨had, ?_⟩
  rcases lt_trichotomy b f with hlt | heq | hgt
  · exfalso
    have hlt' : g < e := by linarith
    have hs : g ^ 2 < e ^ 2 := pow_lt_pow_left₀ hlt' hg0 two_ne_zero
    have k1 := mul_le_mul_of_nonneg_left hs.le hb0
    have k2 := mul_lt_mul_of_pos_right hlt (pow_pos he' 2)
    linarith
  · exact ⟨heq, by linarith⟩
  · exfalso
    have hlt' : e < g := by linarith
    have hs : e ^ 2 < g ^ 2 := pow_lt_pow_left₀ hlt' he0 two_ne_zero
    have k1 := mul_le_mul_of_nonneg_left hs.le hf0
    have k2 := mul_lt_mul_of_pos_right hgt (pow_pos hg' 2)
    linarith

/-- **The law of greatest entropy at a radius target need not be unique.** On `crossedLoops`, with
the rules `S → ⟨A⟩ | ⟨B⟩ | s`, `A → a⟨A⟩ | ⟨B⟩ | e`, `B → b⟨B⟩ | ⟨A⟩ | e` there are two proper laws
whose mean matrices have radius `1/2`, both of greatest entropy from `S` among the proper laws of
that radius, and a derivation from `S` to which they give different probabilities. -/
theorem exists_two_laws_of_greatest_entropy :
    ∃ Q₁ Q₂ : crossedLoops.ProdFun,
      (∀ Q, Q = Q₁ ∨ Q = Q₂ → crossedLoops.IsProperLaw Q ∧
        Matrix.realRadius (crossedLoops.meanMatrix Q) = 1 / 2 ∧
          ∀ Q' : crossedLoops.ProdFun, crossedLoops.IsProperLaw Q' →
            Matrix.realRadius (crossedLoops.meanMatrix Q') = 1 / 2 →
              crossedLoops.derivationEntropy Q' 0 ≤ crossedLoops.derivationEntropy Q 0) ∧
      ∃ τ : crossedLoops.Derivation 0, τ.prob Q₁ ≠ τ.prob Q₂ := by
  obtain ⟨Q, hQ, hr, hmax⟩ := exists_maxEntropy_of_realRadius_eq (G := crossedLoops) 0
    (show (1 / 2 : ℝ) < 1 by norm_num) ⟨oneWayLaw, isProperLaw_oneWayLaw, realRadius_oneWayLaw⟩
  refine ⟨Q, mirror Q, ?_, ?_⟩
  · rintro Q' (rfl | rfl)
    · exact ⟨hQ, hr, hmax⟩
    · refine ⟨isProperLaw_mirror hQ, realRadius_mirror hQ hr, fun Q' hQ' hr' => ?_⟩
      rw [derivationEntropy_mirror hQ hr]
      exact hmax Q' hQ' hr'
  · by_contra hall
    push Not at hall
    have hbig : log 20 ≤ crossedLoops.derivationEntropy Q 0 := by
      rw [← derivationEntropy_oneWayLaw_start]
      exact hmax _ isProperLaw_oneWayLaw realRadius_oneWayLaw
    obtain ⟨h0, h1⟩ := (isProperLaw_iff Q).1 hQ
    obtain ⟨ha, hd, hbf⟩ := (realRadius_eq_half_iff hQ).1 hr
    have t1 := hall (step 0 0 exitAt)
    have t2 := hall (step 0 0 fun S => step S 0 exitAt)
    have t3 := hall (step 0 0 fun S => step S 1 exitAt)
    simp only [prob_step_target _ _ (0 : Fin 3) (by decide),
      prob_step_target _ _ (1 : Fin 3) (by decide), prob_exitAt] at t1 t2 t3
    rcases rows_eq_of_mirror (h0 1 1) (h0 1 2) (h0 2 1) (h0 2 2) (h1 1) (h1 2) ha hd hbf t1 t2 t3
      with ⟨hq, hq'⟩ | ⟨had, hb, he⟩
    · obtain ⟨e0, -, -⟩ := derivationEntropy_system hQ hr
      have hq1 : Q 0 (1 : Fin 3) = 0 := hq'
      have hq2 : Q 0 (2 : Fin 3) = 1 := by linarith [h1 0]
      rw [hq, hq1, hq2] at e0
      simp only [negMulLog_zero, negMulLog_one, zero_mul, add_zero] at e0
      have := Real.log_pos (show (1 : ℝ) < 20 by norm_num)
      linarith
    · exact absurd (derivationEntropy_start_lt_of_eq hQ hr had hb he) (not_lt.2 hbig)

end RadiusTargetEntropyWitness

end PricedGrammars
