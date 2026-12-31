/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.LeastDerivationSize
public import PricedGrammars.Countable.TangentCalculus
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LevelFunctionBound
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.SolvedChargeComparison

/-!
# The boundary walk at equal shares

The grammar `R_0 → a | ⟨R_1⟩ | ⟨R_2⟩`, `R_n → ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩ | ⟨R_{n+2}⟩` (`n ≥ 1`) on the
rules `ℕ`, at the unit charge and the equal shares `1/3`. Read as a law, the shares are a walk
with steps `−1, +1, +2` and a boundary at `R_0`.

* The solved charge lies between `(1 + √2)^n` and `(3^{n+2} − 3)/2` at `R_n`; at every profile it
  is at least `n + 1`, so no profile has a bounded solved charge.
* The equal shares are not exact: `Γ̄(R_n)·max(1 − 4(3/4)^n, 0)` is a nonzero function below the
  solved charge that the output's mean matrix does not lower, so the harmonic part is nonzero.
  Hence the read-off of the priced law is not the equal shares, while it prices the same law, and
  the law's contributions are unequal at some rule.
* Neither the solver Jacobian nor the mean matrix of the output dominates the other entrywise.
* The priced rows depend on the level although the shares do not.
* The law whose rows are the shares finishes from `R_n` with probability `(1 + √2)^{−(n+1)}`, and
  given finishing its interior rows are `(1 + √2)^{−j}/3` on the step `j`.

## Main definitions

* `CountableSkeleton.BoundaryWalkWitness.boundaryWalk` — the skeleton; production `0` of `R_0` is
  the terminal `a`, production `p` of `R_n` references `R_{dest n p}`.
* `CountableSkeleton.BoundaryWalkWitness.third` — the equal shares.
* `CountableSkeleton.BoundaryWalkWitness.growth` — `1 + √2` in `[0, ∞]`.
* `CountableSkeleton.BoundaryWalkWitness.upperBound` — `s_0 = 3`, `s_{n+1} = 3(1 + s_n)`.
* `CountableSkeleton.BoundaryWalkWitness.survivalFactor`,
  `CountableSkeleton.BoundaryWalkWitness.subharmonic` — the subharmonic function above.

## Main results

* `CountableSkeleton.BoundaryWalkWitness.growth_pow_le_chargedLfp`,
  `CountableSkeleton.BoundaryWalkWitness.two_mul_chargedLfp_add_three_le` —
  `(1 + √2)^n ≤ Γ̄(R_n)` and `2Γ̄(R_n) + 3 ≤ 3^{n+2}`.
* `CountableSkeleton.BoundaryWalkWitness.le_chargedLfp`,
  `CountableSkeleton.BoundaryWalkWitness.boundedChargeProfiles_eq_empty`,
  `CountableSkeleton.BoundaryWalkWitness.iSup_chargedLfp_third_eq_top` — at every closed
  profile `Γ̄(R_n) ≥ n + 1`; the bounded-charge profiles are empty; shares at least `1/3`, at most
  one reference per production and charge one do not bound the solved charge.
* `CountableSkeleton.BoundaryWalkWitness.not_isExactProfile_third` — the equal shares are inexact.
* `CountableSkeleton.BoundaryWalkWitness.readOffPricedLaw_third_ne`,
  `CountableSkeleton.BoundaryWalkWitness.chart_readOffPricedLaw_third`,
  `CountableSkeleton.BoundaryWalkWitness.exists_readOffPricedLaw_ne` — `rtr(𝟙/3) ≠ 𝟙/3`, both price
  one law, whose contributions are unequal at some rule.
* `CountableSkeleton.BoundaryWalkWitness.exists_meanMatrix_lt_solverJacobian`,
  `CountableSkeleton.BoundaryWalkWitness.exists_solverJacobian_lt_meanMatrix` — neither of the
  solver Jacobian and the mean matrix dominates the other.
* `CountableSkeleton.BoundaryWalkWitness.exists_chart_ne_chart_one` — the priced rows depend on the
  level.
* `CountableSkeleton.BoundaryWalkWitness.extinctionVector_third`,
  `CountableSkeleton.BoundaryWalkWitness.extinctionVector_third_zero`,
  `CountableSkeleton.BoundaryWalkWitness.extinctionDualRows_third_succ` — the finishing
  probabilities of the root-choice law are `(1 + √2)^{−(n+1)}` (so it survives from `R_0` with
  probability `1 − 1/(1 + √2)`); the conditioned rows.
* `CountableSkeleton.BoundaryWalkWitness.succ_le_leastDerivationSize` — `n + 1 ≤ |R_n|_min`.
* `CountableSkeleton.BoundaryWalkWitness.not_exists_witnessBase` — the least derivation sizes are
  unbounded; at every charge no share profile meets the witness condition of
  `CountableSkeleton.exists_witnessBase_iff`; at every charge with a floor and a bound no profile is
  a bounded-charge profile; every mixture `(1 − λ) • sp + λ • sp` of the equal shares with
  themselves (`λ ∈ [0, 1]`) is inexact at the unit charge.

## Modeling decisions

* Productions are `Fin 3` at every rule, ordered (step down, step up one, step up two) at
  `n ≥ 1` and (terminal, `⟨R_1⟩`, `⟨R_2⟩`) at `R_0`.
* The least fixed point is identified through the uniqueness of the solved charge under a charge
  floor: a positive subsolution below a finite supersolution lies below it
  (`CountableSkeleton.le_chargedLfp_of_isSubsolution`).
* Inexactness is read through a subharmonic function below the solved charge
  (`CountableSkeleton.not_isExactAt_of_le_meanMatrix_smul`), with no value of the harmonic part.
* Values with no closed form (the solved charge and the output's expected charge at `R_0`, the
  escape probability, the limits of `Γ̄(R_n)/(1 + √2)^n` and of the priced rows) are not stated.
* **The witness condition** is the one of `CountableSkeleton.exists_witnessBase_iff` and
  `CountableSkeleton.mem_boundedChargeProfiles_of_witness`: a production `w R` at every rule, a
  rank `ht < n_w` falling along the references of the `w R`, at most `bd` references per production,
  charges at most `γ_max`, shares at least `sf > 0`. Only `γ_max` reads the charge, so the condition
  fails at every charge once it fails at the unit charge.
* **A mixture** is `(1 − λ) • sp′ + λ • sp⁰` with `λ ∈ [0, 1]` in `[0, ∞]`.

## Scope

This module is a witness: one hand-built grammar with infinitely many rules; nothing here is a
result about every admissible grammar. "No mixing step guarantees exactness" is proved in the form
the witness gives: the witness route to exactness (a base meeting the condition) is unavailable, no
profile has a bounded solved charge under a floored bounded charge, and the equal shares are a base
whose mixtures with themselves are inexact
(`CountableSkeleton.BoundaryWalkWitness.not_exists_witnessBase`); that every base on the boundary
walk has an inexact mixture is not stated.

## Tags

witness, countable skeleton, inexact profile, harmonic part, bounded-charge profile, finishing
probabilities, one-counter pattern
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundaryWalkWitness

/-- The rule referenced by production `p` of `R_n`: `R_{n−1}` for `p = 0`, `R_{n+p}` otherwise. -/
def dest (n : ℕ) (p : Fin 3) : ℕ := if p = 0 then n - 1 else n + p

/-- **The boundary walk** `R_0 → a | ⟨R_1⟩ | ⟨R_2⟩`, `R_n → ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩ | ⟨R_{n+2}⟩`
(`n ≥ 1`): production `0` of `R_0` is the terminal `a`; every other production references
`R_{dest n p}` once. -/
abbrev boundaryWalk : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n p := if n = 0 ∧ p = 0 then 0 else Finsupp.single (dest n p) 1

/-- **The equal shares** `1/3` at every production. -/
def third : ∀ n, boundaryWalk.Production n → ℝ≥0∞ := fun _ _ => 3⁻¹

theorem isShareProfile_third : boundaryWalk.IsShareProfile third := by
  refine ⟨fun _ _ => ⟨by simp [third], by simp [third]⟩, fun n => ?_⟩
  change ∑' _ : Fin 3, (3⁻¹ : ℝ≥0∞) = 1
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The unit charge of the boundary walk has a floor. -/
theorem hasChargeFloor_unitCharge : boundaryWalk.HasChargeFloor boundaryWalk.unitCharge :=
  ⟨1, one_pos, fun _ _ => le_rfl⟩

/-- On the boundary walk, the production charge of the terminal production of `R_0` at any state is
its own charge. -/
theorem prodCharge_zero_zero (γ : ∀ R, boundaryWalk.Production R → ℝ≥0) (x : ℕ → ℝ≥0∞) :
    boundaryWalk.prodCharge γ x (R := 0) (0 : Fin 3) = γ 0 0 := by
  simp [prodCharge]

/-- On the boundary walk, the production charge of a referencing production at a state is its own
charge plus the state at the rule it references. -/
theorem prodCharge_of_ne (γ : ∀ R, boundaryWalk.Production R → ℝ≥0) (x : ℕ → ℝ≥0∞) {n : ℕ}
    {p : Fin 3} (h : ¬ (n = 0 ∧ p = 0)) :
    boundaryWalk.prodCharge γ x (R := n) p = γ n p + x (dest n p) := by
  simp [prodCharge, h]

theorem unitCharge_apply (n : ℕ) (p : Fin 3) :
    (boundaryWalk.unitCharge n p : ℝ≥0∞) = 1 := by
  simp [unitCharge]

/-- The reciprocal series of the charged operator at `R_0`. Here, on the boundary walk, the charge
is the unit charge and the shares are equal. -/
theorem tsum_third_div_prodCharge_zero (x : ℕ → ℝ≥0∞) :
    ∑' p : boundaryWalk.Production 0,
        third 0 p / boundaryWalk.prodCharge boundaryWalk.unitCharge x p =
      3⁻¹ / 1 + 3⁻¹ / (1 + x 1) + 3⁻¹ / (1 + x 2) := by
  rw [tsum_fintype, Fin.sum_univ_three, prodCharge_zero_zero,
    prodCharge_of_ne _ _ (by decide : ¬ ((0 : ℕ) = 0 ∧ (1 : Fin 3) = 0)),
    prodCharge_of_ne _ _ (by decide : ¬ ((0 : ℕ) = 0 ∧ (2 : Fin 3) = 0))]
  simp [third, unitCharge, dest]

/-- The reciprocal series of the charged operator at `R_{k+1}`. Here, on the boundary walk, the
charge is the unit charge and the shares are equal. -/
theorem tsum_third_div_prodCharge_succ (x : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' p : boundaryWalk.Production (k + 1),
        third (k + 1) p / boundaryWalk.prodCharge boundaryWalk.unitCharge x p =
      3⁻¹ / (1 + x k) + 3⁻¹ / (1 + x (k + 2)) + 3⁻¹ / (1 + x (k + 3)) := by
  have h : ∀ p : Fin 3, ¬ (k + 1 = 0 ∧ p = 0) := fun p h => Nat.succ_ne_zero k h.1
  rw [tsum_fintype, Fin.sum_univ_three, prodCharge_of_ne _ _ (h 0), prodCharge_of_ne _ _ (h 1),
    prodCharge_of_ne _ _ (h 2)]
  simp [third, unitCharge, dest]


/-! ### Bounds on the least fixed point -/

/-- **The upper bound** `s_0 = 3`, `s_{k+1} = 3(1 + s_k)`, so `2 s_n + 3 = 3^{n+2}`. -/
def upperBound : ℕ → ℝ≥0∞
  | 0 => 3
  | k + 1 => 3 * (1 + upperBound k)

theorem two_mul_upperBound_add_three (n : ℕ) : 2 * upperBound n + 3 = 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num [upperBound]
  | succ k ih =>
    rw [upperBound, pow_succ, ← ih]
    ring

theorem upperBound_ne_top (n : ℕ) : upperBound n ≠ ⊤ := by
  induction n with
  | zero => simp [upperBound]
  | succ k ih => simp [upperBound, ENNReal.mul_eq_top, ih]

theorem pow_le_upperBound (n : ℕ) : (3 : ℝ≥0∞) ^ n ≤ upperBound n := by
  induction n with
  | zero => simp [upperBound]
  | succ k ih =>
    rw [upperBound, pow_succ, mul_comm]
    gcongr
    exact ih.trans le_add_self

/-- The upper bound is a supersolution on the boundary walk at the equal shares and the unit charge.
-/
theorem isSupersolution_upperBound :
    boundaryWalk.IsSupersolution boundaryWalk.unitCharge third upperBound := by
  intro n
  have h3 : third n 0 = 3⁻¹ := rfl
  refine (chargedPhiAtShares_apply_le_prodCharge_div _ upperBound (p := (0 : Fin 3))
    (by simp [h3]) (by simp [h3])).trans_eq ?_
  rw [h3, div_eq_mul_inv, inv_inv]
  cases n with
  | zero => rw [prodCharge_zero_zero, unitCharge_apply, one_mul]; rfl
  | succ k =>
    rw [prodCharge_of_ne _ _ (fun h => Nat.succ_ne_zero k h.1), unitCharge_apply]
    simp [dest, upperBound, mul_comm]

/-- **The solved charge is at most the upper bound**: `2 Γ̄_n + 3 ≤ 3^{n+2}`. Here, on the boundary
walk, the charge is the unit charge and the shares are equal. -/
theorem two_mul_chargedLfp_add_three_le (n : ℕ) :
    2 * boundaryWalk.chargedLfp boundaryWalk.unitCharge third n + 3 ≤ 3 ^ (n + 2) := by
  rw [← two_mul_upperBound_add_three]
  gcongr
  exact chargedLfp_le_of_isSupersolution isSupersolution_upperBound n


/-- **The growth rate** `1 + √2` in `[0, ∞]`. -/
def growth : ℝ≥0∞ := ENNReal.ofReal (1 + Real.sqrt 2)

theorem growth_inv : growth⁻¹ = ENNReal.ofReal (Real.sqrt 2 - 1) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [growth, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  have hpos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right]
  nlinarith

theorem growth_ne_zero : growth ≠ 0 := by
  rw [growth, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

theorem growth_ne_top : growth ≠ ⊤ := ENNReal.ofReal_ne_top

theorem growth_mul_inv : growth * growth⁻¹ = 1 :=
  ENNReal.mul_inv_cancel growth_ne_zero growth_ne_top

/-- **`1 + √2` is a root of `(𝔷 + 1/𝔷 + 1/𝔷²)/3 = 1`**; that it is the largest nonzero real one is
proved in another module (`CountableSkeleton.BoundaryWalkRootWitness.isGreatest_root`). -/
theorem growth_add_inv_add_inv_sq : growth + growth⁻¹ + growth⁻¹ ^ 2 = 3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  rw [growth_inv, growth, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_add (by positivity)
    (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show (1 + Real.sqrt 2 + (Real.sqrt 2 - 1) + (Real.sqrt 2 - 1) ^ 2) = 3 by nlinarith]
  norm_num

theorem growth_le_three : growth ≤ 3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [growth, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.sqrt_nonneg 2])

/-- The powers of the growth rate are a subsolution. Here, on the boundary walk, the charge is the
unit charge and the shares are equal. -/
theorem isSubsolution_growth_pow :
    boundaryWalk.IsSubsolution boundaryWalk.unitCharge third (fun n => growth ^ n) := by
  intro n
  dsimp only
  rw [chargedPhiAtShares_apply, ENNReal.le_inv_iff_mul_le]
  have hle : ∀ a : ℝ≥0∞, (3 : ℝ≥0∞)⁻¹ / (1 + a) ≤ 3⁻¹ * a⁻¹ := fun a => by
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_div_left le_add_self _
  cases n with
  | zero =>
    rw [tsum_third_div_prodCharge_zero, pow_zero, one_mul]
    have h1 : ∀ a : ℝ≥0∞, (3 : ℝ≥0∞)⁻¹ / (1 + a) ≤ 3⁻¹ := fun a =>
      ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le le_self_add)
    calc (3 : ℝ≥0∞)⁻¹ / 1 + 3⁻¹ / (1 + growth ^ 1) + 3⁻¹ / (1 + growth ^ 2)
        ≤ 3⁻¹ + 3⁻¹ + 3⁻¹ := by
          gcongr
          · rw [div_one]
          · exact h1 _
          · exact h1 _
      _ = 1 := by
          rw [← two_mul, ← add_one_mul, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  | succ k =>
    rw [tsum_third_div_prodCharge_succ]
    set w := growth⁻¹
    have e1 : growth ^ (k + 1) * w ^ k = growth := by
      rw [pow_succ, mul_comm (growth ^ k) growth, mul_assoc, ← mul_pow, growth_mul_inv, one_pow,
        mul_one]
    have e2 : growth ^ (k + 1) * w ^ (k + 2) = w := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ w, ← mul_assoc, ← mul_pow, growth_mul_inv,
        one_pow, one_mul]
    have e3 : growth ^ (k + 1) * w ^ (k + 3) = w ^ 2 := by
      rw [show k + 3 = (k + 1) + 2 by ring, pow_add w, ← mul_assoc, ← mul_pow, growth_mul_inv,
        one_pow, one_mul]
    calc growth ^ (k + 1) * (3⁻¹ / (1 + growth ^ k) + 3⁻¹ / (1 + growth ^ (k + 2)) +
          3⁻¹ / (1 + growth ^ (k + 3)))
        ≤ growth ^ (k + 1) * (3⁻¹ * w ^ k + 3⁻¹ * w ^ (k + 2) + 3⁻¹ * w ^ (k + 3)) := by
          gcongr
          · exact (hle _).trans_eq (by rw [ENNReal.inv_pow])
          · exact (hle _).trans_eq (by rw [ENNReal.inv_pow])
          · exact (hle _).trans_eq (by rw [ENNReal.inv_pow])
      _ = 3⁻¹ * (growth ^ (k + 1) * w ^ k + growth ^ (k + 1) * w ^ (k + 2) +
          growth ^ (k + 1) * w ^ (k + 3)) := by ring
      _ = 1 := by
          rw [e1, e2, e3, growth_add_inv_add_inv_sq]
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- **The solved charge grows at least like `(1 + √2)^n`.** Here, on the boundary walk, the charge
is the unit charge and the shares are equal. -/
theorem growth_pow_le_chargedLfp (n : ℕ) :
    ENNReal.ofReal ((1 + Real.sqrt 2) ^ n) ≤
      boundaryWalk.chargedLfp boundaryWalk.unitCharge third n := by
  rw [ENNReal.ofReal_pow (by positivity)]
  refine le_chargedLfp_of_isSubsolution hasChargeFloor_unitCharge
    (fun R => (isShareProfile_third.2 R).le) isSubsolution_growth_pow
    (fun R => ENNReal.pow_pos (pos_iff_ne_zero.mpr growth_ne_zero) R) isSupersolution_upperBound
    (fun R => ?_) upperBound_ne_top n
  exact (pow_le_pow_left₀ zero_le growth_le_three R).trans (pow_le_upperBound R)


/-! ### Every profile has an unbounded solved charge -/

/-- The boundary walk is productive. -/
theorem productive_boundaryWalk : boundaryWalk.Productive := by
  intro n
  induction n with
  | zero => exact .step (0 : Fin 3) fun S h => (h (by simp)).elim
  | succ k ih =>
    refine .step (0 : Fin 3) fun S h => ?_
    have hS : S = k := by
      by_contra hne
      exact h (by simp [dest, Ne.symm hne])
    exact hS ▸ ih

/-- On the boundary walk, at the unit charge and shares of share scale at most one at every rule,
the `k`-th iterate of the charged operator from zero is at least `min(k, n + 1)` at `R_n`. -/
theorem min_le_iterate_zero {m : ∀ R, boundaryWalk.Production R → ℝ≥0∞}
    (hm : ∀ R, boundaryWalk.shareScale m R ≤ 1) (k n : ℕ) :
    ((min k (n + 1) : ℕ) : ℝ≥0∞) ≤
      (boundaryWalk.chargedPhiAtShares boundaryWalk.unitCharge m)^[k] 0 n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine le_chargedPhiAtShares_of_forall_le _ (hm n) fun p => ?_
    by_cases hp : n = 0 ∧ p = 0
    · obtain ⟨rfl, rfl⟩ := hp
      rw [prodCharge_zero_zero, unitCharge_apply]
      exact_mod_cast (by omega : min (k + 1) (0 + 1) ≤ 1)
    · rw [prodCharge_of_ne _ _ hp, unitCharge_apply]
      have hd : n ≤ dest n p + 1 := by unfold dest; split_ifs <;> omega
      calc ((min (k + 1) (n + 1) : ℕ) : ℝ≥0∞) ≤ ((1 + min k (dest n p + 1) : ℕ) : ℝ≥0∞) := by
            exact_mod_cast (by omega)
        _ = 1 + ((min k (dest n p + 1) : ℕ) : ℝ≥0∞) := by push_cast; ring
        _ ≤ 1 + _ := by gcongr; exact ih _

/-- **Every profile `sp` of share scale at most one has `Γ̄_sp(R_n) ≥ n + 1`** on the boundary walk
at the unit charge (closed profiles included). -/
theorem le_chargedLfp {m : ∀ R, boundaryWalk.Production R → ℝ≥0∞}
    (hm : ∀ R, boundaryWalk.shareScale m R ≤ 1) (n : ℕ) :
    (n : ℝ≥0∞) + 1 ≤ boundaryWalk.chargedLfp boundaryWalk.unitCharge m n := by
  have h := min_le_iterate_zero hm (n + 1) n
  rw [min_self] at h
  push_cast at h
  exact h.trans ((iterate_zero_le_and_le_iterate_top _ _
    (chargedPhiAtShares_chargedLfp _ _) (n + 1)).1 n)

/-- **No share profile has a bounded solved charge** on the boundary walk at the unit charge: the
bounded-charge profiles are empty. -/
theorem boundedChargeProfiles_eq_empty :
    boundaryWalk.boundedChargeProfiles boundaryWalk.unitCharge = ∅ := by
  ext m
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hm, hb⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
  refine absurd (hn.trans_le ?_) (lt_irrefl _)
  calc (n : ℝ≥0∞) ≤ n + 1 := le_self_add
    _ ≤ _ := le_chargedLfp (fun R => (hm.2 R).le) n
    _ ≤ _ := le_iSup (fun R => boundaryWalk.chargedLfp boundaryWalk.unitCharge m R) n

/-- **Unbounded productive depth breaks the checkable bound**: on the boundary walk the equal shares
are at least `1/3` on every production, every production has at most one reference and every charge
is `1`, yet the solved charge is unbounded over the rules. -/
theorem iSup_chargedLfp_third_eq_top :
    (∀ n (p : boundaryWalk.Production n), (3⁻¹ : ℝ≥0∞) ≤ third n p) ∧
      (∀ n (p : boundaryWalk.Production n), boundaryWalk.refCount p ≤ 1) ∧
      (∀ n (p : boundaryWalk.Production n), boundaryWalk.unitCharge n p = 1) ∧
      ⨆ n, boundaryWalk.chargedLfp boundaryWalk.unitCharge third n = ⊤ := by
  refine ⟨fun _ _ => le_rfl, fun n p => ?_, fun _ _ => rfl, ?_⟩
  · simp only [refCount]
    split_ifs <;> simp
  · by_contra h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
    exact absurd (hn.trans_le (le_self_add.trans ((le_chargedLfp
      (fun R => (isShareProfile_third.2 R).le) n).trans
        (le_iSup (fun R => boundaryWalk.chargedLfp boundaryWalk.unitCharge third R) n))))
      (lt_irrefl _)


/-! ### The equal shares are inexact -/

/-- The least fixed point at the equal shares is a solved charge. Here, on the boundary walk, the
charge is the unit charge. -/
theorem isSolvedCharge_third : boundaryWalk.IsSolvedCharge boundaryWalk.unitCharge third
    (boundaryWalk.chargedLfp boundaryWalk.unitCharge third) :=
  isSolvedCharge_chargedLfp_of_hasChargeFloor productive_boundaryWalk
    isShareProfile_third hasChargeFloor_unitCharge

/-- The profile used for the subharmonic function: `max(1 − 4·(3/4)^n, 0)`. -/
def survivalFactor (n : ℕ) : ℝ := max (1 - 4 * (3 / 4 : ℝ) ^ n) 0

theorem survivalFactor_nonneg (n : ℕ) : 0 ≤ survivalFactor n := le_max_right _ _

theorem survivalFactor_le_one (n : ℕ) : survivalFactor n ≤ 1 :=
  max_le (by have : (0 : ℝ) ≤ (3 / 4) ^ n := by positivity
             linarith) zero_le_one

/-- The real inequality behind the subinvariance: with `X_d ≥ 2^d` at the three rules referenced
from `R_{k+1}`, the survival factor at `R_{k+1}` is at most the average of
`X_d/(1 + X_d)` times the survival factor at the referenced rule. -/
theorem survivalFactor_le_average {k : ℕ} {X0 X2 X3 : ℝ} (h0 : (2 : ℝ) ^ k ≤ X0)
    (h2 : (2 : ℝ) ^ (k + 2) ≤ X2) (h3 : (2 : ℝ) ^ (k + 3) ≤ X3) :
    survivalFactor (k + 1) ≤ 1 / 3 * (X0 / (1 + X0) * survivalFactor k +
      X2 / (1 + X2) * survivalFactor (k + 2) + X3 / (1 + X3) * survivalFactor (k + 3)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (max_le (by norm_num) le_rfl).trans ?_
    have := survivalFactor_nonneg 0
    have := survivalFactor_nonneg 2
    have := survivalFactor_nonneg 3
    have : (0 : ℝ) < 2 ^ 0 := by positivity
    have : (0 : ℝ) < 2 ^ (0 + 2) := by positivity
    have : (0 : ℝ) < 2 ^ (0 + 3) := by positivity
    have : 0 ≤ X0 / (1 + X0) := div_nonneg (by linarith) (by linarith)
    have : 0 ≤ X2 / (1 + X2) := div_nonneg (by linarith) (by linarith)
    have : 0 ≤ X3 / (1 + X3) := div_nonneg (by linarith) (by linarith)
    positivity
  have hw : ∀ (d : ℕ) (X : ℝ), (2 : ℝ) ^ d ≤ X →
      1 - (1 / 2 : ℝ) ^ d ≤ X / (1 + X) ∧ 0 ≤ X / (1 + X) := by
    intro d X hX
    have hpos : (0 : ℝ) < 2 ^ d := by positivity
    have hX0 : 0 < X := lt_of_lt_of_le hpos hX
    refine ⟨?_, by positivity⟩
    rw [le_div_iff₀ (by linarith), one_div_pow, sub_mul, one_mul, one_div, inv_mul_eq_div]
    have : (1 + X) / 2 ^ d ≥ 1 := by rw [ge_iff_le, le_div_iff₀ hpos]; linarith
    nlinarith
  obtain ⟨l0, p0⟩ := hw k X0 h0
  obtain ⟨l2, p2⟩ := hw (k + 2) X2 h2
  obtain ⟨l3, p3⟩ := hw (k + 3) X3 h3
  set w0 := X0 / (1 + X0)
  set w2 := X2 / (1 + X2)
  set w3 := X3 / (1 + X3)
  set a := (1 / 2 : ℝ) ^ k
  set b := (3 / 4 : ℝ) ^ k
  have ha : 0 < a := by positivity
  have hab : 3 / 2 * a ≤ b := by
    have hb : b = a * (3 / 2) ^ k := by simp only [a, b]; rw [← mul_pow]; norm_num
    have : (3 / 2 : ℝ) ≤ (3 / 2) ^ k := by
      calc (3 / 2 : ℝ) = (3 / 2) ^ 1 := by norm_num
        _ ≤ (3 / 2) ^ k := pow_le_pow_right₀ (by norm_num) hk
    rw [hb]
    nlinarith
  have ha1 : a ≤ 1 / 2 := by
    calc a = (1 / 2) ^ k := rfl
      _ ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have e1 : (3 / 4 : ℝ) ^ (k + 1) = 3 / 4 * b := by rw [pow_succ]; ring
  have e2 : (3 / 4 : ℝ) ^ (k + 2) = 9 / 16 * b := by rw [pow_add]; ring
  have e3 : (3 / 4 : ℝ) ^ (k + 3) = 27 / 64 * b := by rw [pow_add]; ring
  have f2 : (1 / 2 : ℝ) ^ (k + 2) = 1 / 4 * a := by rw [pow_add]; ring
  have f3 : (1 / 2 : ℝ) ^ (k + 3) = 1 / 8 * a := by rw [pow_add]; ring
  rw [f2] at l2
  rw [f3] at l3
  simp only [survivalFactor]
  rw [e1, e2, e3]
  have m0 : (1 - a) * (1 - 4 * b) ≤ w0 * max (1 - 4 * b) 0 := by
    rcases le_total (1 - 4 * b) 0 with h | h
    · nlinarith [le_max_right (1 - 4 * b) 0, mul_nonneg p0 (le_max_right (1 - 4 * b) 0)]
    · rw [max_eq_left h]; nlinarith
  have m2 : (1 - 1 / 4 * a) * (1 - 4 * (9 / 16 * b)) ≤ w2 * max (1 - 4 * (9 / 16 * b)) 0 := by
    rcases le_total (1 - 4 * (9 / 16 * b)) 0 with h | h
    · nlinarith [mul_nonneg p2 (le_max_right (1 - 4 * (9 / 16 * b)) 0)]
    · rw [max_eq_left h]; nlinarith
  have m3 : (1 - 1 / 8 * a) * (1 - 4 * (27 / 64 * b)) ≤ w3 * max (1 - 4 * (27 / 64 * b)) 0 := by
    rcases le_total (1 - 4 * (27 / 64 * b)) 0 with h | h
    · nlinarith [mul_nonneg p3 (le_max_right (1 - 4 * (27 / 64 * b)) 0)]
    · rw [max_eq_left h]; nlinarith
  refine max_le ?_ ?_
  · nlinarith [mul_pos ha (by linarith : (0 : ℝ) < b)]
  · have := le_max_right (1 - 4 * b) 0
    have := le_max_right (1 - 4 * (9 / 16 * b)) 0
    have := le_max_right (1 - 4 * (27 / 64 * b)) 0
    positivity


/-- The references of a referencing production pick out its referenced rule. -/
theorem sum_mult_mul_of_ne {n : ℕ} {p : Fin 3} (h : ¬ (n = 0 ∧ p = 0)) (y : ℕ → ℝ≥0∞) :
    ∑ S ∈ (boundaryWalk.mult n p).support, (boundaryWalk.mult n p S : ℝ≥0∞) * y S =
      y (dest n p) := by
  simp only [h, if_false]
  rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
    Nat.cast_one, one_mul]

/-- The solved charge at the equal shares is at least `2^n` in real terms. Here, on the boundary
walk, the charge is the unit charge. -/
theorem two_pow_le_toReal_chargedLfp (n : ℕ) :
    (2 : ℝ) ^ n ≤ (boundaryWalk.chargedLfp boundaryWalk.unitCharge third n).toReal := by
  have h := (ENNReal.ofReal_le_iff_le_toReal (isSolvedCharge_third.ne_top n)).mp
    (growth_pow_le_chargedLfp n)
  refine le_trans (pow_le_pow_left₀ (by norm_num) ?_ n) h
  have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  linarith

/-- **A subharmonic function below the solved charge**: `g(R_n) = Γ̄(R_n)·max(1 − 4(3/4)^n, 0)`.
Here, on the boundary walk, the charge is the unit charge and the shares are equal. -/
def subharmonic : ℕ → ℝ≥0∞ := fun n =>
  boundaryWalk.chargedLfp boundaryWalk.unitCharge third n *
    ENNReal.ofReal (survivalFactor n)

theorem subharmonic_le :
    subharmonic ≤ boundaryWalk.chargedLfp boundaryWalk.unitCharge third := fun n =>
  mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr (survivalFactor_le_one n))

theorem ofReal_term {Xn Xd φ : ℝ} (hn : 0 ≤ Xn) (hd : 0 ≤ Xd) :
    3⁻¹ * ENNReal.ofReal Xn / (1 + ENNReal.ofReal Xd) * (ENNReal.ofReal Xd * ENNReal.ofReal φ) =
      ENNReal.ofReal (1 / 3 * Xn / (1 + Xd) * (Xd * φ)) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by linarith),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hd, ENNReal.ofReal_add zero_le_one hd,
    ENNReal.ofReal_one, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- **The function `subharmonic` is subharmonic for the output's mean matrix.** Here, on the
boundary walk, the charge is the unit charge and the shares are equal. -/
theorem subharmonic_le_meanMatrix_smul :
    subharmonic ≤ boundaryWalk.meanMatrix (boundaryWalk.pricingOutput boundaryWalk.unitCharge
      third (boundaryWalk.chargedLfp boundaryWalk.unitCharge third)) • subharmonic := by
  intro n
  obtain ⟨X, hX, hX0⟩ : ∃ X : ℕ → ℝ, (∀ d, boundaryWalk.chargedLfp
      boundaryWalk.unitCharge third d = ENNReal.ofReal (X d)) ∧ ∀ d, 0 ≤ X d :=
    ⟨fun d => (boundaryWalk.chargedLfp boundaryWalk.unitCharge third d).toReal,
      fun d => (ENNReal.ofReal_toReal (isSolvedCharge_third.ne_top d)).symm,
      fun _ => ENNReal.toReal_nonneg⟩
  have hXge : ∀ d, (2 : ℝ) ^ d ≤ X d := fun d => by
    have := two_pow_le_toReal_chargedLfp d
    rwa [hX d, ENNReal.toReal_ofReal (hX0 d)] at this
  cases n with
  | zero =>
    have : survivalFactor 0 = 0 := by norm_num [survivalFactor]
    simp [subharmonic, this]
  | succ k =>
    have h : ∀ p : Fin 3, ¬ (k + 1 = 0 ∧ p = 0) := fun p h => Nat.succ_ne_zero k h.1
    rw [meanMatrix_smul_apply, tsum_fintype, Fin.sum_univ_three, sum_mult_mul_of_ne (h 0),
      sum_mult_mul_of_ne (h 1), sum_mult_mul_of_ne (h 2)]
    simp only [pricingOutput_apply, prodCharge_of_ne _ _ (h 0), prodCharge_of_ne _ _ (h 1),
      prodCharge_of_ne _ _ (h 2), unitCharge_apply, third, subharmonic]
    have hd0 : dest (k + 1) 0 = k := by simp [dest]
    have hd1 : dest (k + 1) 1 = k + 2 := by simp [dest]
    have hd2 : dest (k + 1) 2 = k + 3 := by simp [dest]
    have ht : ∀ a d, 0 ≤ 1 / 3 * X a / (1 + X d) * (X d * survivalFactor d) := fun a d => by
      have := hX0 a
      have := hX0 d
      have := survivalFactor_nonneg d
      positivity
    rw [hd0, hd1, hd2, hX (k + 1), hX k, hX (k + 2), hX (k + 3),
      ofReal_term (hX0 _) (hX0 _), ofReal_term (hX0 _) (hX0 _), ofReal_term (hX0 _) (hX0 _),
      ← ENNReal.ofReal_mul (hX0 _), ← ENNReal.ofReal_add (ht _ _) (ht _ _),
      ← ENNReal.ofReal_add (add_nonneg (ht _ _) (ht _ _)) (ht _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hav := survivalFactor_le_average (hXge k) (hXge (k + 2)) (hXge (k + 3))
    calc X (k + 1) * survivalFactor (k + 1)
        ≤ X (k + 1) * (1 / 3 * (X k / (1 + X k) * survivalFactor k +
          X (k + 2) / (1 + X (k + 2)) * survivalFactor (k + 2) +
          X (k + 3) / (1 + X (k + 3)) * survivalFactor (k + 3))) :=
          mul_le_mul_of_nonneg_left hav (hX0 _)
      _ = _ := by ring

/-- **The equal shares are not exact** on the boundary walk at the unit charge: the harmonic part of
the least fixed point is nonzero. -/
theorem not_isExactProfile_third : ¬ boundaryWalk.IsExactProfile boundaryWalk.unitCharge third := by
  refine not_isExactAt_of_le_meanMatrix_smul subharmonic_le subharmonic_le_meanMatrix_smul
    (R := 5) ?_
  refine mul_ne_zero (isSolvedCharge_third.pos 5).ne' ?_
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  norm_num [survivalFactor]


/-- **The equal shares are not their own read-off of the priced law**: the contributions
`P(p|R)·Γ̄^γ_P(p)/Γ̄^γ_P(R)` of the law they price are not the shares. Here, on the boundary walk,
the charge is the unit charge. -/
theorem readOffPricedLaw_third_ne :
    boundaryWalk.readOffPricedLaw boundaryWalk.unitCharge third ≠ third := fun h =>
  not_isExactProfile_third ((readOffPricedLaw_eq_self_iff productive_boundaryWalk
    hasChargeFloor_unitCharge isShareProfile_third).mp h)

/-- **The equal shares and their read-off price one law.** Here, on the boundary walk, the charge is
the unit charge. -/
theorem chart_readOffPricedLaw_third :
    boundaryWalk.chart boundaryWalk.unitCharge
        (boundaryWalk.readOffPricedLaw boundaryWalk.unitCharge third) =
      boundaryWalk.chart boundaryWalk.unitCharge third :=
  chart_readOffPricedLaw productive_boundaryWalk hasChargeFloor_unitCharge isShareProfile_third

/-- **The contributions are unequal at some rule**: the equal shares price a law whose contributions
differ between two productions of one rule. Here, on the boundary walk, the charge is the unit
charge. -/
theorem exists_readOffPricedLaw_ne :
    ∃ n, ∃ p q : boundaryWalk.Production n,
      boundaryWalk.readOffPricedLaw boundaryWalk.unitCharge third n p ≠
        boundaryWalk.readOffPricedLaw boundaryWalk.unitCharge third n q := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  apply readOffPricedLaw_third_ne
  funext n p
  have hsp := isShareProfile_readOffPricedLaw productive_boundaryWalk hasChargeFloor_unitCharge
    isShareProfile_third
  have hsum := hsp.2 n
  change ∑' q : Fin 3, boundaryWalk.readOffPricedLaw boundaryWalk.unitCharge third n q = 1 at hsum
  rw [tsum_congr fun q => hall n q p, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  change _ = 3⁻¹
  rw [Nat.cast_ofNat, mul_comm] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

/-! ### The tangent map and the mean matrix -/

/-- On the boundary walk, from `R_{k+1}`, the entry towards `R_k` picks out production `0`. -/
theorem tsum_mul_mult_succ_self (k : ℕ) (f : Fin 3 → ℝ≥0∞) :
    ∑' q : boundaryWalk.Production (k + 1), f q * (boundaryWalk.mult (k + 1) q k : ℝ≥0∞) =
      f 0 := by
  rw [tsum_fintype, Fin.sum_univ_three]
  simp [dest, show k + 1 + 1 ≠ k by omega, show k + 1 + 2 ≠ k by omega]

/-- On the boundary walk, from `R_{k+1}`, the entry towards `R_{k+2}` picks out production `1`. -/
theorem tsum_mul_mult_succ_add_two (k : ℕ) (f : Fin 3 → ℝ≥0∞) :
    ∑' q : boundaryWalk.Production (k + 1), f q * (boundaryWalk.mult (k + 1) q (k + 2) : ℝ≥0∞) =
      f 1 := by
  rw [tsum_fintype, Fin.sum_univ_three]
  simp [dest]


/-- The law priced at the solved charge, from `R_{k+1}`. Here, on the boundary walk, the charge is
the unit charge and the shares are equal. -/
theorem pricingOutput_succ (k : ℕ) (q : Fin 3) :
    boundaryWalk.pricingOutput boundaryWalk.unitCharge third
        (boundaryWalk.chargedLfp boundaryWalk.unitCharge third) (k + 1) q =
      3⁻¹ * boundaryWalk.chargedLfp boundaryWalk.unitCharge third (k + 1) /
        (1 + boundaryWalk.chargedLfp boundaryWalk.unitCharge third (dest (k + 1) q)) := by
  rw [pricingOutput_apply, prodCharge_of_ne _ _ (fun h => Nat.succ_ne_zero k h.1),
    unitCharge_apply]
  rfl

theorem pricingOutput_succ_ne_zero (k : ℕ) (q : Fin 3) :
    boundaryWalk.pricingOutput boundaryWalk.unitCharge third
        (boundaryWalk.chargedLfp boundaryWalk.unitCharge third) (k + 1) q ≠ 0 := by
  rw [pricingOutput_succ]
  exact ENNReal.div_ne_zero.mpr ⟨mul_ne_zero (by norm_num) (isSolvedCharge_third.pos _).ne',
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, isSolvedCharge_third.ne_top _⟩⟩

theorem pricingOutput_succ_ne_top (k : ℕ) (q : Fin 3) :
    boundaryWalk.pricingOutput boundaryWalk.unitCharge third
        (boundaryWalk.chargedLfp boundaryWalk.unitCharge third) (k + 1) q ≠ ⊤ := by
  rw [pricingOutput_succ]
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num) (isSolvedCharge_third.ne_top _))
    (by simp)

theorem chargedLfp_zero_le : boundaryWalk.chargedLfp boundaryWalk.unitCharge
    third 0 ≤ 3 := chargedLfp_le_of_isSupersolution isSupersolution_upperBound 0

theorem chargedLfp_one_le : boundaryWalk.chargedLfp boundaryWalk.unitCharge
    third 1 ≤ 12 := by
  refine (chargedLfp_le_of_isSupersolution isSupersolution_upperBound 1).trans_eq ?_
  norm_num [upperBound]

/-- **Neither the tangent map nor the mean matrix dominates the other, first half**: some entry of
the mean matrix of the output lies strictly below the solver Jacobian's. Here, on the boundary walk,
the charge is the unit charge and the shares are equal. -/
theorem exists_meanMatrix_lt_solverJacobian :
    ∃ R S, boundaryWalk.meanMatrix (boundaryWalk.pricingOutput boundaryWalk.unitCharge third
        (boundaryWalk.chargedLfp boundaryWalk.unitCharge third)) R S <
      boundaryWalk.solverJacobian boundaryWalk.unitCharge third R S := by
  set x := boundaryWalk.chargedLfp boundaryWalk.unitCharge third with hxdef
  have hk : ∃ k, 1 + x k < x (k + 1) := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have hlin : ∀ n : ℕ, x n ≤ n + 3 := fun n => by
      induction n with
      | zero => simpa using chargedLfp_zero_le
      | succ n ih =>
        calc x (n + 1) ≤ 1 + x n := hall n
          _ ≤ 1 + (n + 3) := by gcongr
          _ = ((n + 1 : ℕ) : ℝ≥0∞) + 3 := by push_cast; ring
    have h3 := two_pow_le_toReal_chargedLfp 3
    have h6 : (x 3).toReal ≤ 6 := by
      have := ENNReal.toReal_mono (by norm_num) (hlin 3)
      rwa [show ((3 : ℕ) : ℝ≥0∞) + 3 = 6 by norm_num, ENNReal.toReal_ofNat] at this
    norm_num at h3
    linarith
  obtain ⟨k, hk⟩ := hk
  refine ⟨k + 1, k, ?_⟩
  rw [solverJacobian_apply, meanMatrix_apply, ← hxdef,
    tsum_mul_mult_succ_self k (boundaryWalk.pricingOutput boundaryWalk.unitCharge third x (k + 1)),
    tsum_mul_mult_succ_self k (fun q => boundaryWalk.pricingOutput boundaryWalk.unitCharge third x
      (k + 1) q * (x (k + 1) / boundaryWalk.prodCharge boundaryWalk.unitCharge x q))]
  rw [prodCharge_of_ne _ _ (fun h => Nat.succ_ne_zero k h.1), unitCharge_apply]
  have hd : dest (k + 1) 0 = k := by simp [dest]
  rw [hd]
  conv_lhs => rw [← mul_one (boundaryWalk.pricingOutput _ _ _ _ _)]
  refine ENNReal.mul_lt_mul_right (pricingOutput_succ_ne_zero k 0) (pricingOutput_succ_ne_top k 0)
    ?_
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simp)) (Or.inl (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, isSolvedCharge_third.ne_top k⟩)), one_mul]
  exact hk

/-- **Neither dominates, second half**: some entry of the solver Jacobian lies strictly below the
mean matrix's. Here, on the boundary walk, the charge is the unit charge and the shares are equal.
-/
theorem exists_solverJacobian_lt_meanMatrix :
    ∃ R S, boundaryWalk.solverJacobian boundaryWalk.unitCharge third R S <
      boundaryWalk.meanMatrix (boundaryWalk.pricingOutput boundaryWalk.unitCharge third
        (boundaryWalk.chargedLfp boundaryWalk.unitCharge third)) R S := by
  set x := boundaryWalk.chargedLfp boundaryWalk.unitCharge third with hxdef
  have hk : ∃ k, x (k + 1) < 1 + x (k + 2) := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have hdec : ∀ k : ℕ, x (k + 1) ≤ x 1 := fun k => by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact le_add_self.trans ((hall k).trans ih)
    have h4 := two_pow_le_toReal_chargedLfp 4
    have h12 : (x 4).toReal ≤ 12 := by
      have := ENNReal.toReal_mono (by norm_num) ((hdec 3).trans chargedLfp_one_le)
      rwa [ENNReal.toReal_ofNat] at this
    norm_num at h4
    linarith
  obtain ⟨k, hk⟩ := hk
  refine ⟨k + 1, k + 2, ?_⟩
  rw [solverJacobian_apply, meanMatrix_apply, ← hxdef,
    tsum_mul_mult_succ_add_two k
      (boundaryWalk.pricingOutput boundaryWalk.unitCharge third x (k + 1)),
    tsum_mul_mult_succ_add_two k (fun q => boundaryWalk.pricingOutput boundaryWalk.unitCharge third
      x (k + 1) q * (x (k + 1) / boundaryWalk.prodCharge boundaryWalk.unitCharge x q))]
  rw [prodCharge_of_ne _ _ (fun h => Nat.succ_ne_zero k h.1), unitCharge_apply]
  have hd : dest (k + 1) 1 = k + 2 := by simp [dest]
  rw [hd]
  conv_rhs => rw [← mul_one (boundaryWalk.pricingOutput _ _ _ _ _)]
  refine ENNReal.mul_lt_mul_right (pricingOutput_succ_ne_zero k 1) (pricingOutput_succ_ne_top k 1)
    ?_
  rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, isSolvedCharge_third.ne_top (k + 2)⟩)), one_mul]
  exact hk


/-! ### The priced rows depend on the level -/

/-- The real ratio read by the priced row from `R_{k+1}` along production `q`. Here, on the boundary
walk, the charge is the unit charge and the shares are equal. -/
theorem toReal_pricingOutput_succ (k : ℕ) (q : Fin 3) :
    (boundaryWalk.pricingOutput boundaryWalk.unitCharge third
        (boundaryWalk.chargedLfp boundaryWalk.unitCharge third) (k + 1) q).toReal =
      (boundaryWalk.chargedLfp boundaryWalk.unitCharge third (k + 1)).toReal /
        (1 + (boundaryWalk.chargedLfp boundaryWalk.unitCharge third
          (dest (k + 1) q)).toReal) / 3 := by
  rw [pricingOutput_succ, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add
    ENNReal.one_ne_top (isSolvedCharge_third.ne_top _), ENNReal.toReal_inv, ENNReal.toReal_one,
    ENNReal.toReal_ofNat]
  ring

/-- **A homogeneous profile prices rows that depend on the level**: at the equal shares (the same
shares at every interior level), the priced row at some level `n ≥ 1` differs from the one at `R_1`.
Here, on the boundary walk, the charge is the unit charge. -/
theorem exists_chart_ne_chart_one :
    ∃ n, ∃ q : Fin 3, 1 ≤ n ∧ boundaryWalk.chart boundaryWalk.unitCharge third n q ≠
      boundaryWalk.chart boundaryWalk.unitCharge third 1 q := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  set X : ℕ → ℝ := fun d =>
    (boundaryWalk.chargedLfp boundaryWalk.unitCharge third d).toReal
  have hX0 : ∀ d, 0 < X d := fun d => ENNReal.toReal_pos (isSolvedCharge_third.pos d).ne'
    (isSolvedCharge_third.ne_top d)
  have hrel : ∀ k q, 1 ≤ k + 1 → X (k + 1) / (1 + X (dest (k + 1) q)) =
      X 1 / (1 + X (dest 1 q)) := fun k q hk => by
    have h := congrArg ENNReal.toReal (hall (k + 1) q hk)
    simp only [chart] at h
    rw [toReal_pricingOutput_succ, toReal_pricingOutput_succ (k := 0)] at h
    have := (div_left_inj' (by norm_num : (3 : ℝ) ≠ 0)).mp h
    exact this
  set α := X 1 / (1 + X 0)
  set β := X 1 / (1 + X 2)
  have hpos : ∀ d, (0 : ℝ) < 1 + X d := fun d => by linarith [hX0 d]
  have e2 : X 2 = α * (1 + X 1) := by
    have := hrel 1 0 (by omega)
    simp only [dest] at this
    rw [div_eq_iff (hpos _).ne'] at this
    simpa using this
  have e6 : X 6 = α * (1 + X 5) := by
    have := hrel 5 0 (by omega)
    simp only [dest] at this
    rw [div_eq_iff (hpos _).ne'] at this
    simpa using this
  have e5 : X 5 = β * (1 + X 6) := by
    have := hrel 4 1 (by omega)
    simp only [dest] at this
    norm_num at this
    rw [div_eq_iff (hpos _).ne'] at this
    simpa using this
  have e1 : X 1 = β * (1 + X 2) := by
    simp only [β]
    rw [div_mul_cancel₀ _ (hpos 2).ne']
  have hβ : 0 < β := div_pos (hX0 1) (hpos 2)
  have hα : 0 < α := div_pos (hX0 1) (hpos 0)
  have hX1 : X 1 ≤ 12 := by
    have := ENNReal.toReal_mono (by norm_num) chargedLfp_one_le
    simpa using this
  have hX5 : (32 : ℝ) ≤ X 5 := by
    have := two_pow_le_toReal_chargedLfp 5
    norm_num at this
    exact this
  have k1 : X 1 * (1 - α * β) = β * (1 + α) := by linear_combination e1 + β * e2
  have k5 : X 5 * (1 - α * β) = β * (1 + α) := by linear_combination e5 + β * e6
  have hab : α * β ≠ 1 := fun h => by
    rw [h, sub_self, mul_zero] at k1
    nlinarith
  have : X 1 = X 5 := by
    have h : (X 1 - X 5) * (1 - α * β) = 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact absurd (by linarith : α * β = 1) hab
  linarith


/-! ### The root-choice law finishes from `R_n` with probability `(1 + √2)^{−(n+1)}` -/

/-- The tree system of the equal shares of the boundary walk at `R_0`. -/
theorem generatingMap_third_zero (t : ℕ → ℝ≥0∞) :
    boundaryWalk.generatingMap third t 0 = 3⁻¹ * (1 + t 1 + t 2) := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_three]
  simp [third, dest, Finsupp.prod_single_index]
  ring

/-- The tree system of the equal shares of the boundary walk at `R_{k+1}`. -/
theorem generatingMap_third_succ (t : ℕ → ℝ≥0∞) (k : ℕ) :
    boundaryWalk.generatingMap third t (k + 1) = 3⁻¹ * (t k + t (k + 2) + t (k + 3)) := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_three]
  simp [third, dest, Finsupp.prod_single_index]
  ring

/-- `1 + r² + r³ = 3r` at `r = √2 − 1`. -/
theorem one_add_inv_sq_add_inv_cube : 1 + growth⁻¹ ^ 2 + growth⁻¹ ^ 3 = 3 * growth⁻¹ := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hr : 0 ≤ Real.sqrt 2 - 1 := by linarith
  rw [growth_inv, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  nlinarith [h3]

/-- The candidate `n ↦ (1 + √2)^{−(n+1)}` solves the tree system of the equal shares of the boundary
walk. -/
theorem generatingMap_third_inv_pow :
    boundaryWalk.generatingMap third (fun n => growth⁻¹ ^ (n + 1)) =
      fun n => growth⁻¹ ^ (n + 1) := by
  funext n
  cases n with
  | zero =>
    rw [generatingMap_third_zero]
    simp only [zero_add, pow_one]
    rw [show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, one_add_inv_sq_add_inv_cube,
      ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  | succ k =>
    rw [generatingMap_third_succ]
    set w := growth⁻¹
    have hgw : w⁻¹ = growth := inv_inv growth
    have e : w ^ (k + 1) + w ^ (k + 2 + 1) + w ^ (k + 3 + 1) =
        w ^ (k + 1 + 1) * (growth + w + w ^ 2) := by
      have : w ^ (k + 1) = w ^ (k + 1 + 1) * growth := by
        rw [pow_succ w (k + 1), mul_assoc, mul_comm w growth, growth_mul_inv, mul_one]
      rw [this]
      ring
    rw [e, growth_add_inv_add_inv_sq, mul_comm, mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]


/-- A maximum principle on the half-line: a bounded nonnegative `E` with `E_0 = (E_1 + E_2)/3`,
`E_{k+1} = (E_k + E_{k+2} + E_{k+3})/3`, and `E_n ≤ r^{n+1}` for some `0 ≤ r < 1`, vanishes. -/
theorem eq_zero_of_average {E : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hE0 : ∀ n, 0 ≤ E n) (hEr : ∀ n, E n ≤ r ^ (n + 1)) (h0 : E 0 = (E 1 + E 2) / 3)
    (hs : ∀ k, E (k + 1) = (E k + E (k + 2) + E (k + 3)) / 3) : ∀ n, E n = 0 := by
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨n₀, hn₀⟩ := hne
  have hpos : 0 < E n₀ := lt_of_le_of_ne (hE0 n₀) (Ne.symm hn₀)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hr1
  have htail : ∀ n, N ≤ n → E n < E n₀ := fun n hn =>
    (hEr n).trans_lt (lt_of_le_of_lt (pow_le_pow_of_le_one hr0 hr1.le (by omega)) hN)
  have hn₀N : n₀ < N := by
    by_contra h
    exact lt_irrefl _ (htail n₀ (by omega))
  obtain ⟨m, hm, hmax⟩ := (Finset.range N).exists_max_image E ⟨n₀, Finset.mem_range.mpr hn₀N⟩
  have hglob : ∀ j, E j ≤ E m := fun j => by
    rcases lt_or_ge j N with h | h
    · exact hmax j (Finset.mem_range.mpr h)
    · exact (htail j h).le.trans (hmax n₀ (Finset.mem_range.mpr hn₀N))
  have hdown : ∀ k, E k = E m → E 0 = E m := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      apply ih
      have := hs k
      have := hglob (k + 2)
      have := hglob (k + 3)
      have := hglob k
      linarith
  have hM := hdown m rfl
  have := hglob 1
  have := hglob 2
  have hMpos : 0 < E m := hpos.trans_le (hglob n₀)
  linarith

/-- **The finishing probabilities of the root-choice law**: the law whose rows are the equal shares
of the boundary walk finishes from `R_n` with probability `(1 + √2)^{−(n+1)}`. -/
theorem extinctionVector_third :
    boundaryWalk.extinctionVector third = fun n => growth⁻¹ ^ (n + 1) := by
  set q := boundaryWalk.extinctionVector third
  set r : ℝ := Real.sqrt 2 - 1
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hr1 : r < 1 := by
    simp only [r]
    nlinarith [Real.sqrt_nonneg 2]
  have hf : ∀ n, growth⁻¹ ^ (n + 1) = ENNReal.ofReal (r ^ (n + 1)) := fun n => by
    rw [growth_inv, ENNReal.ofReal_pow hr0]
  have hle : ∀ n, q n ≤ growth⁻¹ ^ (n + 1) := fun n =>
    (OrderHom.lfp_le _ generatingMap_third_inv_pow.le : q ≤ fun n => growth⁻¹ ^ (n + 1)) n
  have hfix := generatingMap_extinctionVector third
  have hqfin : ∀ n, q n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (by rw [hf]; exact ENNReal.ofReal_ne_top) (hle n)
  set Qr : ℕ → ℝ := fun n => (q n).toReal
  have hQ : ∀ n, q n = ENNReal.ofReal (Qr n) := fun n => (ENNReal.ofReal_toReal (hqfin n)).symm
  have hQ0 : ∀ n, 0 ≤ Qr n := fun _ => ENNReal.toReal_nonneg
  have hQF : ∀ n, Qr n ≤ r ^ (n + 1) := fun n => by
    have := ENNReal.toReal_mono (by rw [hf]; exact ENNReal.ofReal_ne_top) (hle n)
    rwa [hf, ENNReal.toReal_ofReal (by positivity)] at this
  have hrid : 3 * r = 1 + r ^ 2 + r ^ 3 := by
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
    simp only [r]
    nlinarith [h3]
  have hQeq0 : Qr 0 = (1 + Qr 1 + Qr 2) / 3 := by
    have h := congrFun hfix 0
    rw [generatingMap_third_zero] at h
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      hqfin 1⟩) (hqfin 2), ENNReal.toReal_add ENNReal.one_ne_top (hqfin 1), ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_one] at this
    simp only [Qr]
    linarith
  have hQeqs : ∀ k, Qr (k + 1) = (Qr k + Qr (k + 2) + Qr (k + 3)) / 3 := fun k => by
    have h := congrFun hfix (k + 1)
    rw [generatingMap_third_succ] at h
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hqfin k,
      hqfin (k + 2)⟩) (hqfin _), ENNReal.toReal_add (hqfin _) (hqfin _), ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at this
    simp only [Qr]
    linarith
  have hzero := eq_zero_of_average (E := fun n => r ^ (n + 1) - Qr n) hr0 hr1
    (fun n => show 0 ≤ r ^ (n + 1) - Qr n by linarith [hQF n])
    (fun n => show r ^ (n + 1) - Qr n ≤ r ^ (n + 1) by linarith [hQ0 n])
    (show r ^ (0 + 1) - Qr 0 = (r ^ (1 + 1) - Qr 1 + (r ^ (2 + 1) - Qr 2)) / 3 by
      norm_num
      linarith [hQeq0, hrid])
    (fun k => by
      show r ^ (k + 1 + 1) - Qr (k + 1) =
        (r ^ (k + 1) - Qr k + (r ^ (k + 2 + 1) - Qr (k + 2)) + (r ^ (k + 3 + 1) - Qr (k + 3))) / 3
      have : 3 * r ^ (k + 1 + 1) = r ^ (k + 1) + r ^ (k + 2 + 1) + r ^ (k + 3 + 1) := by
        have e : ∀ j, r ^ (k + j + 1) = r ^ (k + 1) * r ^ j := fun j => by ring
        rw [e 1, e 2, e 3]
        linear_combination r ^ (k + 1) * hrid
      linarith [hQeqs k])
  funext n
  rw [hQ n, hf n]
  congr 1
  have := hzero n
  linarith


/-- **The root-choice law survives from `R_0` with probability `1 − 1/(1 + √2)`**: it finishes from
`R_0` with probability `√2 − 1 = 1/(1 + √2)`. Here the rows of the law are the equal shares of the
boundary walk. -/
theorem extinctionVector_third_zero :
    boundaryWalk.extinctionVector third 0 = ENNReal.ofReal (Real.sqrt 2 - 1) := by
  rw [extinctionVector_third]
  simp only [zero_add, pow_one, growth_inv]

/-- **The conditioned root-choice law at an interior level**: given finishing, the rows of the law
whose rows are the equal shares of the boundary walk are `(1 + √2)/3`, `(1 + √2)^{−1}/3`,
`(1 + √2)^{−2}/3` on the steps down one, up one and up two. -/
theorem extinctionDualRows_third_succ (k : ℕ) :
    boundaryWalk.extinctionDualRows third (k + 1) 0 = 3⁻¹ * growth ∧
      boundaryWalk.extinctionDualRows third (k + 1) 1 = 3⁻¹ * growth⁻¹ ∧
      boundaryWalk.extinctionDualRows third (k + 1) 2 = 3⁻¹ * growth⁻¹ ^ 2 := by
  set w := growth⁻¹
  have hw0 : w ≠ 0 := ENNReal.inv_ne_zero.mpr growth_ne_top
  have hwt : w ≠ ⊤ := ENNReal.inv_ne_top.mpr growth_ne_zero
  have hpow0 : ∀ j, w ^ j ≠ 0 := fun j => pow_ne_zero j hw0
  have hpowt : ∀ j, w ^ j ≠ ⊤ := fun j => ENNReal.pow_ne_top hwt
  have h : ∀ q : Fin 3, ¬ (k + 1 = 0 ∧ q = 0) := fun q h => Nat.succ_ne_zero k h.1
  have hrow : ∀ q : Fin 3, boundaryWalk.extinctionDualRows third (k + 1) q =
      3⁻¹ * (w ^ (dest (k + 1) q + 1) / w ^ (k + 2)) := fun q => by
    rw [extinctionDualRows_apply, extinctionVector_third]
    simp only [h q, if_false, third]
    rw [Finsupp.prod_single_index (by simp), pow_one, mul_div_assoc]
  have hdiv : ∀ a : ℕ, w ^ a / w ^ (a + 1) = growth := fun a => by
    rw [pow_succ, show growth = w⁻¹ from (inv_inv growth).symm]
    exact ((ENNReal.eq_div_iff (mul_ne_zero (hpow0 a) hw0) (ENNReal.mul_ne_top (hpowt a) hwt)).mpr
      (by rw [mul_assoc, ENNReal.mul_inv_cancel hw0 hwt, mul_one])).symm
  have hup : ∀ a j : ℕ, w ^ (a + j) / w ^ a = w ^ j := fun a j => by
    rw [pow_add]
    exact ((ENNReal.eq_div_iff (hpow0 a) (hpowt a)).mpr rfl).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hrow, show dest (k + 1) 0 + 1 = k + 1 by simp [dest], hdiv]
  · rw [hrow, show dest (k + 1) 1 + 1 = (k + 2) + 1 by simp [dest], hup, pow_one]
  · rw [hrow, show dest (k + 1) 2 + 1 = (k + 2) + 2 by simp [dest], hup]

/-- **Every derivation from `R_n` on the boundary walk has at least `n + 1` nodes.** -/
theorem succ_le_leastDerivationSize (n : ℕ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ boundaryWalk.leastDerivationSize n := by
  refine le_leastDerivationSize_of_forall_exists_mult (h := id) (fun R p hR => ?_) n
  refine ⟨dest R p, ?_, ?_⟩
  · have : ¬ (R = 0 ∧ p = 0) := fun h => hR.ne' h.1
    simp [this]
  · simp only [id, dest]
    split_ifs <;> omega

/-- **No base profile meets the witness condition on the boundary walk.** The least derivation
sizes are unbounded over the rules; at every charge no share profile meets the bounded-charge
profiles' witness condition; at every charge with a floor and a bound no profile (in particular no
mixture with any base) is a bounded-charge profile; and every mixture of the equal shares `1/3`
with themselves is inexact at the unit charge.

Kept, though the proof does not read it: the bound `γ ≤ γ_max` on the charges of the chosen
productions. The witness denies that any base profile meets the condition, and writes the condition
out whole. -/
theorem not_exists_witnessBase :
    (¬ ∃ L : ℕ, ∀ n, boundaryWalk.leastDerivationSize n ≤ L) ∧
    (∀ γ : ∀ n, boundaryWalk.Production n → ℝ≥0,
      ¬ ∃ (sp₀ : ∀ n, boundaryWalk.Production n → ℝ≥0∞) (w : ∀ n, boundaryWalk.Production n)
        (ht : ℕ → ℕ) (nw bd : ℕ) (γmax : ℝ≥0) (sf : ℝ≥0∞), boundaryWalk.IsShareProfile sp₀ ∧
        (∀ R, ht R < nw) ∧ (∀ R S, boundaryWalk.mult R (w R) S ≠ 0 → ht S < ht R) ∧
        (∀ R, boundaryWalk.refCount (w R) ≤ bd) ∧ (∀ R, γ R (w R) ≤ γmax) ∧ 0 < sf ∧
        ∀ R, sf ≤ sp₀ R (w R)) ∧
    (∀ γ : ∀ n, boundaryWalk.Production n → ℝ≥0, boundaryWalk.HasChargeFloor γ →
      boundaryWalk.IsBoundedCharge γ → boundaryWalk.boundedChargeProfiles γ = ∅) ∧
    ∀ lam : ℝ≥0∞, lam ≤ 1 →
      ¬ boundaryWalk.IsExactProfile boundaryWalk.unitCharge ((1 - lam) • third + lam • third) := by
  have hL : ¬ ∃ L : ℕ, ∀ n, boundaryWalk.leastDerivationSize n ≤ L := by
    rintro ⟨L, hL⟩
    have h := (succ_le_leastDerivationSize L).trans (hL L)
    rw [Nat.cast_le] at h
    omega
  refine ⟨hL, fun γ => ?_, fun γ hfl hb => ?_, fun lam hlam => ?_⟩
  · rintro ⟨sp₀, w, ht, nw, bd, γmax, sf, hsp₀, h1, h2, h3, -, hsf0, hsf⟩
    have hmem := mem_boundedChargeProfiles_of_witness (γ := boundaryWalk.unitCharge) (γmax := 1)
      hsp₀ w h1 h2 h3 (fun _ => le_rfl) hsf0 hsf
    rw [boundedChargeProfiles_eq_empty] at hmem
    exact hmem
  · rw [← Set.not_nonempty_iff_eq_empty, boundedChargeProfiles_nonempty_iff hfl hb]
    exact hL
  · have : (1 - lam) • third + lam • third = third := by
      rw [← add_smul, tsub_add_cancel_of_le hlam, one_smul]
    rw [this]
    exact not_isExactProfile_third

end BoundaryWalkWitness

end CountableSkeleton

end PricedGrammars

end
