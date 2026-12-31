/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Convex.ConvexPressure
public import PricedGrammars.Classical.Probability.TiltedStratumCounting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The gap of a single-rate exponent is an entropy

For a finite nonempty family of rates `r : J → ℝ`, all strictly positive, consider the
exponent

    `logRateSum r β = log (Σ_j (r j)^β)`.

This module computes the
exponent's gap `P(β) − β·P′(β⁺)` (`ConvexPressure.gap`) in closed form.

## Main definitions

* `logRateSum` — the exponent `log (Σ_j (r j)^β)`;
* `entropy` — the Shannon entropy `−Σ_j ν_j·log ν_j` of a real vector.

The rate sum `Σ_j (r j)^β` and the normalized power vector `ν_j = r_j^β / Σ_k r_k^β` are
`ProbabilityTheory.QuasiPower.gradedSum` and `ProbabilityTheory.QuasiPower.tiltMass` of
`PricedGrammars.Classical.Probability.TiltedStratumCounting`, read on the rate family.

## Main results

* `hasDerivAt_logRateSum` — for positive rates the exponent is differentiable at every `β`,
  with derivative `(Σ_j r_j^β·log r_j)/(Σ_j r_j^β)`.
* `gap_logRateSum` — for positive rates, **the gap equals the Shannon entropy of the
  normalized power vector** `ν_j = r_j^β/Σ_k r_k^β`, at every real `β`; an identity, not an
  estimate.
* `entropy_nonneg`, `entropy_pos` — the entropy of a vector with entries in `[0, 1]` is
  nonnegative; that of a positive probability vector on two points or more is positive.
* `entropy_eq_zero_iff` — the entropy of a probability vector is zero
  exactly when one of its entries is `1`.
* `entropy_tiltMass_pos` — the entropy of the normalized power vector of positive rates is strictly
  positive when there are two or more rates.

## Modeling decisions

* The rates are an arbitrary positive real vector `r` on a finite nonempty index type; no
  normalization `Σ r = 1` is assumed, and none is used.
* `ν = tiltMass r β` is computed from the input rates by raising them to the power `β` and
  normalizing; it is a named mathematical object (a power family of the rate vector).
* The gap uses the right derivative `ConvexPressure.rightDeriv`; since the exponent is
  differentiable everywhere (`rightDeriv_logRateSum`), it equals the two-sided derivative.
* `entropy` is a local definition on `J → ℝ`, stated for any real vector; it is the Shannon
  entropy when applied to a probability vector such as `ν` (`sum_tiltMass`,
  `tiltMass_pos`).

## Scope

* Only the exponent `log Σ_j r_j^β` of a finite positive rate vector is treated. Exponents
  defined implicitly (the root of a saddle-point equation, a Perron eigenvalue) are not
  treated, and no statement about them is made.
* Every statement about the exponent and its normalized power vector assumes all rates strictly
  positive.

## References

* R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, Lecture Notes
  in Mathematics 470, Springer, 2nd revised ed., 2008 (the finite Gibbs variational principle)

## Tags

entropy, growth exponent, tilted law, Shannon entropy, gap
-/

@[expose] public section

open scoped BigOperators

namespace InformationTheory.EntropyRate

open ProbabilityTheory.QuasiPower (gradedSum tiltMass gradedSum_pos)

variable {J : Type*} [Fintype J] [Nonempty J]

/-! ### The objects

The rate sum `Σ_j (r j)^β` and the normalized power vector `ν_j = (r j)^β / Σ_k (r k)^β` are
`ProbabilityTheory.QuasiPower.gradedSum` and `ProbabilityTheory.QuasiPower.tiltMass` of
`PricedGrammars.Classical.Probability.TiltedStratumCounting`, read on the rate family `r`.
-/

/-- The exponent `log (Σ_j (r j)^β)`. JUNK VALUE: `0` where `Σ_j (r j)^β = 0`, and the logarithm of
its absolute value where it is negative. -/
noncomputable def logRateSum (r : J → ℝ) (β : ℝ) : ℝ := Real.log
    (ProbabilityTheory.QuasiPower.gradedSum r β)

/-- The Shannon entropy `−Σ_j ν_j·log ν_j` of a real vector. JUNK VALUE: a negative entry `ν j`
enters with `log |ν j|`. -/
noncomputable def entropy (ν : J → ℝ) : ℝ := -∑ j, ν j * Real.log (ν j)

variable {r : J → ℝ}

/-- Every tilted mass `ν_j = r_j^β / Σ_k r_k^β` is strictly positive, for positive rates `r`. -/
theorem tiltMass_pos (hr : ∀ j, 0 < r j) (β : ℝ) (j : J) : 0 < ProbabilityTheory.QuasiPower.tiltMass
    r β j :=
  div_pos (Real.rpow_pos_of_pos (hr j) β) (ProbabilityTheory.QuasiPower.gradedSum_pos hr β)

/-- The tilted masses sum to one: `ν_j = r_j^β / Σ_k r_k^β` is a probability vector, for positive
rates `r`. -/
theorem sum_tiltMass (hr : ∀ j, 0 < r j) (β : ℝ) : ∑ j, ProbabilityTheory.QuasiPower.tiltMass r β j
    = 1 := by
  simp only [ProbabilityTheory.QuasiPower.tiltMass, ← Finset.sum_div]
  exact div_self (ne_of_gt (ProbabilityTheory.QuasiPower.gradedSum_pos hr β))

/-! ### The derivative of the exponent -/

omit [Nonempty J] in
/-- The rate sum is differentiable in `β`, with derivative `Σ_j r_j^β · log r_j`, for positive rates
`r`. -/
theorem hasDerivAt_rateSum (hr : ∀ j, 0 < r j) (β : ℝ) :
    HasDerivAt (ProbabilityTheory.QuasiPower.gradedSum r) (∑ j, (r j) ^ β * Real.log (r j)) β := by
  have hterm : ∀ j : J, HasDerivAt (fun x : ℝ => (r j) ^ x)
      ((r j) ^ β * Real.log (r j)) β := by
    intro j
    have h := (hasDerivAt_id β).const_rpow (a := r j) (hr j)
    simpa [mul_comm] using h
  have heq : ProbabilityTheory.QuasiPower.gradedSum r = ∑ j : J, fun x : ℝ => (r j) ^ x := by
    funext x
    simp [ProbabilityTheory.QuasiPower.gradedSum, Finset.sum_apply]
  rw [heq]
  exact HasDerivAt.sum fun j _ => hterm j

/-- The exponent is differentiable in `β`, with derivative `(Σ_j r_j^β · log r_j) / (Σ_j r_j^β)`,
for positive rates `r`. -/
theorem hasDerivAt_logRateSum (hr : ∀ j, 0 < r j) (β : ℝ) :
    HasDerivAt (logRateSum r)
      ((∑ j, (r j) ^ β * Real.log (r j)) / ProbabilityTheory.QuasiPower.gradedSum r β) β :=
  (hasDerivAt_rateSum hr β).log (ne_of_gt (ProbabilityTheory.QuasiPower.gradedSum_pos hr β))

/-- The right derivative of the exponent agrees with the two-sided derivative, since the exponent is
differentiable everywhere. Here the rates are positive. -/
theorem rightDeriv_logRateSum (hr : ∀ j, 0 < r j) (β : ℝ) :
    ConvexPressure.rightDeriv (logRateSum r) β
      = (∑ j, (r j) ^ β * Real.log (r j)) / ProbabilityTheory.QuasiPower.gradedSum r β :=
  (hasDerivAt_logRateSum hr β).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ioi β)

/-! ### The gap is the entropy -/

/-- **The closed form.** For positive rates, the gap of the single-rate exponent is the
Shannon entropy of the normalized power vector `ν_j = r_j^β / Σ_k r_k^β`. -/
theorem gap_logRateSum (hr : ∀ j, 0 < r j) (β : ℝ) :
    ConvexPressure.gap (logRateSum r) β = entropy (ProbabilityTheory.QuasiPower.tiltMass r β) := by
  have hS : 0 < ProbabilityTheory.QuasiPower.gradedSum r β
      := ProbabilityTheory.QuasiPower.gradedSum_pos hr β
  have hlog : ∀ j : J, Real.log (ProbabilityTheory.QuasiPower.tiltMass r β j)
      = β * Real.log (r j) - Real.log (ProbabilityTheory.QuasiPower.gradedSum r β) := by
    intro j
    rw [ProbabilityTheory.QuasiPower.tiltMass, Real.log_div (ne_of_gt (Real.rpow_pos_of_pos (hr j)
        β))
      (ne_of_gt hS), Real.log_rpow (hr j)]
  have hexp : entropy (ProbabilityTheory.QuasiPower.tiltMass r β)
      = Real.log (ProbabilityTheory.QuasiPower.gradedSum r β) * (∑ j,
          ProbabilityTheory.QuasiPower.tiltMass r β j)
        - β * ∑ j, ProbabilityTheory.QuasiPower.tiltMass r β j * Real.log (r j) := by
    simp only [entropy]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlog j]
    ring
  have hmid : (∑ j, ProbabilityTheory.QuasiPower.tiltMass r β j * Real.log (r j))
      = (∑ j, (r j) ^ β * Real.log (r j)) / ProbabilityTheory.QuasiPower.gradedSum r β := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ProbabilityTheory.QuasiPower.tiltMass]
    ring
  rw [hexp, sum_tiltMass hr β, mul_one, hmid]
  simp only [ConvexPressure.gap, logRateSum, rightDeriv_logRateSum hr β]

/-! ### When the entropy vanishes -/

/-- The entropy of a finite vector `ν` with all entries in `[0, 1]` is nonnegative. -/
theorem entropy_nonneg {J : Type*} [Fintype J] {ν : J → ℝ}
    (h0 : ∀ j, 0 ≤ ν j) (h1 : ∀ j, ν j ≤ 1) : 0 ≤ InformationTheory.EntropyRate.entropy ν := by
  rw [InformationTheory.EntropyRate.entropy, neg_nonneg]
  exact Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (h0 j) (Real.log_nonpos (h0 j) (h1 j))

/-- The entropy of a finite probability vector `ν` is zero exactly when one of its entries is
`1`. -/
theorem entropy_eq_zero_iff {J : Type*} [Fintype J]
    {ν : J → ℝ} (h0 : ∀ j, 0 ≤ ν j) (hsum : ∑ j, ν j = 1) :
    InformationTheory.EntropyRate.entropy ν = 0 ↔ ∃ j, ν j = 1 := by
  have h1 : ∀ j, ν j ≤ 1 := fun j =>
    hsum ▸ Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ j)
  rw [InformationTheory.EntropyRate.entropy, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonpos
    fun j _ => mul_nonpos_of_nonneg_of_nonpos (h0 j) (Real.log_nonpos (h0 j) (h1 j))]
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    refine ⟨j, Real.eq_one_of_pos_of_log_eq_zero (lt_of_le_of_ne (h0 j) hj.symm) ?_⟩
    exact (mul_eq_zero.1 (h j (Finset.mem_univ j))).resolve_left hj
  · rintro ⟨j, hj⟩ k -
    by_cases hk : k = j
    · rw [hk, hj, Real.log_one, mul_zero]
    have hlt : ν k + ν j ≤ 1 := by
      classical
      rw [← hsum, ← Finset.sum_pair hk (f := ν)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i
    rw [show ν k = 0 by linarith [h0 k], zero_mul]

/-- **A positive probability vector on two points or more has positive entropy.** -/
theorem entropy_pos {J : Type*} [Fintype J] [Nontrivial J]
    {ν : J → ℝ} (hν : ∀ j, 0 < ν j) (hsum : ∑ j, ν j = 1) :
    0 < InformationTheory.EntropyRate.entropy ν := by
  have hlt : ∀ r, ν r < 1 := by
    intro r
    obtain ⟨r', hr'⟩ := exists_ne r
    rw [← hsum]
    exact Finset.single_lt_sum hr' (Finset.mem_univ r) (Finset.mem_univ r') (hν r')
      fun k _ _ => (hν k).le
  rw [InformationTheory.EntropyRate.entropy, neg_pos]
  exact Finset.sum_neg (fun r _ => mul_neg_of_pos_of_neg (hν r) (Real.log_neg (hν r) (hlt r)))
    Finset.univ_nonempty

/-- With two or more positive rates every tilted mass is strictly between `0` and `1`, so **the
entropy is strictly positive**. -/
theorem entropy_tiltMass_pos (hr : ∀ j, 0 < r j) (hcard : 1 < Fintype.card J)
    (β : ℝ) : 0 < entropy (ProbabilityTheory.QuasiPower.tiltMass r β) := by
  have := Fintype.one_lt_card_iff_nontrivial.1 hcard
  exact entropy_pos (tiltMass_pos hr β) (sum_tiltMass hr β)

end InformationTheory.EntropyRate
