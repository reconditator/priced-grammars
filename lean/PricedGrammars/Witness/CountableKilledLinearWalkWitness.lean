/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.HalfLineKernel
public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.HalfLineKernelRates
import PricedGrammars.Classical.NonnegKernel.LinePathBound
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.Finishing

/-!
# A killed linear walk

The linear grammar `R_1 → ⟨R_2⟩ | a`, `R_i → ⟨R_{i+1}⟩ | ⟨R_{i−1}⟩` (`i ≥ 2`) under the law
`(pw, 1 − pw)` at every rule: a simple random walk that steps up with probability `pw` and is
killed when it steps below `R_1`. Every production has at most one reference, so a derivation is a
line, the mean matrix is substochastic, and the depth of a derivation is the killing time.

* For `0 < pw < 1` the mean matrix is irreducible and the local rate is `2·√(pw(1 − pw))` at
  every rule.
* For `0 < pw ≤ 1` the walk finishes from every rule exactly when `pw ≤ 1/2`; above `1/2` the
  finishing probabilities are `q(R_{i+1}) = ((1 − pw)/pw)^{i+1}`, so at `pw = 7/10` it survives from
  `R_1` with probability `4/7`: a linear law on a skeleton with finitely many productions at every
  rule need not finish.
* At `pw = 1/2` the local rate is one, the mean matrix is R-transient, and the walk finishes at
  infinite expected size.
* For `0 < pw ≤ 1/2` the mass of the derivations from `R_1` with a node at depth `n`, divided by
  `ρ_loc^n`, tends to zero: the depth tail is not of exact order `ρ_loc^n`.

## Main definitions

* `CountableSkeleton.KilledLinearWalkWitness.killedWalk` — the skeleton on the rules `ℕ`
  (`i` stands for `R_{i+1}`).
* `CountableSkeleton.KilledLinearWalkWitness.law` — the law `(pw, 1 − pw)`.
* `CountableSkeleton.KilledLinearWalkWitness.ratio`,
  `CountableSkeleton.KilledLinearWalkWitness.localRateValue` — `√((1 − pw)/pw)` and
  `2·√(pw(1 − pw))`.

## Main results

* `CountableSkeleton.KilledLinearWalkWitness.isIrreducible_meanMatrix_law`,
  `CountableSkeleton.KilledLinearWalkWitness.localRate_law` — irreducible, `ρ_loc = 2√(pw(1 − pw))`,
  for `0 < pw < 1`.
* `CountableSkeleton.KilledLinearWalkWitness.isFinishing_law` — finishes for `0 < pw ≤ 1/2`;
  `CountableSkeleton.KilledLinearWalkWitness.extinctionVector_law_of_half_lt` — for
  `1/2 < pw ≤ 1`, `q(R_{i+1}) = ((1 − pw)/pw)^{i+1}`;
  `CountableSkeleton.KilledLinearWalkWitness.extinctionVector_sevenTenths` — at `pw = 7/10`,
  `q(R_1) = 3/7`, survival `4/7`, not finishing.
* `CountableSkeleton.KilledLinearWalkWitness.localRate_half`,
  `CountableSkeleton.KilledLinearWalkWitness.isRTransient_half`,
  `CountableSkeleton.KilledLinearWalkWitness.expectedSize_half` — at `pw = 1/2`: local rate one,
  R-transient, infinite expected size at every rule.
* `CountableSkeleton.KilledLinearWalkWitness.one_sub_iterate_le` — for `0 < pw ≤ 1/2`, the depth
  tail at `pw` is at most `ρ^n·r^i` times the depth tail at `1/2`;
  `CountableSkeleton.KilledLinearWalkWitness.tendsto_one_sub_heightMass_div_localRate_pow` — the
  depth tail from `R_1` divided by `ρ_loc^n` tends to zero.
* `CountableSkeleton.KilledLinearWalkWitness.meanMatrix_law_eq_halfLineKernel`,
  `CountableSkeleton.KilledLinearWalkWitness.localRateValue_eq_iInf_stepGenFun` — the mean matrix
  is the half-line kernel of the steps `pw·δ_{+1} + (1 − pw)·δ_{−1}`, and for `0 < pw < 1` the
  local rate `2·√(pw(1 − pw))` is its rate `inf_{z > 0} (pw·z + (1 − pw)/z)`
  (`NonnegKernel.convergenceNorm_halfLineKernel`).

## Modeling decisions

* The rules are `ℕ` with `i` for `R_{i+1}`; production `0` steps up, production `1` steps down,
  and at the first rule production `1` is the terminal `a`.
* "A node at depth `n`" is the complement of the derivations of height at most `n`:
  `1 − Q_R(height ≤ n) = 1 − T^n(0)(R)` (`CountableSkeleton.heightMass_eq_iterate`).
* The finishing probabilities are identified from the tree system: their increments `q(i) − q(i−1)`
  form a geometric sequence of ratio `(1 − pw)/pw`, and nonnegativity (with leastness above `1/2`)
  fixes the first increment.
* R-transience at `pw = 1/2` is read from two non-proportional subinvariant vectors at the local
  rate (`𝟙` and `i + 1`), which an R-recurrent kernel does not have.

## Scope

* A witness: one family of laws on one skeleton. No asymptotic form of the depth tail is proved
here, only that it is `o(ρ_loc^n)` for `0 < pw ≤ 1/2`; at `pw = 1/2` the form `√(2/π)·n^{−1/2}` is
`CountableSkeleton.KilledLinearWalkWitness.tendsto_one_sub_heightMass_half_mul_sqrt`.

## Tags

witness, countable skeleton, linear grammar, killed random walk, local rate, R-transient,
finishing, expected size, depth tail
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace KilledLinearWalkWitness

/-- **The reference multisets of the killed linear walk** on the rules `ℕ` (`i` stands for
`R_{i+1}`): production `0` references the next rule, production `1` the previous one, or is the
terminal `a` at the first rule. -/
def mult (i : ℕ) (p : Fin 2) : ℕ →₀ ℕ :=
  if p = 0 then Finsupp.single (i + 1) 1 else if i = 0 then 0 else Finsupp.single (i - 1) 1

/-- **The killed linear walk** `R_1 → ⟨R_2⟩ | a`, `R_i → ⟨R_{i+1}⟩ | ⟨R_{i−1}⟩` (`i ≥ 2`), on the
rules `ℕ` with `i` for `R_{i+1}`. -/
abbrev killedWalk : CountableSkeleton ℕ where
  Production _ := Fin 2
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult := mult

/-- The row `(pw, 1 − pw)`: up with `pw`, down (or stop at the first rule) with `1 − pw`, read as
`0` if `pw > 1`. -/
def row (pw : ℝ≥0) : Fin 2 → ℝ≥0 := ![pw, 1 - pw]

/-- **The law** `(pw, 1 − pw)` at every rule, for `pw ≤ 1`. -/
def law (pw : ℝ≥0) (hpw : pw ≤ 1) : killedWalk.ProperLaw where
  productionLaw _ := ⟨fun i => (row pw i : ℝ≥0∞), ENNReal.summable.hasSum_iff.mpr (by
    change ∑' i : Fin 2, (row pw i : ℝ≥0∞) = 1
    rw [tsum_fintype, Fin.sum_univ_two, ← ENNReal.coe_add]
    simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_tsub_cancel_of_le hpw, ENNReal.coe_one])⟩

variable {pw : ℝ≥0} (hpw : pw ≤ 1)

theorem law_rows (i : ℕ) (p : Fin 2) : (law pw hpw).rows i p = row pw p := rfl

/-- **The mean matrix acting on a vector**: `(M y)(i) = pw·y(i+1) + (1 − pw)·y(i−1)`, the second
term absent at the first rule. Here the walk is the killed linear walk at the law `(pw, 1 − pw)`,
`pw ≤ 1`, and the rule `i` is `R_{i+1}`. -/
theorem meanMatrix_law_smul_apply (y : ℕ → ℝ≥0∞) (i : ℕ) :
    (killedWalk.meanMatrix (law pw hpw).rows • y) i =
      pw * y (i + 1) + if i = 0 then 0 else (1 - pw : ℝ≥0) * y (i - 1) := by
  rw [meanMatrix_smul_apply, tsum_fintype, Fin.sum_univ_two]
  change (row pw 0 : ℝ≥0∞) * ∑ S ∈ (mult i 0).support, ((mult i 0 S : ℕ) : ℝ≥0∞) * y S +
    (row pw 1 : ℝ≥0∞) * ∑ S ∈ (mult i 1).support, ((mult i 1 S : ℕ) : ℝ≥0∞) * y S = _
  rcases i with _ | i
  · simp [mult, row]
  · simp [mult, row]

/-- The mean matrix one rule up: `M(i, i+1) = pw`. Here the walk is the killed linear walk at the
law `(pw, 1 − pw)`, `pw ≤ 1`, `M` is its mean matrix, and the rule `i` is `R_{i+1}`. -/
theorem meanMatrix_law_succ (i : ℕ) : killedWalk.meanMatrix (law pw hpw).rows i (i + 1) = pw := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_two]
  change (row pw 0 : ℝ≥0∞) * ((mult i 0 (i + 1) : ℕ) : ℝ≥0∞) +
    (row pw 1 : ℝ≥0∞) * ((mult i 1 (i + 1) : ℕ) : ℝ≥0∞) = _
  rcases i with _ | i
  · simp [mult, row]
  · simp [mult, row, Finsupp.single_apply]
    omega

/-- The mean matrix one rule down: `M(i+1, i) = 1 − pw`. Here the walk is the killed linear walk at
the law `(pw, 1 − pw)`, `pw ≤ 1`, `M` is its mean matrix, and the rule `i` is `R_{i+1}`. -/
theorem meanMatrix_law_pred (i : ℕ) :
    killedWalk.meanMatrix (law pw hpw).rows (i + 1) i = ((1 - pw : ℝ≥0) : ℝ≥0∞) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_two]
  change (row pw 0 : ℝ≥0∞) * ((mult (i + 1) 0 i : ℕ) : ℝ≥0∞) +
    (row pw 1 : ℝ≥0∞) * ((mult (i + 1) 1 i : ℕ) : ℝ≥0∞) = _
  simp [mult, row, Finsupp.single_apply]
  omega

/-- **The tree system**: `T(s)(i) = pw·s(i+1) + (1 − pw)·s(i−1)`, with `s(−1)` read as `1` (the
terminal `a` at the first rule). Here the walk is the killed linear walk at the law `(pw, 1 − pw)`,
`pw ≤ 1`, and the rule `i` is `R_{i+1}`. -/
theorem generatingMap_law_apply (s : ℕ → ℝ≥0∞) (i : ℕ) :
    killedWalk.generatingMap (law pw hpw).rows s i =
      pw * s (i + 1) + (1 - pw : ℝ≥0) * (if i = 0 then 1 else s (i - 1)) := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two]
  change (row pw 0 : ℝ≥0∞) * ((mult i 0).prod fun S k => s S ^ k) +
    (row pw 1 : ℝ≥0∞) * ((mult i 1).prod fun S k => s S ^ k) = _
  rcases i with _ | i
  · simp [mult, row]
  · simp [mult, row]

/-- **The mean matrix is irreducible** for `0 < pw < 1`. Here the walk is the killed linear walk at
the law `(pw, 1 − pw)`. -/
theorem isIrreducible_meanMatrix_law (hpw0 : 0 < pw) (hpw1 : pw < 1) :
    (killedWalk.meanMatrix (law pw hpw).rows).IsIrreducible := by
  refine isIrreducible_of_nat (fun n => ?_) (fun n => ?_)
  · rw [meanMatrix_law_succ]; exact ENNReal.coe_ne_zero.2 hpw0.ne'
  · rw [meanMatrix_law_pred]; exact ENNReal.coe_ne_zero.2 (tsub_pos_of_lt hpw1).ne'

/-! ### The local rate -/

/-- The ratio `r = √((1 − pw)/pw)`, which is `0` at `pw = 0` and for `pw > 1`. -/
def ratio (pw : ℝ≥0) : ℝ≥0 := NNReal.sqrt (1 - pw) / NNReal.sqrt pw

/-- The local rate's value `2·√(pw(1 − pw))`, which is `0` for `pw > 1`. -/
def localRateValue (pw : ℝ≥0) : ℝ≥0 := 2 * NNReal.sqrt (pw * (1 - pw))

theorem pw_mul_ratio (hpw0 : 0 < pw) :
    pw * ratio pw = NNReal.sqrt pw * NNReal.sqrt (1 - pw) := by
  have h0 : NNReal.sqrt pw ≠ 0 := (NNReal.sqrt_pos.2 hpw0).ne'
  rw [ratio]
  nth_rw 1 [← NNReal.mul_self_sqrt pw]
  field_simp

theorem one_sub_pw_div_ratio (hpw0 : 0 < pw) (hpw1 : pw < 1) :
    (1 - pw) * (ratio pw)⁻¹ = NNReal.sqrt pw * NNReal.sqrt (1 - pw) := by
  have h0 : NNReal.sqrt (1 - pw) ≠ 0 := (NNReal.sqrt_pos.2 (tsub_pos_of_lt hpw1)).ne'
  have h1 : NNReal.sqrt pw ≠ 0 := (NNReal.sqrt_pos.2 hpw0).ne'
  rw [ratio, inv_div]
  nth_rw 1 [← NNReal.mul_self_sqrt (1 - pw)]
  field_simp

theorem ratio_pos (hpw0 : 0 < pw) (hpw1 : pw < 1) : 0 < ratio pw :=
  div_pos (NNReal.sqrt_pos.2 (tsub_pos_of_lt hpw1)) (NNReal.sqrt_pos.2 hpw0)

theorem two_mul_sqrt_mul_sqrt :
    2 * (NNReal.sqrt pw * NNReal.sqrt (1 - pw)) = localRateValue pw := by
  rw [localRateValue, NNReal.sqrt_mul]

/-- On the killed linear walk at the law `(pw, 1 − pw)`, `0 < pw < 1`, the vector `r^i` at the rule
`R_{i+1}`, `r = √((1 − pw)/pw)`, is subinvariant at `2·√(pw(1 − pw))`. -/
theorem meanMatrix_smul_ratio_pow_le (hpw0 : 0 < pw) (hpw1 : pw < 1) :
    killedWalk.meanMatrix (law pw hpw).rows • (fun i => ((ratio pw ^ i : ℝ≥0) : ℝ≥0∞)) ≤
      (localRateValue pw : ℝ≥0∞) • fun i => ((ratio pw ^ i : ℝ≥0) : ℝ≥0∞) := by
  intro i
  have hr := (ratio_pos hpw0 hpw1).ne'
  have h1 := pw_mul_ratio hpw0 (pw := pw)
  have h2 := one_sub_pw_div_ratio hpw0 hpw1
  rw [meanMatrix_law_smul_apply, Pi.smul_apply, smul_eq_mul, ← two_mul_sqrt_mul_sqrt]
  rcases i with _ | i
  · simp only [if_true, add_zero, zero_add, pow_one, pow_zero]
    norm_cast
    rw [h1, mul_one]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    norm_cast
    apply le_of_eq
    calc pw * ratio pw ^ (i + 1 + 1) + (1 - pw) * ratio pw ^ i
        = ratio pw ^ (i + 1) * (pw * ratio pw) +
            ratio pw ^ (i + 1) * ((1 - pw) * (ratio pw)⁻¹) := by
          field_simp
          ring
      _ = _ := by rw [h1, h2]; ring

/-- The central binomial return masses `C(2k, k)·(pw(1 − pw))^k ≤ M^{2k}(2k, 2k)`. Here the walk is
the killed linear walk at the law `(pw, 1 − pw)`, `pw ≤ 1`, `M` is its mean matrix, and the rule
`2k` is `R_{2k+1}`. -/
theorem choose_mul_pow_le_pow_apply_self (k : ℕ) :
    ((2 * k).choose k : ℝ≥0∞) * ((pw * (1 - pw) : ℝ≥0) : ℝ≥0∞) ^ k ≤
      (killedWalk.meanMatrix (law pw hpw).rows ^ (2 * k)) (2 * k) (2 * k) := by
  have h := choose_mul_pow_le_pow_apply (e := id) Function.injective_id
    (K := killedWalk.meanMatrix (law pw hpw).rows) (a := (pw : ℝ≥0∞))
    (b := ((1 - pw : ℝ≥0) : ℝ≥0∞)) (fun j => (meanMatrix_law_succ hpw j).ge)
    (fun j => (meanMatrix_law_pred hpw j).ge) (2 * k) 0 k
  simp only [id, zero_add, show 2 * k - k = k by omega] at h
  rw [ENNReal.coe_mul, mul_pow, ← mul_assoc]
  exact h

/-- **The local rate of the killed linear walk** is `2·√(pw(1 − pw))` at every rule, at the law
`(pw, 1 − pw)` with `0 < pw < 1`. -/
theorem localRate_law (hpw0 : 0 < pw) (hpw1 : pw < 1) (R : ℕ) :
    killedWalk.localRate (law pw hpw).rows R = localRateValue pw := by
  have hirr := isIrreducible_meanMatrix_law hpw hpw0 hpw1
  rw [localRate_eq]
  have hup : (killedWalk.meanMatrix (law pw hpw).rows).convergenceNorm R ≤ localRateValue pw :=
    convergenceNorm_le_of_smul_le (meanMatrix_smul_ratio_pow_le hpw hpw0 hpw1)
      (ENNReal.coe_ne_zero.2 (pow_ne_zero _ (ratio_pos hpw0 hpw1).ne')) ENNReal.coe_ne_top
  have hlow := mul_le_convergenceNorm_sq hirr
    (fun k => ⟨2 * k, choose_mul_pow_le_pow_apply_self hpw k⟩) R
  set t := ((killedWalk.meanMatrix (law pw hpw).rows).convergenceNorm R).toNNReal
  have ht : (killedWalk.meanMatrix (law pw hpw).rows).convergenceNorm R = t :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hup)).symm
  rw [ht, ENNReal.coe_le_coe] at hup
  rw [ht] at hlow
  rw [ht, ENNReal.coe_inj]
  refine le_antisymm hup ?_
  have h4 : 4 * (pw * (1 - pw)) ≤ t ^ 2 := by exact_mod_cast hlow
  have hsq : localRateValue pw ^ 2 = 4 * (pw * (1 - pw)) := by
    rw [localRateValue, mul_pow, NNReal.sq_sqrt]
    norm_num
  rw [← hsq] at h4
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h4

/-! ### The finishing probabilities -/

/-- **The finishing probabilities as a real recurrence**: with `Δ(i) = q(i) − q(i−1)` (`q(−1) = 1`),
every increment is `c = (1 − pw)/pw` times the previous one, so `q(i) = 1 + Δ(0)·Σ_{k ≤ i} c^k`.
Here the walk is the killed linear walk at the law `(pw, 1 − pw)`, `pw > 0`. -/
theorem toReal_extinctionVector_law (hpw0 : 0 < pw) (i : ℕ) :
    (killedWalk.extinctionVector (law pw hpw).rows i).toReal =
      1 + ((killedWalk.extinctionVector (law pw hpw).rows 0).toReal - 1) *
        ∑ k ∈ Finset.range (i + 1), ((1 - (pw : ℝ)) / pw) ^ k := by
  set q := killedWalk.extinctionVector (law pw hpw).rows with hqdef
  have hq1 : ∀ i, q i ≤ 1 := fun i => extinctionVector_le_one (law pw hpw) i
  have hqt : ∀ i, q i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hq1 i)
  have hfix : ∀ i, (q i).toReal = pw * (q (i + 1)).toReal +
      (1 - pw) * (if i = 0 then 1 else (q (i - 1)).toReal) := fun i => by
    have h := congrFun (generatingMap_extinctionVector (law pw hpw).rows) i
    rw [generatingMap_law_apply, ← hqdef] at h
    rw [← h, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (hqt _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by split_ifs; exacts [ENNReal.one_ne_top, hqt _])),
      ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hpw,
      NNReal.coe_one]
    split_ifs <;> simp
  have hpw' : (0 : ℝ) < pw := hpw0
  set c : ℝ := (1 - pw) / pw
  set Δ : ℕ → ℝ := fun i => (q i).toReal - if i = 0 then 1 else (q (i - 1)).toReal
  have hΔ : ∀ i, Δ (i + 1) = c * Δ i := fun i => by
    have h := hfix i
    simp only [Δ, c, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [div_mul_eq_mul_div, eq_div_iff hpw'.ne']
    split_ifs at h ⊢ <;> linear_combination -h
  have hΔpow : ∀ i, Δ i = c ^ i * Δ 0 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [hΔ, ih, pow_succ]; ring
  have hsum : ∀ i, (q i).toReal = 1 + ∑ k ∈ Finset.range (i + 1), Δ k := fun i => by
    induction i with
    | zero => simp [Δ]
    | succ i ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      simp [Δ]
  rw [hsum i, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hΔpow k, mul_comm]
  simp [Δ]

/-- **At `0 < pw ≤ 1/2` the killed linear walk finishes** from every rule. Here the law is
`(pw, 1 − pw)`. -/
theorem isFinishing_law (hpw0 : 0 < pw) (hhalf : pw ≤ 1 / 2) :
    killedWalk.IsFinishing (law pw hpw).rows := by
  set q := killedWalk.extinctionVector (law pw hpw).rows with hqdef
  have hq1 : ∀ i, q i ≤ 1 := fun i => extinctionVector_le_one (law pw hpw) i
  have hqt : ∀ i, q i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hq1 i)
  have hpw' : (0 : ℝ) < pw := hpw0
  have hc : (1 : ℝ) ≤ (1 - pw) / pw := by
    rw [le_div_iff₀ hpw']
    have : (pw : ℝ) ≤ 1 / 2 := by exact_mod_cast hhalf
    linarith
  have hd : (q 0).toReal - 1 = 0 := by
    have hle : (q 0).toReal - 1 ≤ 0 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (hq1 0)
      simp only [ENNReal.toReal_one] at this
      linarith
    by_contra hne
    have hlt : (q 0).toReal - 1 < 0 := lt_of_le_of_ne hle hne
    obtain ⟨i, hi⟩ := exists_nat_gt (-1 / ((q 0).toReal - 1))
    have h := toReal_extinctionVector_law hpw hpw0 i
    rw [← hqdef] at h
    have hS : (i : ℝ) + 1 ≤ ∑ k ∈ Finset.range (i + 1), ((1 - (pw : ℝ)) / pw) ^ k := by
      calc (i : ℝ) + 1 = ∑ _k ∈ Finset.range (i + 1), (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => one_le_pow₀ hc
    have hneg : 1 + ((q 0).toReal - 1) * ∑ k ∈ Finset.range (i + 1),
        ((1 - (pw : ℝ)) / pw) ^ k < 0 := by
      have h1 : ((q 0).toReal - 1) * ∑ k ∈ Finset.range (i + 1), ((1 - (pw : ℝ)) / pw) ^ k ≤
          ((q 0).toReal - 1) * ((i : ℝ) + 1) := mul_le_mul_of_nonpos_left hS hlt.le
      rw [div_lt_iff_of_neg hlt] at hi
      nlinarith
    rw [← h] at hneg
    exact absurd hneg (not_lt.2 ENNReal.toReal_nonneg)
  funext i
  have h := toReal_extinctionVector_law hpw hpw0 i
  rw [← hqdef, hd, zero_mul, add_zero] at h
  rw [Pi.one_apply, ← hqdef, ← ENNReal.ofReal_toReal (hqt i), h, ENNReal.ofReal_one]

/-- **Above `pw = 1/2` the killed linear walk survives**: the finishing probabilities are
`q(R_{i+1}) = c^{i+1}`, `c = (1 − pw)/pw < 1`. Here the law is `(pw, 1 − pw)`, `pw ≤ 1`. -/
theorem extinctionVector_law_of_half_lt (hhalf : 1 / 2 < pw) (i : ℕ) :
    killedWalk.extinctionVector (law pw hpw).rows i = (((1 - pw) / pw) ^ (i + 1) : ℝ≥0) := by
  have hpw0 : 0 < pw := lt_trans (by norm_num) hhalf
  set q := killedWalk.extinctionVector (law pw hpw).rows with hqdef
  set c : ℝ≥0 := (1 - pw) / pw with hcdef
  have hq1 : ∀ i, q i ≤ 1 := fun i => extinctionVector_le_one (law pw hpw) i
  have hqt : ∀ i, q i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hq1 i)
  have hc1 : c < 1 := by
    rw [hcdef, div_lt_one hpw0, ← NNReal.coe_lt_coe, NNReal.coe_sub hpw]
    have : (1 / 2 : ℝ) < pw := by exact_mod_cast hhalf
    push_cast
    linarith
  have hpc : pw * c = 1 - pw := by rw [hcdef, mul_div_cancel₀ _ hpw0.ne']
  have key : ∀ i, pw * c ^ (i + 1 + 1) + (1 - pw) * c ^ i = c ^ (i + 1) := fun i => by
      have hpc' : pw * c ^ 2 + (1 - pw) = c := by
        rw [sq, ← mul_assoc, hpc]
        calc (1 - pw) * c + (1 - pw) = (1 - pw) * (c + 1) := by ring
          _ = pw * c * (c + 1) := by rw [hpc]
          _ = c * (pw * c + pw) := by ring
          _ = c := by rw [hpc, tsub_add_cancel_of_le hpw, mul_one]
      calc pw * c ^ (i + 1 + 1) + (1 - pw) * c ^ i = c ^ i * (pw * c ^ 2 + (1 - pw)) := by ring
        _ = c ^ (i + 1) := by rw [hpc', pow_succ]
  have hfix : killedWalk.generatingMap (law pw hpw).rows (fun i => ((c ^ (i + 1) : ℝ≥0) : ℝ≥0∞)) =
      fun i => ((c ^ (i + 1) : ℝ≥0) : ℝ≥0∞) := funext fun i => by
    rw [generatingMap_law_apply]
    rcases i with _ | i
    · simp only [if_true, zero_add, pow_one, mul_one]
      have := key 0
      simp only [zero_add, pow_zero, mul_one, pow_one] at this
      exact_mod_cast this
    · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      exact_mod_cast key (i + 1)
  have hle : q ≤ fun i => ((c ^ (i + 1) : ℝ≥0) : ℝ≥0∞) :=
    (isLeast_extinctionVector (law pw hpw)).2
      ⟨fun i => by simp only [Pi.one_apply]; exact_mod_cast pow_le_one₀ c.2 hc1.le, hfix⟩
  -- the increment at `0` is `c − 1`
  have hcr : ((1 - (pw : ℝ)) / pw) = c := by
    rw [hcdef, NNReal.coe_div, NNReal.coe_sub hpw, NNReal.coe_one]
  have hc1r : (c : ℝ) < 1 := by exact_mod_cast hc1
  have hd : (q 0).toReal - 1 = c - 1 := by
    have hup : (q 0).toReal ≤ c := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top (hle 0)
      simpa using this
    refine le_antisymm (by linarith) ?_
    by_contra hlt'
    have hlt := not_le.1 hlt'
    have hpos : 0 < 1 - (c : ℝ) := by linarith
    have hgap : 0 < (c - 1) - ((q 0).toReal - 1) := by linarith
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hgap hc1r
    have h := toReal_extinctionVector_law hpw hpw0 i
    rw [← hqdef, hcr, geom_sum_eq hc1r.ne, ← neg_div_neg_eq, neg_sub, neg_sub] at h
    have hnn := ENNReal.toReal_nonneg (a := q i)
    rw [h] at hnn
    have hci : (c : ℝ) ^ (i + 1) ≤ c ^ i := pow_le_pow_of_le_one c.2 hc1r.le (by omega)
    have hcnn : (0 : ℝ) ≤ c ^ (i + 1) := by positivity
    have hd1 : -1 ≤ (q 0).toReal - 1 := by linarith [ENNReal.toReal_nonneg (a := q 0)]
    have hkey : ((q 0).toReal - 1) * (1 - (c : ℝ) ^ (i + 1)) < -(1 - c) := by nlinarith
    have hneg : ((q 0).toReal - 1) * ((1 - (c : ℝ) ^ (i + 1)) / (1 - c)) < -1 := by
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      linarith
    linarith
  have h := toReal_extinctionVector_law hpw hpw0 i
  rw [← hqdef, hd, hcr, geom_sum_eq hc1r.ne, mul_div_cancel₀ _ (sub_ne_zero.2 hc1r.ne),
    add_sub_cancel] at h
  rw [← ENNReal.ofReal_toReal (hqt i), h, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]

theorem seven_tenths_le_one : (7 / 10 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num

/-- **At `pw = 7/10` the walk survives from `R_1` with probability `4/7`**: it finishes with
probability `3/7`, so a linear law on a skeleton with finitely many productions at every rule need
not finish. Here the walk is the killed linear walk at the law `(7/10, 3/10)`. -/
theorem extinctionVector_sevenTenths :
    killedWalk.extinctionVector (law (7 / 10) seven_tenths_le_one).rows 0 = 3 / 7 ∧
      1 - killedWalk.extinctionVector (law (7 / 10) seven_tenths_le_one).rows 0 = 4 / 7 ∧
      ¬ killedWalk.IsFinishing (law (7 / 10) seven_tenths_le_one).rows := by
  have h : killedWalk.extinctionVector (law (7 / 10) seven_tenths_le_one).rows 0 = 3 / 7 := by
    rw [extinctionVector_law_of_half_lt seven_tenths_le_one
      (by rw [← NNReal.coe_lt_coe]; norm_num) 0, zero_add, pow_one]
    have : ((1 - 7 / 10) / (7 / 10) : ℝ≥0) = 3 / 7 := by
      apply NNReal.eq
      rw [NNReal.coe_div, NNReal.coe_sub seven_tenths_le_one]
      norm_num
    rw [this, ENNReal.coe_div (by norm_num)]
    norm_num
  refine ⟨h, ?_, fun hf => ?_⟩
  · rw [h]
    refine ENNReal.sub_eq_of_eq_add_rev (ENNReal.div_ne_top (by norm_num) (by norm_num)) ?_
    rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 4 = 7 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  · have h1 := congrFun hf 0
    rw [h, Pi.one_apply, ENNReal.div_eq_one_iff (by norm_num) (by norm_num)] at h1
    norm_num at h1

theorem half_le_one : (1 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num

theorem one_sub_half : ((1 - 1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
  have : (1 - 1 / 2 : ℝ≥0) = 1 / 2 := by
    apply NNReal.eq; rw [NNReal.coe_sub half_le_one]; norm_num
  rw [this, ENNReal.coe_div (by norm_num)]
  norm_num

/-- **At `pw = 1/2` the local rate is one** at every rule. Here the walk is the killed linear walk
at the law `(1/2, 1/2)`. -/
theorem localRate_half (R : ℕ) : killedWalk.localRate (law (1 / 2) half_le_one).rows R = 1 := by
  rw [localRate_law half_le_one (by norm_num) (by rw [← NNReal.coe_lt_coe]; norm_num),
    localRateValue, ← ENNReal.coe_one, ENNReal.coe_inj]
  have h : NNReal.sqrt (1 / 2 * (1 - 1 / 2)) = 1 / 2 := by
    rw [NNReal.sqrt_eq_iff_eq_sq]
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_sub half_le_one]
    push_cast
    norm_num
  rw [h]
  norm_num

/-- **At `pw = 1/2` the mean matrix is R-transient**: `𝟙` and `i + 1` are both subinvariant at the
local rate one, and they are not proportional. Here the walk is the killed linear walk at the law
`(1/2, 1/2)`, and the rule `i` is `R_{i+1}`. -/
theorem isRTransient_half (R : ℕ) :
    (killedWalk.meanMatrix (law (1 / 2) half_le_one).rows).IsRTransient R := by
  set K := killedWalk.meanMatrix (law (1 / 2) half_le_one).rows with hK
  have hirr := isIrreducible_meanMatrix_law half_le_one (by norm_num)
    (by rw [← NNReal.coe_lt_coe]; norm_num)
  have hρ : K.convergenceNorm R = 1 := by rw [← localRate_eq, localRate_half]
  by_contra hrec
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h1 := hirr.eq_smul_firstPassageVector (o := R) (by rw [hρ]; exact ENNReal.one_ne_top) hrec
    (y := fun _ => 1) (fun _ => ENNReal.one_ne_top) (fun i => by
      rw [hρ, one_smul, meanMatrix_law_smul_apply, hhalf, one_sub_half, mul_one]
      split_ifs
      · rw [add_zero]; exact ENNReal.div_le_of_le_mul (by norm_num)
      · rw [ENNReal.add_halves])
  have h2 := hirr.eq_smul_firstPassageVector (o := R) (by rw [hρ]; exact ENNReal.one_ne_top) hrec
    (y := fun i => ((i : ℝ≥0∞) + 1)) (fun i => by finiteness) (fun i => by
      rw [hρ, one_smul, meanMatrix_law_smul_apply, hhalf, one_sub_half]
      apply le_of_eq
      split_ifs with hi
      · subst hi
        rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
        simp [ENNReal.toReal_add]
        norm_num
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one]
        rw [← mul_add, show (j : ℝ≥0∞) + 1 + 1 + 1 + ((j : ℝ≥0∞) + 1) = 2 * ((j : ℝ≥0∞) + 1 + 1)
          by ring, ← mul_assoc, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul])
  have e1 := congrFun h1 (R + 1)
  have e2 := congrFun h2 (R + 1)
  simp only [Pi.smul_apply, smul_eq_mul, one_mul] at e1 e2
  rw [← e1, mul_one, Nat.cast_add, Nat.cast_one] at e2
  have e3 : ((R : ℝ≥0∞) + 1) + 1 ≠ (R : ℝ≥0∞) + 1 := by
    intro h
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
      (by finiteness)] at this
    norm_num at this
  exact e3 e2

/-- **At `pw = 1/2` the walk has infinite expected size** from every rule (and finishes,
`CountableSkeleton.KilledLinearWalkWitness.isFinishing_law`). Here the walk is the killed linear
walk at the law `(1/2, 1/2)`. -/
theorem expectedSize_half (i : ℕ) :
    killedWalk.expectedSize (law (1 / 2) half_le_one).rows i = ⊤ := by
  set E := killedWalk.expectedSize (law (1 / 2) half_le_one).rows with hE
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by rw [ENNReal.coe_div (by norm_num)]; norm_num
  have heq : ∀ i, E i = 1 + (1 / 2 * E (i + 1) + if i = 0 then 0 else 1 / 2 * E (i - 1)) :=
    fun i => by
      have h := congrFun (NonnegKernel.potential_eq
        (killedWalk.meanMatrix (law (1 / 2) half_le_one).rows) 1) i
      rw [Pi.add_apply, meanMatrix_law_smul_apply, one_sub_half, hhalf] at h
      exact h
  have hstep : ∀ i, 1 / 2 * E (i + 1) ≤ E i := fun i => by
    rw [heq i]; exact le_add_left (le_self_add)
  have hdown : ∀ i, 1 / 2 * E i ≤ E (i + 1) := fun i => by
    rw [heq (i + 1), if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel]
    exact le_add_left le_add_self
  have h0 : E 0 = ⊤ := by
    by_contra h0
    have hfin : ∀ i, E i ≠ ⊤ := fun i => by
      induction i with
      | zero => exact h0
      | succ i ih =>
        intro htop
        have := hstep i
        rw [htop, ENNReal.mul_top (by norm_num)] at this
        exact ih (top_le_iff.1 this)
    have hreal : ∀ i, (E i).toReal = 1 + ((E (i + 1)).toReal / 2 +
        if i = 0 then 0 else (E (i - 1)).toReal / 2) := fun i => by
      have hmul : ∀ j, 1 / 2 * E j ≠ ⊤ := fun j => ENNReal.mul_ne_top (by norm_num) (hfin j)
      have hif : (if i = 0 then 0 else 1 / 2 * E (i - 1)) ≠ ⊤ := by
        split_ifs; exacts [ENNReal.zero_ne_top, hmul _]
      have h := congrArg ENNReal.toReal (heq i)
      rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.add_ne_top.2 ⟨hmul _, hif⟩),
        ENNReal.toReal_add (hmul _) hif] at h
      rw [h]
      split_ifs <;> simp [ENNReal.toReal_mul, div_eq_inv_mul]
    set e := (E 0).toReal
    have hclosed : ∀ i, (E i).toReal = (i + 1) * (e - i) ∧
        (E (i + 1)).toReal = (i + 2) * (e - (i + 1)) := fun i => by
      induction i with
      | zero =>
        have h := hreal 0
        simp only [if_true, add_zero] at h
        refine ⟨by simp [e], ?_⟩
        push_cast
        linarith
      | succ i ih =>
        refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
        have h := hreal (i + 1)
        rw [if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, ih.1, ih.2] at h
        push_cast
        linarith
    obtain ⟨i, hi⟩ := exists_nat_gt e
    have h := (hclosed i).1
    have hnn := ENNReal.toReal_nonneg (a := E i)
    rw [h] at hnn
    have : ((i : ℝ) + 1) * (e - i) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  induction i with
  | zero => exact h0
  | succ i ih =>
    have := hdown i
    rw [ih, ENNReal.mul_top (by norm_num)] at this
    exact top_le_iff.1 this

/-! ### The depth tail below the local rate -/

/-- The one-step recursion of the mass `d_n(i) = 1 − T^n(0)(i)` of the derivations with a node at
depth `n`: `d_{n+1}(i) = pw·d_n(i+1) + (1 − pw)·d_n(i−1)`, the second term `0` at the first rule.
Here the walk is the killed linear walk at the law `(pw, 1 − pw)`, `pw ≤ 1`, `T` is its tree system,
and the rule `i` is `R_{i+1}`. -/
theorem one_sub_iterate_succ (n i : ℕ) :
    1 - ((killedWalk.generatingMap (law pw hpw).rows)^[n + 1] 0 i).toReal =
      pw * (1 - ((killedWalk.generatingMap (law pw hpw).rows)^[n] 0 (i + 1)).toReal) +
        (1 - pw) * (if i = 0 then 0 else
          1 - ((killedWalk.generatingMap (law pw hpw).rows)^[n] 0 (i - 1)).toReal) := by
  have hs1 : ∀ j, (killedWalk.generatingMap (law pw hpw).rows)^[n] 0 j ≤ 1 := fun j =>
    (iterate_generatingMap_zero_le _ n j).trans (extinctionVector_le_one (law pw hpw) j)
  have hst : ∀ j, (killedWalk.generatingMap (law pw hpw).rows)^[n] 0 j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hs1 j)
  rw [Function.iterate_succ_apply', generatingMap_law_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (hst _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by split_ifs; exacts [ENNReal.one_ne_top, hst _])),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_sub hpw, NNReal.coe_one]
  split_ifs <;> (try simp only [ENNReal.toReal_one]) <;> ring

/-- **The depth tail below one half is dominated by the tail at `pw = 1/2`**: for `0 < pw ≤ 1/2`,
`1 − T^n_{pw}(0)(i) ≤ ρ^n·r^i·(1 − T^n_{1/2}(0)(i))`, `ρ = 2√(pw(1 − pw))`,
`r = √((1 − pw)/pw) ≥ 1`. Here the walk is the killed linear walk, `T_{pw}` is its tree system at
the law `(pw, 1 − pw)`, and the rule `i` is `R_{i+1}`. -/
theorem one_sub_iterate_le (hpw0 : 0 < pw) (hhalf : pw ≤ 1 / 2) (n i : ℕ) :
    1 - ((killedWalk.generatingMap (law pw hpw).rows)^[n] 0 i).toReal ≤
      (localRateValue pw : ℝ) ^ n * (ratio pw : ℝ) ^ i *
        (1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0 i).toReal) := by
  have hpw1 : pw < 1 := lt_of_le_of_lt hhalf (by rw [← NNReal.coe_lt_coe]; norm_num)
  have hr0 := ratio_pos hpw0 hpw1
  have hr1 : (1 : ℝ) ≤ ratio pw := by
    rw [ratio, ← NNReal.coe_one, NNReal.coe_le_coe, one_le_div (NNReal.sqrt_pos.2 hpw0)]
    exact NNReal.sqrt_le_sqrt.2 (by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub hpw]
      have : (pw : ℝ) ≤ 1 / 2 := by exact_mod_cast hhalf
      push_cast
      linarith)
  have h1 : (pw : ℝ) * ratio pw = localRateValue pw / 2 := by
    rw [← two_mul_sqrt_mul_sqrt, ← pw_mul_ratio hpw0]; push_cast; ring
  have h2 : ((1 : ℝ) - pw) * (ratio pw : ℝ)⁻¹ = localRateValue pw / 2 := by
    rw [← two_mul_sqrt_mul_sqrt, ← one_sub_pw_div_ratio hpw0 hpw1]
    push_cast [NNReal.coe_sub hpw]
    ring
  have hU : ∀ (q : ℝ≥0) (hq : q ≤ 1) n j,
      0 ≤ 1 - ((killedWalk.generatingMap (law q hq).rows)^[n] 0 j).toReal := fun q hq n j => by
    have h := (iterate_generatingMap_zero_le (law q hq).rows n j).trans
      (extinctionVector_le_one (law q hq) j)
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    simp only [ENNReal.toReal_one] at this
    linarith
  induction n generalizing i with
  | zero => simpa using one_le_pow₀ hr1
  | succ n ih =>
    rw [one_sub_iterate_succ, one_sub_iterate_succ]
    have hr : (ratio pw : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hhalfc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; ring
    rw [hhalfc]
    have hup := ih (i + 1)
    have hpw' : (0 : ℝ) ≤ pw := pw.2
    have hpw'' : (0 : ℝ) ≤ 1 - pw := by
      have : (pw : ℝ) ≤ 1 / 2 := by exact_mod_cast hhalf
      linarith
    rcases i with _ | i
    · simp only [if_true, mul_zero, add_zero, pow_zero, mul_one]
      calc (pw : ℝ) * (1 - ((killedWalk.generatingMap (law pw hpw).rows)^[n] 0 (0 + 1)).toReal)
          ≤ pw * ((localRateValue pw : ℝ) ^ n * (ratio pw) ^ (0 + 1) *
              (1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0
                (0 + 1)).toReal)) := mul_le_mul_of_nonneg_left hup hpw'
        _ = (localRateValue pw : ℝ) ^ (n + 1) * (1 / 2 *
              (1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0
                (0 + 1)).toReal)) := by
          linear_combination ((localRateValue pw : ℝ) ^ n *
            (1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0
              (0 + 1)).toReal)) * h1
    · have hdn := ih i
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      calc (pw : ℝ) * (1 - ((killedWalk.generatingMap (law pw hpw).rows)^[n] 0
              (i + 1 + 1)).toReal) +
            (1 - pw) * (1 - ((killedWalk.generatingMap (law pw hpw).rows)^[n] 0 i).toReal)
          ≤ pw * ((localRateValue pw : ℝ) ^ n * (ratio pw) ^ (i + 1 + 1) *
              (1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0
                (i + 1 + 1)).toReal)) +
            (1 - pw) * ((localRateValue pw : ℝ) ^ n * (ratio pw) ^ i *
              (1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0
                i).toReal)) :=
          add_le_add (mul_le_mul_of_nonneg_left hup hpw') (mul_le_mul_of_nonneg_left hdn hpw'')
        _ = (localRateValue pw : ℝ) ^ (n + 1) * (ratio pw) ^ (i + 1) *
              (1 / 2 * (1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0
                (i + 1 + 1)).toReal) + (1 - 1 / 2) *
                (1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0
                  i).toReal)) := by
          have e2 : ((1 : ℝ) - pw) * ratio pw ^ i =
              ratio pw ^ (i + 1) * (localRateValue pw / 2) := by
            rw [← h2, pow_succ]
            field_simp
          linear_combination ((localRateValue pw : ℝ) ^ n * ratio pw ^ (i + 1) *
              (1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0
                (i + 1 + 1)).toReal)) * h1 +
            ((localRateValue pw : ℝ) ^ n *
              (1 - ((killedWalk.generatingMap (law (1 / 2) half_le_one).rows)^[n] 0
                i).toReal)) * e2

/-- **The depth tail is not of exact order `ρ_loc^n`** for `0 < pw ≤ 1/2`: the mass of the
derivations from `R_1` with a node at depth `n`, divided by `ρ_loc^n`, tends to zero. Here the walk
is the killed linear walk at the law `(pw, 1 − pw)`, and `ρ_loc` is its local rate at `R_1`. -/
theorem tendsto_one_sub_heightMass_div_localRate_pow (hpw0 : 0 < pw) (hhalf : pw ≤ 1 / 2) :
    Tendsto (fun n => (1 - killedWalk.heightMass (law pw hpw).rows n 0) /
      killedWalk.localRate (law pw hpw).rows 0 ^ n) atTop (𝓝 0) := by
  have hpw1 : pw < 1 := lt_of_le_of_lt hhalf (by rw [← NNReal.coe_lt_coe]; norm_num)
  set T := killedWalk.generatingMap (law (1 / 2) half_le_one).rows
  -- the tail at `1/2` tends to zero
  have hfin := isFinishing_law half_le_one (by norm_num) le_rfl
  have hmono : Monotone fun n => (T^[n] 0) 0 :=
    fun a b hab => (Monotone.monotone_iterate_of_le_map T.monotone zero_le hab) 0
  have hq := extinctionVector_apply_eq_iSup (law (1 / 2) half_le_one).rows 0
  rw [hfin, Pi.one_apply] at hq
  have hT : Tendsto (fun n => (T^[n] 0) 0) atTop (𝓝 1) := by
    rw [hq]; exact tendsto_atTop_iSup hmono
  have hV : Tendsto (fun n => ENNReal.ofReal (1 - ((T^[n] 0) 0).toReal)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      (((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hT).const_sub 1)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV (fun _ => zero_le)
    fun n => ?_
  have hρ := localRate_law hpw hpw0 hpw1 0
  have hρ0 : (0 : ℝ) < localRateValue pw := by
    rw [localRateValue]
    exact_mod_cast mul_pos two_pos (NNReal.sqrt_pos.2 (mul_pos hpw0 (tsub_pos_of_lt hpw1)))
  have hs1 : (killedWalk.generatingMap (law pw hpw).rows)^[n] 0 0 ≤ 1 :=
    (iterate_generatingMap_zero_le (law pw hpw).rows n 0).trans
      (extinctionVector_le_one (law pw hpw) 0)
  have hdom := one_sub_iterate_le hpw hpw0 hhalf n 0
  simp only [pow_zero, mul_one] at hdom
  have e : (1 : ℝ≥0∞) - (killedWalk.generatingMap (law pw hpw).rows)^[n] 0 0 =
      ENNReal.ofReal (1 - ((killedWalk.generatingMap (law pw hpw).rows)^[n] 0 0).toReal) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top),
      ENNReal.toReal_sub_of_le hs1 ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [heightMass_eq_iterate, hρ, e, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow,
    ← ENNReal.ofReal_div_of_pos (pow_pos hρ0 n)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (pow_pos hρ0 n), mul_comm]
  exact hdom


/-- **The mean matrix of the killed linear walk is a half-line kernel**: the walk on `ℕ` with step
`+1` of weight `pw` and step `−1` of weight `1 − pw`, killed below `0`. Here the law is
`(pw, 1 − pw)`, `pw ≤ 1`. -/
theorem meanMatrix_law_eq_halfLineKernel :
    killedWalk.meanMatrix (law pw hpw).rows =
      halfLineKernel (Finsupp.single 1 pw + Finsupp.single (-1) (1 - pw)) := by
  funext i j
  rw [halfLineKernel_apply]
  by_cases h1 : j = i + 1
  · subst h1
    rw [meanMatrix_law_succ, show ((i + 1 : ℕ) : ℤ) - (i : ℤ) = 1 by push_cast; ring]
    simp
  by_cases h2 : i = j + 1
  · subst h2
    rw [meanMatrix_law_pred, show ((j : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = -1 by push_cast; ring]
    simp
  have h3 : (Finsupp.single (1 : ℤ) pw + Finsupp.single (-1) (1 - pw) : ℤ →₀ ℝ≥0)
      ((j : ℤ) - i) = 0 := by
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    rw [if_neg (by omega), if_neg (by omega), add_zero]
  rw [h3, ENNReal.coe_zero, meanMatrix_apply, tsum_fintype, Fin.sum_univ_two]
  change (row pw 0 : ℝ≥0∞) * ((mult i 0 j : ℕ) : ℝ≥0∞) +
    (row pw 1 : ℝ≥0∞) * ((mult i 1 j : ℕ) : ℝ≥0∞) = 0
  rcases i with _ | i
  · simp [mult, Ne.symm h1]
  · simp [mult, Finsupp.single_apply]
    omega

/-- **The local rate as the half-line rate**: `2·√(pw(1 − pw)) = inf_{z > 0} (pw·z + (1 − pw)/z)`,
the instance of `NonnegKernel.convergenceNorm_halfLineKernel` at the step measure
`pw·δ_{+1} + (1 − pw)·δ_{−1}`, for `0 < pw < 1`. -/
theorem localRateValue_eq_iInf_stepGenFun (hpw0 : 0 < pw) (hpw1 : pw < 1) :
    (localRateValue pw : ℝ≥0∞) = ⨅ z : Set.Ioi (0 : ℝ), ENNReal.ofReal
      (stepGenFun (Finsupp.single 1 pw + Finsupp.single (-1) (1 - pw)) z) := by
  rw [← localRate_law hpw1.le hpw0 hpw1 0, localRate, meanMatrix_law_eq_halfLineKernel hpw1.le,
    convergenceNorm_halfLineKernel]

end KilledLinearWalkWitness

end CountableSkeleton

end PricedGrammars
