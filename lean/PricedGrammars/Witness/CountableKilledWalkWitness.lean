/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.FlowsAndUses

/-!
# A killed walk with a harmonic function: a flow that no law produces

The skeleton `R_0 → ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩ | a` (`n ≥ 1`) at the law
`(2/5, 3/5)` at `R_0` and `(2/5, 2/5, 1/5)` above. The mean matrix is `M(n, n ± 1) = 2/5`,
symmetric. The function `𝔥(n) = 2^n − 2^{−n}/4` (`𝔥(0) = 3/4`) is positive and harmonic, so, `M`
being symmetric, also a finite invariant measure. The expected size is `y(n) = 5 − (5/2)·2^{−n}`
exactly (`5/2`, `15/4`, `35/8` at `R_0, R_1, R_2`), so the law has finite expected size and the
tree-law visitation from `R_0` is finite. The flow `N := (v_{R_0} + 𝔥)·Q` conserves flow with root
mass `𝟙_{R_0}`, is anchored and strictly positive, has infinite total, and is no law's tree-law
expected uses.

## Main definitions

* `CountableSkeleton.KilledWalkWitness.killedWalk` — the skeleton.
* `CountableSkeleton.KilledWalkWitness.walkLaw` — the law.
* `CountableSkeleton.KilledWalkWitness.harmonicFn` — `𝔥(n) = 2^n − 2^{−n}/4`.
* `CountableSkeleton.KilledWalkWitness.sizeFn` — `y(n) = 5 − (5/2)·2^{−n}`.
* `CountableSkeleton.KilledWalkWitness.flow` — `(v_{R_0} + 𝔥)·Q`.

## Main results

* `CountableSkeleton.KilledWalkWitness.meanMatrix_walkLaw_apply`,
  `CountableSkeleton.KilledWalkWitness.transpose_meanMatrix` — `M(n, n ± 1) = 2/5`; symmetric.
* `CountableSkeleton.KilledWalkWitness.isHarmonic_harmonicFn`,
  `CountableSkeleton.KilledWalkWitness.harmonicFn_mem_invariantMeasureCone`,
  `CountableSkeleton.KilledWalkWitness.harmonicFn_zero`,
  `CountableSkeleton.KilledWalkWitness.harmonicFn_pos` — `𝔥` is positive, harmonic and invariant.
* `CountableSkeleton.KilledWalkWitness.expectedSize_walkLaw` — the expected size is `y`.
* `CountableSkeleton.KilledWalkWitness.conservesFlow_flow`,
  `CountableSkeleton.KilledWalkWitness.isAnchored_flow`,
  `CountableSkeleton.KilledWalkWitness.flow_pos`,
  `CountableSkeleton.KilledWalkWitness.tsum_ruleMass_flow`,
  `CountableSkeleton.KilledWalkWitness.not_forall_treeLawExpectedUses_eq_flow` — the flow conserves
  flow, is anchored, strictly positive, of infinite total, and no law's tree-law expected uses.

## Modeling decisions

* Rules are `ℕ`; `R_0` has two productions (`Fin 2`: the step up, the terminal) and every other
  rule three (`Fin 3`: up, down, terminal). The law's entries are nonnegative reals read in
  `[0, ∞]`; `𝔥` and `y` are real expressions read in `[0, ∞]` through `ENNReal.ofReal`.

## Scope

A witness: one hand-built grammar with infinitely many rules. The count system at the law's
expected uses is not stated here.

## Tags

witness, countable skeleton, killed walk, harmonic function, invariant measure, flow conservation
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace KilledWalkWitness

/-- The productions: two at `R_0` (up, terminal), three above (up, down, terminal). -/
def Prod : ℕ → Type
  | 0 => Fin 2
  | _ + 1 => Fin 3

/-- The reference multisets: `0` refers up, `1` (above `R_0`) refers down, the last is terminal. -/
def mult : ∀ n, Prod n → ℕ →₀ ℕ
  | 0, p => ![Finsupp.single 1 1, 0] p
  | n + 1, p => ![Finsupp.single (n + 2) 1, Finsupp.single n 1, 0] p

/-- **The killed walk** `R_0 → ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩ | a`. -/
def killedWalk : CountableSkeleton ℕ where
  Production := Prod
  countable n := match n with
    | 0 => (inferInstance : Countable (Fin 2))
    | _ + 1 => (inferInstance : Countable (Fin 3))
  nonempty n := match n with
    | 0 => (inferInstance : Nonempty (Fin 2))
    | _ + 1 => (inferInstance : Nonempty (Fin 3))
  mult := mult

/-- The law's entries, as nonnegative reals. -/
def lawRow : ∀ n, Prod n → ℝ≥0
  | 0, p => ![2 / 5, 3 / 5] p
  | _ + 1, p => ![2 / 5, 2 / 5, 1 / 5] p

theorem sum_lawRow (n : ℕ) : ∑' p, (lawRow n p : ℝ≥0∞) = 1 := by
  cases n with
  | zero =>
    change ∑' p : Fin 2, ((![2 / 5, 3 / 5] p : ℝ≥0) : ℝ≥0∞) = 1
    rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum, Fin.sum_univ_two, ← ENNReal.coe_one]
    congr 1
    apply NNReal.eq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_ofNat, NNReal.coe_one]
    norm_num
  | succ n =>
    change ∑' p : Fin 3, ((![2 / 5, 2 / 5, 1 / 5] p : ℝ≥0) : ℝ≥0∞) = 1
    rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum, Fin.sum_univ_three, ← ENNReal.coe_one]
    congr 1
    apply NNReal.eq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, NNReal.coe_add,
      NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
    norm_num

/-- **The law** `(2/5, 3/5)` at `R_0` and `(2/5, 2/5, 1/5)` above. -/
def walkLaw : killedWalk.ProperLaw where
  productionLaw n := ⟨fun p => (lawRow n p : ℝ≥0∞), ENNReal.summable.hasSum_iff.mpr (sum_lawRow n)⟩

theorem walkLaw_rows (n : ℕ) (p : killedWalk.Production n) :
    walkLaw.rows n p = (lawRow n p : ℝ≥0∞) := rfl

/-! ### The mean matrix -/

/-- **The mean matrix**: `2/5` between neighbouring levels, `0` elsewhere. -/
theorem meanMatrix_walkLaw_apply (n m : ℕ) :
    killedWalk.meanMatrix walkLaw.rows n m =
      if m = n + 1 ∨ n = m + 1 then ((2 / 5 : ℝ≥0) : ℝ≥0∞) else 0 := by
  rw [meanMatrix_apply]
  cases n with
  | zero =>
    change ∑' p : Fin 2, ((lawRow 0 p : ℝ≥0) : ℝ≥0∞) * (mult 0 p m : ℝ≥0∞) = _
    rw [tsum_fintype, Fin.sum_univ_two]
    by_cases h : m = 1
    · subst h; simp [lawRow, mult]
    · simp [lawRow, mult, h]
  | succ n =>
    change ∑' p : Fin 3, ((lawRow (n + 1) p : ℝ≥0) : ℝ≥0∞) * (mult (n + 1) p m : ℝ≥0∞) = _
    rw [tsum_fintype, Fin.sum_univ_three]
    by_cases h1 : m = n + 2
    · subst h1; simp [lawRow, mult]
    by_cases h2 : m = n
    · subst h2; simp [lawRow, mult]
    simp [lawRow, mult, Ne.symm h1, Ne.symm h2]
    omega

/-- **The mean matrix is symmetric.** -/
theorem transpose_meanMatrix :
    (killedWalk.meanMatrix walkLaw.rows).transpose = killedWalk.meanMatrix walkLaw.rows := by
  ext n m
  rw [NonnegKernel.transpose_apply, meanMatrix_walkLaw_apply, meanMatrix_walkLaw_apply]
  congr 1
  apply propext
  constructor <;> rintro (h | h) <;> omega

/-- The mean matrix acting on a vector at `R_0`: `(2/5)·h(1)`. -/
theorem meanMatrix_smul_zero (h : ℕ → ℝ≥0∞) :
    (killedWalk.meanMatrix walkLaw.rows • h) 0 = ((2 / 5 : ℝ≥0) : ℝ≥0∞) * h 1 := by
  rw [NonnegKernel.smul_apply, tsum_eq_single 1 fun m hm => by
    rw [meanMatrix_walkLaw_apply, if_neg (by omega), zero_mul]]
  rw [meanMatrix_walkLaw_apply, if_pos (by omega)]

/-- The mean matrix acting on a vector above `R_0`: `(2/5)·(h(n+2) + h(n))`. -/
theorem meanMatrix_smul_succ (h : ℕ → ℝ≥0∞) (n : ℕ) :
    (killedWalk.meanMatrix walkLaw.rows • h) (n + 1) =
      ((2 / 5 : ℝ≥0) : ℝ≥0∞) * (h (n + 2) + h n) := by
  rw [NonnegKernel.smul_apply, tsum_eq_sum (s := {n + 2, n}) fun m hm => by
    rw [meanMatrix_walkLaw_apply, if_neg (by simp at hm; omega), zero_mul]]
  rw [sum_pair (by omega), meanMatrix_walkLaw_apply, meanMatrix_walkLaw_apply,
    if_pos (by omega), if_pos (by omega), mul_add]

/-! ### The harmonic function -/

/-- The real harmonic function `2^n − 2^{−n}/4`. -/
def harmonicReal (n : ℕ) : ℝ := 2 ^ n - (2 ^ n)⁻¹ / 4

theorem harmonicReal_pos (n : ℕ) : 0 < harmonicReal n := by
  unfold harmonicReal
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h2 : (2 ^ n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  linarith

/-- **The harmonic function** `𝔥(n) = 2^n − 2^{−n}/4`. -/
def harmonicFn (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (harmonicReal n)

/-- **The harmonic function `𝔥(n) = 2^n − 2^{−n}/4` of the killed walk is `3/4` at `R_0`.** -/
theorem harmonicFn_zero : harmonicFn 0 = ENNReal.ofReal (3 / 4) := by
  unfold harmonicFn harmonicReal
  norm_num

/-- **The harmonic function `𝔥(n) = 2^n − 2^{−n}/4` of the killed walk is positive** at every rule
`R_n`. -/
theorem harmonicFn_pos (n : ℕ) : 0 < harmonicFn n :=
  ENNReal.ofReal_pos.2 (harmonicReal_pos n)

theorem coe_two_fifths : ((2 / 5 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 / 5) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1

/-- **`𝔥` is harmonic**: `(2/5)·𝔥(1) = 𝔥(0)` and `(2/5)·(𝔥(n+2) + 𝔥(n)) = 𝔥(n+1)`. -/
theorem isHarmonic_harmonicFn :
    (killedWalk.meanMatrix walkLaw.rows).IsHarmonic harmonicFn := by
  funext n
  cases n with
  | zero =>
    rw [meanMatrix_smul_zero, coe_two_fifths, harmonicFn, harmonicFn,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    unfold harmonicReal
    norm_num
  | succ n =>
    rw [meanMatrix_smul_succ, coe_two_fifths, harmonicFn, harmonicFn, harmonicFn,
      ← ENNReal.ofReal_add (harmonicReal_pos _).le (harmonicReal_pos _).le,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    unfold harmonicReal
    have hx : (0 : ℝ) < 2 ^ n := by positivity
    field_simp
    ring

/-- **`𝔥` is a finite invariant measure** (the mean matrix is symmetric). -/
theorem harmonicFn_mem_invariantMeasureCone :
    harmonicFn ∈ killedWalk.invariantMeasureCone walkLaw.rows := by
  refine ⟨?_, fun n => ENNReal.ofReal_ne_top⟩
  rw [transpose_meanMatrix]
  exact isHarmonic_harmonicFn

theorem harmonicFn_ne_zero : harmonicFn ≠ 0 := fun h =>
  (harmonicFn_pos 0).ne' (congrFun h 0)

/-! ### The expected size -/

/-- The real expected size `5 − (5/2)·2^{−n}`. -/
def sizeReal (n : ℕ) : ℝ := 5 - 5 / 2 * (2 ^ n)⁻¹

theorem sizeReal_nonneg (n : ℕ) : 0 ≤ sizeReal n := by
  unfold sizeReal
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h2 : (2 ^ n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  linarith

theorem sizeReal_le (n : ℕ) : sizeReal n ≤ 5 := by
  unfold sizeReal
  have : 0 ≤ (2 ^ n : ℝ)⁻¹ := by positivity
  linarith

/-- **The expected size** `y(n) = 5 − (5/2)·2^{−n}`. -/
def sizeFn (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (sizeReal n)

/-- `y` solves `y = 1 + M y`. -/
theorem sizeFn_eq : sizeFn = 1 + killedWalk.meanMatrix walkLaw.rows • sizeFn := by
  funext n
  rw [Pi.add_apply, Pi.one_apply]
  cases n with
  | zero =>
    rw [meanMatrix_smul_zero, coe_two_fifths, sizeFn, sizeFn,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) (sizeReal_nonneg _))]
    congr 1
    unfold sizeReal
    norm_num
  | succ n =>
    rw [meanMatrix_smul_succ, coe_two_fifths, sizeFn, sizeFn, sizeFn,
      ← ENNReal.ofReal_add (sizeReal_nonneg _) (sizeReal_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num)
        (mul_nonneg (by norm_num) (add_nonneg (sizeReal_nonneg _) (sizeReal_nonneg _)))]
    congr 1
    unfold sizeReal
    have hx : (0 : ℝ) < 2 ^ n := by positivity
    rw [pow_succ, pow_succ]
    field_simp
    ring

/-- The mean matrix's row sums are at most `4/5`. -/
theorem meanMatrix_smul_one_le :
    killedWalk.meanMatrix walkLaw.rows • (1 : ℕ → ℝ≥0∞) ≤
      ((4 / 5 : ℝ≥0) : ℝ≥0∞) • (1 : ℕ → ℝ≥0∞) := by
  intro n
  rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  cases n with
  | zero =>
    rw [meanMatrix_smul_zero, Pi.one_apply, mul_one]
    exact ENNReal.coe_le_coe.2 (by rw [← NNReal.coe_le_coe]; norm_num)
  | succ n =>
    rw [meanMatrix_smul_succ, Pi.one_apply, Pi.one_apply, ← ENNReal.coe_one,
      ← ENNReal.coe_add, ← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 (by rw [← NNReal.coe_le_coe]; norm_num)

/-- **The expected size is `y(n) = 5 − (5/2)·2^{−n}`**: `5/2` at `R_0`. -/
theorem expectedSize_walkLaw : killedWalk.expectedSize walkLaw.rows = sizeFn := by
  symm
  refine NonnegKernel.eq_potential_of_le_smul_of_lt_one (r := ((4 / 5 : ℝ≥0) : ℝ≥0∞))
    (ENNReal.coe_lt_one_iff.2 (by rw [← NNReal.coe_lt_coe]; norm_num)) meanMatrix_smul_one_le
    (fun _ => ENNReal.one_ne_top) sizeFn_eq (c := 5) ENNReal.ofNat_ne_top fun n => ?_
  rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sizeFn]
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using sizeReal_le n)

theorem expectedSize_walkLaw_values :
    killedWalk.expectedSize walkLaw.rows 0 = ENNReal.ofReal (5 / 2) ∧
      killedWalk.expectedSize walkLaw.rows 1 = ENNReal.ofReal (15 / 4) ∧
      killedWalk.expectedSize walkLaw.rows 2 = ENNReal.ofReal (35 / 8) := by
  simp only [expectedSize_walkLaw, sizeFn, sizeReal]
  norm_num

/-- The tree-law visitation from `R_0` is finite at every rule. -/
theorem treeLawVisitation_ne_top (n : ℕ) : killedWalk.treeLawVisitation walkLaw.rows 0 n ≠ ⊤ := by
  have h : killedWalk.expectedSize walkLaw.rows 0 ≠ ⊤ := by
    rw [expectedSize_walkLaw]; exact ENNReal.ofReal_ne_top
  rw [expectedSize, potential_eq_tsum_treeLawVisitation_mul] at h
  refine ne_top_of_le_ne_top h ?_
  simpa using ENNReal.le_tsum (f := fun n => killedWalk.treeLawVisitation walkLaw.rows 0 n * 1) n

/-! ### The flow with no root mass -/

/-- **The flow** `N := (v_{R_0} + 𝔥)·Q`. -/
def flow : ∀ n, killedWalk.Production n → ℝ≥0∞ :=
  fun n p => (killedWalk.treeLawVisitation walkLaw.rows 0 n + harmonicFn n) * walkLaw.rows n p

/-- **The flow conserves flow** with root mass `𝟙_{R_0}`. Here the flow is `flow` on the killed
walk. -/
theorem conservesFlow_flow : killedWalk.ConservesFlow flow (Pi.single 0 1) :=
  conservesFlow_treeLawVisitation_add_mul harmonicFn_mem_invariantMeasureCone

theorem lawRow_pos (n : ℕ) (p : Prod n) : 0 < lawRow n p := by
  cases n with
  | zero =>
    change Fin 2 at p
    fin_cases p <;> simp [lawRow]
  | succ n =>
    change Fin 3 at p
    fin_cases p <;> simp [lawRow]

/-- **The flow is strictly positive** on every production. Here the flow is `flow` on the killed
walk. -/
theorem flow_pos (n : ℕ) (p : killedWalk.Production n) : 0 < flow n p :=
  ENNReal.mul_pos ((harmonicFn_pos n).trans_le le_add_self).ne'
    (ENNReal.coe_pos.2 (lawRow_pos n p)).ne'

theorem ruleMass_flow (n : ℕ) :
    killedWalk.ruleMass flow n = killedWalk.treeLawVisitation walkLaw.rows 0 n + harmonicFn n :=
  ruleMass_expectedUses walkLaw _ n

/-- **The flow has infinite total.** Here the flow is `flow` on the killed walk. -/
theorem tsum_ruleMass_flow : ∑' n, killedWalk.ruleMass flow n = ⊤ := by
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)]
    _ ≤ ∑' n, killedWalk.ruleMass flow n := ENNReal.tsum_le_tsum fun n => by
        rw [ruleMass_flow]
        refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
        unfold harmonicReal
        have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        have h2 : (2 ^ n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith

/-- **The flow is anchored** at `𝟙_{R_0}`: every level is reached from `R_0` by steps up. Here the
flow is `flow` on the killed walk. -/
theorem isAnchored_flow : killedWalk.IsAnchored flow (Pi.single 0 1) := by
  have hreach : ∀ n, Relation.ReflTransGen (killedWalk.UsedRefs flow) 0 n := by
    intro n
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine ih.tail ?_
      cases n with
      | zero => exact ⟨(0 : Fin 2), (flow_pos 0 _).ne', by simp [killedWalk, mult]⟩
      | succ n => exact ⟨(0 : Fin 3), (flow_pos _ _).ne', by simp [killedWalk, mult]⟩
  exact fun n _ => ⟨0, by simp, hreach n⟩

/-- **The flow `flow` on the killed walk is no law's expected uses** under the tree law, from `R_0`.
-/
theorem not_forall_treeLawExpectedUses_eq_flow (Q' : killedWalk.ProperLaw) :
    ¬ ∀ n p, killedWalk.treeLawExpectedUses Q'.rows 0 n p = flow n p :=
  not_forall_treeLawExpectedUses_eq_treeLawVisitation_add_mul harmonicFn_mem_invariantMeasureCone
    harmonicFn_ne_zero KilledWalkWitness.treeLawVisitation_ne_top

end KilledWalkWitness

end CountableSkeleton

end PricedGrammars
