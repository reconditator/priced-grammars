/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# R-positivity is a class property

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`, entries in `[0, ∞]`), a
state `o` and a point `z ∈ [0, ∞]`, let `x = NonnegKernel.firstPassageVector K o z` (the
first-passage values `F_io(z)` into `o`, `1` at `o`) and `μ` the same vector of the transpose
kernel (the taboo masses of the paths from `o` to `i` that do not come back to `o`, `1` at `o`).
Marking each position of a first-return path at `o` gives the identity
`∑ i, μ i * x i + F_oo(z) = ∑ n, n f_n zⁿ + 1`, with `f_n` the first-return coefficients
(Vere-Jones's representation of the mean return time). At an R-recurrent state and
`z = 1 / ρ`, `ρ` the convergence norm, this reads `meanReturnTime K o = ∑ i, μ i x i`. Over an
irreducible R-recurrent kernel both vectors are unique up to a positive finite factor, so
finiteness of the pairing, hence R-positivity and R-nullity, does not depend on the state.

## Main results

* `NonnegKernel.transpose_taboo_pow_mul_apply` — the paths of the transpose avoiding `o` are the
  reversed taboo paths of `K`; no hypothesis.
* `NonnegKernel.tsum_firstPassageVector_mul_add` — the identity above, for every kernel, state and
  `z`.
* `NonnegKernel.meanReturnTime_eq_tsum` — at an R-recurrent state, the mean return time is the
  pairing of the two first-passage vectors at `1 / ρ`.
* `NonnegKernel.IsIrreducible.isRPositive_iff`, `NonnegKernel.IsIrreducible.isRNull_iff` — over
  an irreducible kernel, R-positivity and R-nullity are the same at every state.

## Modeling decisions

* The classes are `NonnegKernel.IsRPositive` and `NonnegKernel.IsRNull` (R-recurrent with
  finite, respectively infinite, `NonnegKernel.meanReturnTime`); no renewal theorem and no limit
  of `(K ^ n) o o ρ⁻ⁿ` is used.
* The left vector is the first-passage vector of `NonnegKernel.transpose K`, so its uniqueness
  and positivity are `NonnegKernel.IsIrreducible.eq_smul_firstPassageVector_transpose`,
  `NonnegKernel.IsIrreducible.firstPassageVector_transpose_ne_zero` and
  `NonnegKernel.IsIrreducible.firstPassageVector_transpose_ne_top`.

## Scope

* R-positivity is not characterised here by a limit of `(K ^ n) o o ρ⁻ⁿ` (that needs the renewal
  theorem and the period); only its independence of the state is proved.
* Solidarity is proved under irreducibility only.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.2.

## Tags

nonnegative kernel, R-positive, R-null, mean return time, first passage, solidarity
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries

namespace ENNReal

/-- **Summing a function of `n + m` over pairs** counts each `k` exactly `k + 1` times. -/
theorem tsum_tsum_add (h : ℕ → ℝ≥0∞) :
    ∑' n, ∑' m, h (n + m) = ∑' k : ℕ, ((k : ℝ≥0∞) + 1) * h k := by
  rw [← ENNReal.tsum_prod (f := fun n m => h (n + m)),
    ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  have : ∀ p : (Finset.antidiagonal k),
      h ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ) ⟨k, p⟩).1 +
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ) ⟨k, p⟩).2) = h k := by
    intro p
    congr 1
    exact Finset.mem_antidiagonal.1 p.2
  rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

end ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- The taboo kernel of the transpose, transposed back, intertwines `K` with the taboo kernel:
`K * (taboo Kᵀ {o})ᵀ = taboo K {o} * K` (both delete the middle visits to `o`). -/
theorem mul_transpose_taboo_transpose (K : NonnegKernel ι) (o : ι) :
    K * (taboo (transpose K) {o}).transpose = taboo K {o} * K := by
  ext a b
  rw [mul_apply, mul_apply]
  refine tsum_congr fun c => ?_
  rw [transpose_apply]
  by_cases hc : c = o
  · subst hc
    rw [taboo_apply_of_mem _ (Set.mem_singleton c), taboo_apply_of_mem _ (Set.mem_singleton c),
      mul_zero, zero_mul]
  · rw [taboo_apply_of_notMem _ (by simpa using hc), taboo_apply_of_notMem _ (by simpa using hc),
      transpose_apply]

/-- **The paths of the transpose avoiding `o` are the reversed taboo paths of `K`.** -/
theorem transpose_taboo_pow_mul_apply (K : NonnegKernel ι) (o i : ι) (n : ℕ) :
    (taboo (transpose K) {o} ^ n * transpose K) i o = (taboo K {o} ^ n * K) o i := by
  have h : SemiconjBy K (taboo (transpose K) {o}).transpose (taboo K {o}) :=
    mul_transpose_taboo_transpose K o
  have h2 : (taboo (transpose K) {o} ^ n * transpose K).transpose = taboo K {o} ^ n * K := by
    rw [transpose_mul, transpose_transpose, transpose_pow, (h.pow_right n).eq]
  rw [← h2, transpose_apply]

theorem taboo_pow_mul_apply_of_ne (K : NonnegKernel ι) {o i : ι} (h : i ≠ o) (n : ℕ) :
    (taboo K {o} ^ n * K) o i = (taboo K {o} ^ (n + 1)) o i := by
  rw [pow_succ, mul_apply, mul_apply]
  exact tsum_congr fun c => by rw [taboo_apply_of_notMem K (by simpa using h)]

/-- The left first-passage vector away from `o`: the taboo masses of the paths from `o`. -/
theorem firstPassageVector_transpose_of_ne (K : NonnegKernel ι) {o i : ι} (h : i ≠ o)
    (z : ℝ≥0∞) :
    (transpose K).firstPassageVector o z i = ∑' n, z ^ (n + 1) * (taboo K {o} ^ (n + 1)) o i := by
  rw [firstPassageVector_of_ne _ h, evalENNReal_firstPassageSeries_eq]
  exact tsum_congr fun n => by
    rw [transpose_taboo_pow_mul_apply, taboo_pow_mul_apply_of_ne K h]

/-- **Vere-Jones's identity**: `∑ i, μ i x i + F_oo(z) = ∑ n, n f_n zⁿ + 1`, for every kernel, state
and point. Here `x` is the first-passage vector of `K` into `o` at `z`, `μ` that of the transpose
kernel, `F_oo` the first-return series and `f_n` its coefficients. -/
theorem tsum_firstPassageVector_mul_add (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) :
    ∑' i, (transpose K).firstPassageVector o z i * K.firstPassageVector o z i +
        evalENNReal (firstReturnSeries K o) z =
      ∑' n : ℕ, (n : ℝ≥0∞) * coeff n (firstReturnSeries K o) * z ^ n + 1 := by
  classical
  set T := taboo K {o}
  set f : ℕ → ℝ≥0∞ := fun n => coeff n (firstReturnSeries K o) with hf
  -- the left vector, extended by `0` at `o`
  set g : ι → ℝ≥0∞ := fun i => ∑' n, z ^ (n + 1) * (T ^ (n + 1)) o i
  set x' : ι → ℝ≥0∞ := fun i => ∑' m, z ^ (m + 1) * (T ^ m * K) i o
  have hgo : g o = 0 := ENNReal.tsum_eq_zero.2 fun n => by
    rw [taboo_pow_apply_self_eq_zero K o o n.succ_ne_zero, mul_zero]
  have hsplit : ∑' i, (transpose K).firstPassageVector o z i * K.firstPassageVector o z i =
      1 + ∑' i, g i * x' i := by
    rw [ENNReal.tsum_eq_add_tsum_ite o, firstPassageVector_self, firstPassageVector_self, one_mul]
    congr 1
    refine tsum_congr fun i => ?_
    by_cases hi : i = o
    · rw [if_pos hi, hi, hgo, zero_mul]
    · rw [if_neg hi, firstPassageVector_transpose_of_ne K hi, firstPassageVector_of_ne K hi,
        evalENNReal_firstPassageSeries_eq]
  have hpair : ∑' i, g i * x' i = ∑' k : ℕ, ((k : ℝ≥0∞) + 1) * (z ^ (k + 2) * f (k + 2)) := by
    have : ∀ n m, ∑' i, z ^ (n + 1) * (T ^ (n + 1)) o i * (z ^ (m + 1) * (T ^ m * K) i o) =
        z ^ (n + m + 2) * f (n + m + 2) := fun n m => by
      have hf2 : f (n + m + 2) = (T ^ (n + m + 1) * K) o o := by
        rw [hf]; exact coeff_succ_firstPassageSeries K o o (n + m + 1)
      rw [hf2, show n + m + 1 = (n + 1) + m by omega, pow_add T (n + 1) m,
        mul_assoc (T ^ (n + 1)), mul_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [show z ^ (n + m + 2) = z ^ (n + 1) * z ^ (m + 1) by rw [← pow_add]; ring_nf]
      ring
    simp only [g, x', ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_comm (α := ι)]
    simp_rw [this]
    rw [ENNReal.tsum_comm]
    exact ENNReal.tsum_tsum_add (fun k => z ^ (k + 2) * f (k + 2))
  have hF : evalENNReal (firstReturnSeries K o) z =
      f 1 * z + ∑' k, z ^ (k + 2) * f (k + 2) := by
    rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
    simp only [hf, firstReturnSeries, coeff_zero_firstPassageSeries, zero_mul, zero_add, pow_one]
    congr 1
    exact tsum_congr fun k => mul_comm _ _
  have hM : ∑' n : ℕ, (n : ℝ≥0∞) * f n * z ^ n =
      f 1 * z + ∑' k : ℕ, ((k : ℝ≥0∞) + 2) * (z ^ (k + 2) * f (k + 2)) := by
    rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, pow_one]
    congr 1
    refine tsum_congr fun k => ?_
    push_cast
    ring
  rw [hsplit, hpair, hF, hM]
  have hsum : ∑' k : ℕ, ((k : ℝ≥0∞) + 2) * (z ^ (k + 2) * f (k + 2)) =
      ∑' k : ℕ, ((k : ℝ≥0∞) + 1) * (z ^ (k + 2) * f (k + 2)) + ∑' k, z ^ (k + 2) * f (k + 2) := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun k => by ring
  rw [hsum]
  ring

/-- An R-recurrent state has a finite convergence norm. -/
theorem convergenceNorm_ne_top_of_isRRecurrent {K : NonnegKernel ι} {o : ι}
    (h : IsRRecurrent K o) : convergenceNorm K o ≠ ⊤ := by
  intro htop
  have h1 := (isRRecurrent_iff K o).1 h
  rw [htop, ENNReal.inv_top, evalENNReal_zero_right, firstReturnSeries,
    coeff_zero_firstPassageSeries] at h1
  exact zero_ne_one h1

/-- **At an R-recurrent state the mean return time is the pairing of the two first-passage
vectors** at `1 / ρ`. -/
theorem meanReturnTime_eq_tsum {K : NonnegKernel ι} {o : ι} (h : IsRRecurrent K o) :
    meanReturnTime K o = ∑' i, (transpose K).firstPassageVector o (convergenceNorm K o)⁻¹ i *
      K.firstPassageVector o (convergenceNorm K o)⁻¹ i := by
  have hid := tsum_firstPassageVector_mul_add K o (convergenceNorm K o)⁻¹
  rw [(isRRecurrent_iff K o).1 h] at hid
  exact ((ENNReal.add_left_inj ENNReal.one_ne_top).1 hid).symm

namespace IsIrreducible

variable {K : NonnegKernel ι}

/-- Over an irreducible kernel, R-recurrent at `o`, finiteness of the mean return time at `o`
implies it at every state. -/
theorem meanReturnTime_ne_top_of_ne_top (hK : K.IsIrreducible) {o j : ι} (ho : IsRRecurrent K o)
    (h : meanReturnTime K o ≠ ⊤) : meanReturnTime K j ≠ ⊤ := by
  have hj : IsRRecurrent K j := (hK.isRRecurrent_iff o j).1 ho
  have hρ : convergenceNorm K o ≠ ⊤ := convergenceNorm_ne_top_of_isRRecurrent ho
  have hρj : convergenceNorm K j ≠ ⊤ := convergenceNorm_ne_top_of_isRRecurrent hj
  have heq : convergenceNorm K j = convergenceNorm K o := hK.convergenceNorm_eq j o
  have hxle := hK.smul_firstPassageVector_le hρj
  have hμle := hK.transpose_smul_firstPassageVector_le hρj
  have hxtop := hK.firstPassageVector_ne_top j
  have hμtop := hK.firstPassageVector_transpose_ne_top j
  have hmj := meanReturnTime_eq_tsum hj
  rw [heq] at hxle hμle hxtop hμtop hmj
  set x := K.firstPassageVector j (convergenceNorm K o)⁻¹
  set μ := K.transpose.firstPassageVector j (convergenceNorm K o)⁻¹
  have hx : x = x o • K.firstPassageVector o (convergenceNorm K o)⁻¹ :=
    hK.eq_smul_firstPassageVector hρ ho hxtop hxle
  have hμ : μ = μ o • K.transpose.firstPassageVector o (convergenceNorm K o)⁻¹ := by
    have := hK.transpose.eq_smul_firstPassageVector (o := o)
      (by rwa [convergenceNorm_transpose]) ((isRRecurrent_transpose_iff K o).2 ho)
      (y := μ) hμtop (by rwa [convergenceNorm_transpose])
    rwa [convergenceNorm_transpose] at this
  rw [hmj]
  change ∑' i, μ i * x i ≠ ⊤
  rw [hx, hμ]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hc : (μ o * x o) ≠ ⊤ := ENNReal.mul_ne_top (hμtop o) (hxtop o)
  calc ∑' i, μ o * K.transpose.firstPassageVector o (convergenceNorm K o)⁻¹ i *
        (x o * K.firstPassageVector o (convergenceNorm K o)⁻¹ i)
      = μ o * x o * ∑' i, K.transpose.firstPassageVector o (convergenceNorm K o)⁻¹ i *
          K.firstPassageVector o (convergenceNorm K o)⁻¹ i := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => by ring
    _ ≠ ⊤ := ENNReal.mul_ne_top hc (by rwa [← meanReturnTime_eq_tsum ho])

/-- **R-positivity is the same at every state of an irreducible kernel.** -/
theorem isRPositive_iff (hK : K.IsIrreducible) (i j : ι) : IsRPositive K i ↔ IsRPositive K j :=
  ⟨fun h => ⟨(hK.isRRecurrent_iff i j).1 h.1, hK.meanReturnTime_ne_top_of_ne_top h.1 h.2⟩,
    fun h => ⟨(hK.isRRecurrent_iff j i).1 h.1, hK.meanReturnTime_ne_top_of_ne_top h.1 h.2⟩⟩

/-- **R-nullity is the same at every state of an irreducible kernel.** -/
theorem isRNull_iff (hK : K.IsIrreducible) (i j : ι) : IsRNull K i ↔ IsRNull K j := by
  have key : ∀ i j, IsRNull K i → IsRNull K j := fun i j h => by
    have hj := (hK.isRRecurrent_iff i j).1 h.1
    refine ⟨hj, ?_⟩
    by_contra hne
    exact hK.meanReturnTime_ne_top_of_ne_top hj hne h.2
  exact ⟨key i j, key j i⟩

end IsIrreducible

end NonnegKernel
