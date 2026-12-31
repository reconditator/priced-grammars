/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Subinvariant

/-!
# The transpose of a nonnegative kernel and the left subinvariant forms

The transpose `NonnegKernel.transpose K` of a nonnegative kernel `K` on an arbitrary type `ι` has
entries `K j i`. Composition reverses (`(K * L)ᵀ = Lᵀ * Kᵀ`), powers commute with it, and it keeps
irreducibility, the convergence norm, the transition series at a state, R-transience and
R-recurrence. A function `μ : ι → [0, ∞]` read as a measure acts on the left of `K` as
`transpose K • μ`, that is `(μ K) j = ∑' i, μ i * K i j`; the subinvariant-vector theorems for `Kᵀ`
are the left (measure) forms for `K`: for irreducible `K` with `ρ = convergenceNorm K o < ∞` a
positive finite measure with `μ K ≤ ρ μ` (invariant exactly at R-recurrence), one for every `r > ρ`,
none below `ρ`, and uniqueness at R-recurrence.

## Main definitions

* `NonnegKernel.transpose K` — the kernel `fun i j => K j i`.

## Main results

* `NonnegKernel.transpose_mul`, `NonnegKernel.transpose_one`, `NonnegKernel.transpose_pow`,
  `NonnegKernel.transpose_transpose` — the algebra; `NonnegKernel.IsIrreducible.transpose`.
* `NonnegKernel.convergenceNorm_transpose`, `NonnegKernel.transitionSeries_transpose_self`,
  `NonnegKernel.isRTransient_transpose_iff`, `NonnegKernel.isRRecurrent_transpose_iff` — the
  invariants at a state, with no hypothesis.
* Left forms, for irreducible `K` (`ρ < ∞` where stated):
  `NonnegKernel.IsIrreducible.transpose_smul_firstPassageVector_le`,
  `NonnegKernel.IsIrreducible.transpose_smul_firstPassageVector_eq_iff` (equality iff R-recurrent),
  `NonnegKernel.IsIrreducible.firstPassageVector_transpose_ne_zero`,
  `NonnegKernel.IsIrreducible.firstPassageVector_transpose_ne_top`,
  `NonnegKernel.IsIrreducible.exists_transpose_smul_le_of_lt` (`ρ < r < ∞`),
  `NonnegKernel.IsIrreducible.isLeast_convergenceNorm_transpose` (variational form),
  `NonnegKernel.IsIrreducible.exists_transpose_smul_le_self_iff` (`↔ ρ ≤ 1`),
  `NonnegKernel.IsIrreducible.eq_smul_firstPassageVector_transpose` (uniqueness at R-recurrence).

## Modeling decisions

* No separate left action is defined: the measure form of `μ K ≤ r μ` is `transpose K • μ ≤ r • μ`.
* The canonical left vector is the first-passage vector of the transpose,
  `firstPassageVector (transpose K) o R`: at `i ≠ o` it is the value at `R` of the series of the
  masses of the paths of `K` from `o` to `i` that do not return to `o`.

## Scope

* Only the statements obtained by transposition are given; no statement couples a left and a right
  vector (no `R`-positivity criterion through their pairing).

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.2–6.4.

## Tags

nonnegative kernel, transpose, subinvariant measure, convergence norm, R-recurrence

-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- The **transpose** of a kernel: the entries `K j i`. -/
def transpose (K : NonnegKernel ι) : NonnegKernel ι := fun i j => K j i

theorem transpose_apply (K : NonnegKernel ι) (i j : ι) : transpose K i j = K j i := rfl

/-- Transposing twice gives back the kernel. -/
@[simp]
theorem transpose_transpose (K : NonnegKernel ι) : transpose (transpose K) = K := rfl

/-- The transpose of a composition is the composition of the transposes in the reverse order. -/
theorem transpose_mul (K L : NonnegKernel ι) : transpose (K * L) = transpose L * transpose K := by
  ext i k
  simp only [transpose_apply, mul_apply]
  exact tsum_congr fun j => mul_comm _ _

/-- The transpose of the identity kernel is the identity kernel. -/
theorem transpose_one : transpose (1 : NonnegKernel ι) = 1 := by
  classical
  ext i j
  rw [transpose_apply, one_apply, one_apply]
  simp only [eq_comm]

/-- The transpose of the `n`-th power is the `n`-th power of the transpose. -/
theorem transpose_pow (K : NonnegKernel ι) (n : ℕ) : transpose (K ^ n) = transpose K ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, transpose_one]
  | succ n ih => rw [pow_succ, transpose_mul, ih, pow_succ']

theorem pow_transpose_apply (K : NonnegKernel ι) (n : ℕ) (i j : ι) :
    (transpose K ^ n) i j = (K ^ n) j i := by
  rw [← transpose_pow, transpose_apply]

/-- The transpose has the same convergence norm at every state. -/
theorem convergenceNorm_transpose (K : NonnegKernel ι) (o : ι) :
    convergenceNorm (transpose K) o = convergenceNorm K o := by
  simp only [convergenceNorm, pow_transpose_apply]

/-- The transpose has the same transition series from a state to itself. -/
theorem transitionSeries_transpose_self (K : NonnegKernel ι) (o : ι) :
    transitionSeries (transpose K) o o = transitionSeries K o o := by
  ext n
  rw [coeff_transitionSeries, coeff_transitionSeries, pow_transpose_apply]

/-- The transpose is R-transient at a state exactly when the kernel is. -/
theorem isRTransient_transpose_iff (K : NonnegKernel ι) (o : ι) :
    IsRTransient (transpose K) o ↔ IsRTransient K o := by
  rw [IsRTransient, IsRTransient, transitionSeries_transpose_self]

/-- The transpose is R-recurrent at a state exactly when the kernel is. -/
theorem isRRecurrent_transpose_iff (K : NonnegKernel ι) (o : ι) :
    IsRRecurrent (transpose K) o ↔ IsRRecurrent K o :=
  not_congr (isRTransient_transpose_iff K o)

/-- The transpose of an irreducible kernel is irreducible. -/
theorem IsIrreducible.transpose {K : NonnegKernel ι} (hK : K.IsIrreducible) :
    (NonnegKernel.transpose K).IsIrreducible := fun i j => (hK j i).swap

/-! ## Left forms -/

/-- For irreducible `K`, the first-passage vector of the transpose at `R` is finite, `R` the inverse
of the convergence norm of `K` at `o`. -/
theorem IsIrreducible.firstPassageVector_transpose_ne_top {K : NonnegKernel ι}
    (hK : K.IsIrreducible) (o i : ι) :
    firstPassageVector (NonnegKernel.transpose K) o (convergenceNorm K o)⁻¹ i ≠ ⊤ := by
  have := hK.transpose.firstPassageVector_ne_top o i
  rwa [convergenceNorm_transpose] at this

/-- For irreducible `K` whose convergence norm `ρ` at `o` is finite, the first-passage vector of the
transpose at `ρ⁻¹` vanishes nowhere. -/
theorem IsIrreducible.firstPassageVector_transpose_ne_zero {K : NonnegKernel ι}
    (hK : K.IsIrreducible) {o : ι} (hρ : convergenceNorm K o ≠ ⊤) (i : ι) :
    firstPassageVector (NonnegKernel.transpose K) o (convergenceNorm K o)⁻¹ i ≠ 0 := by
  have := hK.transpose.firstPassageVector_ne_zero (o := o)
    (by rwa [convergenceNorm_transpose]) i
  rwa [convergenceNorm_transpose] at this

/-- **The canonical subinvariant measure**: for irreducible `K` with `ρ < ∞`, the first-passage
vector `μ` of the transpose at `ρ⁻¹` satisfies `μ K ≤ ρ μ`, `ρ` the convergence norm at `o`. -/
theorem IsIrreducible.transpose_smul_firstPassageVector_le {K : NonnegKernel ι}
    (hK : K.IsIrreducible) {o : ι} (hρ : convergenceNorm K o ≠ ⊤) :
    NonnegKernel.transpose K • firstPassageVector (NonnegKernel.transpose K) o
        (convergenceNorm K o)⁻¹ ≤
      convergenceNorm K o •
        firstPassageVector (NonnegKernel.transpose K) o (convergenceNorm K o)⁻¹ := by
  have := hK.transpose.smul_firstPassageVector_le (o := o) (by rwa [convergenceNorm_transpose])
  rwa [convergenceNorm_transpose] at this

/-- The canonical subinvariant measure is invariant exactly at R-recurrence. Here `K` is irreducible
and its convergence norm at `o` is finite. -/
theorem IsIrreducible.transpose_smul_firstPassageVector_eq_iff {K : NonnegKernel ι}
    (hK : K.IsIrreducible) {o : ι} (hρ : convergenceNorm K o ≠ ⊤) :
    NonnegKernel.transpose K • firstPassageVector (NonnegKernel.transpose K) o
        (convergenceNorm K o)⁻¹ =
      convergenceNorm K o •
        firstPassageVector (NonnegKernel.transpose K) o (convergenceNorm K o)⁻¹ ↔
      IsRRecurrent K o := by
  have := hK.transpose.smul_firstPassageVector_eq_iff (o := o) (by rwa [convergenceNorm_transpose])
  rwa [convergenceNorm_transpose, isRRecurrent_transpose_iff] at this

/-- For irreducible `K` with convergence norm `ρ` at `o` and `ρ < r < ∞`, there is a positive finite
measure with `μ K ≤ r μ`. -/
theorem IsIrreducible.exists_transpose_smul_le_of_lt {K : NonnegKernel ι} (hK : K.IsIrreducible)
    {o : ι} {r : ℝ≥0∞} (hr : convergenceNorm K o < r) (hrtop : r ≠ ⊤) :
    ∃ μ : ι → ℝ≥0∞, (∀ i, μ i ≠ 0) ∧ (∀ i, μ i ≠ ⊤) ∧ NonnegKernel.transpose K • μ ≤ r • μ :=
  hK.transpose.exists_smul_le_of_lt (o := o) (by rwa [convergenceNorm_transpose]) hrtop

/-- **The variational form, left**: for irreducible `K`, the convergence norm is the least `r`
admitting a positive finite measure with `μ K ≤ r μ`. -/
theorem IsIrreducible.isLeast_convergenceNorm_transpose {K : NonnegKernel ι}
    (hK : K.IsIrreducible) (o : ι) :
    IsLeast {r | ∃ μ : ι → ℝ≥0∞, (∀ i, μ i ≠ 0) ∧ (∀ i, μ i ≠ ⊤) ∧
      NonnegKernel.transpose K • μ ≤ r • μ} (convergenceNorm K o) := by
  have := hK.transpose.isLeast_convergenceNorm o
  rwa [convergenceNorm_transpose] at this

/-- For irreducible `K`, a positive finite measure with `μ K ≤ μ` exists iff the convergence norm
`ρ` at `o` is at most `1`. -/
theorem IsIrreducible.exists_transpose_smul_le_self_iff {K : NonnegKernel ι}
    (hK : K.IsIrreducible) (o : ι) :
    (∃ μ : ι → ℝ≥0∞, (∀ i, μ i ≠ 0) ∧ (∀ i, μ i ≠ ⊤) ∧ NonnegKernel.transpose K • μ ≤ μ) ↔
      convergenceNorm K o ≤ 1 := by
  have := hK.transpose.exists_smul_le_self_iff o
  rwa [convergenceNorm_transpose] at this

/-- **Uniqueness at R-recurrence, left**: for irreducible R-recurrent `K` with `ρ < ∞`, a finite
measure with `μ K ≤ ρ μ` is `μ o` times the first-passage vector of the transpose at `ρ⁻¹`, `ρ` the
convergence norm at `o`. -/
theorem IsIrreducible.eq_smul_firstPassageVector_transpose {K : NonnegKernel ι}
    (hK : K.IsIrreducible) {o : ι} (hρ : convergenceNorm K o ≠ ⊤) (hrec : IsRRecurrent K o)
    {μ : ι → ℝ≥0∞} (hμ : ∀ i, μ i ≠ ⊤)
    (h : NonnegKernel.transpose K • μ ≤ convergenceNorm K o • μ) :
    μ = μ o • firstPassageVector (NonnegKernel.transpose K) o (convergenceNorm K o)⁻¹ := by
  have := hK.transpose.eq_smul_firstPassageVector (o := o) (by rwa [convergenceNorm_transpose])
    ((isRRecurrent_transpose_iff K o).2 hrec) hμ (by rwa [convergenceNorm_transpose])
  rwa [convergenceNorm_transpose] at this

end NonnegKernel
