/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Basic
import Mathlib.Algebra.Order.Ring.Star

/-!
# The affine subcriticality certificate for a nonnegative matrix

Let `M` be an entrywise-nonnegative square matrix and let `W, d ≥ 0` be vectors
with

* `W = d + M·W` (the affine identity),
* every coordinate of `d` either `0` or `≥ 1` (the *gap*),
* rows of `M` and coordinates of `W` vanishing wherever `d` does.

Then the Neumann series converges with `Σ_k M^k·d = W`
(`Matrix.hasSum_pow_mulVec_of_affine`, which needs only the vanishing of `W`) and, on a nonempty
index type, `ρ(M) < 1` (`Matrix.spectralRadius_lt_one_of_affine_gap`, which needs the vanishing
of the rows of `M`).

**Subinvariant (`≤`) form.** Everything except the exact Neumann sum survives
when the affine identity is weakened to the *subinvariance* `d + M·W ≤ W` (the
`…_of_affine_le` family): the partial sums are still bounded by `W`, the series
still converges, the entries are still summable, and `ρ(M) < 1` still holds.
Each `…_of_affine` statement that has an `…_of_affine_le` companion is its specialisation.
In the `≤` form the Neumann solve is dominated by the subinvariant vector
(`Matrix.neumannSolve_le_of_affine_le`).

**Rate.** The certificate pins not only subcriticality but an explicit
contraction ratio: where `d` does not vanish the subinvariance reads
`M·W ≤ W − 1`, and a ceiling `W ≤ W_max` turns that into the pointwise
contraction `M·W ≤ (1 − 1/W_max)·W`; where `d` vanishes the row of `M` vanishes
and the same inequality holds trivially. Iterating gives geometric decay of the
powers in the `W`-weighted sup norm with that ratio. The decay is stated on
`M^k` rather than on a spectral-radius object: no eigenvector, no
Perron–Frobenius theory and no Gelfand limit is taken in that half of the file.

## Main results

* `Matrix.hasSum_pow_mulVec_of_affine` — for `M, d, W ≥ 0` with the gap, `W` vanishing where
  `d` does, and `W = d + M·W`: `Σ_k M^k·d = W`.
* `Matrix.spectralRadius_lt_one_of_affine_gap`,
  `Matrix.spectralRadius_lt_one_of_affine_le` — on a nonempty index type, for `M, d, W ≥ 0`
  with the gap and the rows of `M` vanishing where `d` does: `ρ(M) < 1`, in the identity and
  subinvariant forms. The `d = 1` reading with no gap hypothesis is
  `Matrix.spectralRadius_lt_one_of_affine`.
* `Matrix.neumannSolve_le_of_affine_le` — for `M, d, W ≥ 0` with `d + M·W ≤ W`, the Neumann sum
  `Σ_k (M^k·d)(i)` is at most `W i` (no gap hypothesis).
* `Matrix.summable_pow_apply_of_affine`, `Matrix.summable_pow_apply_of_affine_le` — for
  `M, d, W ≥ 0` under the certificate, with the gap and the rows of `M` vanishing where `d` does:
  entrywise summability of the matrix powers, the hypothesis of the Neumann solver of
  `PricedGrammars.Classical.NonnegMatrix.Basic`.
* `Matrix.mulVec_le_ratio_mul_of_affine_le` — for `W ≥ 0` with `d + M·W ≤ W`, the gap, the rows of
  `M` vanishing where `d` does and a ceiling `W ≤ W_max` with `1 ≤ W_max`: `M·W ≤ (1 − 1/W_max)·W`.
* `Matrix.abs_pow_mulVec_le_pow_mul`, `Matrix.tsum_pow_mulVec_le_of_ratio` — for `M ≥ 0` and a
  contraction `M·W ≤ θ·W` with `0 ≤ θ`: `|M^k·y| ≤ θ^k·W` whenever `|y| ≤ W`, and, when also
  `θ < 1` and `W ≥ 0`, `Σ_k M^k·W ≤ (1 − θ)⁻¹·W`.
* `Matrix.neumannSolve_eq_add_mulVec_of_mul_self_eq_zero` — when `M * M = 0` (no sign or
  summability hypothesis) the solve has two terms, `d + M·d`.

## Modeling decisions

* `M` is a real square matrix over a finite index type and acts on column vectors (`*ᵥ`); `d`
  and `W` are real vectors. `ρ(M)` is the complex spectral radius of the entrywise
  complexification, `spectralRadius ℂ (M.map Complex.ofReal)`, valued in `ℝ≥0∞`.
* Hypotheses are pointwise (`∀ i j, 0 ≤ M i j`, `∀ i, (d + M *ᵥ W) i ≤ W i`), as in
  `PricedGrammars.Classical.NonnegMatrix.Basic`: that is the form in which a matrix built
  from nonnegative data carries the facts, and the order instance on `Matrix` is scoped.
* With the vanishing conditions, the gap hypothesis `∀ i, d i = 0 ∨ 1 ≤ d i` makes `d` a ceiling
  shape for `W` (`W ≤ (Σ_j W j)·d`) and bounds the entries of `M` by a multiple of `d`; it is the
  only normalisation of `d` used, and it is weaker than `d = 1`, the shape of
  `Matrix.spectralRadius_lt_one_of_affine`.
* The Neumann sum is written either as `∑' k, ((M ^ k) *ᵥ d) i` or through `Matrix.neumannSolve`;
  the two agree by definition.
* The contraction results take the ratio `θ` and the ceiling `W_max` as explicit parameters
  rather than computing a best constant.

## Scope

* The spectral-radius bounds need `[Nonempty n]`, the gap and the vanishing of the rows of `M`
  where `d` vanishes; whether the gap or the row-vanishing condition can be dropped is not
  addressed here (only `d = 1` is treated, in another module).
* The exact sum `Σ_k M^k·d = W` is stated only under the identity `W = d + M·W`; under
  subinvariance only the upper bound `≤ W` is given.
* The certificate is sufficient for `ρ(M) < 1`; no converse (existence of such a `W` when
  `ρ(M) < 1`) is stated here.
* The decay bounds are upper bounds in the `W`-weighted sup norm; no lower bound on the decay
  and no identification of `θ` with `ρ(M)` is made.

## References

R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP 2013, §8.1, §8.3.

## Tags

nonnegative matrix, Neumann series, spectral radius, subcriticality,
Collatz–Wielandt
-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {M : Matrix n n ℝ} {d W : n → ℝ}

/-! ## Partial sums, convergence and the exact Neumann sum -/

/-- One-step recursion for the Neumann partial sums:
`Σ_{k<K+1} M^k·d = d + M·(Σ_{k<K} M^k·d)`. -/
theorem sum_range_pow_mulVec_succ (M : Matrix n n ℝ) (d : n → ℝ) (K : ℕ) (i : n) :
    ∑ k ∈ Finset.range (K + 1), ((M ^ k) *ᵥ d) i
      = d i + ∑ j, M i j * ∑ k ∈ Finset.range K, ((M ^ k) *ᵥ d) j := by
  have hshift : ∀ k : ℕ, ((M ^ (k + 1)) *ᵥ d) i
      = ∑ j, M i j * ((M ^ k) *ᵥ d) j := fun k => Matrix.pow_succ_mulVec_apply_eq_sum M d k i
  have hswap : ∑ k ∈ Finset.range K, ((M ^ (k + 1)) *ᵥ d) i
      = ∑ j, M i j * ∑ k ∈ Finset.range K, ((M ^ k) *ᵥ d) j := by
    simp only [hshift]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_range_succ', hswap, pow_zero, Matrix.one_mulVec, add_comm]

/-- **Partial sums under subinvariance.** For `M, W ≥ 0`, with the affine identity weakened to
`d + M·W ≤ W`, the Neumann partial sums are still bounded by `W` — by induction on the truncation
index rather than by the exact remainder. -/
theorem sum_range_pow_mulVec_le_of_affine_le (hM : ∀ i j, 0 ≤ M i j)
    (hW : ∀ i, 0 ≤ W i) (hMW : ∀ i, (d + M *ᵥ W) i ≤ W i) (K : ℕ) (i : n) :
    ∑ k ∈ Finset.range K, ((M ^ k) *ᵥ d) i ≤ W i := by
  induction K generalizing i with
  | zero => simpa using hW i
  | succ K ih =>
      have hstep := sum_range_pow_mulVec_succ M d K i
      have hmono : ∑ j, M i j * ∑ k ∈ Finset.range K, ((M ^ k) *ᵥ d) j
          ≤ ∑ j, M i j * W j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM i j)
      have hfin : d i + ∑ j, M i j * W j ≤ W i := by
        simpa [Matrix.mulVec_apply_eq_sum] using hMW i
      linarith

/-- Partial Neumann sums are bounded by `W`, for `M, W ≥ 0`, from the affine identity `W = d + M·W`
(the specialisation of `Matrix.sum_range_pow_mulVec_le_of_affine_le`). -/
theorem sum_range_pow_mulVec_le_of_affine (hM : ∀ i j, 0 ≤ M i j)
    (hW : ∀ i, 0 ≤ W i) (hMW : W = d + M *ᵥ W) (K : ℕ) (i : n) :
    ∑ k ∈ Finset.range K, ((M ^ k) *ᵥ d) i ≤ W i :=
  sum_range_pow_mulVec_le_of_affine_le hM hW
    (fun i => le_of_eq (congrFun hMW i).symm) K i

/-- The Neumann series `Σ_k (M^k·d)(i)` converges under subinvariance. Here `M, d, W ≥ 0` and
`d + M·W ≤ W`. -/
theorem summable_pow_mulVec_of_affine_le (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hW : ∀ i, 0 ≤ W i)
    (hMW : ∀ i, (d + M *ᵥ W) i ≤ W i) (i : n) :
    Summable fun k => ((M ^ k) *ᵥ d) i :=
  summable_of_sum_range_le
    (fun k => mulVec_nonneg (Matrix.pow_apply_nonneg hM k) hd i)
    (fun K => sum_range_pow_mulVec_le_of_affine_le hM hW hMW K i)

/-- The Neumann series `Σ_k (M^k·d)(i)` converges. Here `M, d, W ≥ 0` and `W = d + M·W`. -/
theorem summable_pow_mulVec_of_affine (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hW : ∀ i, 0 ≤ W i) (hMW : W = d + M *ᵥ W) (i : n) :
    Summable fun k => ((M ^ k) *ᵥ d) i :=
  summable_pow_mulVec_of_affine_le hM hd hW
    (fun i => le_of_eq (congrFun hMW i).symm) i

/-- **The Neumann solve is dominated by the subinvariant vector**: `Σ_k (M^k·d)(i) ≤ W i` for
`M, d, W ≥ 0` with `d + M·W ≤ W`. At a supersolution this is the comparison of the canonical
solution with the supersolution. -/
theorem neumannSolve_le_of_affine_le (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hW : ∀ i, 0 ≤ W i)
    (hMW : ∀ i, (d + M *ᵥ W) i ≤ W i) (i : n) :
    ∑' k, ((M ^ k) *ᵥ d) i ≤ W i :=
  Real.tsum_le_of_sum_range_le
    (fun k => mulVec_nonneg (Matrix.pow_apply_nonneg hM k) hd i)
    (fun K => sum_range_pow_mulVec_le_of_affine_le hM hW hMW K i)

/-- The Neumann terms vanish under subinvariance: `(M^k·d)(i) → 0`. Here `M, d, W ≥ 0` and
`d + M·W ≤ W`. -/
theorem tendsto_pow_mulVec_of_affine_le (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hW : ∀ i, 0 ≤ W i)
    (hMW : ∀ i, (d + M *ᵥ W) i ≤ W i) (i : n) :
    Tendsto (fun k => ((M ^ k) *ᵥ d) i) atTop (𝓝 0) :=
  (summable_pow_mulVec_of_affine_le hM hd hW hMW i).tendsto_atTop_zero

/-- The Neumann terms vanish: `(M^k·d)(i) → 0`. -/
theorem tendsto_pow_mulVec_of_affine (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hW : ∀ i, 0 ≤ W i) (hMW : W = d + M *ᵥ W) (i : n) :
    Tendsto (fun k => ((M ^ k) *ᵥ d) i) atTop (𝓝 0) :=
  tendsto_pow_mulVec_of_affine_le hM hd hW
    (fun i => le_of_eq (congrFun hMW i).symm) i

/-- The Neumann remainder vanishes: `(M^k·W)(i) → 0`, via `W ≤ (Σ_j W j)·d` (the gap hypothesis
makes `d` a ceiling shape for `W`). Here `M, d, W ≥ 0`, every `d i` is `0` or at least `1`, `W`
vanishes where `d` does, and `W = d + M·W`. -/
theorem tendsto_pow_mulVec_self_of_affine (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hWd : ∀ i, d i = 0 → W i = 0) (hW : ∀ i, 0 ≤ W i)
    (hMW : W = d + M *ᵥ W) (i : n) :
    Tendsto (fun k => ((M ^ k) *ᵥ W) i) atTop (𝓝 0) := by
  set c : ℝ := ∑ j, W j with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun j _ => hW j
  have hWc : ∀ j, W j ≤ c * d j := by
    intro j
    rcases hgap j with h0 | h1
    · rw [hWd j h0, h0, mul_zero]
    · calc W j ≤ c :=
          Finset.single_le_sum (fun T _ => hW T) (Finset.mem_univ j)
        _ = c * 1 := (mul_one c).symm
        _ ≤ c * d j := mul_le_mul_of_nonneg_left h1 hc0
  refine squeeze_zero (g := fun k => c * ((M ^ k) *ᵥ d) i)
    (fun k => mulVec_nonneg (Matrix.pow_apply_nonneg hM k) hW i) (fun k => ?_) ?_
  · calc ((M ^ k) *ᵥ W) i
        ≤ ((M ^ k) *ᵥ fun j => c * d j) i :=
          mulVec_mono (Matrix.pow_apply_nonneg hM k) hWc i
      _ = c * ((M ^ k) *ᵥ d) i := mulVec_const_mul _ c _ i
  · have := (tendsto_pow_mulVec_of_affine hM hd hW hMW i).const_mul c
    simpa using this

/-- **Neumann sum.** For `M, d, W ≥ 0` with `W = d + M·W`, every `d i` equal to `0` or at least `1`
and `W` vanishing where `d` does, `Σ_k (M^k·d)(i) = W i`. -/
theorem hasSum_pow_mulVec_of_affine (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hWd : ∀ i, d i = 0 → W i = 0) (hW : ∀ i, 0 ≤ W i)
    (hMW : W = d + M *ᵥ W) (i : n) :
    HasSum (fun k => ((M ^ k) *ᵥ d) i) (W i) := by
  have hsummable := summable_pow_mulVec_of_affine hM hd hW hMW i
  have hpartial : Tendsto
      (fun K => ∑ k ∈ Finset.range K, ((M ^ k) *ᵥ d) i) atTop (𝓝 (W i)) := by
    have hrem : ∀ K, ∑ k ∈ Finset.range K, ((M ^ k) *ᵥ d) i
        = W i - ((M ^ K) *ᵥ W) i := by
      intro K
      have h := Matrix.eq_sum_range_add_pow_mulVec hMW K i
      linarith
    have hlim : Tendsto (fun K => W i - ((M ^ K) *ᵥ W) i) atTop (𝓝 (W i)) := by
      have hconst : Tendsto (fun _ : ℕ => W i) atTop (𝓝 (W i)) :=
        tendsto_const_nhds
      have := hconst.sub
        (tendsto_pow_mulVec_self_of_affine hM hd hgap hWd hW hMW i)
      simpa using this
    simpa only [hrem] using hlim
  have h1 := hsummable.hasSum.tendsto_sum_nat
  have h2 := tendsto_nhds_unique h1 hpartial
  exact h2 ▸ hsummable.hasSum

/-! ## Row sums of the powers, and the spectral radius -/

omit [DecidableEq n] in
/-- Entries are dominated by the total mass times the `d`-shape: `M i j ≤ (Σ Σ M)·d i` (zero rows
where `d` vanishes; `d ≥ 1` elsewhere). Here `M ≥ 0`. -/
theorem apply_le_total_mul_of_affine (hM : ∀ i j, 0 ≤ M i j)
    (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0) (i j : n) :
    M i j ≤ (∑ a, ∑ b, M a b) * d i := by
  have hC0 : 0 ≤ ∑ a, ∑ b, M a b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hM a b
  rcases hgap i with h0 | h1
  · rw [hMd i h0 j, h0, mul_zero]
  · calc M i j
        ≤ ∑ b, M i b :=
          Finset.single_le_sum (fun b _ => hM i b) (Finset.mem_univ j)
      _ ≤ ∑ a, ∑ b, M a b :=
          Finset.single_le_sum
            (fun a _ => Finset.sum_nonneg fun b _ => hM a b)
            (Finset.mem_univ i)
      _ = (∑ a, ∑ b, M a b) * 1 := (mul_one _).symm
      _ ≤ (∑ a, ∑ b, M a b) * d i := mul_le_mul_of_nonneg_left h1 hC0

/-- Entries of `M^{k+1}` are dominated by `C·(M^k·d)(i)`, `C` the sum of all entries of `M`. Here
`M ≥ 0`, every `d i` is `0` or at least `1`, and the rows of `M` vanish where `d` does. -/
theorem pow_succ_apply_le_of_affine (hM : ∀ i j, 0 ≤ M i j)
    (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0) (k : ℕ) (i j : n) :
    (M ^ (k + 1)) i j ≤ (∑ a, ∑ b, M a b) * ((M ^ k) *ᵥ d) i := by
  have hpow := Matrix.pow_apply_nonneg hM k
  calc (M ^ (k + 1)) i j
      = ∑ T, (M ^ k) i T * M T j := by rw [pow_succ, Matrix.mul_apply]
    _ ≤ ∑ T, (M ^ k) i T * ((∑ a, ∑ b, M a b) * d T) :=
        Finset.sum_le_sum fun T _ =>
          mul_le_mul_of_nonneg_left
            (apply_le_total_mul_of_affine hM hgap hMd T j) (hpow i T)
    _ = (∑ a, ∑ b, M a b) * ∑ T, (M ^ k) i T * d T := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ => by ring
    _ = (∑ a, ∑ b, M a b) * ((M ^ k) *ᵥ d) i := by
        rw [Matrix.mulVec_apply_eq_sum]

/-- Row sums of `M^{k+1}` tend to zero as `k → ∞`, under subinvariance. Here `M, d, W ≥ 0`,
`d + M·W ≤ W`, every `d i` is `0` or at least `1`, and the rows of `M` vanish where `d` does. -/
theorem tendsto_pow_rowSum_of_affine_le (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0) (hW : ∀ i, 0 ≤ W i)
    (hMW : ∀ i, (d + M *ᵥ W) i ≤ W i) (i : n) :
    Tendsto (fun k => ∑ j, (M ^ (k + 1)) i j) atTop (𝓝 0) := by
  refine squeeze_zero
    (g := fun k => (Fintype.card n : ℝ) * (∑ a, ∑ b, M a b)
      * ((M ^ k) *ᵥ d) i)
    (fun k => Finset.sum_nonneg fun j _ => Matrix.pow_apply_nonneg hM (k + 1) i j)
    (fun k => ?_) ?_
  · calc ∑ j, (M ^ (k + 1)) i j
        ≤ ∑ _j : n, (∑ a, ∑ b, M a b) * ((M ^ k) *ᵥ d) i :=
          Finset.sum_le_sum fun j _ =>
            pow_succ_apply_le_of_affine hM hgap hMd k i j
      _ = (Fintype.card n : ℝ) * (∑ a, ∑ b, M a b) * ((M ^ k) *ᵥ d) i := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · have := (tendsto_pow_mulVec_of_affine_le hM hd hW hMW i).const_mul
      ((Fintype.card n : ℝ) * (∑ a, ∑ b, M a b))
    simpa using this

/-- Row sums of `M^{k+1}` tend to zero as `k → ∞`. Here `M, d, W ≥ 0`, `W = d + M·W`, every `d i` is
`0` or at least `1`, and the rows of `M` vanish where `d` does. -/
theorem tendsto_pow_rowSum_of_affine (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0) (hW : ∀ i, 0 ≤ W i)
    (hMW : W = d + M *ᵥ W) (i : n) :
    Tendsto (fun k => ∑ j, (M ^ (k + 1)) i j) atTop (𝓝 0) :=
  tendsto_pow_rowSum_of_affine_le hM hd hgap hMd hW
    (fun i => le_of_eq (congrFun hMW i).symm) i

/-- Some positive power of `M` has all row sums `< 1`, under subinvariance. Here `M, d, W ≥ 0`,
`d + M·W ≤ W`, every `d i` is `0` or at least `1`, and the rows of `M` vanish where `d` does. -/
theorem exists_pow_rowSum_lt_one_of_affine_le (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0) (hW : ∀ i, 0 ≤ W i)
    (hMW : ∀ i, (d + M *ᵥ W) i ≤ W i) :
    ∃ K, 0 < K ∧ ∀ i, ∑ j, (M ^ K) i j < 1 := by
  have hall : ∀ᶠ k in atTop, ∀ i : n, ∑ j, (M ^ (k + 1)) i j < 1 := by
    rw [Filter.eventually_all]
    intro i
    exact (tendsto_pow_rowSum_of_affine_le hM hd hgap hMd hW hMW i)
      |>.eventually_lt_const (by norm_num)
  obtain ⟨k, hk⟩ := hall.exists
  exact ⟨k + 1, Nat.succ_pos k, hk⟩

/-- Some positive power of `M` has all row sums `< 1`. Here `M, d, W ≥ 0`, `W = d + M·W`, every
`d i` is `0` or at least `1`, and the rows of `M` vanish where `d` does. -/
theorem exists_pow_rowSum_lt_one_of_affine (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0) (hW : ∀ i, 0 ≤ W i)
    (hMW : W = d + M *ᵥ W) :
    ∃ K, 0 < K ∧ ∀ i, ∑ j, (M ^ K) i j < 1 :=
  exists_pow_rowSum_lt_one_of_affine_le hM hd hgap hMd hW
    fun i => le_of_eq (congrFun hMW i).symm

/-- **Subcriticality certificate (spectral form, subinvariant hypothesis).** An
entrywise-nonnegative matrix admitting a dominating affine *inequality* `d + M·W ≤ W` with
`d, W ≥ 0` and the gap and row-vanishing conditions is subcritical: `ρ(M) < 1`. The route is the
`L∞`-operator norm of a power, not a Perron eigenvector. -/
theorem spectralRadius_lt_one_of_affine_le [Nonempty n]
    (hM : ∀ i j, 0 ≤ M i j) (hd : ∀ i, 0 ≤ d i)
    (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0) (hW : ∀ i, 0 ≤ W i)
    (hMW : ∀ i, (d + M *ᵥ W) i ≤ W i) :
    spectralRadius ℂ (M.map Complex.ofReal) < 1 := by
  obtain ⟨K, hK0, hKrow⟩ :=
    exists_pow_rowSum_lt_one_of_affine_le hM hd hgap hMd hW hMW
  obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := Nat.exists_eq_succ_of_ne_zero hK0.ne'
  subst hm
  set A : Matrix n n ℂ := M.map Complex.ofReal with hA
  have hnorm : ‖A ^ (m + 1)‖₊ < 1 := by
    have hmap : A ^ (m + 1) = (M ^ (m + 1)).map Complex.ofReal := by
      rw [hA]; exact map_ofReal_pow M (m + 1)
    rw [hmap, linfty_opNNNorm_map_ofReal]
    exact linfty_opNNNorm_lt_one_of_rowSum_lt_one
      (Matrix.pow_apply_nonneg hM (m + 1)) hKrow
  have hle := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A m
  have h1 : (‖(1 : Matrix n n ℂ)‖₊ : ℝ≥0∞) = 1 := by
    rw [nnnorm_one, ENNReal.coe_one]
  rw [h1, ENNReal.one_rpow, mul_one] at hle
  refine lt_of_le_of_lt hle ?_
  refine ENNReal.rpow_lt_one ?_ (by positivity)
  exact_mod_cast hnorm

/-- **Subcriticality certificate (spectral form).** An entrywise-nonnegative matrix on a nonempty
index with an affine identity `W = d + M·W`, `d, W ≥ 0`, every entry of `d` either `0` or at least
`1` and the rows of `M` vanishing where `d` does, is subcritical: `ρ(M) < 1` (complex spectral
radius of the entrywise complexification). At `d = 1` the two conditions on `d` are automatic and
the statement is `Matrix.spectralRadius_lt_one_of_affine`; the subinvariant companion is
`Matrix.spectralRadius_lt_one_of_affine_le`. -/
theorem spectralRadius_lt_one_of_affine_gap [Nonempty n] (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0) (hW : ∀ i, 0 ≤ W i)
    (hMW : W = d + M *ᵥ W) :
    spectralRadius ℂ (M.map Complex.ofReal) < 1 :=
  spectralRadius_lt_one_of_affine_le hM hd hgap hMd hW
    fun i => le_of_eq (congrFun hMW i).symm

/-! ## Entrywise summability of the powers

Under the certificate, powers of `M` are entrywise summable; and under
entrywise summability, every affine system `y = d + M·y` is solved — uniquely —
by `Matrix.neumannSolve`. -/

/-- Under the subinvariant certificate, entries of the matrix powers are summable (the entry
domination `(M^{k+1})_{ij} ≤ C·(M^k·d)_i` plus convergence of the Neumann series). Here
`M, d, W ≥ 0`, `d + M·W ≤ W`, every `d i` is `0` or at least `1`, and the rows of `M` vanish where
`d` does. -/
theorem summable_pow_apply_of_affine_le (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0) (hW : ∀ i, 0 ≤ W i)
    (hMW : ∀ i, (d + M *ᵥ W) i ≤ W i) (i j : n) :
    Summable fun k => (M ^ k) i j := by
  have hshift : Summable fun k => (M ^ (k + 1)) i j := by
    refine Summable.of_nonneg_of_le
      (fun k => Matrix.pow_apply_nonneg hM (k + 1) i j)
      (fun k => pow_succ_apply_le_of_affine hM hgap hMd k i j) ?_
    exact (summable_pow_mulVec_of_affine_le hM hd hW hMW i).mul_left _
  exact (summable_nat_add_iff 1).mp hshift

/-- Under the certificate, entries of the matrix powers are summable (the entry domination
`(M^{k+1})_{ij} ≤ C·(M^k·d)_i` plus convergence of the Neumann series). Here `M, d, W ≥ 0`,
`W = d + M·W`, every `d i` is `0` or at least `1`, and the rows of `M` vanish where `d` does. -/
theorem summable_pow_apply_of_affine (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0) (hW : ∀ i, 0 ≤ W i)
    (hMW : W = d + M *ᵥ W) (i j : n) :
    Summable fun k => (M ^ k) i j :=
  summable_pow_apply_of_affine_le hM hd hgap hMd hW
    (fun i => le_of_eq (congrFun hMW i).symm) i j

/-! ## The explicit contraction ratio -/

omit [DecidableEq n] in
/-- **The explicit contraction ratio.** Under the subinvariant certificate, with any ceiling
`W_max ≥ 1` for `W`, the subinvariance sharpens to the pointwise contraction
`M·W ≤ (1 − 1/W_max)·W`. Here `W ≥ 0`, `d + M·W ≤ W`, every `d i` is `0` or at least `1`, and the
rows of `M` vanish where `d` does. -/
theorem mulVec_le_ratio_mul_of_affine_le
    (hW : ∀ i, 0 ≤ W i) (hgap : ∀ i, d i = 0 ∨ 1 ≤ d i)
    (hMd : ∀ i, d i = 0 → ∀ j, M i j = 0)
    (hMW : ∀ i, (d + M *ᵥ W) i ≤ W i)
    {Wmax : ℝ} (hmax : 1 ≤ Wmax) (hbd : ∀ i, W i ≤ Wmax) (i : n) :
    (M *ᵥ W) i ≤ (1 - 1 / Wmax) * W i := by
  have hmax0 : (0 : ℝ) < Wmax := by linarith
  have hratio : 1 / Wmax ≤ 1 := (div_le_one hmax0).2 hmax
  have hexp : (1 - 1 / Wmax) * W i = W i - W i / Wmax := by ring
  rcases hgap i with h0 | h1
  · have hzero : (M *ᵥ W) i = 0 := by
      simp only [Matrix.mulVec_apply_eq_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [hMd i h0 j, zero_mul]
    rw [hzero]
    exact mul_nonneg (by linarith) (hW i)
  · have hstep : (M *ᵥ W) i ≤ W i - d i := by
      have h := hMW i
      simp only [Pi.add_apply] at h
      linarith
    have hdiv : W i / Wmax ≤ 1 := (div_le_one hmax0).2 (hbd i)
    rw [hexp]
    linarith

/-- **Geometric decay of the powers.** A pointwise contraction `M·W ≤ θ·W` iterates: `M^k·W ≤ θ^k·W`
for every `k`. Here `M ≥ 0` and `θ ≥ 0`. -/
theorem pow_mulVec_le_pow_mul (hM : ∀ i j, 0 ≤ M i j) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsub : ∀ i, (M *ᵥ W) i ≤ θ * W i) (k : ℕ) (i : n) :
    ((M ^ k) *ᵥ W) i ≤ θ ^ k * W i := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : ((M ^ (k + 1)) *ᵥ W) i = ((M ^ k) *ᵥ (M *ᵥ W)) i := by
        rw [pow_succ, ← Matrix.mulVec_mulVec]
      rw [hstep]
      calc ((M ^ k) *ᵥ (M *ᵥ W)) i
          ≤ ((M ^ k) *ᵥ fun j => θ * W j) i :=
            mulVec_mono (Matrix.pow_apply_nonneg hM k) hsub i
        _ = θ * ((M ^ k) *ᵥ W) i := mulVec_const_mul _ θ _ i
        _ ≤ θ * (θ ^ k * W i) := mul_le_mul_of_nonneg_left ih hθ
        _ = θ ^ (k + 1) * W i := by ring

/-- **The `W`-weighted sup-norm decay.** If `|y| ≤ W` coordinatewise then `|M^k·y| ≤ θ^k·W`: the
operator norm of `M^k` in the sup norm weighted by `W` is at most `θ^k`. With `θ = 1 − 1/W_max` this
is the quantitative form of the certificate. Here `M ≥ 0`, `θ ≥ 0` and `M·W ≤ θ·W`. -/
theorem abs_pow_mulVec_le_pow_mul (hM : ∀ i j, 0 ≤ M i j) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsub : ∀ i, (M *ᵥ W) i ≤ θ * W i) {y : n → ℝ} (hy : ∀ j, |y j| ≤ W j)
    (k : ℕ) (i : n) :
    |((M ^ k) *ᵥ y) i| ≤ θ ^ k * W i := by
  have hpow := Matrix.pow_apply_nonneg hM k
  calc |((M ^ k) *ᵥ y) i| = |∑ j, (M ^ k) i j * y j| := by
        rw [Matrix.mulVec_apply_eq_sum]
    _ ≤ ∑ j, |(M ^ k) i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (M ^ k) i j * W j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hpow i j)]
        exact mul_le_mul_of_nonneg_left (hy j) (hpow i j)
    _ = ((M ^ k) *ᵥ W) i := by rw [Matrix.mulVec_apply_eq_sum]
    _ ≤ θ ^ k * W i := pow_mulVec_le_pow_mul hM hθ hsub k i

/-- Under a contraction with ratio `θ < 1` the Neumann series applied to `W` itself converges. Here
`M, W ≥ 0`, `0 ≤ θ` and `M·W ≤ θ·W`. -/
theorem summable_pow_mulVec_of_ratio (hM : ∀ i j, 0 ≤ M i j) (hW : ∀ i, 0 ≤ W i)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hsub : ∀ i, (M *ᵥ W) i ≤ θ * W i)
    (i : n) : Summable fun k => ((M ^ k) *ᵥ W) i :=
  Summable.of_nonneg_of_le
    (fun k => mulVec_nonneg (Matrix.pow_apply_nonneg hM k) hW i)
    (fun k => pow_mulVec_le_pow_mul hM hθ hsub k i)
    ((summable_geometric_of_lt_one hθ hθ1).mul_right (W i))

/-- **The quantitative Neumann bound.** With ratio `θ < 1`, `Σ_k (M^k·W)(i) ≤ (1 − θ)⁻¹·W(i)`. At
`θ = 1 − 1/W_max` the factor is exactly `W_max`. Here `M, W ≥ 0`, `0 ≤ θ` and `M·W ≤ θ·W`. -/
theorem tsum_pow_mulVec_le_of_ratio (hM : ∀ i j, 0 ≤ M i j) (hW : ∀ i, 0 ≤ W i)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hsub : ∀ i, (M *ᵥ W) i ≤ θ * W i)
    (i : n) : ∑' k, ((M ^ k) *ᵥ W) i ≤ (1 - θ)⁻¹ * W i := by
  have hgeo : Summable fun k : ℕ => θ ^ k * W i :=
    (summable_geometric_of_lt_one hθ hθ1).mul_right (W i)
  calc ∑' k, ((M ^ k) *ᵥ W) i ≤ ∑' k : ℕ, θ ^ k * W i :=
        (summable_pow_mulVec_of_ratio hM hW hθ hθ1 hsub i).tsum_le_tsum
          (fun k => pow_mulVec_le_pow_mul hM hθ hsub k i) hgeo
    _ = (1 - θ)⁻¹ * W i := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hθ hθ1]

/-! ## A matrix that squares to zero -/

/-- **A solve whose matrix squares to zero is one step long.** Every power above
the first vanishes, so the series has two terms and no summability question
arises. -/
theorem neumannSolve_eq_add_mulVec_of_mul_self_eq_zero {M : Matrix n n ℝ}
    (hM : M * M = 0) (d : n → ℝ) (R : n) :
    neumannSolve M d R = d R + (M *ᵥ d) R := by
  have hpow : ∀ k : ℕ, M ^ (k + 2) = 0 := fun k => by
    rw [pow_add, pow_two, hM, mul_zero]
  have hzero : ∀ k ∉ ({0, 1} : Finset ℕ), ((M ^ k) *ᵥ d) R = 0 := by
    intro k hk
    have hk2 : 2 ≤ k := by
      by_contra hlt
      interval_cases k <;> simp at hk
    rw [show k = (k - 2) + 2 by omega, hpow, Matrix.zero_mulVec, Pi.zero_apply]
  rw [neumannSolve, tsum_eq_sum hzero,
    Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), pow_zero, pow_one,
    Matrix.one_mulVec]

end Matrix
