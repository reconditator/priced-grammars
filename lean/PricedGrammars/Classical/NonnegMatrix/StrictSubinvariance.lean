/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Irreducible
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Strict subinvariance: one coordinate's slack, propagated along paths

A nonnegative matrix `A` with a strictly positive **subinvariant** vector, `A·z ≤ z`, has
`ρ(A) ≤ 1` — the Collatz–Wielandt upper bound of
`PricedGrammars.Classical.NonnegMatrix.SpectralRadius`. This file proves a **strict**
version when the slack `w ≤ z − A·z` is bounded below at a *single* coordinate `R₀` by a fixed
multiple of every live entry of `z`:

    `A·z + w ≤ z` on `T`,   `w(R₀) ≥ θ · z(i)` for every live `i`,

and every live coordinate reaches `R₀` in the support digraph of `A`. The bound is

    `ρ(A) ≤ max (1 − μ·θ/m) 0`,

with `m` and `μ` read off the matrix alone (a positive lower bound `μ` for the `R₀`-column of
the Neumann prefix `Σ_{k<m} A^k` on `T`) and `θ` supplied by the caller; the bound does not involve
`z`, so it survives a limit in which `z` blows up.

## Main definitions

* `Matrix.extendOne` — extension of a
  certificate by `1` off the live set.

## Main results

* `pow_mulVec_le` — for `A ≥ 0`, a subinvariant vector is subinvariant for every power.
* `neumannPrefix_mulVec_le` — the unrolled inequality `A^m·z + (Σ_{k<m}A^k)·w ≤ z`,
  over the prefix `Matrix.neumannPrefix`.
* `exists_uniform_neumannPrefix_pos` — if every live `i` reaches `R₀` (`∃ k, 0 < (A^k) i R₀`),
  there are `m > 0` and `μ > 0` with `(Σ_{k<m}A^k)[i,R₀] ≥ μ` for every live `i`.
* `spectralRadius_le_of_gap` — **the main theorem**: for `A ≥ 0` vanishing outside `T × T`, `z`
  positive on `T` and zero off it, `w ≥ 0`, `θ > 0`, `R₀ ∈ T`, `A·z + w ≤ z` on `T`, the
  one-coordinate gap, and a given `R₀`-column floor `μ > 0` of the Neumann prefix of size `m > 0`,
  `ρ(A) ≤ max (1 − μ·θ/m) 0`.
* `spectralRadius_lt_one_of_gap` — the qualitative reading: under the same hypotheses with
  reachability of `R₀` from every live coordinate in place of the column floor, `ρ(A) < 1`.

## Modeling decisions

* Everything is stated with a `Finset` `T` of *live* coordinates, `A` assumed to vanish outside
  `T × T` and `z` zero off `T`. The certificate vector is extended by `1` off `T` at the last
  step (`extendOne`). This lets the file be applied to a matrix that is the live block of a larger
  one without forming a submatrix or transporting a spectral radius across a subtype.
* The spectral radius is that of the complexification `A.map Complex.ofReal`, valued in `ℝ≥0∞`.
* The connectivity input is combinatorial: `∀ i ∈ T, ∃ k, 0 < (A^k) i R₀` (reachability of `R₀`),
  which irreducibility of the live block implies via Mathlib's
  `Matrix.isIrreducible_iff_exists_pow_pos`. The main theorems ask only for reachability of
  `R₀`, not for full irreducibility.

## Scope

* The gap hypothesis `θ·z(i) ≤ w(R₀)` for every live `i` is asked as stated; a slack that is
  positive but not comparable to `z` is not covered.
* `m` and `μ` are existential in `spectralRadius_lt_one_of_gap`; no explicit value is given there.
  The quantitative bound needs them supplied (`spectralRadius_le_of_gap`), and the bound is
  one-sided (an upper bound on `ρ(A)`).
* Every live coordinate must reach `R₀`; without that reachability nothing is claimed here.

## Implementation notes

No eigenvector is constructed: the vector given to Collatz–Wielandt
(`spectralRadius_le_of_mulVec_le`) is the explicit Neumann prefix `(Σ_{k<m} A^k)·z`, extended by
`1` off `T`.

## Tags

subinvariant vector, spectral radius, Collatz–Wielandt, irreducible matrix,
Neumann series, nonnegative matrix
-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace Matrix


variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Powers of a subinvariant vector -/

/-- **A subinvariant vector of a nonnegative matrix is subinvariant for every power.** -/
theorem pow_mulVec_le {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {z : V → ℝ}
    (hsub : ∀ i, (A *ᵥ z) i ≤ z i) (k : ℕ) (i : V) :
    ((A ^ k) *ᵥ z) i ≤ z i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
      have hmap : ((A ^ (k + 1)) *ᵥ z) i = (A *ᵥ ((A ^ k) *ᵥ z)) i := by
        rw [Matrix.mulVec_mulVec, ← pow_succ']
      rw [hmap]
      exact le_trans (Matrix.mulVec_mono hA (fun j => ih j) i) (hsub i)

/-! ### The Neumann prefix -/

/-- **The unrolled inequality.** From `A·z + w ≤ z`: `A^m·z + (Σ_{k<m}A^k)·w ≤ z`. Here `A` is
entrywise nonnegative. -/
theorem neumannPrefix_mulVec_le {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {z w : V → ℝ} (hsub : ∀ i, (A *ᵥ z) i + w i ≤ z i) (m : ℕ) (i : V) :
    ((A ^ m) *ᵥ z) i + (neumannPrefix A m *ᵥ w) i ≤ z i := by
  induction m generalizing i with
  | zero => simp [neumannPrefix]
  | succ m ih =>
      have e1 : ((A ^ (m + 1)) *ᵥ z) i = (A *ᵥ ((A ^ m) *ᵥ z)) i := by
        rw [Matrix.mulVec_mulVec, ← pow_succ']
      have e2 : (neumannPrefix A (m + 1) *ᵥ w) i
          = w i + (A *ᵥ (neumannPrefix A m *ᵥ w)) i := by
        rw [neumannPrefix_succ, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
          Matrix.mulVec_mulVec]
      have e3 : (A *ᵥ (fun j => ((A ^ m) *ᵥ z) j + (neumannPrefix A m *ᵥ w) j)) i
          = (A *ᵥ ((A ^ m) *ᵥ z)) i + (A *ᵥ (neumannPrefix A m *ᵥ w)) i := by
        simp only [Matrix.mulVec_apply_eq_sum, mul_add]
        exact Finset.sum_add_distrib
      have key : (A *ᵥ (fun j => ((A ^ m) *ᵥ z) j + (neumannPrefix A m *ᵥ w) j)) i
          ≤ (A *ᵥ z) i := Matrix.mulVec_mono hA (fun j => ih j) i
      rw [e3] at key
      have h := hsub i
      rw [e1, e2]
      linarith

/-! ### What irreducibility supplies -/

/-- **Reachability of `R₀` gives a uniform positive column mass in a Neumann prefix.** If every live
`i` reaches `R₀` (some power has a positive `(i, R₀)` entry), the `R₀`-column of `Σ_{k<m}A^k` is
bounded below on `T` by some `μ > 0`, for some `m > 0`. Irreducibility of the live block implies the
reachability hypothesis when `R₀ ∈ T`. Here `A` is entrywise nonnegative and the set `T` of live
coordinates is nonempty. -/
theorem exists_uniform_neumannPrefix_pos {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {T : Finset V} (hT : T.Nonempty) (R₀ : V)
    (hirr : ∀ i ∈ T, ∃ k, 0 < (A ^ k) i R₀) :
    ∃ (m : ℕ) (μ : ℝ), 0 < m ∧ 0 < μ ∧ ∀ i ∈ T, μ ≤ neumannPrefix A m i R₀ := by
  classical
  choose! K hK using hirr
  set m : ℕ := (Finset.univ.sup K) + 1 with hm
  have hpos : ∀ i ∈ T, 0 < neumannPrefix A m i R₀ := by
    intro i hi
    rw [neumannPrefix_apply]
    refine Finset.sum_pos' (fun k _ => Matrix.pow_apply_nonneg hA k i R₀) ⟨K i, ?_, hK i hi⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  refine ⟨m, T.inf' hT (fun i => neumannPrefix A m i R₀), Nat.succ_pos _, ?_,
    fun i hi => Finset.inf'_le _ hi⟩
  obtain ⟨i₀, hi₀, heq⟩ := T.exists_mem_eq_inf' hT (fun i => neumannPrefix A m i R₀)
  rw [heq]
  exact hpos i₀ hi₀

/-! ### Extending a certificate off the support -/

/-- Extend a vector by `1` outside the live set. -/
noncomputable def extendOne (T : Finset V) (v : V → ℝ) : V → ℝ :=
  fun i => if i ∈ T then v i else 1

omit [Fintype V] in
/-- Extending a positive-on-`T` vector by `1` keeps it strictly positive. -/
theorem extendOne_pos {T : Finset V} {v : V → ℝ} (hv : ∀ i ∈ T, 0 < v i) (i : V) :
    0 < extendOne T v i := by
  rw [extendOne]
  split_ifs with h
  · exact hv i h
  · exact one_pos

/-! ### The main theorem -/

/-- **Strict Collatz–Wielandt from a one-coordinate gap.** Let `A ≥ 0` vanish outside `T × T`, let
`z` be positive on `T` and zero off it, and suppose the subinvariance `A·z + w ≤ z` holds on `T`
with a slack `w ≥ 0` whose value at the single coordinate `R₀ ∈ T` dominates `θ·z i` for every live
`i`, where `θ > 0`. If moreover the `R₀`-column of the Neumann prefix `Σ_{k<m}A^k`, `m > 0`, is
bounded below by `μ > 0` on `T` — which reachability of `R₀` from every live coordinate supplies
(for instance irreducibility of the principal submatrix on `T`), see
`Matrix.exists_uniform_neumannPrefix_pos` — then

    `ρ(A) ≤ max (1 − μ·θ/m) 0`.

The bound involves `z` nowhere. -/
theorem spectralRadius_le_of_gap [Nonempty V] {A : Matrix V V ℝ} {z w : V → ℝ}
    {T : Finset V} {R₀ : V} {θ μ : ℝ} {m : ℕ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hArow : ∀ i j, i ∉ T → A i j = 0) (hAcol : ∀ i j, j ∉ T → A i j = 0)
    (hm : 0 < m) (hμ : 0 < μ) (hμle : ∀ i ∈ T, μ ≤ neumannPrefix A m i R₀)
    (hR₀ : R₀ ∈ T)
    (hzpos : ∀ i ∈ T, 0 < z i) (hzout : ∀ i, i ∉ T → z i = 0)
    (hw : ∀ i, 0 ≤ w i) (hθ : 0 < θ) (hgap : ∀ i ∈ T, θ * z i ≤ w R₀)
    (hsub : ∀ i ∈ T, (A *ᵥ z) i + w i ≤ z i) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal (max (1 - μ * θ / m) 0) := by
  classical
  set w' : V → ℝ := fun i => if i ∈ T then w i else 0 with hw'def
  have hw'nonneg : ∀ i, 0 ≤ w' i := by
    intro i; rw [hw'def]; dsimp only; split_ifs; exacts [hw i, le_rfl]
  have hz0 : ∀ i, 0 ≤ z i := by
    intro i
    by_cases h : i ∈ T
    · exact (hzpos i h).le
    · exact (hzout i h).ge
  have hArow0 : ∀ i, i ∉ T → (A *ᵥ z) i = 0 := by
    intro i hi
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [hArow i j hi, zero_mul]
  have hsub' : ∀ i, (A *ᵥ z) i + w' i ≤ z i := by
    intro i
    by_cases h : i ∈ T
    · rw [hw'def]; dsimp only; rw [if_pos h]; exact hsub i h
    · rw [hw'def]; dsimp only; rw [if_neg h, hArow0 i h, hzout i h, add_zero]
  have hsub2 : ∀ i, (A *ᵥ z) i ≤ z i := fun i => le_trans (by linarith [hw'nonneg i]) (hsub' i)
  -- the certificate vector
  set v : V → ℝ := fun i => (neumannPrefix A m *ᵥ z) i with hvdef
  have hvsum : ∀ i, v i = ∑ k ∈ Finset.range m, ((A ^ k) *ᵥ z) i := fun i =>
    neumannPrefix_mulVec A m z i
  have hvz : ∀ i, z i ≤ v i := by
    intro i
    rw [hvsum i]
    refine le_trans (le_of_eq (by simp : z i = ((A ^ 0) *ᵥ z) i)) ?_
    exact Finset.single_le_sum
      (f := fun k => ((A ^ k) *ᵥ z) i)
      (fun k _ => Matrix.mulVec_nonneg (Matrix.pow_apply_nonneg hA k) hz0 i)
      (Finset.mem_range.mpr hm)
  have hvm : ∀ i, v i ≤ (m : ℝ) * z i := by
    intro i
    rw [hvsum i]
    calc ∑ k ∈ Finset.range m, ((A ^ k) *ᵥ z) i
        ≤ ∑ _k ∈ Finset.range m, z i :=
          Finset.sum_le_sum fun k _ => pow_mulVec_le hA hsub2 k i
      _ = (m : ℝ) * z i := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hvpos : ∀ i ∈ T, 0 < v i := fun i hi => lt_of_lt_of_le (hzpos i hi) (hvz i)
  have hvzero : ∀ i, i ∉ T → v i = 0 := by
    intro i hi
    have h1 := hvz i
    have h2 := hvm i
    rw [hzout i hi] at h1 h2
    linarith
  -- the gap, transported to every live coordinate
  have hgapv : ∀ i ∈ T, μ * θ * z i ≤ (neumannPrefix A m *ᵥ w') i := by
    intro i hi
    have hsingle : neumannPrefix A m i R₀ * w' R₀ ≤ (neumannPrefix A m *ᵥ w') i := by
      rw [Matrix.mulVec_apply_eq_sum]
      exact Finset.single_le_sum
        (f := fun j => neumannPrefix A m i j * w' j)
        (fun j _ => mul_nonneg (neumannPrefix_nonneg hA m i j) (hw'nonneg j))
        (Finset.mem_univ R₀)
    refine le_trans ?_ hsingle
    have hwR : θ * z i ≤ w' R₀ := by
      rw [hw'def]; dsimp only; rw [if_pos hR₀]; exact hgap i hi
    calc μ * θ * z i = μ * (θ * z i) := by ring
      _ ≤ neumannPrefix A m i R₀ * w' R₀ :=
          mul_le_mul (hμle i hi) hwR (mul_nonneg hθ.le (hz0 i)) (neumannPrefix_nonneg hA m i R₀)
  -- the Collatz–Wielandt inequality for `v`
  have hAv : ∀ i, (A *ᵥ v) i ≤ v i - (neumannPrefix A m *ᵥ w') i := by
    intro i
    have hexp : (A *ᵥ v) i = v i - z i + ((A ^ m) *ᵥ z) i := by
      have : (A *ᵥ v) i = ((A * neumannPrefix A m) *ᵥ z) i := by
        rw [hvdef, Matrix.mulVec_mulVec]
      rw [this, mul_neumannPrefix, Matrix.add_mulVec, Matrix.sub_mulVec,
        Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply]
    have hun := neumannPrefix_mulVec_le hA hsub' m i
    rw [hexp]
    linarith
  set c : ℝ := max (1 - μ * θ / m) 0 with hcdef
  have hc0 : 0 ≤ c := le_max_right _ _
  have hAvc : ∀ i, (A *ᵥ v) i ≤ c * v i := by
    intro i
    by_cases hi : i ∈ T
    · have h1 := hAv i
      have h2 := hgapv i hi
      have h3 := hvm i
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have h4 : μ * θ / m * v i ≤ μ * θ * z i := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hmpos]
        nlinarith [mul_nonneg hμ.le hθ.le]
      have h5 : (1 - μ * θ / m) * v i ≤ c * v i :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hvpos i hi).le
      nlinarith
    · have hzero : (A *ᵥ v) i = 0 := by
        rw [Matrix.mulVec_apply_eq_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [hArow i j hi, zero_mul]
      rw [hzero, hvzero i hi, mul_zero]
  -- extend off the support and apply Collatz–Wielandt
  set u : V → ℝ := extendOne T v with hudef
  have huv : ∀ i, (A *ᵥ u) i = (A *ᵥ v) i := by
    intro i
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T
    · rw [hudef, extendOne, if_pos hj]
    · rw [hAcol i j hj, zero_mul, zero_mul]
  have hupos : ∀ i, 0 < u i := extendOne_pos hvpos
  have hcw : ∀ i, (A *ᵥ u) i ≤ c * u i := by
    intro i
    rw [huv i]
    by_cases hi : i ∈ T
    · rw [hudef, extendOne, if_pos hi]; exact hAvc i
    · rw [hudef, extendOne, if_neg hi, mul_one]
      have hzero : (A *ᵥ v) i = 0 := by
        rw [Matrix.mulVec_apply_eq_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [hArow i j hi, zero_mul]
      rw [hzero]; exact hc0
  exact spectralRadius_le_of_mulVec_le hA hupos hc0 hcw

/-- **The qualitative reading**: a live block in which every coordinate reaches `R₀` (as in an
irreducible block), with a one-coordinate gap at `R₀`, has spectral radius strictly below `1`. Here
`A` is entrywise nonnegative and vanishes outside `T × T`, `R₀ ∈ T`, `z` is positive on `T` and zero
off it, the slack `w` is nonnegative, `A·z + w ≤ z` on `T`, and `θ·z i ≤ w R₀` on `T` for a `θ > 0`.
-/
theorem spectralRadius_lt_one_of_gap [Nonempty V] {A : Matrix V V ℝ} {z w : V → ℝ}
    {T : Finset V} {R₀ : V} {θ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (hArow : ∀ i j, i ∉ T → A i j = 0) (hAcol : ∀ i j, j ∉ T → A i j = 0)
    (hR₀ : R₀ ∈ T) (hirr : ∀ i ∈ T, ∃ k, 0 < (A ^ k) i R₀)
    (hzpos : ∀ i ∈ T, 0 < z i) (hzout : ∀ i, i ∉ T → z i = 0)
    (hw : ∀ i, 0 ≤ w i) (hθ : 0 < θ) (hgap : ∀ i ∈ T, θ * z i ≤ w R₀)
    (hsub : ∀ i ∈ T, (A *ᵥ z) i + w i ≤ z i) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  obtain ⟨m, μ, hm, hμ, hμle⟩ := Matrix.exists_uniform_neumannPrefix_pos hA ⟨R₀, hR₀⟩ R₀ hirr
  have hle := spectralRadius_le_of_gap hA hArow hAcol hm hμ hμle hR₀ hzpos hzout hw hθ
    hgap hsub
  refine lt_of_le_of_lt hle ?_
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ?_
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  refine max_lt ?_ one_pos
  have : 0 < μ * θ / m := by positivity
  linarith

end Matrix
