/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PricedGrammars.Classical.NonnegKernel.Riesz
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Growth rates of a nonnegative kernel: the `ℓ∞` spectral radius and the convergence norm

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`) this module defines two
growth rates, both in `[0, ∞]` and with no hypothesis on `K`:
* the **`ℓ∞` spectral radius** `linftySpectralRadius K`, the rate `lim_n ‖K ^ n‖_∞ ^ (1 / n)` of
  the largest row sums `‖K‖_∞ = ⨆ i, ∑' j, K i j` (Gelfand's formula for `K` acting on bounded
  functions), defined as the infimum `⨅ n, ‖K ^ (n + 1)‖_∞ ^ (1 / (n + 1))`, which is the limit
  whenever the limit exists (Fekete);
* the **convergence norm** at an index, `convergenceNorm K i = limsup_n (K ^ n) i i ^ (1 / n)`
  (Vere-Jones's convergence norm, the inverse of the convergence parameter).

## Main definitions

* `NonnegKernel.linftyNorm K` — the largest row sum `⨆ i, ∑' j, K i j`.
* `NonnegKernel.linftySpectralRadius K` — `⨅ n, linftyNorm (K ^ (n + 1)) ^ (1 / (n + 1))`.
* `NonnegKernel.convergenceNorm K i` — `limsup_n ((K ^ n) i i) ^ (1 / n)`.

## Main results

* `NonnegKernel.smul_apply_le_linftyNorm_mul` — `(K • y) i ≤ ‖K‖_∞ * ⨆ j, y j`.
* `NonnegKernel.linftyNorm_mul_le`, `NonnegKernel.linftyNorm_pow_le` — submultiplicativity:
  `‖K * L‖_∞ ≤ ‖K‖_∞ * ‖L‖_∞` and `‖K ^ n‖_∞ ≤ ‖K‖_∞ ^ n`.
* `NonnegKernel.linftySpectralRadius_le`, `NonnegKernel.linftySpectralRadius_le_linftyNorm` —
  the radius lies below every `‖K ^ (n + 1)‖_∞ ^ (1 / (n + 1))`, in particular below `‖K‖_∞`.
* `NonnegKernel.linftySpectralRadius_eq_of_tendsto` — if `‖K ^ n‖_∞ ^ (1 / n)` converges, its
  limit is `linftySpectralRadius K`.
* `NonnegKernel.linftySpectralRadius_lt_one_iff` — the radius is below one iff some power has
  `‖K ^ (n + 1)‖_∞ < 1`.
* `NonnegKernel.linftySpectralRadius_le_of_linftyNorm_pow_le` — a geometric bound
  `‖K ^ n‖_∞ ≤ C * q ^ n` with `C` finite gives radius at most `q`.
* `NonnegKernel.convergenceNorm_le_one` — if `(K ^ n) i i ≤ 1` for all `n`, the convergence norm
  at `i` is at most one; `NonnegKernel.pow_apply_self_le_one_of_isExcessive`,
  `NonnegKernel.convergenceNorm_le_one_of_isExcessive` — this holds at every index where an
  excessive function is positive and finite.
* `NonnegKernel.convergenceNorm_le_linftyNorm` — the convergence norm lies below `‖K‖_∞`.
* `NonnegKernel.potential_le_mul_iSup` — the Neumann series in `ℓ∞`: a kernel with finite `ℓ∞`
  norm and `ℓ∞` spectral radius below one has a potential bounded by a constant times the
  supremum of the input.

## Modeling decisions

* Both rates take values in `[0, ∞]` and are defined for every kernel: the `ℓ∞` spectral radius
  as an infimum and the convergence norm as a `limsup`, so neither needs a convergence
  hypothesis. Powers `x ^ (1 / n)` are real powers in `[0, ∞]` (`ENNReal.rpow`); at `n = 0` the
  exponent `1 / 0` is `0` and the term is `1`, which does not affect a `limsup`.
* The convergence norm is attached to an index; that it does not depend on the index for an
  irreducible kernel is `NonnegKernel.IsIrreducible.convergenceNorm_eq`, in
  `PricedGrammars/Classical/NonnegKernel/GlobalRateIrreducible.lean`, not here.

## Scope

* That `‖K ^ n‖_∞ ^ (1 / n)` converges is not proved here: at a finite norm it is
  `NonnegKernel.tendsto_linftyNorm_pow_rpow` (Fekete's lemma), in
  `PricedGrammars/Classical/NonnegKernel/GlobalRate.lean`. This module identifies the infimum with
  the limit where the limit exists (`NonnegKernel.linftySpectralRadius_eq_of_tendsto`).
* The identification of `linftySpectralRadius` with the spectral radius on a finite index (finite
  entries) is `NonnegKernel.linftySpectralRadius_eq_realRadius`, in
  `PricedGrammars/Classical/NonnegKernel/MatrixPassage.lean`.
* This module gives no comparison between the convergence norm and the `ℓ∞` spectral radius beyond
  `convergenceNorm_le_linftyNorm`, no other rate and no `R`-classification. The row growth rate,
  the bounded Collatz–Wielandt number and the comparisons between the rates are in
  `PricedGrammars/Classical/NonnegKernel/GlobalRate.lean`; the `R`-classification is in
  `PricedGrammars/Classical/NonnegKernel/RClassification.lean`.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6.

## Tags

nonnegative kernel, spectral radius, Gelfand formula, convergence norm, convergence parameter

-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter

namespace NonnegKernel

variable {ι : Type*}

/-! ## The `ℓ∞` norm -/

/-- The **`ℓ∞` operator norm** of a kernel: its largest row sum `⨆ i, ∑' j, K i j`. -/
def linftyNorm (K : NonnegKernel ι) : ℝ≥0∞ := ⨆ i, ∑' j, K i j

theorem tsum_le_linftyNorm (K : NonnegKernel ι) (i : ι) : ∑' j, K i j ≤ linftyNorm K :=
  le_iSup (fun i => ∑' j, K i j) i

theorem apply_le_linftyNorm (K : NonnegKernel ι) (i j : ι) : K i j ≤ linftyNorm K :=
  (ENNReal.le_tsum j).trans (tsum_le_linftyNorm K i)

/-- The action is bounded by the norm times the supremum of the function. -/
theorem smul_apply_le_linftyNorm_mul (K : NonnegKernel ι) (y : ι → ℝ≥0∞) (i : ι) :
    (K • y) i ≤ linftyNorm K * ⨆ j, y j := by
  calc (K • y) i = ∑' j, K i j * y j := smul_apply K y i
    _ ≤ ∑' j, K i j * ⨆ j, y j := ENNReal.tsum_le_tsum fun j => by
        gcongr; exact le_iSup y j
    _ = (∑' j, K i j) * ⨆ j, y j := ENNReal.tsum_mul_right
    _ ≤ linftyNorm K * ⨆ j, y j := by gcongr; exact tsum_le_linftyNorm K i

/-- **Submultiplicativity** of the `ℓ∞` norm. -/
theorem linftyNorm_mul_le (K L : NonnegKernel ι) :
    linftyNorm (K * L) ≤ linftyNorm K * linftyNorm L := by
  refine iSup_le fun i => ?_
  calc ∑' k, (K * L) i k = ∑' k, (∑' j, K i j * L j k) * 1 := by
        simp only [mul_apply, mul_one]
    _ = ∑' j, K i j * ∑' k, L j k * 1 := ENNReal.tsum_tsum_mul_assoc _ _ _
    _ ≤ ∑' j, K i j * linftyNorm L := ENNReal.tsum_le_tsum fun j => by
        gcongr
        simpa using tsum_le_linftyNorm L j
    _ = (∑' j, K i j) * linftyNorm L := ENNReal.tsum_mul_right
    _ ≤ linftyNorm K * linftyNorm L := by gcongr; exact tsum_le_linftyNorm K i

theorem linftyNorm_one_le : linftyNorm (1 : NonnegKernel ι) ≤ 1 :=
  iSup_le fun i => by simpa using (tsum_one_mul i (fun _ => (1 : ℝ≥0∞))).le

/-- `‖K ^ n‖_∞ ≤ ‖K‖_∞ ^ n`. -/
theorem linftyNorm_pow_le (K : NonnegKernel ι) (n : ℕ) : linftyNorm (K ^ n) ≤ linftyNorm K ^ n := by
  induction n with
  | zero => simpa using linftyNorm_one_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (linftyNorm_mul_le _ _).trans (by gcongr)

/-! ## The `ℓ∞` spectral radius -/

/-- The **`ℓ∞` spectral radius** of a kernel: the growth rate of the norms of its powers,
`⨅ n, ‖K ^ (n + 1)‖_∞ ^ (1 / (n + 1))`, which is `lim_n ‖K ^ n‖_∞ ^ (1 / n)` whenever that limit
exists (`NonnegKernel.linftySpectralRadius_eq_of_tendsto`). -/
def linftySpectralRadius (K : NonnegKernel ι) : ℝ≥0∞ :=
  ⨅ n : ℕ, linftyNorm (K ^ (n + 1)) ^ (1 / ((n : ℝ) + 1))

/-- **The `ℓ∞` spectral radius is at most every root of the norms of the powers**:
`linftySpectralRadius K ≤ ‖K ^ (n + 1)‖_∞ ^ (1 / (n + 1))`. -/
theorem linftySpectralRadius_le (K : NonnegKernel ι) (n : ℕ) :
    linftySpectralRadius K ≤ linftyNorm (K ^ (n + 1)) ^ (1 / ((n : ℝ) + 1)) :=
  iInf_le (fun n : ℕ => linftyNorm (K ^ (n + 1)) ^ (1 / ((n : ℝ) + 1))) n

/-- **The `ℓ∞` spectral radius is at most the `ℓ∞` norm**: `linftySpectralRadius K ≤ ‖K‖_∞`. -/
theorem linftySpectralRadius_le_linftyNorm (K : NonnegKernel ι) :
    linftySpectralRadius K ≤ linftyNorm K := by
  simpa using linftySpectralRadius_le K 0

/-- The `ℓ∞` spectral radius is at most `‖K ^ m‖_∞ ^ (1 / m)` for every `m ≥ 1`. -/
theorem linftySpectralRadius_le_of_pos (K : NonnegKernel ι) {m : ℕ} (hm : 0 < m) :
    linftySpectralRadius K ≤ linftyNorm (K ^ m) ^ (1 / (m : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa using linftySpectralRadius_le K n

/-- **The radius is the limit when the limit exists.** If `‖K ^ n‖_∞ ^ (1 / n)` converges, its
limit is `linftySpectralRadius K`. -/
theorem linftySpectralRadius_eq_of_tendsto {K : NonnegKernel ι} {r : ℝ≥0∞}
    (h : Tendsto (fun n : ℕ => linftyNorm (K ^ n) ^ (1 / (n : ℝ))) atTop (𝓝 r)) :
    linftySpectralRadius K = r := by
  refine le_antisymm ?_ (le_iInf fun m => ?_)
  · refine ge_of_tendsto h (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    exact linftySpectralRadius_le_of_pos K hn
  · -- along the multiples of `m + 1` the terms lie below `‖K ^ (m + 1)‖_∞ ^ (1 / (m + 1))`
    set a := linftyNorm (K ^ (m + 1))
    have hsub : Tendsto (fun k : ℕ => (m + 1) * k) atTop atTop :=
      tendsto_id.const_mul_atTop' (Nat.succ_pos m)
    refine le_of_tendsto (h.comp hsub) (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
    simp only [Function.comp_apply]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    calc linftyNorm (K ^ ((m + 1) * k)) ^ (1 / (((m + 1) * k : ℕ) : ℝ))
        ≤ (a ^ k) ^ (1 / (((m + 1) * k : ℕ) : ℝ)) := by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [pow_mul]
          exact linftyNorm_pow_le _ k
      _ = a ^ (1 / ((m : ℝ) + 1)) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          congr 1
          push_cast
          field_simp

/-- The `ℓ∞` spectral radius is below one iff some power has norm below one. -/
theorem linftySpectralRadius_lt_one_iff (K : NonnegKernel ι) :
    linftySpectralRadius K < 1 ↔ ∃ n : ℕ, linftyNorm (K ^ (n + 1)) < 1 := by
  rw [linftySpectralRadius, iInf_lt_iff]
  refine exists_congr fun n => ?_
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  conv_lhs => rw [← ENNReal.one_rpow (1 / ((n : ℝ) + 1))]
  exact ENNReal.rpow_lt_rpow_iff hpos

/-- **A geometric bound on the norms bounds the radius**: if `‖K ^ n‖_∞ ≤ C * q ^ n` for every
`n` with `C` finite, then `linftySpectralRadius K ≤ q`. -/
theorem linftySpectralRadius_le_of_linftyNorm_pow_le {K : NonnegKernel ι} {C q : ℝ≥0∞}
    (hC : C ≠ ⊤) (h : ∀ n, linftyNorm (K ^ n) ≤ C * q ^ n) : linftySpectralRadius K ≤ q := by
  have hbound : ∀ n : ℕ, linftySpectralRadius K ≤ C ^ (1 / ((n : ℝ) + 1)) * q := by
    intro n
    refine (linftySpectralRadius_le K n).trans ?_
    calc linftyNorm (K ^ (n + 1)) ^ (1 / ((n : ℝ) + 1))
        ≤ (C * q ^ (n + 1)) ^ (1 / ((n : ℝ) + 1)) :=
          ENNReal.rpow_le_rpow (h (n + 1)) (by positivity)
      _ = C ^ (1 / ((n : ℝ) + 1)) * q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          congr 1
          have := ENNReal.pow_rpow_inv_natCast (Nat.succ_ne_zero n) q
          simpa using this
  rcases eq_or_ne C 0 with hC0 | hC0
  · have h0 := hbound 0
    rw [hC0, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at h0
    exact h0.trans zero_le
  have hCpos : 0 < C.toReal := ENNReal.toReal_pos hC0 hC
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => C.toReal ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 (C.toReal ^ (0 : ℝ))) :=
    ((Real.continuousAt_const_rpow hCpos.ne').tendsto).comp h1
  rw [Real.rpow_zero] at h2
  have h3 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_one] at h3
  have hlim : Tendsto (fun n : ℕ => C ^ (1 / ((n : ℝ) + 1)) * q) atTop (𝓝 q) := by
    have h4 := ENNReal.Tendsto.mul_const h3 (Or.inl one_ne_zero) (b := q)
    rw [one_mul] at h4
    refine h4.congr fun n => ?_
    rw [← ENNReal.ofReal_rpow_of_pos hCpos, ENNReal.ofReal_toReal hC]
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-! ## The convergence norm -/

/-- The **convergence norm** of a kernel at an index (Vere-Jones): the growth rate
`limsup_n ((K ^ n) i i) ^ (1 / n)` of the return masses at `i`, the inverse of the convergence
parameter. -/
def convergenceNorm (K : NonnegKernel ι) (i : ι) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ((K ^ n) i i) ^ (1 / (n : ℝ))) atTop

/-- Return masses at most one give a convergence norm at most one. -/
theorem convergenceNorm_le_one {K : NonnegKernel ι} {i : ι} (h : ∀ n, (K ^ n) i i ≤ 1) :
    convergenceNorm K i ≤ 1 :=
  limsup_le_of_le (h := Eventually.of_forall fun n =>
    ENNReal.rpow_le_one (h n) (by positivity))

/-- At an index where an excessive function is positive and finite, every return mass is at most
one. -/
theorem pow_apply_self_le_one_of_isExcessive {K : NonnegKernel ι} {x : ι → ℝ≥0∞}
    (hx : IsExcessive K x) {i : ι} (h0 : x i ≠ 0) (htop : x i ≠ ⊤) (n : ℕ) :
    (K ^ n) i i ≤ 1 := by
  have h1 : (K ^ n) i i * x i ≤ (K ^ n • x) i := by
    rw [smul_apply]
    exact ENNReal.le_tsum (f := fun j => (K ^ n) i j * x j) i
  have h2 : (K ^ n • x) i ≤ x i := by
    have := hx.antitone_pow_smul (Nat.zero_le n) i
    simpa using this
  have h3 : (K ^ n) i i * x i ≤ 1 * x i := by simpa using h1.trans h2
  exact (ENNReal.mul_le_mul_iff_left h0 htop).1 h3

/-- **The convergence norm is at most one** at every index where an excessive function is
positive and finite. -/
theorem convergenceNorm_le_one_of_isExcessive {K : NonnegKernel ι} {x : ι → ℝ≥0∞}
    (hx : IsExcessive K x) {i : ι} (h0 : x i ≠ 0) (htop : x i ≠ ⊤) :
    convergenceNorm K i ≤ 1 :=
  convergenceNorm_le_one (pow_apply_self_le_one_of_isExcessive hx h0 htop)

/-- The convergence norm is at most the `ℓ∞` norm. -/
theorem convergenceNorm_le_linftyNorm (K : NonnegKernel ι) (i : ι) :
    convergenceNorm K i ≤ linftyNorm K := by
  refine limsup_le_of_le (h := eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  calc ((K ^ n) i i) ^ (1 / (n : ℝ)) ≤ (linftyNorm K ^ n) ^ (1 / (n : ℝ)) :=
        ENNReal.rpow_le_rpow ((apply_le_linftyNorm _ i i).trans (linftyNorm_pow_le K n))
          (by positivity)
    _ = linftyNorm K := by
        have := ENNReal.pow_rpow_inv_natCast (Nat.pos_iff_ne_zero.1 hn) (linftyNorm K)
        simpa using this

section

open scoped NNReal

/-- **The Neumann series in `ℓ∞`**: if `‖K‖_∞ < ∞` and `ρ_∞(K) < 1`, then for a constant `C` the
potential `Σ_n K^n d` is at most `C · sup_j d(j)` at every index, for every `d`. -/
theorem potential_le_mul_iSup {K : NonnegKernel ι} (hK : linftyNorm K ≠ ⊤)
    (hρ : linftySpectralRadius K < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (d : ι → ℝ≥0∞) (i : ι), potential K d i ≤ C * ⨆ j, d j := by
  obtain ⟨n, hn⟩ := (linftySpectralRadius_lt_one_iff K).mp hρ
  set L := K ^ (n + 1)
  set q := linftyNorm L
  have hq : (1 - q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hn).ne'
  set B := ∑ j ∈ Finset.range (n + 1), linftyNorm K ^ j
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.mpr fun j _ => ENNReal.pow_ne_top hK
  refine ⟨B * (1 - q)⁻¹, ENNReal.mul_ne_top hB hq, fun d i => ?_⟩
  set D := ⨆ j, d j
  set z := potential L d
  -- the block potential is bounded by the geometric series
  have hz : ∀ r, z r ≤ (1 - q)⁻¹ * D := fun r => by
    calc z r = ∑' k, (L ^ k • d) r := rfl
      _ ≤ ∑' k, q ^ k * D := ENNReal.tsum_le_tsum fun k =>
          (smul_apply_le_linftyNorm_mul _ d r).trans (by gcongr; exact linftyNorm_pow_le L k)
      _ = (1 - q)⁻¹ * D := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have hzs : ⨆ r, z r ≤ (1 - q)⁻¹ * D := iSup_le hz
  -- the blocks reassemble into a fixed point of `y ↦ d + K y`
  set y := ∑ j ∈ Finset.range (n + 1), K ^ j • z
  have hfix : d + K • y = y := by
    have hzL : z = d + L • z := potential_eq L d
    have hKy : K • y = ∑ j ∈ Finset.range (n + 1), K ^ (j + 1) • z := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_smul, ← pow_succ']
    rw [hKy, Finset.sum_range_succ, ← add_assoc, add_comm d, add_assoc, ← hzL]
    change _ = ∑ j ∈ Finset.range (n + 1), K ^ j • z
    rw [Finset.sum_range_succ' (fun j => K ^ j • z) n, pow_zero, one_smul]
  have hle : potential K d ≤ y := potential_le_of_le K hfix.le
  refine (hle i).trans ?_
  calc y i = ∑ j ∈ Finset.range (n + 1), (K ^ j • z) i := Finset.sum_apply i _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), linftyNorm K ^ j * ((1 - q)⁻¹ * D) :=
        Finset.sum_le_sum fun j _ => (smul_apply_le_linftyNorm_mul _ z i).trans
          (mul_le_mul' (linftyNorm_pow_le K j) hzs)
    _ = B * (1 - q)⁻¹ * D := by rw [← Finset.sum_mul, mul_assoc]

end

end NonnegKernel
