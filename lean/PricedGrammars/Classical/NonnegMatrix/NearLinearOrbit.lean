/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.Analysis.PolynomialScale
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.Analysis.DepthTailLinearRecursion
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.Cyclic
import PricedGrammars.Classical.NonnegMatrix.PowerAsymptotics
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction

/-!
# Near-linear orbits of a nonnegative matrix on the critical classes

A near-linear orbit is a sequence of nonnegative vectors with `w (n+1) ≤ M w n`, short of equality
by a geometrically small multiple of a square. This module follows such an orbit on a class of `M`
whose block powers converge. The mass of the class against its left vector is moved only by the
entries of `M` that leave the class and by the defect. When the orbit is geometrically small at the
outside neighbours of the class, this gives a positive limit of `w n c` at each index `c` of the
class where `w n c` stays bounded below by a positive number; when the orbit has limits at those
neighbours at one binomial scale, it has a limit on the class at the next. A linear step on a set
whose block has spectral radius below one, for vectors with a small defect, is stated separately.

## Main definitions

* `rowSupportSum` — the sum of the entries of a vector where a row of the matrix is nonzero.
* `IsNearLinearOrbit` — the near-linear orbit of a nonnegative matrix.

## Main results

* `IsNearLinearOrbit.dotProduct_succ_bounds` — one step of the mass of a class.
* `IsNearLinearOrbit.tendsto_div_of_class` — the vector on the class follows the mass of the class.
* `IsNearLinearOrbit.exists_tendsto_of_geometric_outside` — a positive limit on a class, at an index
  where the orbit stays above a positive number, when it is geometrically small at the outside
  neighbours.
* `IsNearLinearOrbit.tendsto_div_binomScale_succ` — the limit at scale `C(n+j+1, j+1)` on a class
  when the orbit has limits at scale `C(n+j, j)` at its outside neighbours.
* `IsNearLinearOrbit.pow` — the orbit along a residue class is near-linear for `M ^ H`.
* `isNearLinearOrbit_pow_mulVec` — the orbit of a nonnegative vector under a nonnegative matrix is
  near-linear.
* `Matrix.tendsto_div_of_blockOn_of_defect_le` — the linear step on a set of indices whose block
  has spectral radius below one, for vectors `y (n + 1) ≤ M y n` with a small defect.

## Modeling decisions

* In the limit results `IsNearLinearOrbit.tendsto_div_of_class`,
  `IsNearLinearOrbit.exists_tendsto_of_geometric_outside` and
  `IsNearLinearOrbit.tendsto_div_binomScale_succ` the class is any set of indices with vectors `u`,
  `v` fixed by its block, `u ⬝ v = 1`, and block powers tending to `v uᵀ`; these are hypotheses of
  each of them.
* The outside neighbours of a class are the indices `S` outside it with `M c S ≠ 0` for some `c` in
  it.
* The defect of an `IsNearLinearOrbit` is bounded by `K θ ^ n` times the square of
  `rowSupportSum`.
* `Matrix.tendsto_div_of_blockOn_of_defect_le` takes instead any set whose block has spectral radius
  below one, and the defect as it stands in its hypothesis.

## Scope

* Finite index set. The deterministic orbit only.

## Tags

critical class, Perron vector, orbit, binomial scale
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sum of the entries of `x` at the indices `S` where the row `R` is nonzero (`M R S ≠ 0`). -/
noncomputable def rowSupportSum (M : Matrix V V ℝ) (x : V → ℝ) (R : V) : ℝ :=
  ∑ S, if M R S = 0 then 0 else x S

omit [DecidableEq V] in
/-- `rowSupportSum` of a nonnegative vector is nonnegative. -/
theorem rowSupportSum_nonneg {M : Matrix V V ℝ} {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    0 ≤ rowSupportSum M x R :=
  Finset.sum_nonneg fun S _ => by split_ifs; exacts [le_rfl, hx S]

omit [DecidableEq V] in
/-- `rowSupportSum M x R` is at most the total of a nonnegative `c` that bounds `x` at the indices
`S` with `M R S ≠ 0`. -/
theorem rowSupportSum_le {M : Matrix V V ℝ} {x c : V → ℝ} {R : V} (hc0 : ∀ S, 0 ≤ c S)
    (hc : ∀ S, M R S ≠ 0 → x S ≤ c S) : rowSupportSum M x R ≤ ∑ S, c S :=
  Finset.sum_le_sum fun S _ => by
    split_ifs with h
    · exact hc0 S
    · exact hc S h

/-- **A near-linear orbit** of a nonnegative matrix `M`: nonnegative vectors with
`w (n + 1) ≤ M w n`, short of equality at each index `R` by at most `K θ ^ n` times the square of
`rowSupportSum M (w n) R`, with `K ≥ 0` and `0 < θ < 1`. -/
structure IsNearLinearOrbit (M : Matrix V V ℝ) (w : ℕ → V → ℝ) (K θ : ℝ) : Prop where
  /-- The matrix is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ M i j
  /-- The sequence is nonnegative. -/
  w_nonneg : ∀ n S, 0 ≤ w n S
  /-- The upper comparison. -/
  up : ∀ n R, w (n + 1) R ≤ (M *ᵥ w n) R
  /-- The constant of the defect is nonnegative. -/
  K_nonneg : 0 ≤ K
  /-- The rate of the defect is positive. -/
  θ_pos : 0 < θ
  /-- The rate of the defect is below one. -/
  θ_lt : θ < 1
  /-- The lower comparison. -/
  low : ∀ n R, (M *ᵥ w n) R - w (n + 1) R ≤ K * θ ^ n * rowSupportSum M (w n) R ^ 2

omit [DecidableEq V] in
/-- On a class, `rowSupportSum` of the vectors is at most a multiple of a scale `s` when the vectors
are so bounded on the class and at its outside neighbours. Here every `s n` is positive. -/
theorem exists_rowSupportSum_le {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {C : Set V} {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) {A : ℝ} (hA : ∀ n, ∀ c ∈ C, w n c ≤ A * s n)
    (hout : ∀ c ∈ C, ∀ S, S ∉ C → M c S ≠ 0 → ∃ b : ℝ, ∀ n, w n S ≤ b * s n) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ n, ∀ c ∈ C, rowSupportSum M (w n) c ≤ s n * G := by
  classical
  have : ∀ S, ∃ c : ℝ, 0 ≤ c ∧ ∀ n, (S ∈ C ∨ ∃ b ∈ C, M b S ≠ 0) → w n S ≤ s n * c := fun S => by
    by_cases hSC : S ∈ C
    · refine ⟨|A|, abs_nonneg _, fun n _ => ?_⟩
      calc w n S ≤ A * s n := hA n S hSC
        _ ≤ |A| * s n := mul_le_mul_of_nonneg_right (le_abs_self A) (hs n).le
        _ = s n * |A| := mul_comm _ _
    · by_cases hSW : ∃ b ∈ C, M b S ≠ 0
      · obtain ⟨b, hb, hM0⟩ := hSW
        obtain ⟨c, hc⟩ := hout b hb S hSC hM0
        refine ⟨|c|, abs_nonneg _, fun n _ => ?_⟩
        calc w n S ≤ c * s n := hc n
          _ ≤ |c| * s n := mul_le_mul_of_nonneg_right (le_abs_self c) (hs n).le
          _ = s n * |c| := mul_comm _ _
      · exact ⟨0, le_rfl, fun n hW => absurd (hW.resolve_left hSC) hSW⟩
  choose c hc0 hc using this
  refine ⟨∑ S, c S, Finset.sum_nonneg fun S _ => hc0 S, fun n b hb => ?_⟩
  rw [Finset.mul_sum]
  refine rowSupportSum_le (fun S => mul_nonneg (hs n).le (hc0 S)) fun S hM0 => ?_
  by_cases hSC : S ∈ C
  · exact hc S n (Or.inl hSC)
  · exact hc S n (Or.inr ⟨b, hb, hM0⟩)

/-- Let `M` be a nonnegative matrix and `L` a set of indices whose block has spectral radius below
one, and let vectors `y n` satisfy `y (n + 1) ≤ M y n` on `L`. If the entries of `y n` outside `L`
referenced from `L` are at most a constant times a positive scale `s n` with `s (n + 1) / s n → 1`,
then so are its entries on `L`. -/
private theorem exists_le_mul_scale_of_blockOn {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {L : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn M L).map Complex.ofReal) < 1)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1))
    {y : ℕ → V → ℝ} (hup : ∀ n, ∀ R ∈ L, y (n + 1) R ≤ (M *ᵥ y n) R)
    (hout : ∀ R ∈ L, ∀ S, S ∉ L → M R S ≠ 0 → ∃ c : ℝ, ∀ n, y n S ≤ c * s n) :
    ∃ A : ℝ, ∀ n, ∀ R ∈ L, y n R ≤ A * s n := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, fun _ R => (hV.false R).elim⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix V V ℝ, B = Matrix.blockOn M L := ⟨_, rfl⟩
  rw [← hB] at hρ
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j => by rw [hB]; exact Matrix.blockOn_nonneg hM L i j
  obtain ⟨h, q, hh, hq0, hq1, hBh⟩ := DepthTail.exists_contraction hBnn hρ
  obtain ⟨z, hz⟩ : ∃ z : ℕ → V → ℝ, ∀ n S, z n S = if S ∈ L then max (y n S) 0 / s n else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hz0 : ∀ n S, 0 ≤ z n S := fun n S => by
    rw [hz]; split_ifs; exacts [div_nonneg (le_max_right _ _) (hs0 n).le, le_rfl]
  -- the forcing from outside `L` is bounded
  have : ∀ S, ∃ c : ℝ, 0 ≤ c ∧ ∀ n, (∃ R ∈ L, S ∉ L ∧ M R S ≠ 0) → y n S ≤ c * s n := fun S => by
    by_cases hS : ∃ R ∈ L, S ∉ L ∧ M R S ≠ 0
    · obtain ⟨R, hR, hSL, hM0⟩ := hS
      obtain ⟨c, hc⟩ := hout R hR S hSL hM0
      exact ⟨max c 0, le_max_right _ _, fun n _ =>
        (hc n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hs0 n).le)⟩
    · exact ⟨0, le_rfl, fun _ h => absurd h hS⟩
  choose c hc0 hc using this
  obtain ⟨O, hOd⟩ : ∃ O : ℝ, O = ∑ R, ∑ S, M R S * c S := ⟨_, rfl⟩
  have hO0 : 0 ≤ O := by
    rw [hOd]
    exact Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun S _ => mul_nonneg (hM R S) (hc0 S)
  -- the recursion of the quotients on `L`
  have hstep : ∀ n, ∀ i ∈ L, z (n + 1) i ≤ s n / s (n + 1) * ((B *ᵥ z n) i + O) := fun n i hi => by
    have h1 : (M *ᵥ y n) i ≤ s n * ((B *ᵥ z n) i + ∑ S, M i S * c S) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hM0 : M i S = 0
      · have : B i S = 0 := by
          rw [hB]
          by_cases hS : S ∈ L
          · rw [Matrix.blockOn_of_mem hi hS, hM0]
          · rw [Matrix.blockOn_of_notMem_right hS]
        simp [hM0, this]
      by_cases hS : S ∈ L
      · have e : s n * (B i S * z n S + M i S * c S) =
            M i S * max (y n S) 0 + s n * (M i S * c S) := by
          rw [hB, Matrix.blockOn_of_mem hi hS, hz, if_pos hS]
          have := (hs0 n).ne'
          field_simp
        rw [e]
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hM i S)).trans
          (le_add_of_nonneg_right (mul_nonneg (hs0 n).le (mul_nonneg (hM i S) (hc0 S))))
      · rw [hB, Matrix.blockOn_of_notMem_right hS, zero_mul, zero_add]
        have := mul_le_mul_of_nonneg_left (hc S n ⟨i, hi, hS, hM0⟩) (hM i S)
        linarith
    have h2 : ∑ S, M i S * c S ≤ O := by
      rw [hOd]
      exact Finset.single_le_sum (f := fun R => ∑ S, M R S * c S)
        (fun R _ => Finset.sum_nonneg fun S _ => mul_nonneg (hM R S) (hc0 S)) (Finset.mem_univ i)
    have h3 := (hup n i hi).trans (h1.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl h2) (hs0 n).le))
    have h4 : 0 ≤ s n * ((B *ᵥ z n) i + O) := mul_nonneg (hs0 n).le
      (add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hBnn i j) (hz0 n j)) hO0)
    rw [hz, if_pos hi, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (max_le h3 h4) (hs0 (n + 1)).le
  -- the ratio of the scale
  have hr : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 1) := by
    simpa using hsr.inv₀ one_ne_zero
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 / (1 + q) := ⟨_, rfl⟩
  have hθ1 : 1 < θ := by rw [hθ, lt_div_iff₀ (by linarith)]; linarith
  have hθq : θ * q < 1 := by rw [hθ, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hr.eventually (ge_mem_nhds hθ1))
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  have hhm : ∀ i, h i0 ≤ h i := fun i => hi0 i (Finset.mem_univ i)
  have hBz0 : ∀ n i, 0 ≤ (B *ᵥ z n) i := fun n i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hBnn i j) (hz0 n j)
  obtain ⟨T, hT⟩ := DepthTail.exists_bound_of_affine_le (D := B) (q := q) hBnn hh hBh
    (θ := θ) (c := θ * O / h i0) (by linarith) hθq
    (z := z) hz0 n0 (fun n hn i => by
      have h5 : θ * O ≤ θ * O / h i0 * h i := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (hh i0)]
        exact mul_le_mul_of_nonneg_left (hhm i) (mul_nonneg (by linarith) hO0)
      by_cases hi : i ∈ L
      · have h4 := mul_le_mul_of_nonneg_right (hn0 n hn) (add_nonneg (hBz0 n i) hO0)
        linarith [hstep n i hi, mul_add θ ((B *ᵥ z n) i) O]
      · rw [hz (n + 1), if_neg hi]
        have := mul_nonneg (show (0 : ℝ) ≤ θ by linarith) (hBz0 n i)
        linarith [mul_nonneg hO0 (show (0 : ℝ) ≤ θ by linarith)])
  refine ⟨∑ S, |T * h S|, fun n R hR => ?_⟩
  have h1 := hT n R
  rw [hz, if_pos hR, div_le_iff₀ (hs0 n)] at h1
  refine (le_max_left _ _).trans (h1.trans (mul_le_mul_of_nonneg_right ?_ (hs0 n).le))
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun S => |T * h S|) (fun S _ => abs_nonneg _) (Finset.mem_univ R))

/-- **The linear step for a sub-orbit with a small defect.** Let `M` be a nonnegative matrix and
`L` a set of indices whose block has spectral radius below one, and let nonnegative vectors `y n`
satisfy `y (n + 1) ≤ M y n` on `L`, with
`(M y n)_R - y (n + 1) R ≤ t n (rowSupportSum M (y n) R) ^ 2 + r n (M y n)_R`. At a positive
scale `s` with `s (n + 1) / s n → 1`, `t n s n → 0` and `r n → 0`: if `y n S / s n → κ S` at
every `S` outside `L` referenced from `L`, and `κ = M κ` on `L`, then `y n R / s n → κ R` on
`L`. -/
theorem tendsto_div_of_blockOn_of_defect_le {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {L : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn M L).map Complex.ofReal) < 1)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1))
    {y : ℕ → V → ℝ} (hy0 : ∀ n S, 0 ≤ y n S)
    (hup : ∀ n, ∀ R ∈ L, y (n + 1) R ≤ (M *ᵥ y n) R)
    {t r : ℕ → ℝ} (hts : Tendsto (fun n => t n * s n) atTop (𝓝 0)) (hrt : Tendsto r atTop (𝓝 0))
    (hlow : ∀ n, ∀ R ∈ L,
      (M *ᵥ y n) R - y (n + 1) R ≤ t n * Matrix.rowSupportSum M (y n) R ^ 2 + r n * (M *ᵥ y n) R)
    {κ : V → ℝ} (hκL : ∀ R ∈ L, (M *ᵥ κ) R = κ R)
    (hκ : ∀ R ∈ L, ∀ S, S ∉ L → M R S ≠ 0 → Tendsto (fun n => y n S / s n) atTop (𝓝 (κ S)))
    {R : V} (hR : R ∈ L) : Tendsto (fun n => y n R / s n) atTop (𝓝 (κ R)) := by
  classical
  have hne : Nonempty V := ⟨R⟩
  have hout : ∀ R ∈ L, ∀ S, S ∉ L → M R S ≠ 0 → ∃ c : ℝ, ∀ n, y n S ≤ c * s n :=
    fun R hR S hS hM0 => by
      obtain ⟨c, hc⟩ := (hκ R hR S hS hM0).bddAbove_range
      exact ⟨c, fun n => (div_le_iff₀ (hs0 n)).1 (hc (Set.mem_range_self n))⟩
  obtain ⟨A, hA⟩ := Matrix.exists_le_mul_scale_of_blockOn hM hρ hs0 hsr hup hout
  obtain ⟨G, -, hG⟩ := Matrix.exists_rowSupportSum_le (M := M) (w := y) (C := L) hs0 hA hout
  obtain ⟨B, hB⟩ : ∃ B : Matrix V V ℝ, B = Matrix.blockOn M L := ⟨_, rfl⟩
  rw [← hB] at hρ
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j => by rw [hB]; exact Matrix.blockOn_nonneg hM L i j
  have hBin : ∀ i j, i ∈ L → j ∈ L → B i j = M i j := fun i j hi hj => by
    rw [hB, Matrix.blockOn_of_mem hi hj]
  have hBr : ∀ i j, j ∉ L → B i j = 0 := fun i j hj => by
    rw [hB, Matrix.blockOn_of_notMem_right hj]
  have hBl : ∀ i j, i ∉ L → B i j = 0 := fun i j hi => by
    rw [hB, Matrix.blockOn_of_notMem_left hi]
  obtain ⟨h, q, hh, hq0, hq1, hBh⟩ := DepthTail.exists_contraction hBnn hρ
  obtain ⟨z, hz⟩ : ∃ z : ℕ → V → ℝ, ∀ n S, z n S = if S ∈ L then y n S / s n else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hzL : ∀ n S, S ∈ L → z n S = y n S / s n := fun n S hS => by rw [hz, if_pos hS]
  have hzN : ∀ n S, S ∉ L → z n S = 0 := fun n S hS => by rw [hz, if_neg hS]
  have hz0 : ∀ n S, 0 ≤ z n S := fun n S => by
    by_cases hS : S ∈ L
    · rw [hzL n S hS]; exact div_nonneg (hy0 n S) (hs0 n).le
    · rw [hzN n S hS]
  obtain ⟨o, ho⟩ : ∃ o : ℕ → V → ℝ, ∀ n R, o n R =
      ∑ S, if S ∈ L then 0 else M R S * (y n S / s n) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : V → ℝ, ∀ R, b R = ∑ S, if S ∈ L then 0 else M R S * κ S :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨κL, hκLd⟩ : ∃ κL : V → ℝ, ∀ S, κL S = if S ∈ L then κ S else 0 := ⟨_, fun _ => rfl⟩
  have hot : ∀ i ∈ L, Tendsto (fun n => o n i) atTop (𝓝 (b i)) := fun i hi => by
    simp only [ho, hb]
    refine tendsto_finsetSum _ fun S _ => ?_
    by_cases hS : S ∈ L
    · simp only [hS, if_true]; exact tendsto_const_nhds
    · simp only [hS, if_false]
      by_cases hM0 : M i S = 0
      · simp only [hM0, zero_mul]; exact tendsto_const_nhds
      · exact (hκ i hi S hS hM0).const_mul _
  -- splitting `M y` and `M κ` on `L`
  have hsplit : ∀ n, ∀ i ∈ L, (M *ᵥ y n) i = s n * ((B *ᵥ z n) i + o n i) := fun n i hi => by
    rw [ho]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hsn := (hs0 n).ne'
    by_cases hS : S ∈ L
    · rw [hBin i S hi hS, hzL n S hS, if_pos hS]; field_simp; ring
    · rw [hBr i S hS, hzN n S hS, if_neg hS]; field_simp; ring
  have hsplitκ : ∀ i ∈ L, κ i = (B *ᵥ κL) i + b i := fun i hi => by
    rw [← hκL i hi, hb]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ L
    · rw [hBin i S hi hS, hκLd, if_pos hS, if_pos hS, add_zero]
    · rw [hBr i S hS, hκLd, if_neg hS, if_neg hS, zero_mul, zero_add]
  have hr : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 1) := by
    simpa using hsr.inv₀ one_ne_zero
  have hz_le : ∀ n S, z n S ≤ |A| := fun n S => by
    by_cases hS : S ∈ L
    · rw [hzL n S hS, div_le_iff₀ (hs0 n)]
      exact (hA n S hS).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (hs0 n).le)
    · rw [hzN n S hS]; exact abs_nonneg A
  -- the error recursion
  obtain ⟨d, hd⟩ : ∃ d : ℕ → V → ℝ, ∀ n S, d n S = z n S - κL S := ⟨_, fun _ _ => rfl⟩
  have hdf : ∀ n, d n = z n - κL := fun n => funext fun S => hd n S
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → V → ℝ, ∀ n, ε n = d (n + 1) - B *ᵥ d n := ⟨_, fun _ => rfl⟩
  have hrec : ∀ n, d (n + 1) = B *ᵥ d n + ε n := fun n => by rw [hε]; abel
  have hεt : Tendsto ε atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    change Tendsto (fun n => ε n i) atTop (𝓝 0)
    by_cases hi : i ∉ L
    · have : ∀ n, ε n i = 0 := fun n => by
        have h1 : (B *ᵥ d n) i = 0 :=
          Finset.sum_eq_zero fun S _ => by
            change B i S * d n S = 0
            rw [hBl i S hi, zero_mul]
        rw [hε, Pi.sub_apply, hd, hzN _ i hi, hκLd, if_neg hi, h1]
        ring
      simp only [this]
      exact tendsto_const_nhds
    rw [not_not] at hi
    have hBz0 : ∀ n, 0 ≤ (B *ᵥ z n) i := fun n =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hBnn i j) (hz0 n j)
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ j, B i j * |A| := ⟨_, rfl⟩
    have hBzC : ∀ n, (B *ᵥ z n) i ≤ C := fun n => by
      rw [hC]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz_le n j) (hBnn i j)
    obtain ⟨O, hO⟩ := (hot i hi).bddAbove_range
    have he : ∀ n, ε n i = y (n + 1) i / s (n + 1) - (B *ᵥ z n) i - b i := fun n => by
      rw [hε, Pi.sub_apply, hd, hdf, Matrix.mulVec_sub, Pi.sub_apply, hzL _ i hi, hκLd,
        if_pos hi, hsplitκ i hi]
      ring
    obtain ⟨U, hU⟩ : ∃ U : ℕ → ℝ, ∀ n, U n = (s n / s (n + 1) - 1) * (B *ᵥ z n) i +
        (s n / s (n + 1) * o n i - b i) := ⟨_, fun _ => rfl⟩
    have hUt : Tendsto U atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (s n / s (n + 1) - 1) * (B *ᵥ z n) i) atTop (𝓝 0) := by
        have h2 := ((hr.sub_const 1).abs).mul_const C
        rw [sub_self, abs_zero, zero_mul] at h2
        refine squeeze_zero_norm (fun n => ?_) h2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hBz0 n)]
        exact mul_le_mul_of_nonneg_left (hBzC n) (abs_nonneg _)
      have h3 := (hr.mul (hot i hi)).sub_const (b i)
      rw [one_mul, sub_self] at h3
      have := h1.add h3
      rw [add_zero] at this
      exact this.congr fun n => (hU n).symm
    have hEt : Tendsto (fun n => s n / s (n + 1) * (G ^ 2 * |t n * s n| + |r n| * (C + O)))
        atTop (𝓝 0) := by
      have := hr.mul ((hts.abs.const_mul (G ^ 2)).add (hrt.abs.mul_const (C + O)))
      simpa using this
    have hLt := hUt.sub hEt
    rw [sub_zero] at hLt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLt hUt (fun n => ?_) (fun n => ?_)
    · change U n - s n / s (n + 1) * (G ^ 2 * |t n * s n| + |r n| * (C + O)) ≤ ε n i
      have h1 := hlow n i hi
      rw [hsplit n i hi] at h1
      have h2 : t n * Matrix.rowSupportSum M (y n) i ^ 2 ≤ |t n| * (s n * G) ^ 2 :=
        mul_le_mul (le_abs_self _) (pow_le_pow_left₀
          (Matrix.rowSupportSum_nonneg (hy0 n) i) (hG n i hi) 2) (sq_nonneg _) (abs_nonneg _)
      have h2' : r n * (s n * ((B *ᵥ z n) i + o n i)) ≤ |r n| * (s n * (C + O)) := by
        refine mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left
          (add_le_add (hBzC n) (hO (Set.mem_range_self n))) (hs0 n).le) ?_ (abs_nonneg _)
        rw [← hsplit n i hi]
        exact Finset.sum_nonneg fun S _ => mul_nonneg (hM i S) (hy0 n S)
      have h3 : s n * ((B *ᵥ z n) i + o n i) - |t n| * (s n * G) ^ 2 -
          |r n| * (s n * (C + O)) ≤ y (n + 1) i := by linarith
      have h4 := div_le_div_of_nonneg_right h3 (hs0 (n + 1)).le
      have e : (s n * ((B *ᵥ z n) i + o n i) - |t n| * (s n * G) ^ 2 -
          |r n| * (s n * (C + O))) / s (n + 1) =
          s n / s (n + 1) * ((B *ᵥ z n) i + o n i) -
            s n / s (n + 1) * (G ^ 2 * |t n * s n| + |r n| * (C + O)) := by
        rw [abs_mul (t n), abs_of_pos (hs0 n)]
        ring
      rw [e] at h4
      rw [he n, hU n]
      linarith
    · change ε n i ≤ U n
      have h1 := hup n i hi
      rw [hsplit n i hi] at h1
      have h4 := div_le_div_of_nonneg_right h1 (hs0 (n + 1)).le
      have e : s n * ((B *ᵥ z n) i + o n i) / s (n + 1) =
          s n / s (n + 1) * ((B *ᵥ z n) i + o n i) := by ring
      rw [e] at h4
      rw [he n, hU n]
      linarith
  have hd0 := DepthTail.tendsto_zero_of_affine hBnn hh hBh hq0 hq1 hrec hεt
  have h1 := (tendsto_pi_nhds.1 hd0 R).add_const (κ R)
  simp only [Pi.zero_apply, zero_add] at h1
  refine h1.congr fun n => ?_
  rw [hd, hzL n R hR, hκLd, if_pos hR]
  ring

omit [DecidableEq V] in
open scoped Classical in
/-- **The mass of a class against its left vector**: in one step it grows by the forcing from the
outside neighbours of the class, up to the defect. Here `w` is a near-linear orbit of `M`, and
`u ≥ 0` vanishes off `C` and is fixed from the left by the block of `M` on `C`. -/
theorem IsNearLinearOrbit.dotProduct_succ_bounds {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ) {C : Set V}
    {u : V → ℝ} (hunn : ∀ i, 0 ≤ u i) (hu0 : ∀ i, i ∉ C → u i = 0)
    (hum : u ᵥ* M.blockOn C = u) (n : ℕ) :
    u ⬝ᵥ w (n + 1) ≤ u ⬝ᵥ w n + ∑ b, u b * ∑ S, (if S ∈ C then 0 else M b S * w n S) ∧
    u ⬝ᵥ w n + ∑ b, u b * ∑ S, (if S ∈ C then 0 else M b S * w n S) -
      ∑ b, u b * (K * θ ^ n * rowSupportSum M (w n) b ^ 2) ≤ u ⬝ᵥ w (n + 1) := by
  have key : u ⬝ᵥ (M *ᵥ w n) =
      u ⬝ᵥ w n + ∑ b, u b * ∑ S, (if S ∈ C then 0 else M b S * w n S) := by
    have e1 : ∀ b, u b * (M *ᵥ w n) b = ∑ S, u b * M.blockOn C b S * w n S +
        u b * ∑ S, (if S ∈ C then 0 else M b S * w n S) := fun b => by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hb : b ∈ C
      · by_cases hS : S ∈ C
        · rw [Matrix.blockOn_of_mem hb hS, if_pos hS]; ring
        · rw [Matrix.blockOn_of_notMem_right hS, if_neg hS]; ring
      · rw [hu0 b hb]; simp
    have e2 : ∑ b, ∑ S, u b * M.blockOn C b S * w n S = u ⬝ᵥ w n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_mul]
      have := congrFun hum S
      simp only [Matrix.vecMul, dotProduct] at this
      rw [this]
    calc u ⬝ᵥ (M *ᵥ w n) = ∑ b, u b * (M *ᵥ w n) b := rfl
      _ = ∑ b, (∑ S, u b * M.blockOn C b S * w n S +
          u b * ∑ S, (if S ∈ C then 0 else M b S * w n S)) :=
        Finset.sum_congr rfl fun b _ => e1 b
      _ = _ := by rw [Finset.sum_add_distrib, e2]
  constructor
  · rw [← key]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hD.up n b) (hunn b)
  · rw [← key]
    have : u ⬝ᵥ (M *ᵥ w n) - ∑ b, u b * (K * θ ^ n * rowSupportSum M (w n) b ^ 2) =
        ∑ b, u b * ((M *ᵥ w n) b - K * θ ^ n * rowSupportSum M (w n) b ^ 2) := by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (by linarith [hD.low n b]) (hunn b)

/-- **The class follows its mass**: on a class with fixed vectors `u`, `v`, `u ⬝ v = 1`, and block
powers tending to `v uᵀ`, if the class is bounded at a scale `s` with `s (n+1) / s n → 1` and
`θ ^ n s n → 0`, the orbit at the outside neighbours of the class vanishes at that scale, and
`(u ⬝ w n) / s n → ℓ`, then `w n c / s n → ℓ v c` on the class. Here `w` is a near-linear orbit of
`M`, `u` vanishes off `C` and every `s n` is positive. -/
theorem IsNearLinearOrbit.tendsto_div_of_class {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ)
    {C : Set V} {u v : V → ℝ} (hu0 : ∀ i, i ∉ C → u i = 0)
    (hum : u ᵥ* M.blockOn C = u) (hvm : M.blockOn C *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hpow : ∀ a b, Tendsto (fun k => (M.blockOn C ^ k) a b) atTop (𝓝 (v a * u b)))
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hsr : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1))
    (hθs : Tendsto (fun n => θ ^ n * s n) atTop (𝓝 0))
    {A : ℝ} (hA : ∀ n, ∀ c ∈ C, w n c ≤ A * s n)
    (hout : ∀ c ∈ C, ∀ S, S ∉ C → M c S ≠ 0 → Tendsto (fun n => w n S / s n) atTop (𝓝 0))
    {ℓ : ℝ} (ha : Tendsto (fun n => u ⬝ᵥ w n / s n) atTop (𝓝 ℓ)) {c : V} (hc : c ∈ C) :
    Tendsto (fun n => w n c / s n) atTop (𝓝 (ℓ * v c)) := by
  classical
  have hMnn := hD.nonneg
  have hw0 := hD.w_nonneg
  obtain ⟨P, hP⟩ : ∃ P : Matrix V V ℝ, P = M.blockOn C := ⟨_, rfl⟩
  rw [← hP] at hum hvm hpow
  obtain ⟨x, hx⟩ : ∃ x : ℕ → V → ℝ, ∀ n b, x n b = if b ∈ C then w n b else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hxC : ∀ n b, b ∈ C → x n b = w n b := fun n b hb => by rw [hx, if_pos hb]
  have hxN : ∀ n b, b ∉ C → x n b = 0 := fun n b hb => by rw [hx, if_neg hb]
  obtain ⟨φ, hφd⟩ : ∃ φ : ℕ → V → ℝ, ∀ n, φ n = x (n + 1) - P *ᵥ x n := ⟨_, fun _ => rfl⟩
  have hrec : ∀ n, x (n + 1) = P *ᵥ x n + φ n := fun n => by rw [hφd]; abel
  obtain ⟨f, hf⟩ : ∃ f : ℕ → V → ℝ, ∀ n b, f n b = ∑ S, if S ∈ C then 0 else M b S * w n S :=
    ⟨_, fun _ _ => rfl⟩
  have hMw : ∀ n b, b ∈ C → (M *ᵥ w n) b = (P *ᵥ x n) b + f n b := fun n b hb => by
    rw [hf]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ C
    · rw [hP, Matrix.blockOn_of_mem hb hS, hxC n S hS, if_pos hS, add_zero]
    · rw [hP, Matrix.blockOn_of_notMem_right hS, if_neg hS, zero_mul, zero_add]
  have hφC : ∀ n b, b ∈ C → φ n b = f n b - ((M *ᵥ w n) b - w (n + 1) b) := fun n b hb => by
    rw [hφd, Pi.sub_apply, hxC _ b hb, hMw n b hb]; ring
  have hφN : ∀ n b, b ∉ C → φ n b = 0 := fun n b hb => by
    rw [hφd, Pi.sub_apply, hxN _ b hb]
    have : (P *ᵥ x n) b = 0 := Finset.sum_eq_zero fun S _ => by
      change P b S * x n S = 0
      rw [hP, Matrix.blockOn_of_notMem_left hb, zero_mul]
    rw [this, sub_zero]
  have hft : ∀ b ∈ C, Tendsto (fun n => f n b / s n) atTop (𝓝 0) := fun b hb => by
    have h0 : Tendsto (fun n => ∑ S, if S ∈ C then 0 else M b S * (w n S / s n)) atTop
        (𝓝 (∑ _S : V, (0 : ℝ))) :=
      tendsto_finsetSum _ fun S _ => by
        by_cases hS : S ∈ C
        · simp only [hS, if_true]; exact tendsto_const_nhds
        · simp only [hS, if_false]
          by_cases hM0 : M b S = 0
          · simp only [hM0, zero_mul]; exact tendsto_const_nhds
          · have := (hout b hb S hS hM0).const_mul (M b S)
            rwa [mul_zero] at this
    rw [Finset.sum_const_zero] at h0
    refine h0.congr fun n => ?_
    rw [hf, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · rw [zero_div]
    · rw [mul_div_assoc]
  obtain ⟨G, hG0, hG⟩ := exists_rowSupportSum_le (M := M) hs hA fun b hb S hS hM0 => by
    obtain ⟨c, hc⟩ := (hout b hb S hS hM0).bddAbove_range
    refine ⟨c, fun n => ?_⟩
    have h1 : w n S / s n ≤ c := hc (Set.mem_range_self n)
    rwa [div_le_iff₀ (hs n)] at h1
  have hr : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 1) := by
    have := hsr.inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.congr fun n => by rw [inv_div]
  have hφ : ∀ b, Tendsto (fun n => φ n b / s (n + 1)) atTop (𝓝 0) := fun b => by
    by_cases hb : b ∈ C
    · have hup : Tendsto (fun n => s n / s (n + 1) * (f n b / s n)) atTop (𝓝 0) := by
        have := hr.mul (hft b hb)
        rwa [mul_zero] at this
      have hlo : Tendsto (fun n => s n / s (n + 1) * (f n b / s n) -
          s n / s (n + 1) * (K * G ^ 2 * (θ ^ n * s n))) atTop (𝓝 0) := by
        have h1 := hr.mul (hθs.const_mul (K * G ^ 2))
        rw [mul_zero, mul_zero] at h1
        have := hup.sub h1
        rwa [sub_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun n => ?_) (fun n => ?_)
      · change s n / s (n + 1) * (f n b / s n) - s n / s (n + 1) * (K * G ^ 2 * (θ ^ n * s n)) ≤
          φ n b / s (n + 1)
        have h1 := hD.low n b
        have h2 : rowSupportSum M (w n) b ^ 2 ≤ (s n * G) ^ 2 :=
          pow_le_pow_left₀ (rowSupportSum_nonneg (hw0 n) b) (hG n b hb) 2
        have h3 : f n b - K * θ ^ n * (s n * G) ^ 2 ≤ φ n b := by
          rw [hφC n b hb]
          have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hD.K_nonneg (pow_nonneg hD.θ_pos.le n))
          linarith
        have h4 := div_le_div_of_nonneg_right h3 (hs (n + 1)).le
        have e : (f n b - K * θ ^ n * (s n * G) ^ 2) / s (n + 1) =
            s n / s (n + 1) * (f n b / s n) - s n / s (n + 1) * (K * G ^ 2 * (θ ^ n * s n)) := by
          have := (hs n).ne'
          field_simp
        rwa [e] at h4
      · change φ n b / s (n + 1) ≤ s n / s (n + 1) * (f n b / s n)
        have h3 : φ n b ≤ f n b := by
          rw [hφC n b hb]; linarith [hD.up n b]
        have h4 := div_le_div_of_nonneg_right h3 (hs (n + 1)).le
        have e : f n b / s (n + 1) = s n / s (n + 1) * (f n b / s n) := by
          have := (hs n).ne'
          field_simp
        rwa [e] at h4
    · simp only [hφN _ b hb, zero_div]; exact tendsto_const_nhds
  have hB : ∀ n b, |x n b| ≤ |A| * s n := fun n b => by
    by_cases hb : b ∈ C
    · rw [hxC n b hb, abs_of_nonneg (hw0 n b)]
      exact (hA n b hb).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (hs n).le)
    · rw [hxN n b hb, abs_zero]; exact mul_nonneg (abs_nonneg _) (hs n).le
  have hux : ∀ n, u ⬝ᵥ x n = u ⬝ᵥ w n := fun n => Finset.sum_congr rfl fun b _ => by
    by_cases hb : b ∈ C
    · rw [hxC n b hb]
    · rw [hu0 b hb, zero_mul, zero_mul]
  have h := tendsto_apply_div_of_pow_tendsto_vecMulVec hvm hum huv hpow hs hrec hr hφ hB (ℓ := ℓ)
    (by simpa only [hux] using ha) c
  refine h.congr fun n => ?_
  rw [hxC n c hc]

omit [DecidableEq V] in
/-- On a set of indices where `u` is positive, the orbit is bounded by a multiple of its mass
`u ⬝ w n`. Here `w` and `u` are nonnegative. -/
theorem IsNearLinearOrbit.exists_forall_le_mul_dotProduct {w : ℕ → V → ℝ} (hw0 : ∀ n S, 0 ≤ w n S)
    {C : Set V} {u : V → ℝ}
    (hu : ∀ i ∈ C, 0 < u i) (hunn : ∀ i, 0 ≤ u i) :
    ∃ Ui : ℝ, 0 ≤ Ui ∧ ∀ n, ∀ c ∈ C, w n c ≤ Ui * (u ⬝ᵥ w n) := by
  classical
  refine ⟨∑ b, (if b ∈ C then (u b)⁻¹ else 0), Finset.sum_nonneg fun b _ => by
    split_ifs with hb
    · exact (inv_pos.2 (hu b hb)).le
    · exact le_rfl, fun n c hc => ?_⟩
  have ha0 : 0 ≤ u ⬝ᵥ w n := Finset.sum_nonneg fun b _ => mul_nonneg (hunn b) (hw0 n b)
  have h1 : u c * w n c ≤ u ⬝ᵥ w n :=
    Finset.single_le_sum (f := fun b => u b * w n b)
      (fun b _ => mul_nonneg (hunn b) (hw0 n b)) (Finset.mem_univ c)
  have h2 : (u c)⁻¹ ≤ ∑ b, (if b ∈ C then (u b)⁻¹ else 0) := by
    have := Finset.single_le_sum (f := fun b => if b ∈ C then (u b)⁻¹ else 0)
      (fun b _ => by
        split_ifs with hb
        · exact (inv_pos.2 (hu b hb)).le
        · exact le_rfl) (Finset.mem_univ c)
    simpa only [if_pos hc] using this
  calc w n c = (u c)⁻¹ * (u c * w n c) := by
        rw [← mul_assoc, inv_mul_cancel₀ (hu c hc).ne', one_mul]
    _ ≤ (u c)⁻¹ * (u ⬝ᵥ w n) := mul_le_mul_of_nonneg_left h1 (inv_pos.2 (hu c hc)).le
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 ha0

/-- **A class with a geometrically small orbit outside.** For `u` positive on the class, block
powers tending to `v uᵀ` and the orbit at the outside neighbours of the class bounded by `K₁ r ^ n`,
`r < 1`, every index `c` of the class with `w n c` bounded below by a positive number has a positive
limit. Here `w` is a near-linear orbit of `M`, `u` vanishes off `C`, the block of `M` on `C` fixes
`u` from the left and `v` from the right, `u ⬝ v = 1`, `K₁ ≥ 0` and `0 ≤ r`. -/
theorem IsNearLinearOrbit.exists_tendsto_of_geometric_outside {M : Matrix V V ℝ} {w : ℕ → V → ℝ}
    {K θ : ℝ} (hD : IsNearLinearOrbit M w K θ)
    {C : Set V} {u v : V → ℝ} (hu : ∀ i ∈ C, 0 < u i) (hu0 : ∀ i, i ∉ C → u i = 0)
    (hum : u ᵥ* M.blockOn C = u) (hvm : M.blockOn C *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hpow : ∀ a b, Tendsto (fun k => (M.blockOn C ^ k) a b) atTop (𝓝 (v a * u b)))
    {K₁ r : ℝ} (hK₁ : 0 ≤ K₁) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hgeo : ∀ c ∈ C, ∀ S, S ∉ C → M c S ≠ 0 → ∀ n, w n S ≤ K₁ * r ^ n)
    {c : V} (hc : c ∈ C) {δ : ℝ} (hδ : 0 < δ) (hpos : ∀ n, δ ≤ w n c) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun n => w n c) atTop (𝓝 κ) := by
  classical
  have hMnn := hD.nonneg
  have hw0 := hD.w_nonneg
  have hunn : ∀ i, 0 ≤ u i := fun i => by
    by_cases hi : i ∈ C
    · exact (hu i hi).le
    · rw [hu0 i hi]
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ n, a n = u ⬝ᵥ w n := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    rw [ha]; exact Finset.sum_nonneg fun b _ => mul_nonneg (hunn b) (hw0 n b)
  obtain ⟨Fo, hFo⟩ : ∃ Fo : ℕ → ℝ, ∀ n, Fo n =
      ∑ b, u b * ∑ S, (if S ∈ C then 0 else M b S * w n S) := ⟨_, fun _ => rfl⟩
  obtain ⟨Er, hEr⟩ : ∃ Er : ℕ → ℝ, ∀ n, Er n =
      ∑ b, u b * (K * θ ^ n * rowSupportSum M (w n) b ^ 2) := ⟨_, fun _ => rfl⟩
  have hinc : ∀ n, a (n + 1) ≤ a n + Fo n ∧ a n + Fo n - Er n ≤ a (n + 1) := fun n => by
    rw [ha, ha, hFo, hEr]; exact dotProduct_succ_bounds hD hunn hu0 hum n
  -- the forcing is geometrically small
  obtain ⟨U₁, hU₁⟩ : ∃ U₁ : ℝ, U₁ = (∑ b, u b * ∑ S, M b S) * K₁ := ⟨_, rfl⟩
  have hU₁0 : 0 ≤ U₁ := by
    rw [hU₁]
    exact mul_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hunn b)
      (Finset.sum_nonneg fun S _ => hMnn b S)) hK₁
  have hFo0 : ∀ n, 0 ≤ Fo n := fun n => by
    rw [hFo]
    refine Finset.sum_nonneg fun b _ => mul_nonneg (hunn b) (Finset.sum_nonneg fun S _ => ?_)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hMnn b S) (hw0 n S)
  have hFole : ∀ n, Fo n ≤ U₁ * r ^ n := fun n => by
    rw [hFo, hU₁, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b ∈ C
    · rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hunn b)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : S ∈ C
      · rw [if_pos hS]
        exact mul_nonneg (hMnn b S) (mul_nonneg hK₁ (pow_nonneg hr0 n))
      · rw [if_neg hS]
        by_cases hM0 : M b S = 0
        · rw [hM0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hgeo b hb S hS hM0 n) (hMnn b S)
    · simp [hu0 b hb]
  -- the mass is bounded
  have h1r : 0 < 1 - r := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = U₁ / (1 - r) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg hU₁0 h1r.le
  have hqU : U₁ = q * (1 - r) := by rw [hq, div_mul_cancel₀ _ h1r.ne']
  have hab : ∀ n, a n + q * r ^ n ≤ a 0 + q := fun n => by
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih =>
      have h1 := (hinc n).1
      have h2 := hFole n
      have e : U₁ * r ^ n = q * r ^ n - q * r ^ (n + 1) := by rw [hqU, pow_succ]; ring
      linarith
  have habd : ∀ n, a n ≤ a 0 + q := fun n =>
    le_trans (le_add_of_nonneg_right (mul_nonneg hq0 (pow_nonneg hr0 n))) (hab n)
  obtain ⟨Ui, hUi0, hUi⟩ := exists_forall_le_mul_dotProduct hw0 hu hunn
  have hA : ∀ n, ∀ c ∈ C, w n c ≤ Ui * (a 0 + q) * (fun _ : ℕ => (1 : ℝ)) n := fun n c hc => by
    rw [mul_one]
    refine (hUi n c hc).trans (mul_le_mul_of_nonneg_left ?_ hUi0)
    rw [← ha]; exact habd n
  -- the entries read from the class are bounded
  obtain ⟨G, hG0, hG⟩ :=
    exists_rowSupportSum_le (M := M) (s := fun _ => (1 : ℝ)) (fun _ => one_pos) hA
    fun b hb S hS hM0 => ⟨K₁, fun n => by
      rw [mul_one]
      exact (hgeo b hb S hS hM0 n).trans
        (mul_le_of_le_one_right hK₁ (pow_le_one₀ hr0 hr1.le))⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : ℝ, U₂ = (∑ b, u b) * (K * G ^ 2) := ⟨_, rfl⟩
  have hU₂0 : 0 ≤ U₂ := by
    rw [hU₂]
    exact mul_nonneg (Finset.sum_nonneg fun b _ => hunn b)
      (mul_nonneg hD.K_nonneg (sq_nonneg G))
  have hEr0 : ∀ n, 0 ≤ Er n := fun n => by
    rw [hEr]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hunn b)
      (mul_nonneg (mul_nonneg hD.K_nonneg (pow_nonneg hD.θ_pos.le n)) (sq_nonneg _))
  have hErle : ∀ n, Er n ≤ U₂ * θ ^ n := fun n => by
    rw [hEr, hU₂, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b ∈ C
    · have h2 : rowSupportSum M (w n) b ^ 2 ≤ G ^ 2 := by
        have := hG n b hb
        rw [one_mul] at this
        exact pow_le_pow_left₀ (rowSupportSum_nonneg (hw0 n) b) this 2
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hD.K_nonneg (pow_nonneg hD.θ_pos.le n))
      have h4 := mul_le_mul_of_nonneg_left h3 (hunn b)
      calc u b * (K * θ ^ n * rowSupportSum M (w n) b ^ 2) ≤ u b * (K * θ ^ n * G ^ 2) := h4
        _ = u b * (K * G ^ 2) * θ ^ n := by ring
    · rw [hu0 b hb, zero_mul, zero_mul, zero_mul]
  -- the mass converges
  have hsum : Summable fun n => a (n + 1) - a n := by
    refine Summable.of_norm_bounded (g := fun n => U₁ * r ^ n + U₂ * θ ^ n)
      (((summable_geometric_of_lt_one hr0 hr1).mul_left U₁).add
        ((summable_geometric_of_lt_one hD.θ_pos.le hD.θ_lt).mul_left U₂)) fun n => ?_
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hinc n
    have h2 := hFole n
    have h3 := hErle n
    have h4 := hFo0 n
    have h5 := hEr0 n
    have h6 : 0 ≤ U₁ * r ^ n := mul_nonneg hU₁0 (pow_nonneg hr0 n)
    have h7 : 0 ≤ U₂ * θ ^ n := mul_nonneg hU₂0 (pow_nonneg hD.θ_pos.le n)
    constructor <;> linarith [h1.1, h1.2]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Tendsto a atTop (𝓝 ℓ) := by
    refine ⟨a 0 + ∑' n, (a (n + 1) - a n), ?_⟩
    have h1 := hsum.hasSum.tendsto_sum_nat.const_add (a 0)
    refine h1.congr fun n => ?_
    rw [Finset.sum_range_sub]
    ring
  -- the direction
  have hθ1 : Tendsto (fun n => θ ^ n * (fun _ : ℕ => (1 : ℝ)) n) atTop (𝓝 0) := by
    simp only [mul_one]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hD.θ_pos.le hD.θ_lt
  have hout : ∀ c ∈ C, ∀ S, S ∉ C → M c S ≠ 0 →
      Tendsto (fun n => w n S / (fun _ : ℕ => (1 : ℝ)) n) atTop (𝓝 0) := fun b hb S hS hM0 => by
    simp only [div_one]
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul K₁
    rw [mul_zero] at h1
    exact squeeze_zero (fun n => hw0 n S) (fun n => hgeo b hb S hS hM0 n) h1
  have hcore :=
    tendsto_div_of_class hD hu0 hum hvm huv hpow (s := fun _ => (1 : ℝ)) (fun _ => one_pos)
    (by simp) hθ1 hA hout (ℓ := ℓ) (by simpa only [div_one, ← ha] using hℓ) hc
  simp only [div_one] at hcore
  exact ⟨ℓ * v c, lt_of_lt_of_le hδ (ge_of_tendsto' hcore hpos), hcore⟩

open scoped Classical in
/-- **A class above limits at one binomial scale.** If the orbit at the outside neighbours of the
class has limits `lam` at the scale `C(n + j, j)`, then every index `c` of the class has the limit
`g v c` at the scale `C(n + j + 1, j + 1)`, `g = Σ_b u_b Σ_{S ∉ C} M b S lam S` the forcing from
outside. Here `w` is a near-linear orbit of `M`, `u` is positive on `C` and zero off it, the block
of `M` on `C` fixes `u` from the left and `v` from the right, `u ⬝ v = 1`, and the powers of the
block tend to `v uᵀ`. -/
theorem IsNearLinearOrbit.tendsto_div_binomScale_succ {M : Matrix V V ℝ} {w : ℕ → V → ℝ}
    {K θ : ℝ} (hD : IsNearLinearOrbit M w K θ)
    {C : Set V} {u v : V → ℝ} (hu : ∀ i ∈ C, 0 < u i) (hu0 : ∀ i, i ∉ C → u i = 0)
    (hum : u ᵥ* M.blockOn C = u) (hvm : M.blockOn C *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hpow : ∀ a b, Tendsto (fun k => (M.blockOn C ^ k) a b) atTop (𝓝 (v a * u b)))
    (j : ℕ) {lam : V → ℝ}
    (hlam : ∀ c ∈ C, ∀ S, S ∉ C → M c S ≠ 0 →
      Tendsto (fun n => w n S / Real.binomScale j n) atTop (𝓝 (lam S)))
    {c : V} (hc : c ∈ C) :
    Tendsto (fun n => w n c / Real.binomScale (j + 1) n) atTop
      (𝓝 ((∑ b, u b * ∑ S, (if S ∈ C then 0 else M b S * lam S)) * v c)) := by
  have hMnn := hD.nonneg
  have hw0 := hD.w_nonneg
  have hunn : ∀ i, 0 ≤ u i := fun i => by
    by_cases hi : i ∈ C
    · exact (hu i hi).le
    · rw [hu0 i hi]
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ n, a n = u ⬝ᵥ w n := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    rw [ha]; exact Finset.sum_nonneg fun b _ => mul_nonneg (hunn b) (hw0 n b)
  obtain ⟨Fo, hFo⟩ : ∃ Fo : ℕ → ℝ, ∀ n, Fo n =
      ∑ b, u b * ∑ S, (if S ∈ C then 0 else M b S * w n S) := ⟨_, fun _ => rfl⟩
  obtain ⟨Er, hEr⟩ : ∃ Er : ℕ → ℝ, ∀ n, Er n =
      ∑ b, u b * (K * θ ^ n * rowSupportSum M (w n) b ^ 2) := ⟨_, fun _ => rfl⟩
  have hinc : ∀ n, a (n + 1) ≤ a n + Fo n ∧ a n + Fo n - Er n ≤ a (n + 1) := fun n => by
    rw [ha, ha, hFo, hEr]; exact dotProduct_succ_bounds hD hunn hu0 hum n
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ∑ b, u b * ∑ S, (if S ∈ C then 0 else M b S * lam S) :=
    ⟨_, rfl⟩
  rw [← hg]
  -- the forcing at the scale `Real.binomScale j`
  have hFt : Tendsto (fun n => Fo n / Real.binomScale j n) atTop (𝓝 g) := by
    rw [hg]
    have h0 : Tendsto
      (fun n => ∑ b, u b * ∑ S, (if S ∈ C then 0 else M b S * (w n S / Real.binomScale j n)))
        atTop (𝓝 (∑ b, u b * ∑ S, (if S ∈ C then 0 else M b S * lam S))) := by
      refine tendsto_finsetSum _ fun b _ => ?_
      by_cases hb : b ∈ C
      · refine (tendsto_finsetSum _ fun S _ => ?_).const_mul (u b)
        by_cases hS : S ∈ C
        · simp only [hS, if_true]; exact tendsto_const_nhds
        · simp only [hS, if_false]
          by_cases hM0 : M b S = 0
          · simp only [hM0, zero_mul]; exact tendsto_const_nhds
          · exact (hlam b hb S hS hM0).const_mul (M b S)
      · simp only [hu0 b hb, zero_mul]; exact tendsto_const_nhds
    refine h0.congr fun n => ?_
    rw [hFo, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · rw [zero_div]
    · rw [mul_div_assoc]
  have hFo0 : ∀ n, 0 ≤ Fo n := fun n => by
    rw [hFo]
    refine Finset.sum_nonneg fun b _ => mul_nonneg (hunn b) (Finset.sum_nonneg fun S _ => ?_)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hMnn b S) (hw0 n S)
  obtain ⟨Fb, hFb0, hFb⟩ : ∃ Fb : ℝ, 0 ≤ Fb ∧ ∀ n, Fo n ≤ Fb * Real.binomScale j n := by
    obtain ⟨c, hc⟩ := hFt.bddAbove_range
    refine ⟨max c 0, le_max_right _ _, fun n => ?_⟩
    have h1 : Fo n / Real.binomScale j n ≤ max c 0 :=
      (hc (Set.mem_range_self n)).trans (le_max_left c 0)
    rwa [div_le_iff₀ (Real.binomScale_pos j n)] at h1
  -- the mass is of order `Real.binomScale (j + 1)`
  have hab : ∀ n, a n ≤ a 0 + Fb * ∑ i ∈ Finset.range n, Real.binomScale j i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [(hinc n).1, hFb n]
  have habd : ∀ n, a n ≤ (a 0 + Fb) * Real.binomScale (j + 1) n := fun n => by
    have h1 := mul_le_mul_of_nonneg_left (Real.sum_range_binomScale_le j n) hFb0
    have h2 : a 0 ≤ a 0 * Real.binomScale (j + 1) n :=
      le_mul_of_one_le_right (ha0 0) (Real.one_le_binomScale _ n)
    have h3 := hab n
    rw [add_mul]
    linarith
  obtain ⟨Ui, hUi0, hUi⟩ := exists_forall_le_mul_dotProduct hw0 hu hunn
  have hA : ∀ n, ∀ c ∈ C, w n c ≤ Ui * (a 0 + Fb) * Real.binomScale (j + 1) n := fun n c hc => by
    rw [mul_assoc]
    refine (hUi n c hc).trans (mul_le_mul_of_nonneg_left ?_ hUi0)
    rw [← ha]; exact habd n
  -- the entries read from the class are of order `Real.binomScale (j + 1)`
  obtain ⟨G, hG0, hG⟩ :=
    exists_rowSupportSum_le (M := M) (Real.binomScale_pos (j + 1)) hA fun b hb S hS hM0 => by
    obtain ⟨c, hc⟩ := (hlam b hb S hS hM0).bddAbove_range
    refine ⟨max c 0, fun n => ?_⟩
    have h1 : w n S / Real.binomScale j n ≤ max c 0 :=
      (hc (Set.mem_range_self n)).trans (le_max_left c 0)
    rw [div_le_iff₀ (Real.binomScale_pos j n)] at h1
    exact h1.trans
      (mul_le_mul_of_nonneg_left (Real.binomScale_le_binomScale_succ j n) (le_max_right _ _))
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : ℝ, U₂ = (∑ b, u b) * (K * G ^ 2) := ⟨_, rfl⟩
  have hEr0 : ∀ n, 0 ≤ Er n := fun n => by
    rw [hEr]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hunn b)
      (mul_nonneg (mul_nonneg hD.K_nonneg (pow_nonneg hD.θ_pos.le n)) (sq_nonneg _))
  have hErle : ∀ n, Er n ≤ U₂ * (θ ^ n * Real.binomScale (j + 1) n ^ 2) := fun n => by
    rw [hEr, hU₂, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : b ∈ C
    · have h2 : rowSupportSum M (w n) b ^ 2 ≤ (Real.binomScale (j + 1) n * G) ^ 2 :=
        pow_le_pow_left₀ (rowSupportSum_nonneg (hw0 n) b) (hG n b hb) 2
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hD.K_nonneg (pow_nonneg hD.θ_pos.le n))
      have h4 := mul_le_mul_of_nonneg_left h3 (hunn b)
      calc u b * (K * θ ^ n * rowSupportSum M (w n) b ^ 2)
          ≤ u b * (K * θ ^ n * (Real.binomScale (j + 1) n * G) ^ 2) := h4
        _ = u b * (K * G ^ 2) * (θ ^ n * Real.binomScale (j + 1) n ^ 2) := by ring
    · rw [hu0 b hb, zero_mul, zero_mul, zero_mul]
  -- the increments at the scale `Real.binomScale j`
  have hEt : Tendsto (fun n => Er n / Real.binomScale j n) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_binomScale_sq_div hD.θ_pos hD.θ_lt j).const_mul U₂
    rw [mul_zero] at h1
    refine squeeze_zero (fun n => div_nonneg (hEr0 n) (Real.binomScale_pos j n).le) (fun n => ?_) h1
    rw [div_le_iff₀ (Real.binomScale_pos j n)]
    have e : U₂ * (θ ^ n * (Real.binomScale (j + 1) n ^ 2 / Real.binomScale j n)) *
      Real.binomScale j n =
        U₂ * (θ ^ n * Real.binomScale (j + 1) n ^ 2) := by
      have := (Real.binomScale_pos j n).ne'
      field_simp
    rw [e]
    exact hErle n
  have hdt : Tendsto (fun n => (a (n + 1) - a n) / Real.binomScale j n) atTop (𝓝 g) := by
    have hlo := hFt.sub hEt
    rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hFt (fun n => ?_) (fun n => ?_)
    · change Fo n / Real.binomScale j n - Er n / Real.binomScale j n ≤
        (a (n + 1) - a n) / Real.binomScale j n
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [(hinc n).2]) (Real.binomScale_pos j n).le
    · change (a (n + 1) - a n) / Real.binomScale j n ≤ Fo n / Real.binomScale j n
      exact div_le_div_of_nonneg_right (by linarith [(hinc n).1]) (Real.binomScale_pos j n).le
  have hat := Real.tendsto_div_binomScale_succ_of_sub j hdt
  -- the indices outside the class are invisible at the scale `Real.binomScale (j + 1)`
  have hout : ∀ c ∈ C, ∀ S, S ∉ C → M c S ≠ 0 →
      Tendsto (fun n => w n S / Real.binomScale (j + 1) n) atTop (𝓝 0) := fun b hb S hS hM0 => by
    have h1 := (hlam b hb S hS hM0).mul (Real.tendsto_binomScale_div_binomScale_succ j)
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    have := (Real.binomScale_pos j n).ne'
    field_simp
  exact tendsto_div_of_class hD hu0 hum hvm huv hpow (Real.binomScale_pos (j + 1))
    (Real.tendsto_binomScale_succ_div (j + 1))
    (Real.tendsto_pow_mul_binomScale hD.θ_pos hD.θ_lt (j + 1)) hA hout
      (by simpa only [← ha] using hat) hc

/-- After `k` steps the orbit is at most `M ^ k` applied to it. Here `w` is a near-linear orbit of
`M`. -/
theorem IsNearLinearOrbit.iterate_le {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ)
    (k n : ℕ) (R : V) : w (n + k) R ≤ (M ^ k *ᵥ w n) R := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (hD.up (n + k) R).trans (Matrix.mulVec_mono hD.nonneg (fun S => ih S) R)

/-- For `S` reached from `R` in `k` steps, `rowSupportSum M x S` is at most
`rowSupportSum (M ^ (k + 1)) x R`. Here `M` and `x` are nonnegative. -/
theorem rowSupportSum_le_rowSupportSum_pow_succ {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) {k : ℕ} {R S : V} (hRS : (M ^ k) R S ≠ 0) :
    rowSupportSum M x S ≤ rowSupportSum (M ^ (k + 1)) x R := by
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hSX : M S X = 0
  · rw [if_pos hSX]
    split_ifs
    · exact le_rfl
    · exact hx X
  · have h1 : 0 < (M ^ k) R S := lt_of_le_of_ne (Matrix.pow_apply_nonneg hM k R S) (Ne.symm hRS)
    have h2 : 0 < (M ^ 1) S X := by
      rw [pow_one]; exact lt_of_le_of_ne (hM S X) (Ne.symm hSX)
    have h3 := Matrix.pow_add_apply_pos hM h1 h2
    rw [if_neg hSX, if_neg h3.ne']

/-- `rowSupportSum` for `M ^ k` at time `n + 1` is at most a multiple of `rowSupportSum` for
`M ^ (k + 1)` at time `n`. Here `w` is a near-linear orbit of `M`. -/
theorem IsNearLinearOrbit.rowSupportSum_pow_succ_le {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ) (k n : ℕ) (R : V) :
    rowSupportSum (M ^ k) (w (n + 1)) R ≤ (∑ S, ∑ X, M S X) * rowSupportSum (M ^ (k + 1)) (w n) R :=
      by
  have hM := hD.nonneg
  have hw0 := hD.w_nonneg
  obtain ⟨t, ht⟩ : ∃ t : V → ℝ, ∀ X, t X = if (M ^ (k + 1)) R X = 0 then 0 else w n X :=
    ⟨_, fun _ => rfl⟩
  have ht0 : ∀ X, 0 ≤ t X := fun X => by
    rw [ht]; split_ifs
    · exact le_rfl
    · exact hw0 n X
  have hT : rowSupportSum (M ^ (k + 1)) (w n) R = ∑ X, t X :=
    Finset.sum_congr rfl fun X _ => (ht X).symm
  have htT : ∀ X, t X ≤ ∑ X, t X := fun X =>
    Finset.single_le_sum (fun X _ => ht0 X) (Finset.mem_univ X)
  rw [hT, Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  have hrow : ∑ X, M S X * t X ≤ (∑ X, M S X) * ∑ X, t X := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (htT X) (hM S X)
  refine le_trans ?_ hrow
  by_cases hRS : (M ^ k) R S = 0
  · rw [if_pos hRS]
    exact Finset.sum_nonneg fun X _ => mul_nonneg (hM S X) (ht0 X)
  · rw [if_neg hRS]
    refine (hD.up n S).trans (Finset.sum_le_sum fun X _ => ?_)
    change M S X * w n X ≤ M S X * t X
    by_cases hSX : M S X = 0
    · rw [hSX, zero_mul, zero_mul]
    · have h1 : 0 < (M ^ k) R S :=
        lt_of_le_of_ne (Matrix.pow_apply_nonneg hM k R S) (Ne.symm hRS)
      have h2 : 0 < (M ^ 1) S X := by
        rw [pow_one]; exact lt_of_le_of_ne (hM S X) (Ne.symm hSX)
      have h3 := Matrix.pow_add_apply_pos hM h1 h2
      rw [ht, if_neg h3.ne']

/-- The lower comparison after `k` steps: the shortfall from `M ^ k w n` is at most a multiple of
`θ ^ n` times the square of `rowSupportSum` for `M ^ k`. Here `w` is a near-linear orbit of `M`. -/
theorem IsNearLinearOrbit.exists_sub_iterate_le {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ)
    (k : ℕ) : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ n R,
      (M ^ k *ᵥ w n) R - w (n + k) R ≤ K' * θ ^ n * rowSupportSum (M ^ k) (w n) R ^ 2 := by
  have hM := hD.nonneg
  have hw0 := hD.w_nonneg
  have hK := hD.K_nonneg
  have hθ := hD.θ_pos.le
  induction k with
  | zero => exact ⟨0, le_rfl, fun n R => by simp⟩
  | succ k ih =>
    obtain ⟨K', hK', h⟩ := ih
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ∑ S, ∑ X, M S X := ⟨_, rfl⟩
    have hμ0 : 0 ≤ μ := by
      rw [hμ]; exact Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun X _ => hM S X
    obtain ⟨mk, hmk⟩ : ∃ mk : ℝ, mk = ∑ R, ∑ S, (M ^ k) R S := ⟨_, rfl⟩
    have hmk0 : 0 ≤ mk := by
      rw [hmk]
      exact Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun S _ =>
        Matrix.pow_apply_nonneg hM k R S
    refine ⟨K * mk + K' * θ * μ ^ 2, add_nonneg (mul_nonneg hK hmk0)
      (mul_nonneg (mul_nonneg hK' hθ) (sq_nonneg μ)), fun n R => ?_⟩
    obtain ⟨rs, hrs⟩ : ∃ rs : ℝ, rs = rowSupportSum (M ^ (k + 1)) (w n) R := ⟨_, rfl⟩
    have hrs0 : 0 ≤ rs := by rw [hrs]; exact rowSupportSum_nonneg (hw0 n) R
    rw [← hrs]
    have hθn : 0 ≤ θ ^ n := pow_nonneg hθ n
    -- the first bracket
    have h1 : (M ^ k *ᵥ (M *ᵥ w n)) R - (M ^ k *ᵥ w (n + 1)) R ≤ mk * (K * θ ^ n * rs ^ 2) := by
      have e : (M ^ k *ᵥ (M *ᵥ w n)) R - (M ^ k *ᵥ w (n + 1)) R =
          ∑ S, (M ^ k) R S * ((M *ᵥ w n) S - w (n + 1) S) := by
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [e]
      have hrow : ∑ S, (M ^ k) R S ≤ mk := by
        rw [hmk]
        exact Finset.single_le_sum (f := fun R => ∑ S, (M ^ k) R S)
          (fun R _ => Finset.sum_nonneg fun S _ => Matrix.pow_apply_nonneg hM k R S)
          (Finset.mem_univ R)
      have hc0 : 0 ≤ K * θ ^ n * rs ^ 2 := mul_nonneg (mul_nonneg hK hθn) (sq_nonneg rs)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hrow hc0)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hRS : (M ^ k) R S = 0
      · rw [hRS, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ((hD.low n S).trans ?_)
          (Matrix.pow_apply_nonneg hM k R S)
        have h2 : rowSupportSum M (w n) S ^ 2 ≤ rs ^ 2 := by
          rw [hrs]
          exact pow_le_pow_left₀ (rowSupportSum_nonneg (hw0 n) S)
            (rowSupportSum_le_rowSupportSum_pow_succ hM (hw0 n) hRS) 2
        exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hK hθn)
    -- the second bracket
    have h2 : (M ^ k *ᵥ w (n + 1)) R - w (n + 1 + k) R ≤ K' * θ * μ ^ 2 * (θ ^ n * rs ^ 2) := by
      refine (h (n + 1) R).trans ?_
      have h3 : rowSupportSum (M ^ k) (w (n + 1)) R ^ 2 ≤ (μ * rs) ^ 2 := by
        rw [hrs, hμ]
        exact pow_le_pow_left₀ (rowSupportSum_nonneg (hw0 (n + 1)) R)
          (hD.rowSupportSum_pow_succ_le k n R) 2
      calc K' * θ ^ (n + 1) * rowSupportSum (M ^ k) (w (n + 1)) R ^ 2
          ≤ K' * θ ^ (n + 1) * (μ * rs) ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg hK' (pow_nonneg hθ _))
        _ = K' * θ * μ ^ 2 * (θ ^ n * rs ^ 2) := by rw [pow_succ]; ring
    have e : (M ^ (k + 1) *ᵥ w n) R - w (n + (k + 1)) R =
        ((M ^ k *ᵥ (M *ᵥ w n)) R - (M ^ k *ᵥ w (n + 1)) R) +
          ((M ^ k *ᵥ w (n + 1)) R - w (n + 1 + k) R) := by
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      have e2 : n + (k + 1) = n + 1 + k := by omega
      rw [e2]
      ring
    rw [e]
    calc (M ^ k *ᵥ (M *ᵥ w n)) R - (M ^ k *ᵥ w (n + 1)) R +
          ((M ^ k *ᵥ w (n + 1)) R - w (n + 1 + k) R)
        ≤ mk * (K * θ ^ n * rs ^ 2) + K' * θ * μ ^ 2 * (θ ^ n * rs ^ 2) := add_le_add h1 h2
      _ = (K * mk + K' * θ * μ ^ 2) * θ ^ n * rs ^ 2 := by ring

/-- **The orbit along a residue class**: for `H > 0`, `m ↦ w (H m + r)` is a near-linear orbit of
`M ^ H` with rate `θ ^ H` and a constant independent of `r`. Here `w` is a near-linear orbit of `M`
with rate `θ`. -/
theorem IsNearLinearOrbit.pow {M : Matrix V V ℝ} {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit M w K θ) {H : ℕ}
    (hH : 0 < H) : ∃ K' : ℝ, ∀ r, IsNearLinearOrbit (M ^ H) (fun m => w (H * m + r)) K' (θ ^ H) :=
      by
  obtain ⟨K', hK', hlow⟩ := hD.exists_sub_iterate_le H
  refine ⟨K', fun r => ⟨Matrix.pow_apply_nonneg hD.nonneg H, fun m S => hD.w_nonneg _ S,
    fun m R => ?_, hK', pow_pos hD.θ_pos H, pow_lt_one₀ hD.θ_pos.le hD.θ_lt hH.ne',
    fun m R => ?_⟩⟩
  · have h1 := hD.iterate_le H (H * m + r) R
    have e : H * (m + 1) + r = H * m + r + H := by ring
    change w (H * (m + 1) + r) R ≤ (M ^ H *ᵥ w (H * m + r)) R
    rw [e]; exact h1
  · have h1 := hlow (H * m + r) R
    have e : H * (m + 1) + r = H * m + r + H := by ring
    change (M ^ H *ᵥ w (H * m + r)) R - w (H * (m + 1) + r) R ≤
      K' * (θ ^ H) ^ m * rowSupportSum (M ^ H) (w (H * m + r)) R ^ 2
    rw [e]
    refine h1.trans ?_
    have h2 : θ ^ (H * m + r) ≤ (θ ^ H) ^ m := by
      rw [pow_add, pow_mul]
      exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hD.θ_pos.le H) m)
        (pow_le_one₀ hD.θ_pos.le hD.θ_lt.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK') (sq_nonneg _)

/-- The orbit `n ↦ A ^ n x` of a nonnegative vector under a nonnegative matrix is near-linear,
with no defect. -/
theorem isNearLinearOrbit_pow_mulVec {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) :
    IsNearLinearOrbit A (fun n => A ^ n *ᵥ x) 0 (1 / 2) := by
  have e : ∀ n, A *ᵥ (A ^ n *ᵥ x) = A ^ (n + 1) *ᵥ x := fun n => by
    rw [Matrix.mulVec_mulVec, ← pow_succ']
  exact
    { nonneg := hA
      w_nonneg := fun n S => Finset.sum_nonneg fun T _ =>
        mul_nonneg (Matrix.pow_apply_nonneg hA n S T) (hx T)
      up := fun n R => le_of_eq (congrFun (e n) R).symm
      K_nonneg := le_rfl
      θ_pos := by norm_num
      θ_lt := by norm_num
      low := fun n R => by
        have := congrFun (e n) R
        simp only [this, sub_self, zero_mul, le_refl] }

/-- A matrix applied to one plus the indicator of an index `S` is its value on one plus its column
at `S`. -/
theorem mulVec_one_add_single (B : Matrix V V ℝ) (R S : V) :
    (B *ᵥ fun T => 1 + if T = S then (1 : ℝ) else 0) R = (B *ᵥ fun _ => (1 : ℝ)) R + B R S := by
  simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Matrix
