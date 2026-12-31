/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.RealAction
public import PricedGrammars.Classical.NonnegKernel.Transpose
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.DoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Classical.NonnegKernel.ScaledKernel

/-!
# A bounded Perron vector under a Doeblin condition: the left eigenvector and the limit of powers

Let `K` be a nonnegative kernel on an arbitrary index type `ι` with a bounded Perron vector
`K v = ρ v`, `0 < a ≤ v ≤ b < ∞` (`NonnegKernel.BoundedPerronVector`), `ρ < ∞`, and a Doeblin
condition `(Dn)`: `K^n(i, j) ≥ c 𝔡(j)` (`NonnegKernel.IsDoeblin`). Kesten's kernel
`Kes = diag(v)⁻¹ K diag(v) / ρ` is stochastic and inherits `(Dn)`, so Doeblin's theorem
(`NonnegKernel.IsDoeblin.exists_transpose_smul_eq` and its companions) applies to it. Read back on
`K`:
* `K` has a left eigenvector `u` at `ρ`, `u K = ρ u`, normalised by `Σ u v = 1`, summable, and
  unique under that normalisation; `u v` is the invariant law of `Kes`;
* the normalised powers converge geometrically, uniformly in the row:
  `(K^m y)(i) = ρ^m (v i ⟨u, y⟩ + O(g^m ‖y‖_∞))` with `g < 1`, for bounded `y`;
* the convergence norm at every index where `u` is positive is `ρ`, the kernel is R-recurrent
  there and its return masses are eventually positive;
* on an irreducible kernel `u` is positive everywhere, the convergence norm is `ρ` at every index
  and the kernel is R-positive.

## Main results

* `NonnegKernel.BoundedPerronVector.radius_ne_zero` — under `(Dn)` the eigenvalue is nonzero.
* `NonnegKernel.BoundedPerronVector.isDoeblin_kestenKernel` — Kesten's kernel satisfies `(Dn)`
  with the same `n` and `𝔡`; needs `ρ < ∞`.
* `NonnegKernel.BoundedPerronVector.transpose_kestenKernel_smul_mul_eq_iff` — `u` is a left
  eigenvector of `K` at `ρ` iff `u v` is invariant under Kesten's kernel; needs `0 < ρ < ∞`.
* `NonnegKernel.BoundedPerronVector.exists_transpose_smul_eq` — a left eigenvector `u` with
  `Σ u v = 1`, `Σ u < ∞` and `u > 0` on the support of `𝔡`; needs `ρ < ∞` and `(Dn)`.
* `NonnegKernel.BoundedPerronVector.eq_of_transpose_smul_eq` — uniqueness of the normalised left
  eigenvector; needs `ρ < ∞` and `(Dn)`.
* `NonnegKernel.BoundedPerronVector.exists_pow_smul_le_add` — the two-sided uniform bound
  `|(K^m y)(i) - ρ^m v i ⟨u, y⟩| ≤ ρ^m C g^m B` for `0 ≤ y ≤ B`, with `C < ∞`, `g < 1`
  independent of `y`, `m`, `i` and of the normalised `u`; needs `ρ < ∞` and `(Dn)`.
* `NonnegKernel.BoundedPerronVector.exists_abs_realAction_pow_sub_le` — the same for real `y`
  with `|y| ≤ B`, through the real action `NonnegKernel.realAction` (meaningful for every `m`).
* `NonnegKernel.BoundedPerronVector.convergenceNorm_eq_radius`,
  `NonnegKernel.BoundedPerronVector.isRRecurrent`,
  `NonnegKernel.BoundedPerronVector.eventually_pow_apply_self_ne_zero` — at an index `o` with
  `u o ≠ 0`: the convergence norm is `ρ`, `K` is R-recurrent at `o`, and `K^m(o, o) ≠ 0` for every
  large `m`; needs `ρ < ∞` and `(Dn)`.
* `NonnegKernel.BoundedPerronVector.ne_zero_of_isIrreducible`,
  `NonnegKernel.BoundedPerronVector.convergenceNorm_eq_radius_of_isIrreducible`,
  `NonnegKernel.BoundedPerronVector.isRPositive` — for irreducible `K`, `ρ < ∞` and `(Dn)`: `u` is
  positive at every index, the convergence norm is `ρ` at every index (the row growth rate is `ρ` by
  `NonnegKernel.BoundedPerronVector.rowGrowthRate_eq`), and `K` is R-positive at every index.
* `NonnegKernel.BoundedPerronVector.tsum_ne_top_of_transpose_smul_eq` — with a Doeblin condition
  and a finite eigenvalue, the normalised left eigenvector is summable.
* `NonnegKernel.BoundedPerronVector.exists_le_toReal_vec_and_toReal_vec_le` — a bounded Perron
  vector, read in `ℝ`, lies between two constants, the lower one positive.

## Modeling decisions

* **The left eigenvector is not a definition.** The statements take any `u` with
  `transpose K • u = ρ • u` and `Σ u v = 1`; existence and uniqueness are theorems, so every such
  `u` is the one built from the invariant law of Kesten's kernel.
* **Values in `[0, ∞]`, and the real form.** The uniform convergence is stated for
  `y : ι → [0, ∞]` bounded by `B`, as the pair of inequalities
  `(K^m y)(i) ≤ ρ^m (v i ⟨u, y⟩ + C g^m B)` and `ρ^m v i ⟨u, y⟩ ≤ (K^m y)(i) + ρ^m C g^m B`, and
  for real `y` with `|y| ≤ B` through `NonnegKernel.realAction`, with `⟨u, y⟩` the real series
  `Σ_j (u j).toReal * y j` (summable, since `u` is).
* **Hypotheses.** `ρ < ∞` is assumed (`ρ = ∞` is allowed by
  `NonnegKernel.BoundedPerronVector`); `ρ ≠ 0` follows from `(Dn)`. Irreducibility is assumed
  only where it is needed: R-positivity and the rate at every index.

## Scope

Aperiodicity is given as eventual positivity of the return masses at an index where `u` is
positive, not as a statement about the period. Without irreducibility an index outside the
support of `u` may have a smaller convergence norm, and nothing is claimed there. No branching
process is constructed.

## References

H. Kesten, *Supercritical branching processes with countably many types and the size of random
Cantor sets*, 1989; D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J.
Math. 22 (1967); E. Nummelin, *General Irreducible Markov Chains and Non-negative Operators*,
Cambridge 1984.

## Tags

Perron vector, Doeblin condition, Kesten's kernel, left eigenvector, R-positivity, uniform
ergodicity, convergence norm
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace ENNReal

/-- A series of terms eventually at least `ε ≠ 0` diverges. -/
theorem tsum_eq_top_of_eventually_le {x : ℕ → ℝ≥0∞} {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (h : ∀ᶠ m in atTop, ε ≤ x m) : ∑' m, x m = ⊤ := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ε := (ENNReal.tsum_const_eq_top_of_ne_zero hε).symm
    _ ≤ ∑' m, x (m + M) := ENNReal.tsum_le_tsum fun m => hM _ (by omega)
    _ ≤ ∑' m, x m := ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective M) x

/-- **A rate along multiples, as a geometric rate**: for `θ < 1` and `n ≥ 1` there are `C < ∞`
and `g < 1` with `θ^(m / n) ≤ C g^m` for every `m`. -/
theorem exists_pow_div_le_mul_pow {θ : ℝ≥0∞} (hθ : θ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C g : ℝ≥0∞, C ≠ ⊤ ∧ g < 1 ∧ ∀ m, θ ^ (m / n) ≤ C * g ^ m := by
  have hnpos : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set g := max (θ ^ (1 / (n : ℝ))) 2⁻¹ with hg
  have hg1 : g < 1 := max_lt (ENNReal.rpow_lt_one hθ hnpos) ENNReal.one_half_lt_one
  have hg0 : g ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (le_max_right _ _)).ne'
  have hgtop : g ≠ ⊤ := (hg1.trans ENNReal.one_lt_top).ne
  have hθg : θ ≤ g ^ n := by
    calc θ = (θ ^ (1 / (n : ℝ))) ^ n := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div,
            inv_mul_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)), ENNReal.rpow_one]
      _ ≤ g ^ n := pow_le_pow_left' (le_max_left _ _) n
  have hgn0 : g ^ n ≠ 0 := pow_ne_zero n hg0
  have hgntop : g ^ n ≠ ⊤ := ENNReal.pow_ne_top hgtop
  refine ⟨(g ^ n)⁻¹, g, ENNReal.inv_ne_top.2 hgn0, hg1, fun m => ?_⟩
  have hmod : g ^ n ≤ g ^ (m % n) :=
    pow_le_pow_right_of_le_one' hg1.le (Nat.mod_lt m (by omega)).le
  calc θ ^ (m / n) ≤ (g ^ n) ^ (m / n) := pow_le_pow_left' hθg _
    _ = (g ^ n)⁻¹ * (g ^ n * g ^ (n * (m / n))) := by
        rw [← pow_mul, ← mul_assoc, ENNReal.inv_mul_cancel hgn0 hgntop, one_mul]
    _ ≤ (g ^ n)⁻¹ * (g ^ (m % n) * g ^ (n * (m / n))) := by gcongr
    _ = (g ^ n)⁻¹ * g ^ m := by rw [← pow_add, Nat.mod_add_div]

/-- Two finite numbers within a finite `e` of each other in both directions are within `e` as
real numbers. -/
theorem abs_toReal_sub_le_of_le_add {a b e : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (he : e ≠ ⊤)
    (h₁ : a ≤ b + e) (h₂ : b ≤ a + e) : |a.toReal - b.toReal| ≤ e.toReal := by
  have h₁' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, he⟩) h₁
  have h₂' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, he⟩) h₂
  rw [ENNReal.toReal_add hb he] at h₁'
  rw [ENNReal.toReal_add ha he] at h₂'
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end ENNReal

namespace NonnegKernel

namespace BoundedPerronVector

variable {ι : Type*} {K : NonnegKernel ι} (P : K.BoundedPerronVector) {n : ℕ} {c : ℝ≥0∞}
  {𝔡 : PMF ι}

/-- A bounded Perron vector, read in `ℝ`, lies between two constants, the lower one positive. -/
theorem exists_le_toReal_vec_and_toReal_vec_le (P : K.BoundedPerronVector) :
    ∃ a b : ℝ≥0, 0 < a ∧ (∀ i, (a : ℝ) ≤ (P.vec i).toReal) ∧ ∀ i, (P.vec i).toReal ≤ b := by
  obtain ⟨a, ha0, ha⟩ := P.lower
  obtain ⟨b, hb⟩ := P.upper
  exact ⟨a, b, ha0, fun i => by simpa using ENNReal.toReal_mono (P.vec_ne_top i) (ha i),
    fun i => by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hb i)⟩

/-- **Under a Doeblin condition the eigenvalue of a bounded Perron vector is nonzero.** -/
theorem radius_ne_zero (hD : K.IsDoeblin n c 𝔡) : P.radius ≠ 0 := by
  intro h0
  obtain ⟨j, hj⟩ := 𝔡.support_nonempty
  have hj' : 𝔡 j ≠ 0 := (PMF.mem_support_iff 𝔡 j).1 hj
  have hpow := congrFun (P.pow_smul_vec n) j
  rw [Pi.smul_apply, smul_eq_mul, h0, zero_pow (by have := hD.1; omega), zero_mul] at hpow
  have hle : (K ^ n) j j * P.vec j ≤ (K ^ n • P.vec) j := by
    rw [NonnegKernel.smul_apply]
    exact ENNReal.le_tsum (f := fun l => (K ^ n) j l * P.vec l) j
  rw [hpow, nonpos_iff_eq_zero, mul_eq_zero] at hle
  rcases hle with h | h
  · have hc := hD.2.2 j j
    rw [h, nonpos_iff_eq_zero, mul_eq_zero] at hc
    rcases hc with h1 | h1
    · exact hD.2.1.ne' h1
    · exact hj' h1
  · exact (P.vec_pos j).ne' h

/-- The powers of Kesten's kernel: `Kes^m(i, j) = K^m(i, j) v j / (v i ρ^m)`. Here `v` is a bounded
Perron vector of `K` of value `ρ`. -/
theorem pow_kestenKernel_apply (m : ℕ) (i j : ι) :
    (kestenKernel K P.radius P.vec ^ m) i j =
      (P.radius ^ m)⁻¹ * ((K ^ m) i j * P.vec j / P.vec i) := by
  rw [kestenKernel, smul_pow, doobTransform_pow (fun i => (P.vec_pos i).ne') P.vec_ne_top,
    smul_kernel_apply, doobTransform_apply, ENNReal.inv_pow]

/-- The return masses of `K` and of Kesten's kernel differ by the factor `ρ^m`. Here `K` has a
bounded Perron vector of value `ρ`, with `0 < ρ < ∞`. -/
theorem pow_apply_self_eq (h0 : P.radius ≠ 0) (hρ : P.radius ≠ ⊤) (m : ℕ) (o : ι) :
    (K ^ m) o o = P.radius ^ m * (kestenKernel K P.radius P.vec ^ m) o o := by
  rw [pow_kestenKernel_apply, mul_div_assoc,
    ENNReal.div_self (P.vec_pos o).ne' (P.vec_ne_top o), mul_one, ← mul_assoc,
    ENNReal.mul_inv_cancel (pow_ne_zero m h0) (ENNReal.pow_ne_top hρ), one_mul]

/-- **Kesten's kernel inherits the Doeblin condition** with the same `n` and `𝔡`. Here `K` has a
bounded Perron vector of value `ρ < ∞`. -/
theorem isDoeblin_kestenKernel (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡) :
    ∃ c' : ℝ≥0∞, (kestenKernel K P.radius P.vec).IsDoeblin n c' 𝔡 := by
  obtain ⟨a, ha0, ha⟩ := P.lower
  obtain ⟨b, hb⟩ := P.upper
  refine ⟨(P.radius ^ n)⁻¹ * c * a / b, hD.1, ?_, fun i j => ?_⟩
  · refine ENNReal.div_pos_iff.2 ⟨?_, ENNReal.coe_ne_top⟩
    refine mul_ne_zero (mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top hρ))
      hD.2.1.ne') ?_
    exact_mod_cast ha0.ne'
  · rw [pow_kestenKernel_apply]
    calc (P.radius ^ n)⁻¹ * c * a / b * 𝔡 j
        = (P.radius ^ n)⁻¹ * (c * 𝔡 j * a * (b : ℝ≥0∞)⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (P.radius ^ n)⁻¹ * ((K ^ n) i j * P.vec j * (P.vec i)⁻¹) := by
          gcongr
          · exact hD.2.2 i j
          · exact ha j
          · exact hb i
      _ = (P.radius ^ n)⁻¹ * ((K ^ n) i j * P.vec j / P.vec i) := by rw [div_eq_mul_inv]

/-- Kesten's kernel acting on the measure `u v` is `ρ⁻¹ v` times `K` acting on `u`. Here `v` is a
bounded Perron vector of `K` of value `ρ`. -/
theorem transpose_kestenKernel_smul_mul (u : ι → ℝ≥0∞) (j : ι) :
    (transpose (kestenKernel K P.radius P.vec) • fun i => u i * P.vec i) j =
      P.radius⁻¹ * P.vec j * (transpose K • u) j := by
  simp only [NonnegKernel.smul_apply, transpose_apply, kestenKernel_apply]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  calc P.radius⁻¹ * (K i j * P.vec j / P.vec i) * (u i * P.vec i)
      = P.radius⁻¹ * P.vec j * (K i j * u i) * ((P.vec i)⁻¹ * P.vec i) := by
        rw [div_eq_mul_inv]; ring
    _ = P.radius⁻¹ * P.vec j * (K i j * u i) := by
        rw [ENNReal.inv_mul_cancel (P.vec_pos i).ne' (P.vec_ne_top i), mul_one]

/-- **Left eigenvectors of `K` are the invariant measures of Kesten's kernel**, divided by `v`:
`u K = ρ u` iff `u v` is invariant under Kesten's kernel, for `0 < ρ < ∞`. Here `v` is a bounded
Perron vector of `K` of value `ρ`. -/
theorem transpose_kestenKernel_smul_mul_eq_iff (h0 : P.radius ≠ 0) (hρ : P.radius ≠ ⊤)
    (u : ι → ℝ≥0∞) :
    (transpose (kestenKernel K P.radius P.vec) • fun i => u i * P.vec i) =
        (fun i => u i * P.vec i) ↔ transpose K • u = P.radius • u := by
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    rw [P.transpose_kestenKernel_smul_mul] at hj
    rw [Pi.smul_apply, smul_eq_mul]
    have hv0 := (P.vec_pos j).ne'
    have hvt := P.vec_ne_top j
    calc (transpose K • u) j
        = (P.radius * P.radius⁻¹) * ((P.vec j)⁻¹ * P.vec j) * (transpose K • u) j := by
          rw [ENNReal.mul_inv_cancel h0 hρ, ENNReal.inv_mul_cancel hv0 hvt, one_mul, one_mul]
      _ = P.radius * (P.vec j)⁻¹ * (P.radius⁻¹ * P.vec j * (transpose K • u) j) := by ring
      _ = P.radius * u j * ((P.vec j)⁻¹ * P.vec j) := by rw [hj]; ring
      _ = P.radius * u j := by rw [ENNReal.inv_mul_cancel hv0 hvt, mul_one]
  · intro h
    funext j
    rw [P.transpose_kestenKernel_smul_mul, h, Pi.smul_apply, smul_eq_mul]
    calc P.radius⁻¹ * P.vec j * (P.radius * u j)
        = (P.radius⁻¹ * P.radius) * (u j * P.vec j) := by ring
      _ = u j * P.vec j := by rw [ENNReal.inv_mul_cancel h0 hρ, one_mul]

/-- Kesten's kernel is stochastic under a Doeblin condition and `ρ < ∞`. Here `ρ` is the value of a
bounded Perron vector of `K`. -/
theorem tsum_kestenKernel_of_isDoeblin (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡) (i : ι) :
    ∑' j, kestenKernel K P.radius P.vec i j = 1 :=
  tsum_kestenKernel P (P.radius_ne_zero hD) hρ i

/-- **The summable left eigenvector**: for a kernel `K` with a bounded Perron vector `v` of value
`ρ`, under the Doeblin condition `(Dn)` and `ρ < ∞` there is `u` with `u K = ρ u`, `Σ u v = 1`, `Σ u
< ∞`, and `u j ≠ 0` wherever `𝔡 j ≠ 0`. -/
theorem exists_transpose_smul_eq (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡) :
    ∃ u : ι → ℝ≥0∞, transpose K • u = P.radius • u ∧ ∑' i, u i * P.vec i = 1 ∧
      ∑' i, u i ≠ ⊤ ∧ ∀ j, 𝔡 j ≠ 0 → u j ≠ 0 := by
  have h0 := P.radius_ne_zero hD
  have hKes := P.tsum_kestenKernel_of_isDoeblin hρ hD
  obtain ⟨c', hD'⟩ := P.isDoeblin_kestenKernel hρ hD
  obtain ⟨π, hπ⟩ := hD'.exists_transpose_smul_eq hKes
  have hcancel : ∀ i, π i / P.vec i * P.vec i = π i := fun i =>
    ENNReal.div_mul_cancel (P.vec_pos i).ne' (P.vec_ne_top i)
  refine ⟨fun i => π i / P.vec i, ?_, ?_, ?_, fun j hj => ?_⟩
  · refine (P.transpose_kestenKernel_smul_mul_eq_iff h0 hρ _).1 ?_
    simp only [hcancel]
    exact hπ
  · simp only [hcancel]
    exact PMF.tsum_coe π
  · obtain ⟨a, ha0, ha⟩ := P.lower
    refine ne_top_of_le_ne_top (b := ∑' i, π i * (a : ℝ≥0∞)⁻¹) ?_ ?_
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact ENNReal.inv_ne_top.2 (by exact_mod_cast ha0.ne')
    · exact ENNReal.tsum_le_tsum fun i => by
        rw [div_eq_mul_inv]
        exact mul_le_mul_right (ENNReal.inv_le_inv.2 (ha i)) _
  · have hle := hD'.mul_le_of_transpose_smul_eq hπ (PMF.tsum_coe π) j
    have hπj : π j ≠ 0 := by
      intro h
      rw [h, nonpos_iff_eq_zero, mul_eq_zero] at hle
      rcases hle with h1 | h1
      · exact hD'.2.1.ne' h1
      · exact hj h1
    exact ENNReal.div_ne_zero.2 ⟨hπj, P.vec_ne_top j⟩

/-- **Uniqueness of the normalised left eigenvector**: for a kernel with a bounded Perron vector `v`
of value `ρ`, under the Doeblin condition `(Dn)` and `ρ < ∞`, two left eigenvectors `u`, `w` at `ρ`
with `Σ u v = Σ w v = 1` are equal. -/
theorem eq_of_transpose_smul_eq (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡)
    {u w : ι → ℝ≥0∞} (hu : transpose K • u = P.radius • u) (hw : transpose K • w = P.radius • w)
    (hu1 : ∑' i, u i * P.vec i = 1) (hw1 : ∑' i, w i * P.vec i = 1) : u = w := by
  have h0 := P.radius_ne_zero hD
  obtain ⟨c', hD'⟩ := P.isDoeblin_kestenKernel hρ hD
  have heq := hD'.eq_of_transpose_smul_eq (P.tsum_kestenKernel_of_isDoeblin hρ hD)
    ((P.transpose_kestenKernel_smul_mul_eq_iff h0 hρ u).2 hu)
    ((P.transpose_kestenKernel_smul_mul_eq_iff h0 hρ w).2 hw) (hu1.trans hw1.symm)
    (by rw [hw1]; exact ENNReal.one_ne_top)
  funext i
  have hi := congrFun heq i
  rw [← ENNReal.mul_div_cancel_right (a := u i) (P.vec_pos i).ne' (P.vec_ne_top i), hi,
    ENNReal.mul_div_cancel_right (P.vec_pos i).ne' (P.vec_ne_top i)]

/-- The action of `K^m` read through Kesten's kernel: `(K^m y)(i) = ρ^m v i (Kes^m (y / v))(i)`.
Here `v` is a bounded Perron vector of `K` of value `ρ`, with `0 < ρ < ∞`. -/
theorem pow_smul_eq_mul_pow_kestenKernel_smul (h0 : P.radius ≠ 0) (hρ : P.radius ≠ ⊤)
    (y : ι → ℝ≥0∞) (m : ℕ) (i : ι) :
    (K ^ m • y) i = P.radius ^ m * P.vec i *
      (kestenKernel K P.radius P.vec ^ m • fun j => y j / P.vec j) i := by
  simp only [NonnegKernel.smul_apply, pow_kestenKernel_apply]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hr0 : P.radius ^ m ≠ 0 := pow_ne_zero m h0
  have hrt : P.radius ^ m ≠ ⊤ := ENNReal.pow_ne_top hρ
  calc (K ^ m) i j * y j
      = (P.radius ^ m * (P.radius ^ m)⁻¹) * (P.vec i * (P.vec i)⁻¹) *
          ((P.vec j)⁻¹ * P.vec j) * ((K ^ m) i j * y j) := by
        rw [ENNReal.mul_inv_cancel hr0 hrt,
          ENNReal.mul_inv_cancel (P.vec_pos i).ne' (P.vec_ne_top i),
          ENNReal.inv_mul_cancel (P.vec_pos j).ne' (P.vec_ne_top j), one_mul, one_mul, one_mul]
    _ = P.radius ^ m * P.vec i *
          ((P.radius ^ m)⁻¹ * ((K ^ m) i j * P.vec j / P.vec i) * (y j / P.vec j)) := by
        simp only [div_eq_mul_inv]; ring

/-- **Uniform geometric convergence of the normalised powers, at the Doeblin rate**: under `(Dn)`
and `ρ < ∞` there are `C < ∞` and `θ < 1` such that for every normalised left eigenvector `u`, every
`y ≤ B`, every `m` and `i`, `(K^m y)(i)` and `ρ^m v i ⟨u, y⟩` differ by at most `ρ^m C θ^(m / n) B`.
Here `v` is a bounded Perron vector of `K` of value `ρ`. -/
theorem exists_pow_smul_le_add_pow_div (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡) :
    ∃ C θ : ℝ≥0∞, C ≠ ⊤ ∧ θ < 1 ∧ ∀ u : ι → ℝ≥0∞, transpose K • u = P.radius • u →
      ∑' i, u i * P.vec i = 1 → ∀ (y : ι → ℝ≥0∞) (B : ℝ≥0∞), (∀ j, y j ≤ B) → ∀ m i,
        (K ^ m • y) i ≤
          P.radius ^ m * (P.vec i * ∑' j, u j * y j + C * θ ^ (m / n) * B) ∧
        P.radius ^ m * (P.vec i * ∑' j, u j * y j) ≤
          (K ^ m • y) i + P.radius ^ m * (C * θ ^ (m / n) * B) := by
  have h0 := P.radius_ne_zero hD
  have hKes := P.tsum_kestenKernel_of_isDoeblin hρ hD
  obtain ⟨c', hD'⟩ := P.isDoeblin_kestenKernel hρ hD
  obtain ⟨a, ha0, ha⟩ := P.lower
  obtain ⟨b, hb⟩ := P.upper
  have ha0' : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha0.ne'
  refine ⟨b * (a : ℝ≥0∞)⁻¹, 1 - c',
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.2 ha0'),
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hD'.2.1.ne',
    fun u hu hu1 y B hy m i => ?_⟩
  have hπ := (P.transpose_kestenKernel_smul_mul_eq_iff h0 hρ u).2 hu
  have hf : ∀ j, y j / P.vec j ≤ B * (a : ℝ≥0∞)⁻¹ := fun j => by
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_div (hy j) (ha j)
  have hpair : ∑' j, u j * P.vec j * (y j / P.vec j) = ∑' j, u j * y j := tsum_congr fun j => by
    rw [mul_assoc, mul_comm (P.vec j), ENNReal.div_mul_cancel (P.vec_pos j).ne' (P.vec_ne_top j)]
  have hup := hD'.pow_smul_le_add hKes hπ hu1 hf m i
  have hlo := hD'.le_pow_smul_add hKes hπ hu1 hf m i
  rw [hpair] at hup hlo
  have hK := P.pow_smul_eq_mul_pow_kestenKernel_smul h0 hρ y m i
  set X := (kestenKernel K P.radius P.vec ^ m • fun j => y j / P.vec j) i
  set E := (1 - c') ^ (m / n)
  set U := ∑' j, u j * y j
  have herr : P.vec i * (B * (a : ℝ≥0∞)⁻¹ * E) ≤ b * (a : ℝ≥0∞)⁻¹ * E * B := by
    calc P.vec i * (B * (a : ℝ≥0∞)⁻¹ * E) ≤ b * (B * (a : ℝ≥0∞)⁻¹ * E) :=
          mul_le_mul_left (hb i) _
      _ = b * (a : ℝ≥0∞)⁻¹ * E * B := by ring
  constructor
  · rw [hK, mul_assoc]
    refine mul_le_mul_right ?_ _
    calc P.vec i * X ≤ P.vec i * (U + B * (a : ℝ≥0∞)⁻¹ * E) := mul_le_mul_right hup _
      _ = P.vec i * U + P.vec i * (B * (a : ℝ≥0∞)⁻¹ * E) := mul_add _ _ _
      _ ≤ P.vec i * U + b * (a : ℝ≥0∞)⁻¹ * E * B := add_le_add_right herr _
  · rw [hK, mul_assoc, ← mul_add]
    refine mul_le_mul_right ?_ _
    calc P.vec i * U ≤ P.vec i * (X + B * (a : ℝ≥0∞)⁻¹ * E) := mul_le_mul_right hlo _
      _ = P.vec i * X + P.vec i * (B * (a : ℝ≥0∞)⁻¹ * E) := mul_add _ _ _
      _ ≤ P.vec i * X + b * (a : ℝ≥0∞)⁻¹ * E * B := add_le_add_right herr _

/-- **Uniform geometric convergence of the normalised powers**: for a kernel `K` with a bounded
Perron vector `v` of value `ρ`, under the Doeblin condition `(Dn)` and `ρ < ∞` there are `C < ∞` and
`g < 1` such that for every normalised left eigenvector `u`, every `y ≤ B`, every `m` and `i`, `(K^m
y)(i)` and `ρ^m v i ⟨u, y⟩` differ by at most `ρ^m C g^m B`. -/
theorem exists_pow_smul_le_add (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡) :
    ∃ C g : ℝ≥0∞, C ≠ ⊤ ∧ g < 1 ∧ ∀ u : ι → ℝ≥0∞, transpose K • u = P.radius • u →
      ∑' i, u i * P.vec i = 1 → ∀ (y : ι → ℝ≥0∞) (B : ℝ≥0∞), (∀ j, y j ≤ B) → ∀ m i,
        (K ^ m • y) i ≤ P.radius ^ m * (P.vec i * ∑' j, u j * y j + C * g ^ m * B) ∧
        P.radius ^ m * (P.vec i * ∑' j, u j * y j) ≤
          (K ^ m • y) i + P.radius ^ m * (C * g ^ m * B) := by
  obtain ⟨C₁, θ, hC₁, hθ, h⟩ := P.exists_pow_smul_le_add_pow_div hρ hD
  obtain ⟨C₂, g, hC₂, hg, hθg⟩ := ENNReal.exists_pow_div_le_mul_pow hθ hD.1
  refine ⟨C₁ * C₂, g, ENNReal.mul_ne_top hC₁ hC₂, hg, fun u hu hu1 y B hy m i => ?_⟩
  have hle : C₁ * θ ^ (m / n) * B ≤ C₁ * C₂ * g ^ m * B := by
    calc C₁ * θ ^ (m / n) * B ≤ C₁ * (C₂ * g ^ m) * B := by gcongr; exact hθg m
      _ = C₁ * C₂ * g ^ m * B := by ring
  obtain ⟨h1, h2⟩ := h u hu hu1 y B hy m i
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

/-- Kesten's return masses at an index where the invariant law is positive are eventually at least
half of it. Here `K` has a bounded Perron vector of value `ρ < ∞` and satisfies a Doeblin condition
`(Dn)`. -/
theorem eventually_le_pow_kestenKernel_apply_self (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡)
    {u : ι → ℝ≥0∞} (hu : transpose K • u = P.radius • u) (hu1 : ∑' i, u i * P.vec i = 1)
    {o : ι} (ho : u o ≠ 0) :
    ∀ᶠ m in atTop, u o * P.vec o / 2 ≤ (kestenKernel K P.radius P.vec ^ m) o o := by
  have h0 := P.radius_ne_zero hD
  have hKes := P.tsum_kestenKernel_of_isDoeblin hρ hD
  obtain ⟨c', hD'⟩ := P.isDoeblin_kestenKernel hρ hD
  have hπ := (P.transpose_kestenKernel_smul_mul_eq_iff h0 hρ u).2 hu
  set π : ι → ℝ≥0∞ := fun i => u i * P.vec i
  have hπo : π o ≠ 0 := mul_ne_zero ho (P.vec_pos o).ne'
  have hπotop : π o ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (hu1 ▸ ENNReal.le_tsum (f := π) o)
  have hθ : 1 - c' < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hD'.2.1.ne'
  have hlim : Tendsto (fun m : ℕ => (1 - c') ^ (m / n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 hθ).comp
      (Nat.tendsto_div_const_atTop (by have := hD'.1; omega))
  have hhalf : (0 : ℝ≥0∞) < π o / 2 := ENNReal.div_pos hπo ENNReal.ofNat_ne_top
  filter_upwards [hlim.eventually (gt_mem_nhds hhalf)] with m hm
  have hsum := hD'.tsum_tsub_pow_apply_le hKes hπ hu1 m o
  have hterm : π o - (kestenKernel K P.radius P.vec ^ m) o o ≤ (1 - c') ^ (m / n) :=
    (ENNReal.le_tsum (f := fun j => π j - (kestenKernel K P.radius P.vec ^ m) o j) o).trans hsum
  have h1 : π o ≤ (kestenKernel K P.radius P.vec ^ m) o o + π o / 2 :=
    tsub_le_iff_left.1 (hterm.trans hm.le)
  have h2 : π o / 2 + π o / 2 ≤ (kestenKernel K P.radius P.vec ^ m) o o + π o / 2 := by
    rwa [ENNReal.add_halves]
  exact ENNReal.le_of_add_le_add_right (ENNReal.div_ne_top hπotop two_ne_zero) h2

/-- **The local rate is the Perron value `ρ`** at an index `o` where a normalised left eigenvector
is positive: `convergenceNorm K o = ρ`, for a kernel `K` with a bounded Perron vector, under the
Doeblin condition `(Dn)` and `ρ < ∞`. -/
theorem convergenceNorm_eq_radius (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡)
    {u : ι → ℝ≥0∞} (hu : transpose K • u = P.radius • u) (hu1 : ∑' i, u i * P.vec i = 1)
    {o : ι} (ho : u o ≠ 0) : convergenceNorm K o = P.radius := by
  have h0 := P.radius_ne_zero hD
  have hKes := P.tsum_kestenKernel_of_isDoeblin hρ hD
  have hev := P.eventually_le_pow_kestenKernel_apply_self hρ hD hu hu1 ho
  have hπo : u o * P.vec o / 2 ≠ 0 :=
    (ENNReal.div_pos (mul_ne_zero ho (P.vec_pos o).ne') ENNReal.ofNat_ne_top).ne'
  have hπotop : u o * P.vec o / 2 ≠ ⊤ := by
    refine ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) two_ne_zero
    exact hu1 ▸ ENNReal.le_tsum (f := fun i => u i * P.vec i) o
  have hlo : ∀ᶠ m : ℕ in atTop, ((u o * P.vec o / 2) * P.radius ^ m) ^ (1 / (m : ℝ)) ≤
      ((K ^ m) o o) ^ (1 / (m : ℝ)) := by
    filter_upwards [hev] with m hm
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [P.pow_apply_self_eq h0 hρ, mul_comm]
    exact mul_le_mul_right hm _
  have hup : ∀ᶠ m : ℕ in atTop, ((K ^ m) o o) ^ (1 / (m : ℝ)) ≤
      (1 * P.radius ^ m) ^ (1 / (m : ℝ)) := by
    refine Eventually.of_forall fun m => ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [P.pow_apply_self_eq h0 hρ, one_mul]
    refine mul_le_of_le_one_right' ?_
    exact (ENNReal.le_tsum (f := fun j => (kestenKernel K P.radius P.vec ^ m) o j) o).trans
      (tsum_pow_apply_eq_one hKes m o).le
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ENNReal.tendsto_mul_pow_rpow_one_div hπo hπotop P.radius)
    (ENNReal.tendsto_mul_pow_rpow_one_div one_ne_zero ENNReal.one_ne_top P.radius) hlo hup
  exact h.limsup_eq

/-- **Eventual positivity of the return masses** at an index where a normalised left eigenvector is
positive, for a kernel with a bounded Perron vector of value `ρ`, under the Doeblin condition `(Dn)`
and `ρ < ∞`. -/
theorem eventually_pow_apply_self_ne_zero (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡)
    {u : ι → ℝ≥0∞} (hu : transpose K • u = P.radius • u) (hu1 : ∑' i, u i * P.vec i = 1)
    {o : ι} (ho : u o ≠ 0) : ∀ᶠ m in atTop, (K ^ m) o o ≠ 0 := by
  have h0 := P.radius_ne_zero hD
  filter_upwards [P.eventually_le_pow_kestenKernel_apply_self hρ hD hu hu1 ho] with m hm
  rw [P.pow_apply_self_eq h0 hρ]
  refine mul_ne_zero (pow_ne_zero m h0) (ne_of_gt (lt_of_lt_of_le ?_ hm))
  exact ENNReal.div_pos (mul_ne_zero ho (P.vec_pos o).ne') ENNReal.ofNat_ne_top

/-- **R-recurrence** at an index where a normalised left eigenvector is positive, for a kernel with
a bounded Perron vector of value `ρ`, under the Doeblin condition `(Dn)` and `ρ < ∞`. -/
theorem isRRecurrent (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡)
    {u : ι → ℝ≥0∞} (hu : transpose K • u = P.radius • u) (hu1 : ∑' i, u i * P.vec i = 1)
    {o : ι} (ho : u o ≠ 0) : IsRRecurrent K o := by
  have h0 := P.radius_ne_zero hD
  rw [IsRRecurrent, isRTransient_iff_evalENNReal, not_not,
    P.convergenceNorm_eq_radius hρ hD hu hu1 ho, PowerSeries.evalENNReal_apply]
  have hterm : ∀ m, PowerSeries.coeff m (transitionSeries K o o) * P.radius⁻¹ ^ m =
      (kestenKernel K P.radius P.vec ^ m) o o := fun m => by
    rw [transitionSeries, PowerSeries.coeff_mk, P.pow_apply_self_eq h0 hρ, ← ENNReal.inv_pow,
      mul_comm, ← mul_assoc,
      ENNReal.inv_mul_cancel (pow_ne_zero m h0) (ENNReal.pow_ne_top hρ), one_mul]
  simp only [hterm]
  exact ENNReal.tsum_eq_top_of_eventually_le
    (ENNReal.div_pos (mul_ne_zero ho (P.vec_pos o).ne') ENNReal.ofNat_ne_top).ne'
    (P.eventually_le_pow_kestenKernel_apply_self hρ hD hu hu1 ho)

/-- A normalised left eigenvector is somewhere positive. -/
theorem exists_ne_zero {u : ι → ℝ≥0∞} (hu1 : ∑' i, u i * P.vec i = 1) : ∃ o, u o ≠ 0 := by
  by_contra h
  have h' : ∀ o, u o = 0 := fun o => by
    by_contra h''
    exact h ⟨o, h''⟩
  simp [h'] at hu1

/-- **The local rate is the Perron value `ρ` at every index** of an irreducible kernel with a
bounded Perron vector, under the Doeblin condition `(Dn)` and `ρ < ∞`. -/
theorem convergenceNorm_eq_radius_of_isIrreducible (hK : K.IsIrreducible) (hρ : P.radius ≠ ⊤)
    (hD : K.IsDoeblin n c 𝔡) (o : ι) : convergenceNorm K o = P.radius := by
  obtain ⟨u, hu, hu1, -, -⟩ := P.exists_transpose_smul_eq hρ hD
  obtain ⟨o₀, ho₀⟩ := P.exists_ne_zero hu1
  rw [hK.convergenceNorm_eq o o₀]
  exact P.convergenceNorm_eq_radius hρ hD hu hu1 ho₀

/-- **The first-passage factorisation** of a normalised left eigenvector `u` and of `v` at an index
`o`: `u o · v o` times the mean return time at `o` is `1`, for an irreducible kernel with a bounded
Perron vector `v` of value `ρ`, under the Doeblin condition `(Dn)` and `ρ < ∞`. -/
theorem tsum_mul_eq_mul_meanReturnTime (hK : K.IsIrreducible) (hρ : P.radius ≠ ⊤)
    (hD : K.IsDoeblin n c 𝔡) {u : ι → ℝ≥0∞} (hu : transpose K • u = P.radius • u)
    (hu1 : ∑' i, u i * P.vec i = 1) (o : ι) :
    u o * P.vec o * meanReturnTime K o = 1 := by
  obtain ⟨o₀, ho₀⟩ := P.exists_ne_zero hu1
  have hrec : IsRRecurrent K o :=
    (hK.isRRecurrent_iff o₀ o).1 (P.isRRecurrent hρ hD hu hu1 ho₀)
  have hcn : convergenceNorm K o = P.radius :=
    P.convergenceNorm_eq_radius_of_isIrreducible hK hρ hD o
  have hcnt : convergenceNorm K o ≠ ⊤ := hcn ▸ hρ
  have hutop : ∀ i, u i ≠ ⊤ := fun i => by
    intro h
    have hle : u i * P.vec i ≤ 1 := hu1 ▸ ENNReal.le_tsum (f := fun i => u i * P.vec i) i
    rw [h, ENNReal.top_mul (P.vec_pos i).ne'] at hle
    exact absurd hle (by simp)
  have hv := hK.eq_smul_firstPassageVector hcnt hrec P.vec_ne_top (by rw [hcn, P.eq])
  have hu' := hK.eq_smul_firstPassageVector_transpose hcnt hrec hutop (by rw [hcn, hu])
  rw [meanReturnTime_eq_tsum hrec, ← ENNReal.tsum_mul_left, ← hu1]
  refine tsum_congr fun i => ?_
  conv_rhs => rw [congrFun hu' i, congrFun hv i]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **A normalised left eigenvector is positive at every index** of an irreducible kernel with a
bounded Perron vector of value `ρ`, under the Doeblin condition `(Dn)` and `ρ < ∞`. -/
theorem ne_zero_of_isIrreducible (hK : K.IsIrreducible) (hρ : P.radius ≠ ⊤)
    (hD : K.IsDoeblin n c 𝔡) {u : ι → ℝ≥0∞} (hu : transpose K • u = P.radius • u)
    (hu1 : ∑' i, u i * P.vec i = 1) (o : ι) : u o ≠ 0 := by
  intro h
  have := P.tsum_mul_eq_mul_meanReturnTime hK hρ hD hu hu1 o
  rw [h, zero_mul, zero_mul] at this
  exact zero_ne_one this

/-- **R-positivity**: an irreducible kernel with a bounded Perron vector at `ρ < ∞` and a Doeblin
condition is R-positive at every index. -/
theorem isRPositive (hK : K.IsIrreducible) (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡)
    (o : ι) : IsRPositive K o := by
  obtain ⟨u, hu, hu1, -, -⟩ := P.exists_transpose_smul_eq hρ hD
  refine ⟨P.isRRecurrent hρ hD hu hu1 (P.ne_zero_of_isIrreducible hK hρ hD hu hu1 o), ?_⟩
  intro htop
  have := P.tsum_mul_eq_mul_meanReturnTime hK hρ hD hu hu1 o
  rw [htop, ENNReal.mul_top (mul_ne_zero (P.ne_zero_of_isIrreducible hK hρ hD hu hu1 o)
    (P.vec_pos o).ne')] at this
  exact ENNReal.top_ne_one this

/-- **The left fixed vector is summable**: with a bounded Perron vector `v` at a finite
eigenvalue `ρ` and a Doeblin condition, a vector `u` with `uK = ρ u` and `⟨u, v⟩ = 1` has
finite total mass. -/
theorem tsum_ne_top_of_transpose_smul_eq (P : K.BoundedPerronVector) (hρ : P.radius ≠ ⊤)
    {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF ι} (hD : K.IsDoeblin n c 𝔡) {u : ι → ℝ≥0∞}
    (hu : NonnegKernel.transpose K • u = P.radius • u) (huv : ∑' i, u i * P.vec i = 1) :
    ∑' i, u i ≠ ⊤ := by
  obtain ⟨u₀, hu₀, hu₀1, hu₀sum, -⟩ := P.exists_transpose_smul_eq hρ hD
  rwa [P.eq_of_transpose_smul_eq hρ hD hu hu₀ huv hu₀1]

/-- **Uniform geometric convergence of the normalised powers on signed vectors**: for a kernel `K`
with a bounded Perron vector `v` of value `ρ`, under the Doeblin condition `(Dn)` and `ρ < ∞` there
are real `C ≥ 0` and `0 ≤ g < 1` such that for every normalised left eigenvector `u`, every real `y`
with `|y| ≤ B`, and every `m`, the real action of `K^m` on `y` is meaningful and `|(K^m y)(i) - ρ^m
v i ⟨u, y⟩| ≤ ρ^m C g^m B` at every `i`. -/
theorem exists_abs_realAction_pow_sub_le (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡) :
    ∃ C g : ℝ, 0 ≤ C ∧ 0 ≤ g ∧ g < 1 ∧ ∀ u : ι → ℝ≥0∞, transpose K • u = P.radius • u →
      ∑' i, u i * P.vec i = 1 → ∀ (y : ι → ℝ) (B : ℝ), (∀ j, |y j| ≤ B) → ∀ m : ℕ,
        RealSummable (K ^ m) y ∧ ∀ i, |realAction (K ^ m) y i -
          (P.radius ^ m * P.vec i).toReal * ∑' j, (u j).toReal * y j| ≤
            (P.radius ^ m).toReal * (C * g ^ m * B) := by
  obtain ⟨C, g, hC, hg, h⟩ := P.exists_pow_smul_le_add hρ hD
  have hgtop : g ≠ ⊤ := (hg.trans ENNReal.one_lt_top).ne
  refine ⟨2 * C.toReal, g.toReal, by positivity, ENNReal.toReal_nonneg, ?_,
    fun u hu hu1 y B hy m => ?_⟩
  · simpa using (ENNReal.toReal_lt_toReal hgtop ENNReal.one_ne_top).2 hg
  -- the left eigenvector `u` is summable
  have husum : ∑' i, u i ≠ ⊤ := P.tsum_ne_top_of_transpose_smul_eq hρ hD hu hu1
  have hutop : ∀ j, u j ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top husum
  have hρm : P.radius ^ m ≠ ⊤ := ENNReal.pow_ne_top hρ
  -- finite entries of `K^m`
  have hKm : ∀ i j, (K ^ m) i j ≠ ⊤ := fun i j => by
    refine ne_top_of_smul_ne_top (x := P.vec) ?_ (P.vec_pos j).ne'
    rw [P.pow_smul_vec m, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top hρm (P.vec_ne_top i)
  -- the positive and negative parts
  set xp : ι → ℝ≥0∞ := fun j => ENNReal.ofReal (y j) with hxp
  set xn : ι → ℝ≥0∞ := fun j => ENNReal.ofReal (-y j) with hxn
  have hy_eq : y = fun j => (xp j).toReal - (xn j).toReal := funext fun j => by
    simp only [hxp, hxn, ENNReal.toReal_ofReal']
    exact (max_zero_sub_max_neg_zero_eq_self (y j)).symm
  have hxpB : ∀ j, xp j ≤ ENNReal.ofReal B := fun j =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hy j))
  have hxnB : ∀ j, xn j ≤ ENNReal.ofReal B := fun j =>
    ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hy j))
  have hpair : ∀ x : ι → ℝ≥0∞, (∀ j, x j ≤ ENNReal.ofReal B) → ∑' j, u j * x j ≠ ⊤ :=
    fun x hx => by
      refine ne_top_of_le_ne_top (b := ∑' j, u j * ENNReal.ofReal B) ?_
        (ENNReal.tsum_le_tsum fun j => mul_le_mul_right (hx j) _)
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top husum ENNReal.ofReal_ne_top
  have hbound := fun x hx => h u hu hu1 x (ENNReal.ofReal B) hx m
  have hfin : ∀ x : ι → ℝ≥0∞, (∀ j, x j ≤ ENNReal.ofReal B) → ∀ i, (K ^ m • x) i ≠ ⊤ :=
    fun x hx i => by
      refine ne_top_of_le_ne_top ?_ (hbound x hx i).1
      exact ENNReal.mul_ne_top hρm (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (P.vec_ne_top i)
        (hpair x hx), ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hgtop))
          ENNReal.ofReal_ne_top⟩)
  have hxpt : ∀ j, xp j ≠ ⊤ := fun j => ENNReal.ofReal_ne_top
  have hxnt : ∀ j, xn j ≠ ⊤ := fun j => ENNReal.ofReal_ne_top
  obtain ⟨hsum, hact⟩ := realAction_toReal_sub hKm hxpt hxnt (hfin xp hxpB) (hfin xn hxnB)
  rw [← hy_eq] at hsum hact
  refine ⟨hsum, fun i => ?_⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hy i)
  -- the pairing splits
  have hsplit : ∑' j, (u j).toReal * y j =
      (∑' j, u j * xp j).toReal - (∑' j, u j * xn j).toReal := by
    rw [ENNReal.tsum_toReal_eq fun j => ENNReal.mul_ne_top (hutop j) (hxpt j),
      ENNReal.tsum_toReal_eq fun j => ENNReal.mul_ne_top (hutop j) (hxnt j),
      ← Summable.tsum_sub (ENNReal.summable_toReal (hpair xp hxpB))
        (ENNReal.summable_toReal (hpair xn hxnB))]
    refine tsum_congr fun j => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, hy_eq]
  -- the error in each part
  set E := P.radius ^ m * (C * g ^ m * ENNReal.ofReal B) with hE
  have hEt : E ≠ ⊤ := ENNReal.mul_ne_top hρm (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    hC (ENNReal.pow_ne_top hgtop)) ENNReal.ofReal_ne_top)
  have hpart : ∀ x : ι → ℝ≥0∞, (∀ j, x j ≤ ENNReal.ofReal B) →
      |((K ^ m • x) i).toReal - (P.radius ^ m * P.vec i * ∑' j, u j * x j).toReal| ≤
        E.toReal := fun x hx => by
    obtain ⟨h1, h2⟩ := hbound x hx i
    refine ENNReal.abs_toReal_sub_le_of_le_add (hfin x hx i)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hρm (P.vec_ne_top i)) (hpair x hx)) hEt ?_ ?_
    · rwa [mul_assoc, hE, ← mul_add]
    · rwa [mul_assoc]
  have hp := hpart xp hxpB
  have hn := hpart xn hxnB
  rw [ENNReal.toReal_mul (a := P.radius ^ m * P.vec i)] at hp hn
  rw [congrFun hact i, hsplit]
  have hEr : E.toReal = (P.radius ^ m).toReal * (C.toReal * g.toReal ^ m * B) := by
    simp only [hE, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hB]
  calc |((K ^ m • xp) i).toReal - ((K ^ m • xn) i).toReal -
        (P.radius ^ m * P.vec i).toReal *
          ((∑' j, u j * xp j).toReal - (∑' j, u j * xn j).toReal)|
      = |(((K ^ m • xp) i).toReal -
            (P.radius ^ m * P.vec i).toReal * (∑' j, u j * xp j).toReal) -
          (((K ^ m • xn) i).toReal -
            (P.radius ^ m * P.vec i).toReal * (∑' j, u j * xn j).toReal)| := by ring_nf
    _ ≤ E.toReal + E.toReal := (abs_sub _ _).trans (add_le_add hp hn)
    _ = (P.radius ^ m).toReal * (2 * C.toReal * g.toReal ^ m * B) := by rw [hEr]; ring

end BoundedPerronVector

end NonnegKernel

end
