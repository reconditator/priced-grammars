/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PricedGrammars.Classical.NonnegKernel.LinePathBound
import PricedGrammars.Classical.NonnegKernel.Subinvariant

/-!
# The discounted taboo mass of a nonnegative kernel

For a kernel `K`, a state `o` and `t > 0`, the *taboo weight* at `t` is
`W_t(i) = Σ_j t^{−j} (K_{∖o}^j 𝟙)(i)`, with `K_{∖o}` the kernel with every step into `o` cut. At a
rate `t` below the convergence norm `ρ` of `K` at `o`, where `W_t(o)` is finite, the weight is
carried by `K` from `o` at the rate `ρ`; at the rate `ρ` itself it dominates the row sums of the
powers of `K`, where the column of `o` is bounded and the row sums at `o` grow at most like `ρ^n`.
Where the row sums of `K_{∖o}^j` are at most `b^j`, the weight at `ρ` is at most a constant times a
power below one of the weight at `t`. If the first-return series is one at `1/ρ`, the column of `o`
is bounded and `W_t(o)` is finite at some `0 < t < ρ < ∞`, then in every window of some fixed length
some return mass `K^k(o, o)` is at least `δρ^k`.

## Main results

* `NonnegKernel.pow_smul_apply_self_eq_sum` — the last-exit decomposition read at `o`.
* `NonnegKernel.taboo_pow_smul_tabooWeight_le` — `K_{∖o}^i W_t ≤ t^i W_t`, for `0 < t < ∞`.
* `NonnegKernel.pow_smul_tabooWeight_apply_self_le` — `(K^n W_t)(o) ≤ C ρ^n`, `C` explicit, for
  `0 < t < ∞` and `0 < ρ < ∞`.
* `NonnegKernel.pow_smul_one_le_tabooWeight` — `K^n 𝟙 ≤ C ρ^n W_ρ`, where `0 < ρ < ∞`, the column of
  `o` is bounded and the row sums at `o` grow at most like `ρ^n`.
* `NonnegKernel.exists_tabooWeight_le_rpow` — `W_ρ ≤ C W_t^β` for some `β ∈ [1/2, 1)` and finite
  `C`, where `0 < t < ρ`, `b > 0` and `K_{∖o}^j 𝟙 ≤ b^j`.
* `NonnegKernel.exists_window_pow_apply_self` — the window.

## Modeling decisions

* All sums are in `[0, ∞]`; the weight is defined at every `t`, with `t⁻¹` the inverse of
  `[0, ∞]`.

## Scope

* No irreducibility and no aperiodicity: the window is stated in place of a limit of
  `ρ^{−n} K^n(o, o)`.

## Tags

nonnegative kernel, taboo probability, convergence norm, renewal, R-positive
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- **The taboo weight** at `t`: `W_t(i) = Σ_j t^{−j} (K_{∖o}^j 𝟙)(i)`, with `K_{∖o}` the kernel
with every step into `o` cut. -/
def tabooWeight (K : NonnegKernel ι) (o : ι) (t : ℝ≥0∞) (i : ι) : ℝ≥0∞ :=
  ∑' j, t⁻¹ ^ j * (taboo K {o} ^ j • fun _ => (1 : ℝ≥0∞)) i

/-- The weight is at least one. -/
theorem one_le_tabooWeight (K : NonnegKernel ι) (o : ι) (t : ℝ≥0∞) (i : ι) :
    1 ≤ tabooWeight K o t i := by
  refine le_trans ?_ (ENNReal.le_tsum 0)
  simp

/-- The weight does not increase with the rate. -/
theorem tabooWeight_anti (K : NonnegKernel ι) (o : ι) {s t : ℝ≥0∞} (h : s ≤ t) (i : ι) :
    tabooWeight K o t i ≤ tabooWeight K o s i :=
  ENNReal.tsum_le_tsum fun j => by gcongr

/-- At `o` the weight is the taboo row-sum series at `1/t`. -/
theorem tabooWeight_self (K : NonnegKernel ι) (o : ι) (t : ℝ≥0∞) :
    tabooWeight K o t o = evalENNReal (tabooRowSumSeries K o) t⁻¹ := by
  rw [evalENNReal_apply, tabooWeight]
  exact tsum_congr fun j => by rw [coeff_tabooRowSumSeries, mul_comm]

/-- **The last-exit decomposition read at `o`**:
`(K^n y)(o) = Σ_{k ≤ n} K^k(o, o) (K_{∖o}^{n−k} y)(o)`, with `K_{∖o}` the kernel with every step
into `o` cut. -/
theorem pow_smul_apply_self_eq_sum (K : NonnegKernel ι) (o : ι) (y : ι → ℝ≥0∞) (n : ℕ) :
    (K ^ n • y) o = ∑ k ∈ Finset.range (n + 1),
      (K ^ k) o o * (taboo K {o} ^ (n - k) • y) o := by
  classical
  rw [pow_smul_eq_lastExit K o y n, Pi.add_apply, Finset.sum_apply, Finset.sum_range_succ',
    add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_smul_column, show n - (k + 1) = n - 1 - k by omega]
  · simp

/-- **The cut kernel carries the weight at the rate `t`**: `K_{∖o}^i W_t ≤ t^i W_t` for `0 < t < ∞`,
with `K_{∖o}` the kernel with every step into `o` cut. -/
theorem taboo_pow_smul_tabooWeight_le (K : NonnegKernel ι) (o : ι) {t : ℝ≥0∞} (h0 : t ≠ 0)
    (ht : t ≠ ⊤) (i : ℕ) (l : ι) :
    (taboo K {o} ^ i • tabooWeight K o t) l ≤ t ^ i * tabooWeight K o t l := by
  have hW : tabooWeight K o t = fun l => ∑' j, (fun j => t⁻¹ ^ j •
      (taboo K {o} ^ j • fun _ => (1 : ℝ≥0∞))) j l := by
    funext l; rfl
  have h1 : (taboo K {o} ^ i • tabooWeight K o t) l =
      ∑' j, t⁻¹ ^ j * (taboo K {o} ^ (i + j) • fun _ => (1 : ℝ≥0∞)) l := by
    rw [smul_apply]
    simp only [tabooWeight, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun j => ?_
    rw [pow_add, mul_smul, smul_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => by ring
  rw [h1]
  have h2 : ∀ j, t⁻¹ ^ j * (taboo K {o} ^ (i + j) • fun _ => (1 : ℝ≥0∞)) l =
      t ^ i * (t⁻¹ ^ (i + j) * (taboo K {o} ^ (i + j) • fun _ => (1 : ℝ≥0∞)) l) := fun j => by
    rw [pow_add t⁻¹, ← mul_assoc, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel h0 ht, one_pow,
      one_mul]
  rw [tsum_congr h2, ENNReal.tsum_mul_left]
  gcongr
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective i)
    fun j => t⁻¹ ^ j * (taboo K {o} ^ j • fun _ => (1 : ℝ≥0∞)) l

/-- **From `o` the kernel carries the weight at the rate `ρ`**:
`(K^n W_t)(o) ≤ ρ^n · W_t(o) · Σ_j (t/ρ)^j`. Here `ρ` is the convergence norm of `K` at `o`, and `t`
and `ρ` lie in `(0, ∞)`. -/
theorem pow_smul_tabooWeight_apply_self_le (K : NonnegKernel ι) (o : ι) {t : ℝ≥0∞} (h0 : t ≠ 0)
    (hρ0 : convergenceNorm K o ≠ 0) (hρ : convergenceNorm K o ≠ ⊤) (ht : t ≠ ⊤) (n : ℕ) :
    (K ^ n • tabooWeight K o t) o ≤
      convergenceNorm K o ^ n *
        (tabooWeight K o t o * ∑' j, (t * (convergenceNorm K o)⁻¹) ^ j) := by
  set ρ := convergenceNorm K o
  rw [pow_smul_apply_self_eq_sum]
  calc ∑ k ∈ Finset.range (n + 1), (K ^ k) o o * (taboo K {o} ^ (n - k) • tabooWeight K o t) o
      ≤ ∑ k ∈ Finset.range (n + 1), ρ ^ n * (tabooWeight K o t o * (t * ρ⁻¹) ^ (n - k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkn : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
        calc _ ≤ ρ ^ k * (t ^ (n - k) * tabooWeight K o t o) :=
              mul_le_mul' (pow_apply_self_le_convergenceNorm_pow K o k)
                (taboo_pow_smul_tabooWeight_le K o h0 ht _ o)
          _ = ρ ^ k * (ρ * ρ⁻¹) ^ (n - k) * (t ^ (n - k) * tabooWeight K o t o) := by
              rw [ENNReal.mul_inv_cancel hρ0 hρ, one_pow, mul_one]
          _ = ρ ^ (k + (n - k)) * (tabooWeight K o t o * (t * ρ⁻¹) ^ (n - k)) := by
              rw [pow_add]; ring
          _ = _ := by rw [Nat.add_sub_cancel' hkn]
    _ = ρ ^ n * (tabooWeight K o t o * ∑ k ∈ Finset.range (n + 1), (t * ρ⁻¹) ^ (n - k)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = ρ ^ n * (tabooWeight K o t o * ∑ k ∈ Finset.range (n + 1), (t * ρ⁻¹) ^ k) := by
        rw [← Finset.sum_range_reflect (fun k => (t * ρ⁻¹) ^ k)]
        simp
    _ ≤ _ := by
        gcongr
        exact ENNReal.sum_le_tsum _

/-- **The powers' row sums are at most the weight at `ρ`**: with `K(·, o) ≤ a` and
`(K^n 𝟙)(o) ≤ Cρ^n`, `K^n 𝟙 ≤ (1 + aCρ⁻¹) ρ^n W_ρ`. Here `ρ` is the convergence norm of `K` at `o`
and lies in `(0, ∞)`. -/
theorem pow_smul_one_le_tabooWeight (K : NonnegKernel ι) (o : ι)
    (hρ0 : convergenceNorm K o ≠ 0) (hρ : convergenceNorm K o ≠ ⊤) {a C : ℝ≥0∞}
    (ha : ∀ i, K i o ≤ a)
    (hC : ∀ n, (K ^ n • fun _ => (1 : ℝ≥0∞)) o ≤ C * convergenceNorm K o ^ n) (n : ℕ) (i : ι) :
    (K ^ n • fun _ => (1 : ℝ≥0∞)) i ≤ (1 + a * C * (convergenceNorm K o)⁻¹) *
      convergenceNorm K o ^ n * tabooWeight K o (convergenceNorm K o) i := by
  set ρ := convergenceNorm K o
  set g : ℕ → ℝ≥0∞ := fun j => (taboo K {o} ^ j • fun _ => (1 : ℝ≥0∞)) i
  have hg : ∀ j, g j ≤ ρ ^ j * tabooWeight K o ρ i := fun j => by
    calc g j = ρ ^ j * (ρ⁻¹ ^ j * g j) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hρ0 hρ, one_pow, one_mul]
      _ ≤ _ := by gcongr; exact ENNReal.le_tsum j
  rw [pow_smul_eq_firstEntrance K o _ n, Pi.add_apply, Finset.sum_apply]
  have hstep : ∀ k ∈ Finset.range n,
      (taboo K {o} ^ k • fun l => K l o * (K ^ (n - 1 - k) • fun _ => (1 : ℝ≥0∞)) o) i ≤
        a * C * ρ⁻¹ * ρ ^ n * (ρ⁻¹ ^ k * g k) := fun k hk => by
    have hkn : k < n := Finset.mem_range.1 hk
    calc _ ≤ (taboo K {o} ^ k • fun _ => a * (C * ρ ^ (n - 1 - k)) * 1) i :=
          smul_mono_right _ (fun l => by
            rw [mul_one]; exact mul_le_mul' (ha l) (hC _)) i
      _ = a * (C * ρ ^ (n - 1 - k)) * g k := by
          simp only [smul_apply, g, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun l => by ring
      _ = a * C * (ρ ^ (n - 1 - k) * (ρ * ρ⁻¹) ^ (k + 1)) * g k := by
          rw [ENNReal.mul_inv_cancel hρ0 hρ, one_pow, mul_one]; ring
      _ = a * C * ρ⁻¹ * ρ ^ (n - 1 - k + (k + 1)) * (ρ⁻¹ ^ k * g k) := by
          rw [mul_pow, pow_add ρ (n - 1 - k), pow_succ ρ⁻¹]; ring
      _ = _ := by rw [show n - 1 - k + (k + 1) = n by omega]
  calc g n + ∑ k ∈ Finset.range n, _
      ≤ ρ ^ n * tabooWeight K o ρ i +
          ∑ k ∈ Finset.range n, a * C * ρ⁻¹ * ρ ^ n * (ρ⁻¹ ^ k * g k) :=
        add_le_add (hg n) (Finset.sum_le_sum hstep)
    _ ≤ ρ ^ n * tabooWeight K o ρ i + a * C * ρ⁻¹ * ρ ^ n * tabooWeight K o ρ i := by
        rw [← Finset.mul_sum]
        gcongr
        exact ENNReal.sum_le_tsum _
    _ = _ := by ring

/-- For `0 < t < ρ` and a bound `b > 0` some `β ∈ [1/2, 1)` keeps `t^β b^{1−β}` below `ρ`. -/
theorem _root_.NNReal.exists_rpow_mul_rpow_lt {t ρ b : ℝ≥0} (ht : t ≠ 0) (hb : b ≠ 0)
    (h : t < ρ) : ∃ β : ℝ, 2⁻¹ ≤ β ∧ β < 1 ∧ t ^ β * b ^ (1 - β) < ρ := by
  have hc : Tendsto (fun β : ℝ => t ^ β * b ^ (1 - β)) (𝓝 1) (𝓝 (t ^ (1 : ℝ) * b ^ (1 - 1 : ℝ))) :=
    (tendsto_const_nhds.nnrpow tendsto_id (Or.inl ht)).mul
      (tendsto_const_nhds.nnrpow (tendsto_const_nhds.sub tendsto_id) (Or.inl hb))
  rw [NNReal.rpow_one, sub_self, NNReal.rpow_zero, mul_one] at hc
  have h1 := (hc.eventually (gt_mem_nhds h)).filter_mono (nhdsWithin_le_nhds (s := Set.Iio 1))
  have h2 : ∀ᶠ β : ℝ in 𝓝[<] 1, 2⁻¹ < β :=
    (lt_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨β, h1, h2, h3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  exact ⟨β, h2.le, h3, h1⟩

/-- **The weight at `ρ` is at most a constant times a power below one of the weight at `t`**, for
`0 < t < ρ`, where the cut kernel's row sums after `j` steps are at most `b^j`, `b > 0`. The
constant is finite and the exponent lies in `[1/2, 1)`. -/
theorem exists_tabooWeight_le_rpow (K : NonnegKernel ι) (o : ι) {t ρ b : ℝ≥0} (ht : t ≠ 0)
    (hb : b ≠ 0) (h : t < ρ)
    (hg : ∀ (j : ℕ) (i : ι), (taboo K {o} ^ j • fun _ => (1 : ℝ≥0∞)) i ≤ (b : ℝ≥0∞) ^ j) :
    ∃ (β : ℝ) (C : ℝ≥0∞), 2⁻¹ ≤ β ∧ β < 1 ∧ C ≠ ⊤ ∧
      ∀ i, tabooWeight K o ρ i ≤ C * tabooWeight K o t i ^ β := by
  obtain ⟨β, h2, h1, hlt⟩ := NNReal.exists_rpow_mul_rpow_lt ht hb h
  have h0 : 0 < β := lt_of_lt_of_le (by norm_num) h2
  have hρ : ρ ≠ 0 := (pos_of_gt h).ne'
  have htE : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht
  set r : ℝ≥0∞ := (ρ : ℝ≥0∞)⁻¹ * ((t : ℝ≥0∞) ^ β * (b : ℝ≥0∞) ^ (1 - β)) with hr
  have hr1 : r < 1 := by
    rw [hr, ← ENNReal.coe_rpow_of_ne_zero ht, ← ENNReal.coe_rpow_of_ne_zero hb,
      ← ENNReal.coe_mul, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_lt_of_lt_mul' (by rw [mul_one]; exact_mod_cast hlt)
  refine ⟨β, ∑' j, r ^ j, h2, h1, ?_, fun i => ?_⟩
  · rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne'
  rw [tabooWeight, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun j => ?_
  set g := (taboo K {o} ^ j • fun _ => (1 : ℝ≥0∞)) i
  have hW : g ≤ (t : ℝ≥0∞) ^ j * tabooWeight K o t i := by
    calc g = (t : ℝ≥0∞) ^ j * ((t : ℝ≥0∞)⁻¹ ^ j * g) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel htE ENNReal.coe_ne_top, one_pow,
            one_mul]
      _ ≤ _ := by gcongr; exact ENNReal.le_tsum j
  have hsplit : g = g ^ β * g ^ (1 - β) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ h0.le (sub_nonneg.2 h1.le), add_sub_cancel,
      ENNReal.rpow_one]
  calc (ρ : ℝ≥0∞)⁻¹ ^ j * g = (ρ : ℝ≥0∞)⁻¹ ^ j * (g ^ β * g ^ (1 - β)) := by rw [← hsplit]
    _ ≤ (ρ : ℝ≥0∞)⁻¹ ^ j * (((t : ℝ≥0∞) ^ j * tabooWeight K o t i) ^ β *
          ((b : ℝ≥0∞) ^ j) ^ (1 - β)) := by
        gcongr
        exact hg j i
    _ = r ^ j * tabooWeight K o t i ^ β := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, hr, mul_pow, mul_pow,
          ← ENNReal.rpow_natCast ((t : ℝ≥0∞) ^ β), ← ENNReal.rpow_natCast ((b : ℝ≥0∞) ^ (1 - β)),
          ← ENNReal.rpow_natCast (t : ℝ≥0∞), ← ENNReal.rpow_natCast (b : ℝ≥0∞),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_comm β, mul_comm (1 - β)]
        ring

/-- **In every window some return mass is of the order `ρ^k`**: if the first-return series is one at
`1/ρ`, `ρ` the convergence norm at `o` and finite, and the weight at some `0 < t < ρ` is finite at
`o`, with `K(·, o)` bounded, then for some `L` and `δ > 0` every `n` has a `k ≤ n < k + L` with
`K^k(o, o) ≥ δ ρ^k`. -/
theorem exists_window_pow_apply_self (K : NonnegKernel ι) (o : ι) {t : ℝ≥0∞} (h0 : t ≠ 0)
    (htρ : t < convergenceNorm K o) (hρ : convergenceNorm K o ≠ ⊤)
    (hF : evalENNReal (firstReturnSeries K o) (convergenceNorm K o)⁻¹ = 1)
    (hW : tabooWeight K o t o ≠ ⊤) {a : ℝ≥0∞} (hat : a ≠ ⊤) (ha : ∀ i, K i o ≤ a) :
    ∃ (L : ℕ) (δ : ℝ≥0∞), δ ≠ 0 ∧ ∀ n, ∃ k ≤ n, n < k + L ∧
      δ * convergenceNorm K o ^ k ≤ (K ^ k) o o := by
  set ρ := convergenceNorm K o
  have hρ0 : ρ ≠ 0 := (pos_of_gt htρ).ne'
  have ht : t ≠ ⊤ := ne_top_of_lt htρ
  set v := firstPassageVector K o ρ⁻¹ with hv
  -- the vector is harmonic at `ρ` and below the weight
  have hKv : K • v = ρ • v := by
    funext i
    have h := mul_smul_firstPassageVector K o ρ⁻¹ i
    have h2 : evalENNReal (firstPassageSeries K o i) ρ⁻¹ = v i := by
      by_cases hi : i = o
      · subst hi; rw [hv, firstPassageVector_self]; exact hF
      · rw [hv, firstPassageVector_of_ne K hi]
    rw [h2] at h
    rw [Pi.smul_apply, smul_eq_mul, ← h, ← mul_assoc, ENNReal.mul_inv_cancel hρ0 hρ, one_mul]
  have hKnv : ∀ n, (K ^ n • v) o = ρ ^ n := fun n => by
    have : K ^ n • v = ρ ^ n • v := by
      induction n with
      | zero => simp
      | succ n ih => rw [(pow_succ_smul K n v).2, ih, smul_comm, hKv, smul_smul, pow_succ]
    rw [this, Pi.smul_apply, hv, firstPassageVector_self, smul_eq_mul, mul_one]
  set C := 1 + a * ρ⁻¹ with hC
  have hCt : C ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hat (ENNReal.inv_ne_top.2 hρ0)⟩
  have hvW : ∀ i, v i ≤ C * tabooWeight K o t i := fun i => by
    by_cases hi : i = o
    · subst hi
      rw [hv, firstPassageVector_self]
      exact one_le_mul (le_self_add) (one_le_tabooWeight K _ t _)
    · rw [hv, firstPassageVector_of_ne K hi, evalENNReal_firstPassageSeries_eq]
      calc ∑' n, ρ⁻¹ ^ (n + 1) * (taboo K {o} ^ n * K) i o
          ≤ ∑' n, a * ρ⁻¹ * (ρ⁻¹ ^ n * (taboo K {o} ^ n • fun _ => (1 : ℝ≥0∞)) i) := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            have : (taboo K {o} ^ n * K) i o ≤
                a * (taboo K {o} ^ n • fun _ => (1 : ℝ≥0∞)) i := by
              rw [mul_apply, smul_apply, ← ENNReal.tsum_mul_left]
              refine ENNReal.tsum_le_tsum fun j => ?_
              rw [mul_one, mul_comm]
              exact mul_le_mul' (ha j) le_rfl
            calc _ ≤ ρ⁻¹ ^ (n + 1) * (a * (taboo K {o} ^ n • fun _ => (1 : ℝ≥0∞)) i) := by gcongr
              _ = _ := by ring
        _ = a * ρ⁻¹ * tabooWeight K o ρ i := ENNReal.tsum_mul_left
        _ ≤ C * tabooWeight K o t i :=
            mul_le_mul' le_add_self (tabooWeight_anti K o htρ.le i)
  -- the tail of the last-exit decomposition
  set q := t * ρ⁻¹ with hq
  have hq1 : q < 1 := by
    rw [hq, ← div_eq_mul_inv]
    exact ENNReal.div_lt_of_lt_mul' (by rwa [mul_one])
  set D := C * tabooWeight K o t o with hD
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top hCt hW
  have hD1 : 1 ≤ D := one_le_mul le_self_add (one_le_tabooWeight K o t o)
  have hterm : ∀ i, (taboo K {o} ^ i • v) o ≤ ρ ^ i * (D * q ^ i) := fun i => by
    calc (taboo K {o} ^ i • v) o ≤ (taboo K {o} ^ i • (C • tabooWeight K o t)) o :=
          smul_mono_right _ hvW o
      _ = C * (taboo K {o} ^ i • tabooWeight K o t) o := by
          rw [smul_comm, Pi.smul_apply, smul_eq_mul]
      _ ≤ C * (t ^ i * tabooWeight K o t o) := by
          gcongr; exact taboo_pow_smul_tabooWeight_le K o h0 ht i o
      _ = (ρ * ρ⁻¹) ^ i * (C * (t ^ i * tabooWeight K o t o)) := by
          rw [ENNReal.mul_inv_cancel hρ0 hρ, one_pow, one_mul]
      _ = _ := by rw [hq, hD, mul_pow, mul_pow]; ring
  have hinv : (1 - q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne'
  have hinv0 : (1 - q)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, D * (1 - q)⁻¹ * q ^ L < 2⁻¹ := by
    have hlim : Tendsto (fun L : ℕ => D * (1 - q)⁻¹ * q ^ L) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1)
        (Or.inr (ENNReal.mul_ne_top hDt hinv))
    exact (hlim.eventually (gt_mem_nhds (by simp))).exists
  have hB0 : D * (1 - q)⁻¹ ≠ 0 := mul_ne_zero (zero_lt_one.trans_le hD1).ne' hinv0
  have hBt : D * (1 - q)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hDt hinv
  refine ⟨L, 2⁻¹ * (D * (1 - q)⁻¹)⁻¹, mul_ne_zero (by simp) (ENNReal.inv_ne_zero.2 hBt),
    fun n => ?_⟩
  by_contra hno
  push Not at hno
  set δ := 2⁻¹ * (D * (1 - q)⁻¹)⁻¹ with hδ
  set e : ℕ → ℝ≥0∞ := fun i => δ * D * q ^ i + if L ≤ i then D * q ^ i else 0 with he
  have hle : ∀ i ∈ Finset.range (n + 1),
      (K ^ (n - i)) o o * (taboo K {o} ^ i • v) o ≤ ρ ^ n * e i := fun i hi => by
    have hin : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    have hpow : ρ ^ (n - i) * ρ ^ i = ρ ^ n := by rw [← pow_add, Nat.sub_add_cancel hin]
    by_cases hLi : L ≤ i
    · calc _ ≤ ρ ^ (n - i) * (ρ ^ i * (D * q ^ i)) :=
            mul_le_mul' (pow_apply_self_le_convergenceNorm_pow K o _) (hterm i)
        _ = ρ ^ n * (D * q ^ i) := by rw [← mul_assoc, hpow]
        _ ≤ _ := by gcongr; rw [he]; simp only [if_pos hLi]; exact le_add_self
    · calc _ ≤ δ * ρ ^ (n - i) * (ρ ^ i * (D * q ^ i)) :=
            mul_le_mul' (hno (n - i) (Nat.sub_le _ _) (by omega)).le (hterm i)
        _ = ρ ^ (n - i) * ρ ^ i * (δ * D * q ^ i) := by ring
        _ = ρ ^ n * (δ * D * q ^ i) := by rw [hpow]
        _ ≤ _ := by gcongr; exact le_self_add
  have htail : ∑' i, (if L ≤ i then D * q ^ i else 0) = D * (1 - q)⁻¹ * q ^ L := by
    rw [← Summable.sum_add_tsum_nat_add' (k := L) ENNReal.summable, Finset.sum_eq_zero, zero_add]
    · simp only [le_add_iff_nonneg_left, zero_le, if_true, pow_add]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]; ring
    · exact fun i hi => if_neg (by simpa using hi)
  have hsum : ∑' i, e i < 1 := by
    rw [he, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, htail,
      mul_assoc δ, hδ, mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, mul_one]
    calc (2 : ℝ≥0∞)⁻¹ + D * (1 - q)⁻¹ * q ^ L < 2⁻¹ + 2⁻¹ :=
          ENNReal.add_lt_add_left (by simp) hL
      _ = 1 := ENNReal.inv_two_add_inv_two
  have hfin : ρ ^ n ≤ ρ ^ n * ∑' i, e i := by
    calc ρ ^ n = ∑ k ∈ Finset.range (n + 1), (K ^ k) o o * (taboo K {o} ^ (n - k) • v) o := by
          rw [← pow_smul_apply_self_eq_sum, hKnv]
      _ = ∑ i ∈ Finset.range (n + 1), (K ^ (n - i)) o o * (taboo K {o} ^ i • v) o := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hin : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
          rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
      _ ≤ ∑ i ∈ Finset.range (n + 1), ρ ^ n * e i := Finset.sum_le_sum hle
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          gcongr
          exact ENNReal.sum_le_tsum _
  exact absurd hfin (not_le.2 (by
    calc ρ ^ n * ∑' i, e i < ρ ^ n * 1 :=
          ENNReal.mul_lt_mul_right (pow_ne_zero n hρ0) (ENNReal.pow_ne_top hρ) hsum
      _ = ρ ^ n := mul_one _))

end NonnegKernel
