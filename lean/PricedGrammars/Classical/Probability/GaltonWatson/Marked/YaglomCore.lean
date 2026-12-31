/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.Analysis.ProportionalTimeChange
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FixedPointDichotomy
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovUniform

/-!
# The generating-function limit behind Yaglom's theorem, countably many types

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types,
offspring vectors of degree at most `bd`, a bounded Perron vector `v` (bounded below by a positive
constant) of its mean kernel `M` at eigenvalue `1`, a Doeblin condition for `M` and a finishing
floor — the hypotheses of Kolmogorov's estimate
`MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun` — this module proves the
analytic core of Yaglom's theorem: for starts `s n ∈ [0, 1]^V` with `n (1 − s n)` bounded and
convergent at every type to `z`, `n (1 − T^n(s n)) → c v / (1 + c B)` uniformly in the type,
`c = ⟨u, z⟩` for the left fixed vector `u` of `M` with `⟨u, v⟩ = 1`, `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`,
`T` the tree system.

## Main results

* `MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_tendsto` —
  **Yaglom's generating-function limit, uniform in the type**: bounded offspring counts, a
  bounded Perron vector of `M` at eigenvalue `1`, a Doeblin condition, a finishing floor, `uM = u`
  with `⟨u, v⟩ = 1`; starts with `0 ≤ s n ≤ 1`, `n (1 − s n) ≤ C₀` and `n (1 − s n) → z`
  pointwise.
* `MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_tendsto_of_eq` —
  the same with the mean kernel given under a name `K`.
* `MarkedGaltonWatson.tendstoUniformly_natCast_mul_of_sandwich` — the real-variable sandwich: for
  `0 < a ≤ v ≤ W`, `B > 0` and `c ≥ 0`, families `D` with `D n n ≥ 0` that are compared with a
  Kolmogorov sequence `m x m → v / B` by monotonicity, and that after a fixed number of steps lie
  within `c'' v / n` and above `c' v / n` for every `c' < c < c''`, satisfy
  `n D n n → c v / (1 + c B)` uniformly.
* `MarkedGaltonWatson.ofReal_one_sub_toReal_iterate_le`,
  `MarkedGaltonWatson.ofReal_pow_mul_le_ofReal_one_sub_toReal_iterate`,
  `MarkedGaltonWatson.one_sub_toReal_iterate_le_pow_mul` — from a start `s ≤ 𝟙`, `1 − T^k(s)` is at
  most `M^k (𝟙 − s)`, at least `(1 − bd σ / 2) ^ k M^k (𝟙 − s)` when the earlier `1 − T^j(s)` are at
  most `σ`, and at most `bd ^ k σ` when `1 − s ≤ σ` (bounded offspring counts).
* `MarkedGaltonWatson.one_sub_toReal_iterate_le_realAction_pow`,
  `MarkedGaltonWatson.pow_mul_realAction_pow_le_one_sub_toReal_iterate` — the two comparisons of
  `1 − T^N(s)` with `M^N (𝟙 − s)` in the real action, for `s ≤ 𝟙` and bounded offspring counts; the
  lower one asks `1 − s ≤ σ` and `bd (bd + 1) ^ N σ ≤ 2`.
* `MarkedGaltonWatson.one_sub_toReal_iterate_add_le_of_le`,
  `MarkedGaltonWatson.le_one_sub_toReal_iterate_add_of_le` — comparison with the orbit from `0`.
* `NonnegKernel.BoundedPerronVector.toReal_pow_smul_ofReal_eq_realAction` — with a bounded Perron
  vector at a finite eigenvalue, `M^m` on a bounded nonnegative vector is finite and its real
  value is the real action.

## Modeling decisions

* The tree system is `T = weightedGenFun c μ 1` on `[0, ∞]^V`; starts are real vectors in
  `[0, 1]^V` entered through `ENNReal.ofReal`, and the values `1 − T^k(s)(R)` are read in `ℝ`
  through `ENNReal.toReal`.
* Joffe and Spitzer's scheme: a fixed number `N` of steps turns `n (1 − s n)` into
  `≈ ⟨u, n (1 − s n)⟩ v` up to a uniform geometric error
  (`NonnegKernel.BoundedPerronVector.exists_abs_realAction_pow_sub_le`) and a second-order factor
  that tends to `1`; the orbit from `s n` is then squeezed between two time shifts of the orbit
  from `0`, whose values `1 − T^k(0)` obey Kolmogorov's estimate. The Doeblin condition replaces the
  primitivity of a finite mean matrix.
* The convergence `n (1 − s n) → z` is asked only pointwise, with a uniform bound; the pairing
  `⟨u, n (1 − s n)⟩ → ⟨u, z⟩` follows by dominated convergence because `u` is summable.
* No irreducibility is assumed, and `⟨u, z⟩ = 0` is allowed (the limit is then `0`).

## Scope

* Only eigenvalue `1` (the critical case) is treated; the starts must satisfy a uniform bound
  `n (1 − s n) ≤ C₀`.
* Bounded offspring counts are assumed; laws with only finite second or third moments are not
  covered. No rate of convergence is stated.
* The limit law of the generation vector is not stated here; it is read from this limit in
  `PricedGrammars/Classical/Probability/GaltonWatson/Marked/YaglomLaw.lean`.

## References

* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967), §3.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §V.5.

## Tags

multitype branching process, countably many types, critical branching, Yaglom's theorem,
generating function, Doeblin condition
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace NonnegKernel.BoundedPerronVector

variable {ι : Type*} {K : NonnegKernel ι}

/-- **A power of a kernel with a bounded Perron vector on a bounded nonnegative vector**: for
`0 ≤ y ≤ σ` and a finite eigenvalue, `(K^m y)(i)` read in `[0, ∞]` is finite and its real value
is the real action of `K^m` on `y`. -/
theorem toReal_pow_smul_ofReal_eq_realAction (P : K.BoundedPerronVector) (hρ : P.radius ≠ ⊤)
    {y : ι → ℝ} {σ : ℝ} (hy0 : ∀ j, 0 ≤ y j) (hyσ : ∀ j, y j ≤ σ) (m : ℕ) (i : ι) :
    (K ^ m • fun j => ENNReal.ofReal (y j)) i ≠ ⊤ ∧
      ((K ^ m • fun j => ENNReal.ofReal (y j)) i).toReal = realAction (K ^ m) y i := by
  have hfin : ∀ i, (K ^ m • fun j => ENNReal.ofReal (y j)) i ≠ ⊤ := fun i => by
    have hle : (fun j => ENNReal.ofReal (y j)) ≤ fun j => ENNReal.ofReal σ * 1 := fun j => by
      rw [mul_one]; exact ENNReal.ofReal_le_ofReal (hyσ j)
    have h1 := NonnegKernel.smul_mono_right (K ^ m) hle i
    rw [NonnegKernel.pow_smul_const_mul_apply K m (ENNReal.ofReal σ) (fun _ => 1) i] at h1
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ?_ (P.pow_smul_one_le m i))) h1
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 P.iInf_vec_ne_zero)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hρ) (P.vec_ne_top i))
  refine ⟨hfin i, ?_⟩
  have h := congrFun (NonnegKernel.realAction_toReal (K := K ^ m) hfin) i
  simp only [ENNReal.toReal_ofReal (hy0 _)] at h
  exact h.symm

end NonnegKernel.BoundedPerronVector

namespace MarkedGaltonWatson

/-! ### Kolmogorov's sequence along a proportional time change -/

/-- **The upper half of Yaglom's sandwich.** Let `m · x m → v / B` uniformly (`a ≤ v ≤ W`,
`a, B > 0`), and let a family `D n k` be compared with `x` by monotonicity (`D n N ≤ x m` forces
`D n (j + N) ≤ x (j + m)`). If `c ≥ 0` and for every `c'' > c` some `N` has `D n N ≤ c'' v / n`
eventually, then, for every `ε > 0`, `n D n n < c v / (1 + c B) + ε` eventually, uniformly. -/
theorem eventually_natCast_mul_lt_of_le_div {ι : Type*} {D : ℕ → ℕ → ι → ℝ}
    {x : ℕ → ι → ℝ} {v : ι → ℝ} {a W B c : ℝ} (ha : 0 < a) (hva : ∀ i, a ≤ v i)
    (hvW : ∀ i, v i ≤ W) (hB : 0 < B) (hc : 0 ≤ c)
    (hx : TendstoUniformly (fun (m : ℕ) i => (m : ℝ) * x m i) (fun i => v i / B) atTop)
    (hcmp : ∀ n N m, (∀ i, D n N i ≤ x m i) → ∀ j i, D n (j + N) i ≤ x (j + m) i)
    (hup : ∀ c'', c < c'' → ∃ N, ∀ᶠ n in atTop, ∀ i, D n N i ≤ c'' * v i / n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i, (n : ℝ) * D n n i < c / (1 + c * B) * v i + ε := by
  set W₁ := |W| + 1 with hW₁
  have hW₁0 : 0 < W₁ := by positivity
  have hvW₁ : ∀ i, v i ≤ W₁ := fun i => (hvW i).trans ((le_abs_self W).trans (by linarith))
  have hv0 : ∀ i, 0 ≤ v i := fun i => ha.le.trans (hva i)
  have hg : ∀ i, |v i / B| ≤ W₁ / B := fun i => by
    rw [abs_of_nonneg (div_nonneg (hv0 i) hB.le)]; gcongr; exact hvW₁ i
  -- the choice of `δ`
  have hφ : Tendsto (fun δ : ℝ => (c + δ) / ((c + δ) * B + 1 - δ)) (𝓝[>] 0)
      (𝓝 (c / (1 + c * B))) := by
    have h : ContinuousAt (fun δ : ℝ => (c + δ) / ((c + δ) * B + 1 - δ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop)
        (by simp only [add_zero, sub_zero, ne_eq]; positivity)
    have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [add_zero, sub_zero] at h'
    rwa [add_comm (c * B) 1] at h'
  obtain ⟨δ, hδφ, hδ0, hδ1⟩ : ∃ δ : ℝ, (c + δ) / ((c + δ) * B + 1 - δ) <
      c / (1 + c * B) + ε / (2 * W₁) ∧ 0 < δ ∧ δ < 1 / 2 := by
    have hε' : 0 < ε / (2 * W₁) := by positivity
    obtain ⟨δ, h1, h2⟩ := ((hφ.eventually (gt_mem_nhds (show c / (1 + c * B) <
      c / (1 + c * B) + ε / (2 * W₁) by linarith))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    exact ⟨δ, h1, h2.1, h2.2⟩
  set c'' := c + δ with hc''
  have hc''0 : 0 < c'' := by linarith
  set lam := (1 - δ) / (c'' * B) with hlam
  have hlam0 : 0 < lam := div_pos (by linarith) (by positivity)
  obtain ⟨N, hN⟩ := hup c'' (by linarith)
  -- the comparison time
  set m : ℕ → ℕ := fun n => ⌊lam * n⌋₊ with hm
  have hmlim : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam) :=
    (tendsto_nat_floor_mul_div_atTop hlam0.le).comp tendsto_natCast_atTop_atTop
  have h1 := tendstoUniformly_natCast_mul_comp hg hx hlam0 hmlim
  rw [Metric.tendstoUniformly_iff] at h1
  have hτ : 0 < c'' * a * δ / (1 - δ) := div_pos (by positivity) (by linarith)
  have hcmpN : ∀ᶠ n : ℕ in atTop, ∀ i, D n N i ≤ x (m n) i := by
    filter_upwards [hN, h1 _ hτ, eventually_ge_atTop 1] with n hn hn1 hn0 i
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    refine (hn i).trans ?_
    have hd := hn1 i
    rw [Real.dist_eq, abs_lt] at hd
    have e : v i / B / lam = c'' * v i / (1 - δ) := by
      rw [hlam]; field_simp
    have key : c'' * v i ≤ c'' * v i / (1 - δ) - c'' * a * δ / (1 - δ) := by
      rw [← sub_div, le_div_iff₀ (by linarith)]
      nlinarith [hva i, mul_le_mul_of_nonneg_left (hva i) (le_of_lt (mul_pos hc''0 hδ0))]
    rw [div_le_iff₀ hnpos]
    rw [e] at hd
    linarith
  -- the comparison and the limit along `n − N + m n`
  have hk := tendsto_natCast_sub_add_div hmlim N
  have h2 := tendstoUniformly_natCast_mul_comp hg hx (by positivity : 0 < 1 + lam) hk
  rw [Metric.tendstoUniformly_iff] at h2
  filter_upwards [hcmpN, h2 _ (half_pos hε), eventually_ge_atTop N] with n hn hn2 hnN i
  have hD := hcmp n N (m n) hn (n - N) i
  rw [Nat.sub_add_cancel hnN] at hD
  have hd := hn2 i
  rw [Real.dist_eq, abs_lt] at hd
  have e : v i / B / (1 + lam) = (c + δ) / ((c + δ) * B + 1 - δ) * v i := by
    have : (c + δ) * B + 1 - δ ≠ 0 := by nlinarith
    rw [hlam, hc'']; field_simp; ring
  have hφv : (c + δ) / ((c + δ) * B + 1 - δ) * v i ≤ c / (1 + c * B) * v i + ε / 2 := by
    have h3 : ε / (2 * W₁) * v i ≤ ε / 2 := by
      calc ε / (2 * W₁) * v i ≤ ε / (2 * W₁) * W₁ := by gcongr; exact hvW₁ i
        _ = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hδφ.le (hv0 i)]
  calc (n : ℝ) * D n n i ≤ (n : ℝ) * x (n - N + m n) i :=
        mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg n)
    _ < v i / B / (1 + lam) + ε / 2 := by linarith
    _ ≤ c / (1 + c * B) * v i + ε := by rw [e]; linarith

/-- **The lower half of Yaglom's sandwich**: let `m · x m → v / B` uniformly (`a ≤ v ≤ W`,
`a, B > 0`, `c ≥ 0`), and let a family `D n k` with `D n n ≥ 0` be compared with `x` by monotonicity
(`x m ≤ D n N` forces `x (j + m) ≤ D n (j + N)`). If for every `0 < c' < c` some `N` has
`c' v / n ≤ D n N` eventually, then, for every `ε > 0`, `c v / (1 + c B) − ε < n D n n` eventually,
uniformly. -/
theorem eventually_lt_natCast_mul_of_div_le {ι : Type*} {D : ℕ → ℕ → ι → ℝ}
    {x : ℕ → ι → ℝ} {v : ι → ℝ} {a W B c : ℝ} (ha : 0 < a) (hva : ∀ i, a ≤ v i)
    (hvW : ∀ i, v i ≤ W) (hB : 0 < B) (hc : 0 ≤ c)
    (hx : TendstoUniformly (fun (m : ℕ) i => (m : ℝ) * x m i) (fun i => v i / B) atTop)
    (hD0 : ∀ n i, 0 ≤ D n n i)
    (hcmp : ∀ n N m, (∀ i, x m i ≤ D n N i) → ∀ j i, x (j + m) i ≤ D n (j + N) i)
    (hlow : ∀ c', 0 < c' → c' < c → ∃ N, ∀ᶠ n in atTop, ∀ i, c' * v i / n ≤ D n N i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i, c / (1 + c * B) * v i - ε < (n : ℝ) * D n n i := by
  rcases hc.eq_or_lt with hc0 | hcpos
  · subst hc0
    exact Eventually.of_forall fun n i => by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hD0 n i)
      simp only [zero_div, zero_mul, zero_sub]; linarith
  set W₁ := |W| + 1 with hW₁
  have hW₁0 : 0 < W₁ := by positivity
  have hvW₁ : ∀ i, v i ≤ W₁ := fun i => (hvW i).trans ((le_abs_self W).trans (by linarith))
  have hv0 : ∀ i, 0 ≤ v i := fun i => ha.le.trans (hva i)
  have hg : ∀ i, |v i / B| ≤ W₁ / B := fun i => by
    rw [abs_of_nonneg (div_nonneg (hv0 i) hB.le)]; gcongr; exact hvW₁ i
  -- the choice of `δ`
  have hψ : Tendsto (fun δ : ℝ => (c - δ) / ((c - δ) * B + 1 + δ)) (𝓝[>] 0)
      (𝓝 (c / (1 + c * B))) := by
    have h : ContinuousAt (fun δ : ℝ => (c - δ) / ((c - δ) * B + 1 + δ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop)
        (by simp only [sub_zero, add_zero, ne_eq]; positivity)
    have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [sub_zero, add_zero] at h'
    rwa [add_comm (c * B) 1] at h'
  obtain ⟨δ, hδψ, hδ0, hδ1⟩ : ∃ δ : ℝ, c / (1 + c * B) - ε / (2 * W₁) <
      (c - δ) / ((c - δ) * B + 1 + δ) ∧ 0 < δ ∧ δ < c := by
    have hε' : 0 < ε / (2 * W₁) := by positivity
    obtain ⟨δ, h1, h2⟩ := ((hψ.eventually (lt_mem_nhds (show c / (1 + c * B) -
      ε / (2 * W₁) < c / (1 + c * B) by linarith))).and (Ioo_mem_nhdsGT hcpos)).exists
    exact ⟨δ, h1, h2.1, h2.2⟩
  set c' := c - δ with hc'
  have hc'0 : 0 < c' := by linarith
  set lam := (1 + δ) / (c' * B) with hlam
  have hlam0 : 0 < lam := div_pos (by linarith) (by positivity)
  obtain ⟨N, hN⟩ := hlow c' hc'0 (by linarith)
  -- the comparison time
  set m : ℕ → ℕ := fun n => ⌈lam * n⌉₊ with hm
  have hmlim : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 lam) :=
    (tendsto_nat_ceil_mul_div_atTop hlam0.le).comp tendsto_natCast_atTop_atTop
  have h1 := tendstoUniformly_natCast_mul_comp hg hx hlam0 hmlim
  rw [Metric.tendstoUniformly_iff] at h1
  have hτ : 0 < c' * a * δ / (1 + δ) := div_pos (by positivity) (by linarith)
  have hcmpN : ∀ᶠ n : ℕ in atTop, ∀ i, x (m n) i ≤ D n N i := by
    filter_upwards [hN, h1 _ hτ, eventually_ge_atTop 1] with n hn hn1 hn0 i
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    refine le_trans ?_ (hn i)
    have hd := hn1 i
    rw [Real.dist_eq, abs_lt] at hd
    have e : v i / B / lam = c' * v i / (1 + δ) := by
      rw [hlam]; field_simp
    have key : c' * v i / (1 + δ) + c' * a * δ / (1 + δ) ≤ c' * v i := by
      rw [← add_div, div_le_iff₀ (by linarith)]
      nlinarith [hva i, mul_le_mul_of_nonneg_left (hva i) (le_of_lt (mul_pos hc'0 hδ0))]
    rw [le_div_iff₀ hnpos]
    rw [e] at hd
    linarith
  -- the comparison and the limit along `n − N + m n`
  have hk := tendsto_natCast_sub_add_div hmlim N
  have h2 := tendstoUniformly_natCast_mul_comp hg hx (by positivity : 0 < 1 + lam) hk
  rw [Metric.tendstoUniformly_iff] at h2
  filter_upwards [hcmpN, h2 _ (half_pos hε), eventually_ge_atTop N] with n hn hn2 hnN i
  have hD := hcmp n N (m n) hn (n - N) i
  rw [Nat.sub_add_cancel hnN] at hD
  have hd := hn2 i
  rw [Real.dist_eq, abs_lt] at hd
  have e : v i / B / (1 + lam) = (c - δ) / ((c - δ) * B + 1 + δ) * v i := by
    have : (c - δ) * B + 1 + δ ≠ 0 := by nlinarith
    have : c - δ ≠ 0 := (show 0 < c - δ by linarith).ne'
    rw [hlam, hc']; field_simp; ring
  have hψv : c / (1 + c * B) * v i - ε / 2 ≤ (c - δ) / ((c - δ) * B + 1 + δ) * v i := by
    have h3 : ε / (2 * W₁) * v i ≤ ε / 2 := by
      calc ε / (2 * W₁) * v i ≤ ε / (2 * W₁) * W₁ := by gcongr; exact hvW₁ i
        _ = ε / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hδψ.le (hv0 i)]
  calc c / (1 + c * B) * v i - ε ≤ v i / B / (1 + lam) - ε / 2 := by rw [e]; linarith
    _ < (n : ℝ) * x (n - N + m n) i := by linarith
    _ ≤ (n : ℝ) * D n n i := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg n)

/-- **Yaglom's sandwich**: let `m · x m → v / B` uniformly (`a ≤ v ≤ W`, `a, B > 0`, `c ≥ 0`), and
let a family `D n k` with `D n n ≥ 0` be compared with `x` by monotonicity in both directions
(`D n N ≤ x m` forces `D n (j + N) ≤ x (j + m)`, and `x m ≤ D n N` forces
`x (j + m) ≤ D n (j + N)`). If for every `c'' > c` some `N` has `D n N ≤ c'' v / n` eventually, and
for every `0 < c' < c` some `N` has `c' v / n ≤ D n N` eventually, then `n D n n → c v / (1 + c B)`
uniformly. -/
theorem tendstoUniformly_natCast_mul_of_sandwich {ι : Type*} {D : ℕ → ℕ → ι → ℝ}
    {x : ℕ → ι → ℝ} {v : ι → ℝ} {a W B c : ℝ} (ha : 0 < a) (hva : ∀ i, a ≤ v i)
    (hvW : ∀ i, v i ≤ W) (hB : 0 < B) (hc : 0 ≤ c)
    (hx : TendstoUniformly (fun (m : ℕ) i => (m : ℝ) * x m i) (fun i => v i / B) atTop)
    (hD0 : ∀ n i, 0 ≤ D n n i)
    (hcmpU : ∀ n N m, (∀ i, D n N i ≤ x m i) → ∀ j i, D n (j + N) i ≤ x (j + m) i)
    (hcmpL : ∀ n N m, (∀ i, x m i ≤ D n N i) → ∀ j i, x (j + m) i ≤ D n (j + N) i)
    (hup : ∀ c'', c < c'' → ∃ N, ∀ᶠ n in atTop, ∀ i, D n N i ≤ c'' * v i / n)
    (hlow : ∀ c', 0 < c' → c' < c → ∃ N, ∀ᶠ n in atTop, ∀ i, c' * v i / n ≤ D n N i) :
    TendstoUniformly (fun (n : ℕ) i => (n : ℝ) * D n n i) (fun i => c / (1 + c * B) * v i)
      atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_natCast_mul_lt_of_le_div ha hva hvW hB hc hx hcmpU hup hε,
    eventually_lt_natCast_mul_of_div_le ha hva hvW hB hc hx hD0 hcmpL hlow hε] with n h1 h2 i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1 i, h2 i]

/-! ### Iterates of the tree system from a start below `𝟙` -/

section Iterates

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  {μ : ∀ R, Measure (P R)} [∀ R, IsProbabilityMeasure (μ R)]

/-- The iterates of the tree system from a start below `𝟙` stay below `𝟙`. Here the mark laws `μ R`
are probability measures. -/
theorem iterate_weightedGenFun_le_one_of_le {s : V → ℝ≥0∞} (hs : ∀ S, s S ≤ 1) (k : ℕ)
    (R : V) : (weightedGenFun c μ 1)^[k] s R ≤ 1 := by
  have h : (weightedGenFun c μ 1)^[k] s ≤ (weightedGenFun c μ 1)^[k] 1 :=
    (weightedGenFun c μ 1).monotone.iterate k fun S => hs S
  rw [Function.iterate_fixed (weightedGenFun_one_one (c := c) μ) k] at h
  exact h R

/-- The value `1 − T^k(s)` of an iterate from a start below `𝟙` lies in `[0, 1]`. Here `T` is the
tree system and the mark laws `μ R` are probability measures. -/
theorem one_sub_toReal_iterate_mem_Icc {s : V → ℝ≥0∞} (hs : ∀ S, s S ≤ 1) (k : ℕ) (R : V) :
    0 ≤ 1 - ((weightedGenFun c μ 1)^[k] s R).toReal ∧
      1 - ((weightedGenFun c μ 1)^[k] s R).toReal ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top
    (iterate_weightedGenFun_le_one_of_le (c := c) (μ := μ) hs k R)
  rw [ENNReal.toReal_one] at h
  exact ⟨by linarith, by linarith [ENNReal.toReal_nonneg (a := (weightedGenFun c μ 1)^[k] s R)]⟩

/-- **Comparison with the orbit from `0`, from above**: for a start `s ≤ 𝟙`, if after `N` steps
`1 − T^N(s)` is at every type at most `1 − T^m(0)`, the value of the orbit from `0` at time `m`, the
same holds `j` steps later at times `j + N` and `j + m`. Here `T` is the tree system and the mark
laws `μ R` are probability measures. -/
theorem one_sub_toReal_iterate_add_le_of_le {s : V → ℝ≥0∞} (hs : ∀ S, s S ≤ 1) {N m : ℕ}
    (h : ∀ S, 1 - ((weightedGenFun c μ 1)^[N] s S).toReal ≤
      1 - ((weightedGenFun c μ 1)^[m] 0 S).toReal) (j : ℕ) (R : V) :
    1 - ((weightedGenFun c μ 1)^[j + N] s R).toReal ≤
      1 - ((weightedGenFun c μ 1)^[j + m] 0 R).toReal := by
  have h0 : ∀ S, (0 : V → ℝ≥0∞) S ≤ 1 := fun S => zero_le_one
  have hle : (weightedGenFun c μ 1)^[m] 0 ≤ (weightedGenFun c μ 1)^[N] s := fun S =>
    (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (iterate_weightedGenFun_le_one_of_le h0 m S))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (iterate_weightedGenFun_le_one_of_le hs N S))).1
      (by linarith [h S])
  have h2 := (weightedGenFun c μ 1).monotone.iterate j hle R
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h2
  have := ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (iterate_weightedGenFun_le_one_of_le hs (j + N) R)) h2
  linarith

/-- **Comparison with the orbit from `0`, from below**: for a start `s ≤ 𝟙`, if after `N` steps
`1 − T^N(s)` is at every type at least `1 − T^m(0)`, the value of the orbit from `0` at time `m`,
the same holds `j` steps later at times `j + N` and `j + m`. Here `T` is the tree system and the
mark laws `μ R` are probability measures. -/
theorem le_one_sub_toReal_iterate_add_of_le {s : V → ℝ≥0∞} (hs : ∀ S, s S ≤ 1) {N m : ℕ}
    (h : ∀ S, 1 - ((weightedGenFun c μ 1)^[m] 0 S).toReal ≤
      1 - ((weightedGenFun c μ 1)^[N] s S).toReal) (j : ℕ) (R : V) :
    1 - ((weightedGenFun c μ 1)^[j + m] 0 R).toReal ≤
      1 - ((weightedGenFun c μ 1)^[j + N] s R).toReal := by
  have h0 : ∀ S, (0 : V → ℝ≥0∞) S ≤ 1 := fun S => zero_le_one
  have hle : (weightedGenFun c μ 1)^[N] s ≤ (weightedGenFun c μ 1)^[m] 0 := fun S =>
    (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (iterate_weightedGenFun_le_one_of_le hs N S))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (iterate_weightedGenFun_le_one_of_le h0 m S))).1
      (by linarith [h S])
  have h2 := (weightedGenFun c μ 1).monotone.iterate j hle R
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h2
  have := ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (iterate_weightedGenFun_le_one_of_le h0 (j + m) R)) h2
  linarith

variable [Countable V] (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)

include hc in
/-- **One more step of the tree system, read in real numbers**: `1 − T^{k+1}(s)` is
`1 − ∫ Π_S (1 − y_S) ^ c_S dμ_R` of `y = 1 − T^k(s)`. Here `s ≤ 𝟙`, `T` is the tree system, `c_S`
counts the children of type `S` and the mark laws `μ R` are probability measures. -/
theorem one_sub_toReal_iterate_succ {s : V → ℝ≥0∞} (hs : ∀ S, s S ≤ 1) (k : ℕ) (R : V) :
    1 - ((weightedGenFun c μ 1)^[k + 1] s R).toReal = 1 - ∫ x, (c R x).prod
      (fun S j => (1 - (1 - ((weightedGenFun c μ 1)^[k] s S).toReal)) ^ j) ∂μ R := by
  simp only [sub_sub_cancel]
  rw [integral_prod_pow_eq_toReal_weightedGenFun hc (fun S => ENNReal.toReal_nonneg)
    (fun S => by linarith [(one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs k S).1]) R]
  simp only [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (iterate_weightedGenFun_le_one_of_le hs k _)), Function.iterate_succ_apply']

include hc hbd in
/-- **The mean kernel bounds `1 − T^k(s)` from above**: from a start `s ≤ 𝟙`,
`1 − T^k(s) ≤ M^k (𝟙 − s)`, read in `[0, ∞]`. Here `T` is the tree system, `M` the mean kernel,
every offspring vector has degree at most `bd` and the mark laws `μ R` are probability measures. -/
theorem ofReal_one_sub_toReal_iterate_le {s : V → ℝ≥0∞} (hs : ∀ S, s S ≤ 1) (k : ℕ) (R : V) :
    ENNReal.ofReal (1 - ((weightedGenFun c μ 1)^[k] s R).toReal) ≤
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k •
        fun S => ENNReal.ofReal (1 - (s S).toReal)) R := by
  set K := MultitypeGaltonWatson.meanKernel (offspringLaw c μ) with hK
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    set y : V → ℝ := fun S => 1 - ((weightedGenFun c μ 1)^[k] s S).toReal with hy
    have hy0 : ∀ S, 0 ≤ y S := fun S => (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs k S).1
    have hy1 : ∀ S, y S ≤ 1 := fun S => (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs k S).2
    rw [one_sub_toReal_iterate_succ hc hs k R, pow_succ', mul_smul]
    calc ENNReal.ofReal (1 - ∫ x, (c R x).prod (fun S j => (1 - y S) ^ j) ∂μ R)
        ≤ ENNReal.ofReal (NonnegKernel.realAction K y R) :=
          ENNReal.ofReal_le_ofReal (one_sub_integral_prod_le_realAction hc hbd hy0 hy1 R)
      _ = (K • fun S => ENNReal.ofReal (y S)) R := by
          rw [hK, meanKernel_smul_ofReal_apply hc hbd hy0 hy1 R,
            realAction_meanKernel_eq_integral hc hbd hy0 hy1 R]
      _ ≤ _ := NonnegKernel.smul_mono_right K (fun S => ih S) R

include hc hbd in
/-- **The values `1 − T^k(s)` grow at most by the factor `bd` per step**: if `1 − s ≤ σ`, then
`1 − T^k(s) ≤ bd ^ k σ`. Here `s ≤ 𝟙`, `T` is the tree system, every offspring vector has degree at
most `bd` and the mark laws `μ R` are probability measures. -/
theorem one_sub_toReal_iterate_le_pow_mul {s : V → ℝ≥0∞} (hs : ∀ S, s S ≤ 1) {σ : ℝ}
    (hσ : ∀ S, 1 - (s S).toReal ≤ σ) (k : ℕ) (R : V) :
    1 - ((weightedGenFun c μ 1)^[k] s R).toReal ≤ (bd : ℝ) ^ k * σ := by
  induction k generalizing R with
  | zero => simpa using hσ R
  | succ k ih =>
    set y : V → ℝ := fun S => 1 - ((weightedGenFun c μ 1)^[k] s S).toReal with hy
    have hy0 : ∀ S, 0 ≤ y S := fun S => (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs k S).1
    have hy1 : ∀ S, y S ≤ 1 := fun S => (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs k S).2
    have hb0 : 0 ≤ (bd : ℝ) ^ k * σ := (hy0 R).trans (ih R)
    rw [one_sub_toReal_iterate_succ hc hs k R]
    refine (one_sub_integral_prod_le_realAction hc hbd hy0 hy1 R).trans ?_
    rw [realAction_meanKernel_eq_integral hc hbd hy0 hy1 R]
    calc ∫ x, (c R x).sum (fun S j => (j : ℝ) * y S) ∂μ R
        ≤ ∫ _x, (bd : ℝ) * ((bd : ℝ) ^ k * σ) ∂μ R :=
          integral_mono (integrable_sum_mul hc hbd hy0 hy1 R) (integrable_const _) fun x =>
            (Finsupp.sum_mul_le_degree_mul (c R x) fun S => ih S).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hbd R x) hb0)
      _ = (bd : ℝ) ^ (k + 1) * σ := by simp [pow_succ]; ring

include hc hbd in
/-- **The tree system bounds `1 − T^k(s)` from below to second order**: if every value `1 − T^j(s)`,
`j < k`, is at most `σ`, then `(1 − bd σ / 2) ^ k M^k (𝟙 − s) ≤ 1 − T^k(s)`, read in `[0, ∞]`. Here
`s ≤ 𝟙`, `T` is the tree system, `M` the mean kernel, every offspring vector has degree at most `bd`
and the mark laws `μ R` are probability measures. -/
theorem ofReal_pow_mul_le_ofReal_one_sub_toReal_iterate {s : V → ℝ≥0∞} (hs : ∀ S, s S ≤ 1)
    {σ : ℝ} (k : ℕ) (hσ : ∀ j < k, ∀ S, 1 - ((weightedGenFun c μ 1)^[j] s S).toReal ≤ σ)
    (R : V) :
    ENNReal.ofReal (1 - bd * σ / 2) ^ k *
        (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k •
          fun S => ENNReal.ofReal (1 - (s S).toReal)) R ≤
      ENNReal.ofReal (1 - ((weightedGenFun c μ 1)^[k] s R).toReal) := by
  set K := MultitypeGaltonWatson.meanKernel (offspringLaw c μ) with hK
  set θ : ℝ := 1 - bd * σ / 2 with hθ
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    set y : V → ℝ := fun S => 1 - ((weightedGenFun c μ 1)^[k] s S).toReal with hy
    have hy0 : ∀ S, 0 ≤ y S := fun S => (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs k S).1
    have hy1 : ∀ S, y S ≤ 1 := fun S => (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs k S).2
    have ih' := ih (fun j hj => hσ j (Nat.lt_succ_of_lt hj))
    have hKc : ∀ (t : ℝ≥0∞) (z : V → ℝ≥0∞), (K • fun S => t * z S) R = t * (K • z) R :=
      fun t z => by simpa using NonnegKernel.pow_smul_const_mul_apply K 1 t z R
    rw [one_sub_toReal_iterate_succ hc hs k R, pow_succ' (ENNReal.ofReal θ) k, mul_assoc,
      pow_succ' K k, mul_smul, ← hKc]
    calc ENNReal.ofReal θ * (K • fun S => ENNReal.ofReal θ ^ k *
          (K ^ k • fun S => ENNReal.ofReal (1 - (s S).toReal)) S) R
        ≤ ENNReal.ofReal θ * (K • fun S => ENNReal.ofReal (y S)) R := by
          gcongr
          exact NonnegKernel.smul_mono_right K (fun S => ih' S) R
      _ = ENNReal.ofReal θ * ENNReal.ofReal (NonnegKernel.realAction K y R) := by
          rw [hK, meanKernel_smul_ofReal_apply hc hbd hy0 hy1 R,
            realAction_meanKernel_eq_integral hc hbd hy0 hy1 R]
      _ ≤ ENNReal.ofReal (1 - ∫ x, (c R x).prod (fun S j => (1 - y S) ^ j) ∂μ R) := by
          rcases le_total θ 0 with h | h
          · rw [ENNReal.ofReal_of_nonpos h, zero_mul]; exact bot_le
          · rw [← ENNReal.ofReal_mul h]
            exact ENNReal.ofReal_le_ofReal
              (mul_realAction_le_one_sub_integral_prod hc hbd hy0 hy1
                (fun S => hσ k (Nat.lt_succ_self k) S) R)

include hc hbd in
/-- A power of the mean kernel on a real vector with values in `[0, 1]` is finite, and its value
read in `ℝ` is the real action. Here every offspring vector has degree at most `bd` and the mark
laws `μ R` are probability measures. -/
private theorem toReal_pow_meanKernel_smul_ofReal {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hy1 : ∀ S, y S ≤ 1) (N : ℕ) (R : V) :
    (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ N •
        fun S => ENNReal.ofReal (y S)) R ≠ ⊤ ∧
      ((MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ N •
          fun S => ENNReal.ofReal (y S)) R).toReal =
        (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ N).realAction y R := by
  set K := MultitypeGaltonWatson.meanKernel (offspringLaw c μ) with hK
  have h1 : K • (1 : V → ℝ≥0∞) ≤ (bd : ℝ≥0∞) • (1 : V → ℝ≥0∞) := fun R => by
    have h : (K • fun _ : V => ENNReal.ofReal 1) R ≤ bd := by
      rw [hK, meanKernel_smul_ofReal_apply hc hbd (y := fun _ => 1) (fun _ => zero_le_one)
        (fun _ => le_rfl) R]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      calc ∫ x, (c R x).sum (fun _ j => (j : ℝ) * 1) ∂μ R ≤ ∫ _x, (bd : ℝ) ∂μ R :=
            integral_mono
              (integrable_sum_mul hc hbd (y := fun _ => 1) (fun _ => zero_le_one)
                (fun _ => le_rfl) R) (integrable_const _) fun x =>
              (Finsupp.sum_mul_le_degree_mul (c R x) fun _ => le_rfl).trans
                (by rw [mul_one]; exact_mod_cast hbd R x)
        _ = (bd : ℝ≥0∞).toReal := by simp
    simp only [ENNReal.ofReal_one] at h
    simpa [Pi.one_def] using h
  have hfin : ∀ R, (K ^ N • fun S => ENNReal.ofReal (y S)) R ≠ ⊤ := fun R => by
    have h2 := (NonnegKernel.smul_mono_right (K ^ N)
      (y := fun S => ENNReal.ofReal (y S)) (fun S => ENNReal.ofReal_le_one.2 (hy1 S)) R).trans
      (NonnegKernel.pow_smul_le_pow_smul_of_smul_le h1 N R)
    exact ne_top_of_le_ne_top (by simp) h2
  refine ⟨hfin R, ?_⟩
  have h := congrFun (NonnegKernel.realAction_toReal (K := K ^ N) hfin) R
  simp only [ENNReal.toReal_ofReal (hy0 _)] at h
  exact h.symm

include hc hbd in
/-- **The mean kernel bounds `1 − T^N(s)` from above, read in `ℝ`**: from a start `s ≤ 𝟙`,
`1 − T^N(s)(R) ≤ (M^N (𝟙 − s))(R)` in the real action. Here `T` is the tree system, `M` the mean
kernel, every offspring vector has degree at most `bd` and the mark laws `μ R` are probability
measures. -/
theorem one_sub_toReal_iterate_le_realAction_pow {s : V → ℝ≥0∞} (hs : ∀ S, s S ≤ 1) (N : ℕ)
    (R : V) :
    1 - ((weightedGenFun c μ 1)^[N] s R).toReal ≤
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ N).realAction
        (fun S => 1 - (s S).toReal) R := by
  have hy0 : ∀ S, 0 ≤ 1 - (s S).toReal := fun S =>
    (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs 0 S).1
  have hy1 : ∀ S, 1 - (s S).toReal ≤ 1 := fun S =>
    (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs 0 S).2
  have h := ofReal_one_sub_toReal_iterate_le (μ := μ) hc hbd hs N R
  obtain ⟨hfin, heq⟩ := toReal_pow_meanKernel_smul_ofReal (μ := μ) hc hbd hy0 hy1 N R
  rw [← heq]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h

include hc hbd in
/-- **The tree system bounds `1 − T^N(s)` from below to second order, read in `ℝ`**: from a start
`s ≤ 𝟙` with `1 − s ≤ σ` and `bd (bd + 1) ^ N σ ≤ 2`,
`(1 − bd (bd + 1) ^ N σ / 2) ^ N (M^N (𝟙 − s))(R) ≤ 1 − T^N(s)(R)` in the real action. Here `T` is
the tree system, `M` the mean kernel, every offspring vector has degree at most `bd` and the mark
laws `μ R` are probability measures. -/
theorem pow_mul_realAction_pow_le_one_sub_toReal_iterate {s : V → ℝ≥0∞} (hs : ∀ S, s S ≤ 1)
    {σ : ℝ} (hσ : ∀ S, 1 - (s S).toReal ≤ σ) (N : ℕ)
    (hN : (bd : ℝ) * ((bd + 1) ^ N * σ) ≤ 2) (R : V) :
    (1 - bd * ((bd + 1) ^ N * σ) / 2) ^ N *
        (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ N).realAction
          (fun S => 1 - (s S).toReal) R ≤
      1 - ((weightedGenFun c μ 1)^[N] s R).toReal := by
  have hy0 : ∀ S, 0 ≤ 1 - (s S).toReal := fun S =>
    (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs 0 S).1
  have hy1 : ∀ S, 1 - (s S).toReal ≤ 1 := fun S =>
    (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs 0 S).2
  have hσ0 : 0 ≤ σ := (hy0 R).trans (hσ R)
  have hj : ∀ j < N, ∀ S, 1 - ((weightedGenFun c μ 1)^[j] s S).toReal ≤
      (bd + 1 : ℝ) ^ N * σ := fun j hj S => by
    refine (one_sub_toReal_iterate_le_pow_mul (μ := μ) hc hbd hs hσ j S).trans ?_
    have hb1 : (bd : ℝ) ^ j ≤ (bd + 1) ^ N :=
      (pow_le_pow_left₀ (Nat.cast_nonneg bd) (by linarith) j).trans
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg bd : (0 : ℝ) ≤ bd)]) hj.le)
    exact mul_le_mul_of_nonneg_right hb1 hσ0
  have h := ofReal_pow_mul_le_ofReal_one_sub_toReal_iterate (μ := μ) hc hbd hs N hj R
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
    (toReal_pow_meanKernel_smul_ofReal hc hbd hy0 hy1 N R).2, ENNReal.toReal_ofReal
      (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) hs N R).1] at h2

end Iterates

/-! ### The generating-function limit -/

section Core

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  {μ : ∀ R, Measure (P R)} [∀ R, IsProbabilityMeasure (μ R)]

/-- **Yaglom's generating-function limit, uniform in the type, with the mean kernel named.** Under
the hypotheses of Kolmogorov's estimate for a marked branching process (countably many types,
offspring vectors of degree at most `bd`, a bounded Perron vector `v` of the mean kernel `K` at
eigenvalue `1`, a Doeblin condition for `K`, a finishing floor, and `u` with `uK = u` and
`⟨u, v⟩ = 1`; `MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_eq`), let
`s n ∈ [0, 1]^V` with `n (1 − s n) ≤ C₀` and `n (1 − s n (S)) → z S` at every type. Then
`n (1 − T^n(s n)) → c v / (1 + c B)` uniformly, `c = Σ_S u_S z_S`, `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]` and
`T` the tree system, whose generating functions are `𝔉` and `𝔉″` their second derivatives. -/
theorem tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_tendsto_of_eq [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd) {K : NonnegKernel V}
    (hK : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) = K) (Pv : K.BoundedPerronVector)
    (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF V} (hD : K.IsDoeblin n₀ c₀ 𝔡)
    (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R)
    {u : V → ℝ≥0∞} (hu : NonnegKernel.transpose K • u = u) (huv : ∑' R, u R * Pv.vec R = 1)
    {s : ℕ → V → ℝ} (hs0 : ∀ n S, 0 ≤ s n S) (hs1 : ∀ n S, s n S ≤ 1) {C₀ : ℝ}
    (hC₀ : ∀ (n : ℕ) S, (n : ℝ) * (1 - s n S) ≤ C₀) {z : V → ℝ}
    (hz : ∀ S, Tendsto (fun n : ℕ => (n : ℝ) * (1 - s n S)) atTop (𝓝 (z S))) :
    TendstoUniformly (fun (n : ℕ) R => (n : ℝ) *
        (1 - ((weightedGenFun c μ 1)^[n] (fun S => ENNReal.ofReal (s n S)) R).toReal))
      (fun R => (∑' S, (u S).toReal * z S) / (1 + (∑' S, (u S).toReal * z S) *
        ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2) *
          (Pv.vec R).toReal) atTop := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Metric.tendstoUniformly_iff]
    exact fun ε _ => Eventually.of_forall fun _ R => isEmptyElim R
  obtain ⟨R₀⟩ := id hV
  obtain ⟨hB, hkol⟩ :=
    tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_eq hc hbd hK Pv hρ hD hfloor hu huv
  set B := ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2 with hBdef
  have hρ' : Pv.radius ≠ ⊤ := by rw [hρ]; exact ENNReal.one_ne_top
  have hu' : NonnegKernel.transpose K • u = Pv.radius • u := by rw [hρ, one_smul]; exact hu
  have husum : ∑' R, u R ≠ ⊤ := Pv.tsum_ne_top_of_transpose_smul_eq hρ' hD hu' huv
  set ur : V → ℝ := fun R => (u R).toReal with hurdef
  have hur0 : ∀ R, 0 ≤ ur R := fun R => ENNReal.toReal_nonneg
  have hursum : Summable ur := ENNReal.summable_toReal husum
  obtain ⟨vlow, vup, hvlow0, hvrlow, hvrup⟩ := Pv.exists_le_toReal_vec_and_toReal_vec_le
  set vr : V → ℝ := fun R => (Pv.vec R).toReal with hvrdef
  have ha : (0 : ℝ) < vlow := by exact_mod_cast hvlow0
  have hvr0 : ∀ R, 0 ≤ vr R := fun R => ha.le.trans (hvrlow R)
  -- the starts and the values `1 − T^k(s)`
  set S₀ : ℕ → V → ℝ≥0∞ := fun n S => ENNReal.ofReal (s n S) with hS₀
  have hS₀1 : ∀ n S, S₀ n S ≤ 1 := fun n S => ENNReal.ofReal_le_one.2 (hs1 n S)
  have hS₀r : ∀ n S, (S₀ n S).toReal = s n S := fun n S => ENNReal.toReal_ofReal (hs0 n S)
  set D : ℕ → ℕ → V → ℝ := fun n k R =>
    1 - ((weightedGenFun c μ 1)^[k] (S₀ n) R).toReal with hDdef
  set x : ℕ → V → ℝ := fun m R => 1 - ((weightedGenFun c μ 1)^[m] 0 R).toReal with hxdef
  have hC₀0 : 0 ≤ C₀ := by simpa using hC₀ 0 R₀
  have hy0 : ∀ n S, 0 ≤ 1 - s n S := fun n S => by linarith [hs1 n S]
  have hyσ : ∀ n S, 1 ≤ n → 1 - s n S ≤ C₀ / n := fun n S hn => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn0, mul_comm]; exact hC₀ n S
  -- the limit vector and the pairing
  have hz0 : ∀ S, 0 ≤ z S := fun S =>
    ge_of_tendsto' (hz S) fun n => mul_nonneg (Nat.cast_nonneg n) (hy0 n S)
  set cz := ∑' S, ur S * z S with hczdef
  have hcz0 : 0 ≤ cz := tsum_nonneg fun S => mul_nonneg (hur0 S) (hz0 S)
  have hA : Tendsto (fun n : ℕ => ∑' S, ur S * ((n : ℝ) * (1 - s n S))) atTop (𝓝 cz) :=
    tendsto_tsum_of_dominated_convergence (bound := fun S => ur S * C₀)
      (hursum.mul_right C₀) (fun S => (hz S).const_mul (ur S))
      (Eventually.of_forall fun n S => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hur0 S)
          (mul_nonneg (Nat.cast_nonneg n) (hy0 n S)))]
        exact mul_le_mul_of_nonneg_left (hC₀ n S) (hur0 S))
  have hpair : ∀ n : ℕ, (n : ℝ) * ∑' S, ur S * (1 - s n S) =
      ∑' S, ur S * ((n : ℝ) * (1 - s n S)) := fun n => by
    rw [← tsum_mul_left]; exact tsum_congr fun S => by ring
  -- the gap, read on real vectors
  obtain ⟨Cg, g, hCg0, hg0, hg1, hgap⟩ := Pv.exists_abs_realAction_pow_sub_le hρ' hD
  have hgap' : ∀ n N R, 1 ≤ n → |(K ^ N).realAction (fun S => 1 - s n S) R -
      vr R * ∑' S, ur S * (1 - s n S)| ≤ Cg * g ^ N * (C₀ / n) := fun n N R hn => by
    have h := ((hgap u hu' huv (fun S => 1 - s n S) (C₀ / n) fun S => by
      rw [abs_of_nonneg (hy0 n S)]; exact hyσ n S hn) N).2 R
    simpa [hρ] using h
  have hY : ∀ n, (fun S => 1 - (S₀ n S).toReal) = fun S => 1 - s n S := fun n =>
    funext fun S => by rw [hS₀r]
  have hgN : Tendsto (fun N : ℕ => Cg * g ^ N * C₀) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg1).const_mul Cg).mul_const C₀
  -- the upper bound after `N` steps
  have hup : ∀ c'', cz < c'' → ∃ N, ∀ᶠ n in atTop, ∀ R, D n N R ≤ c'' * vr R / n := by
    intro c'' hc''
    set η := (c'' - cz) / 2 with hη
    have hη0 : 0 < η := by rw [hη]; linarith
    obtain ⟨N, hN⟩ := (hgN.eventually (ge_mem_nhds (mul_pos hη0 ha))).exists
    refine ⟨N, ?_⟩
    filter_upwards [hA.eventually (ge_mem_nhds (show cz < cz + η by linarith)),
      eventually_ge_atTop 1] with n hn hn1 R
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h2 := one_sub_toReal_iterate_le_realAction_pow (μ := μ) hc hbd (hS₀1 n) N R
    rw [hY n, hK] at h2
    change D n N R ≤ _ at h2
    have h3 := (abs_le.1 (hgap' n N R hn1)).2
    have h4 : (n : ℝ) * D n N R ≤ vr R * ((n : ℝ) * ∑' S, ur S * (1 - s n S)) +
        Cg * g ^ N * C₀ := by
      have e : (n : ℝ) * (Cg * g ^ N * (C₀ / n)) = Cg * g ^ N * C₀ := by field_simp
      have := mul_le_mul_of_nonneg_left (show D n N R ≤
        vr R * (∑' S, ur S * (1 - s n S)) + Cg * g ^ N * (C₀ / n) by linarith) hn0.le
      rwa [mul_add, e, mul_left_comm] at this
    rw [hpair] at h4
    rw [le_div_iff₀ hn0]
    have h5 := mul_le_mul_of_nonneg_left hn (hvr0 R)
    have h6 := mul_le_mul_of_nonneg_left (hvrlow R) hη0.le
    have hc2' : c'' = cz + 2 * η := by rw [hη]; ring
    rw [mul_comm, hc2']
    linarith
  -- the lower bound after `N` steps
  have hlow : ∀ c', 0 < c' → c' < cz → ∃ N, ∀ᶠ n in atTop, ∀ R, c' * vr R / n ≤ D n N R := by
    intro c' hc'0 hc'
    set η := (cz - c') / 3 with hη
    have hη0 : 0 < η := by rw [hη]; linarith
    obtain ⟨N, hN⟩ := (hgN.eventually (ge_mem_nhds (mul_pos hη0 ha))).exists
    refine ⟨N, ?_⟩
    set θ : ℕ → ℝ := fun n => 1 - bd * ((bd + 1) ^ N * (C₀ / n)) / 2 with hθ
    have hθlim : Tendsto θ atTop (𝓝 1) := by
      have h := ((tendsto_const_div_atTop_nhds_zero_nat C₀).const_mul
        ((bd : ℝ) * (bd + 1) ^ N)).div_const 2
      have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      simp only [mul_zero, zero_div, sub_zero] at h'
      refine h'.congr fun n => ?_
      simp only [hθ]; ring
    have hθA := (hθlim.pow N).mul hA
    rw [one_pow, one_mul] at hθA
    filter_upwards [hθA.eventually (le_mem_nhds (show cz - η < cz by linarith)),
      hθlim.eventually (le_mem_nhds (show (0 : ℝ) < 1 by norm_num)), eventually_ge_atTop 1]
      with n hn hθ0 hn1 R
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hθ1 : θ n ≤ 1 := by
      simp only [hθ]
      have : 0 ≤ (bd : ℝ) * ((bd + 1) ^ N * (C₀ / n)) := by positivity
      linarith
    have h2 := pow_mul_realAction_pow_le_one_sub_toReal_iterate (μ := μ) hc hbd (hS₀1 n)
      (σ := C₀ / n) (fun S => by rw [hS₀r]; exact hyσ n S hn1) N
      (by simp only [hθ] at hθ0; linarith) R
    rw [hY n, hK] at h2
    change θ n ^ N * _ ≤ D n N R at h2
    have h3 := (abs_le.1 (hgap' n N R hn1)).1
    have hθN0 : 0 ≤ θ n ^ N := pow_nonneg (by simpa [hθ] using hθ0) N
    have hθN1 : θ n ^ N ≤ 1 := pow_le_one₀ (by simpa [hθ] using hθ0) hθ1
    have hE0 : 0 ≤ Cg * g ^ N * C₀ := by positivity
    -- `n D ≥ θ^N (vr ⟨u, n y⟩ − E)`
    have h4 : θ n ^ N * (vr R * ((n : ℝ) * ∑' S, ur S * (1 - s n S)) - Cg * g ^ N * C₀) ≤
        (n : ℝ) * D n N R := by
      have e : (n : ℝ) * (Cg * g ^ N * (C₀ / n)) = Cg * g ^ N * C₀ := by field_simp
      have h5 : vr R * ((n : ℝ) * ∑' S, ur S * (1 - s n S)) - Cg * g ^ N * C₀ ≤
          (n : ℝ) * (K ^ N).realAction (fun S => 1 - s n S) R := by
        have := mul_le_mul_of_nonneg_left (show vr R * (∑' S, ur S * (1 - s n S)) -
          Cg * g ^ N * (C₀ / n) ≤ (K ^ N).realAction (fun S => 1 - s n S) R by linarith) hn0.le
        rwa [mul_sub, e, mul_left_comm] at this
      calc θ n ^ N * (vr R * ((n : ℝ) * ∑' S, ur S * (1 - s n S)) - Cg * g ^ N * C₀)
          ≤ θ n ^ N * ((n : ℝ) * (K ^ N).realAction (fun S => 1 - s n S) R) :=
            mul_le_mul_of_nonneg_left h5 hθN0
        _ = (n : ℝ) * (θ n ^ N * (K ^ N).realAction (fun S => 1 - s n S) R) := by ring
        _ ≤ (n : ℝ) * D n N R := mul_le_mul_of_nonneg_left h2 hn0.le
    rw [hpair] at h4
    rw [div_le_iff₀ hn0]
    have h6 : θ n ^ N * (vr R * ∑' S, ur S * ((n : ℝ) * (1 - s n S))) ≥ vr R * (cz - η) := by
      rw [ge_iff_le, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hn (hvr0 R)
    have h7 := mul_le_mul_of_nonneg_left (hvrlow R) hη0.le
    have h8 : θ n ^ N * (Cg * g ^ N * C₀) ≤ Cg * g ^ N * C₀ := mul_le_of_le_one_left hE0 hθN1
    have hc'eq : c' = cz - 3 * η := by rw [hη]; ring
    have h9 : 0 ≤ vr R * η := mul_nonneg (hvr0 R) hη0.le
    rw [mul_sub] at h4
    rw [mul_comm (D n N R), hc'eq]
    linarith
  -- the comparisons
  have hcmpU : ∀ n N m, (∀ R, D n N R ≤ x m R) → ∀ j R, D n (j + N) R ≤ x (j + m) R :=
    fun n N m h j R => one_sub_toReal_iterate_add_le_of_le (hS₀1 n) h j R
  have hcmpL : ∀ n N m, (∀ R, x m R ≤ D n N R) → ∀ j R, x (j + m) R ≤ D n (j + N) R :=
    fun n N m h j R => le_one_sub_toReal_iterate_add_of_le (hS₀1 n) h j R
  have hD0 : ∀ n R, 0 ≤ D n n R := fun n R =>
    (one_sub_toReal_iterate_mem_Icc (c := c) (μ := μ) (hS₀1 n) n R).1
  exact tendstoUniformly_natCast_mul_of_sandwich ha hvrlow hvrup hB hcz0 hkol hD0 hcmpU hcmpL
    hup hlow

/-- **Yaglom's generating-function limit, uniform in the type, at countably many types** (the
analytic core of Yaglom's theorem; Joffe and Spitzer's comparison with the orbit from `0`, with a
uniform gap). Let the marked branching process have countably many types, offspring vectors of
degree at most `bd`, a bounded Perron vector `v` of its mean kernel at eigenvalue `1`, a Doeblin
condition, and a finishing floor, and let `u` be the left fixed vector with `⟨u, v⟩ = 1`. Let
`s n ∈ [0, 1]^V` with `n (1 − s n) ≤ C₀` at every type and `n (1 − s n (S)) → z S` at every type
`S`. Then `n (1 − T^n(s n)(R)) → c v_R / (1 + c B)` uniformly in `R`, with `c = ⟨u, z⟩`,
`B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]` and `T` the tree system, whose generating functions are `𝔉` and `𝔉″`
their second derivatives. -/
theorem tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_tendsto [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin n₀ c₀ 𝔡)
    (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R)
    {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) • u = u)
    (huv : ∑' R, u R * Pv.vec R = 1)
    {s : ℕ → V → ℝ} (hs0 : ∀ n S, 0 ≤ s n S) (hs1 : ∀ n S, s n S ≤ 1) {C₀ : ℝ}
    (hC₀ : ∀ (n : ℕ) S, (n : ℝ) * (1 - s n S) ≤ C₀) {z : V → ℝ}
    (hz : ∀ S, Tendsto (fun n : ℕ => (n : ℝ) * (1 - s n S)) atTop (𝓝 (z S))) :
    TendstoUniformly (fun (n : ℕ) R => (n : ℝ) *
        (1 - ((weightedGenFun c μ 1)^[n] (fun S => ENNReal.ofReal (s n S)) R).toReal))
      (fun R => (∑' S, (u S).toReal * z S) / (1 + (∑' S, (u S).toReal * z S) *
        ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2) *
          (Pv.vec R).toReal) atTop :=
  tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_tendsto_of_eq hc hbd rfl Pv hρ hD hfloor
    hu huv hs0 hs1 hC₀ hz

end Core

end MarkedGaltonWatson
