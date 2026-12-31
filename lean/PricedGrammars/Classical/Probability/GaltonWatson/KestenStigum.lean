/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Process
import Mathlib.Probability.Independence.Integration
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigumVariance
import PricedGrammars.Classical.Probability.GaltonWatson.RandomSum

/-!
# The Kesten–Stigum theorem

For the single-type Galton–Watson process `Z n` of
`PricedGrammars/Classical/Probability/GaltonWatson/Process.lean`
with offspring law `p` of finite mean `m > 1`, the almost-sure limit `W` of the martingale
`Z n / m ^ n` has mean `1` if and only if `∑ k log k p k < ∞` (the `L log L` condition), and
`W = 0` almost surely otherwise. Under `L log L` the martingale is uniformly integrable, so it
converges to `W` in `L¹`, and `W` vanishes exactly on extinction: `ℙ(W = 0) = extinctionProb p`
and `{W > 0} = {∀ n, Z n > 0}` up to a null set. No second moment is assumed.

The sufficiency proof truncates the offspring count of generation `k` at the level `m ^ k`:
`Z n / m ^ n` is a martingale bounded in `L²` (the truncated, centred offspring) plus a family
dominated by one integrable function (the large offspring counts and their means), whose
integrability is the `L log L` condition. The converse iterates the functional equation
`φ (m t) = f (φ t)` of the Laplace transform `φ` of `W` towards `t = 0`: if `𝔼 W > 0`, the
defects `m - (1 - f (1 - s)) / s` along `s = δ m ^ (-j)` have a finite sum, and that sum
controls `∑ k log k p k`.

## Main definitions

* `GaltonWatson.lowerPart`, `GaltonWatson.upperPart` — an offspring count cut at a level `c`:
  the part `≤ c` and the part `> c`.
* `GaltonWatson.lowerMean`, `GaltonWatson.upperMean` — their means under the offspring law.
* `GaltonWatson.truncatedIncrement`, `GaltonWatson.truncatedMartingale` — the cut, centred and
  normalised offspring of generation `k`, and their sum over the generations before `n`.
* `GaltonWatson.largePartBound` — the bound of the remaining part of generation `k`.
* `GaltonWatson.chordSlope` — the chord slope `(1 - f (1 - s)) / s` of the offspring
  generating function, as the series `∑ p k ∑_{i < k} (1 - s) ^ i`.

## Main results

Statements on the process take a probability measure `μ` on `ℕ` and `p : ℕ → ℝ` with
`μ.real {k} = p k`, the mean as `HasSum (fun k ↦ k * p k) m` with `1 < m`, and the `L log L`
condition, where named, as `Summable fun j ↦ j * Real.log j * p j`; `W` is
`filtration.limitProcess (fun n ω ↦ Z n ω / m ^ n) (offspringArrayLaw μ)`.

* `GaltonWatson.integral_limitProcess_generationSize_div_eq_one_iff` — **the Kesten–Stigum
  theorem**: `𝔼 W = 1` if and only if `∑ j log j p j < ∞`.
* `GaltonWatson.limitProcess_generationSize_div_ae_eq_zero` — if the series is not summable,
  `W = 0` almost surely.
* `GaltonWatson.uniformIntegrable_generationSize_div`,
  `GaltonWatson.tendsto_eLpNorm_one_generationSize_div_sub_limitProcess`,
  `GaltonWatson.integral_limitProcess_generationSize_div_of_summable_mul_log` — under `L log L`:
  `Z n / m ^ n` is uniformly integrable, converges to `W` in `L¹`, and `𝔼 W = 1`.
* `GaltonWatson.summable_mul_log_of_integral_limitProcess_ne_zero` — the converse: `𝔼 W ≠ 0`
  implies `∑ j log j p j < ∞`.
* `GaltonWatson.measure_limitProcess_generationSize_div_eq_zero_of_summable_mul_log`,
  `GaltonWatson.setOf_limitProcess_generationSize_div_pos_ae_eq_of_summable_mul_log` — under
  `L log L`, `ℙ(W = 0) = extinctionProb p` and `{W > 0}` is survival up to a null set; the
  forms ending in `_of_integral_ne_zero` take `𝔼 W ≠ 0` instead.
* `GaltonWatson.martingale_truncatedMartingale`,
  `GaltonWatson.exists_integral_sq_truncatedMartingale_le` — at a finite mean `m > 1` (no
  `L log L`), the truncated martingale is a martingale bounded in `L²`.
* `ProbabilityTheory.lintegral_ofReal_sq_sum_range_eq_of_indepFun` — for independent real
  `X i` of mean `0` and second moment `v`, and a count `N` independent of the sequence,
  `𝔼[(∑_{i < N} X i)²] = v 𝔼[N]` in `ℝ≥0∞`.
* `MeasureTheory.unifIntegrable_of_enorm_le`, `MeasureTheory.unifIntegrable_one_of_eLpNorm_two_le`
  — a family dominated by one function of finite lower integral, and a family bounded in
  `L²`, are uniformly integrable in `L¹`.

## Modeling decisions

* The process, its filtration by generations and the limit `W` are those of

  `PricedGrammars/Classical/Probability/GaltonWatson/Process.lean`; `W` is Mathlib's
  `Filtration.limitProcess`, the
  almost-sure limit by `GaltonWatson.ae_tendsto_generationSize_div`.
* The `L log L` condition is the summability of `j * Real.log j * p j`. Mathlib's `Real.log`
  vanishes at `0` and `1`, so the terms are `j log⁺ j p j ≥ 0` and summability is finiteness of
  `𝔼[ξ log⁺ ξ]` for an offspring count `ξ`.
* The truncation level of generation `k` is `m ^ k`, compared as a real number; the parts are
  natural numbers, so the random-sum identities of
  `PricedGrammars/Classical/Probability/GaltonWatson/RandomSum.lean` apply to them.
* Uniform integrability is Mathlib's `UniformIntegrable` with exponent `1`; `L¹` convergence
  is `eLpNorm (W n - W) 1 → 0`.
* The converse is stated as "`𝔼 W ≠ 0` implies `L log L`"; with `W ≥ 0` this is the same as
  "`L log L` fails implies `W = 0` almost surely".

## Scope

* Both directions are proved, by the analytic route: sufficiency by truncation at `m ^ k`
  (an `L²` martingale plus a dominated family), the converse by the functional equation of
  the Laplace transform of `W`. No size-biased tree or change of measure is constructed.
* Single-type processes from one individual, at a finite mean `m > 1`. A mean `m ≤ 1` and an
  infinite mean are not treated.
* The law of `W` is not described beyond its mean, its null set and the facts of
  `PricedGrammars/Classical/Probability/GaltonWatson/KestenStigumVariance.lean`; absolute continuity
  of `W` on `(0, ∞)` and the Seneta–Heyde norming when `L log L` fails are not proved.
* Single-type only; the multitype theorem is in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/KestenStigum.lean` (sufficiency) and
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/KestenStigumConverse.lean`
  (necessity).
* The truncated martingale and the large-part bound are proof devices tied to the level
  `m ^ k`; no other truncation is stated.

## References

* H. Kesten, B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*,
  Ann. Math. Statist. 37 (1966).
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Chapter I.10.
* R. Lyons, R. Pemantle, Y. Peres, *Conceptual proofs of L log L criteria for mean behavior of
  branching processes*, Ann. Probab. 23 (1995).

## Tags

Galton–Watson process, Kesten–Stigum theorem, L log L, uniform integrability, martingale
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α β ι : Type*} {m0 : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup β]

/-- A family dominated almost everywhere by one function of finite lower integral is uniformly
integrable in `L¹`. -/
theorem unifIntegrable_of_enorm_le {f : ι → α → β} {g : α → ℝ≥0∞} (hg : ∫⁻ x, g x ∂μ ≠ ∞)
    (hfg : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ₑ ≤ g x) : UnifIntegrable f 1 μ := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg (ε := ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.2 hε).ne'
  have hδ1 : 0 < (min δ 1).toReal :=
    ENNReal.toReal_pos (lt_min hδ one_pos).ne' (min_le_right δ 1 |>.trans_lt ENNReal.one_lt_top).ne
  refine ⟨(min δ 1).toReal / 2, half_pos hδ1, fun i s hs hμs => ?_⟩
  have hlt : μ s < δ := by
    refine hμs.trans_lt ?_
    calc ENNReal.ofReal ((min δ 1).toReal / 2) < ENNReal.ofReal (min δ 1).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hδ1).2 (half_lt_self hδ1)
      _ = min δ 1 := ENNReal.ofReal_toReal (min_le_right δ 1 |>.trans_lt ENNReal.one_lt_top).ne
      _ ≤ δ := min_le_left _ _
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator hs]
  exact (setLIntegral_mono_ae' hs ((hfg i).mono fun x hx _ => hx)).trans (hδε s hlt).le

/-- A family bounded in `L²` is uniformly integrable in `L¹`. -/
theorem unifIntegrable_one_of_eLpNorm_two_le {f : ι → α → β}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) {C : ℝ≥0} (hC : ∀ i, eLpNorm (f i) 2 μ ≤ C) :
    UnifIntegrable f 1 μ := by
  intro ε hε
  have hC1 : (0 : ℝ) < C + 1 := by positivity
  refine ⟨(ε / (C + 1)) ^ 2, by positivity, fun i s hs hμs => ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    ((hf i).restrict (s := s))
  have h2 : eLpNorm (f i) 2 (μ.restrict s) ≤ C :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC i)
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h1
  have h3 : μ s ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≤
      ENNReal.ofReal (ε / (C + 1)) := by
    have he : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (2 : ℝ)⁻¹ := by norm_num
    rw [he]
    calc μ s ^ (2 : ℝ)⁻¹ ≤ (ENNReal.ofReal ((ε / (C + 1)) ^ 2)) ^ (2 : ℝ)⁻¹ := by gcongr
      _ = ENNReal.ofReal (ε / (C + 1)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  refine h1.trans ((mul_le_mul' h2 h3).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ hC1]
  nlinarith [C.coe_nonneg]

end MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Splitting a lower integral over the values of a count: for measurable `F n`,
`∫⁻ F (N ω) ω = ∑ₙ ∫⁻ 1{N = n} F n`. -/
theorem lintegral_comp_eq_tsum_setLIntegral {N : Ω → ℕ} (hN : Measurable N)
    {F : ℕ → Ω → ℝ≥0∞} (hF : ∀ n, Measurable (F n)) :
    ∫⁻ ω, F (N ω) ω ∂P = ∑' n, ∫⁻ ω in {ω | N ω = n}, F n ω ∂P := by
  have hs : ∀ n, MeasurableSet {ω | N ω = n} := fun n => hN (measurableSet_singleton n)
  have h : ∀ ω, F (N ω) ω = ∑' n, {ω | N ω = n}.indicator (F n) ω := fun ω => by
    rw [tsum_eq_single (N ω) fun n hn => Set.indicator_of_notMem (fun h => hn h.symm) _]
    exact (Set.indicator_of_mem (s := {ω | N ω = N ω}) (rfl : N ω = N ω) (F (N ω))).symm
  rw [lintegral_congr h, lintegral_tsum fun n => ((hF n).indicator (hs n)).aemeasurable]
  exact tsum_congr fun n => lintegral_indicator (hs n) _

/-- **The second moment of a centred random sum**: for independent real `X i`, each
square-integrable with mean `0` and `𝔼[(X i)²] = v`, and a count `N` independent of the sequence,
`𝔼[(∑_{i < N} X i)²] = v · 𝔼[N]`, in `ℝ≥0∞`. Here `P` is a probability measure. -/
theorem lintegral_ofReal_sq_sum_range_eq_of_indepFun [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hXi : iIndepFun X P)
    (hX2 : ∀ i, MemLp (X i) 2 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {v : ℝ}
    (hv : ∀ i, ∫ ω, X i ω ^ 2 ∂P = v) {N : Ω → ℕ} (hN : Measurable N)
    (hind : IndepFun N (fun ω i => X i ω) P) :
    ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ range (N ω), X i ω) ^ 2) ∂P =
      ENNReal.ofReal v * ∫⁻ ω, (N ω : ℝ≥0∞) ∂P := by
  have hv0 : 0 ≤ v := hv 0 ▸ integral_nonneg fun ω => sq_nonneg _
  have hfix : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ range n, X i ω) ^ 2) ∂P =
      ENNReal.ofReal (n * v) := by
    intro n
    have hmem : MemLp (fun ω => ∑ i ∈ range n, X i ω) 2 P := memLp_finsetSum _ fun i _ => hX2 i
    rw [← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _)]
    congr 1
    have hmean : ∫ ω, ∑ i ∈ range n, X i ω ∂P = 0 := by
      rw [integral_finsetSum _ fun i _ => (hX2 i).integrable one_le_two]
      simp [h0]
    rw [← variance_of_integral_eq_zero hmem.aestronglyMeasurable.aemeasurable hmean]
    have hsum := IndepFun.variance_sum (s := range n) (fun i _ => hX2 i)
      (fun i _ j _ hij => hXi.indepFun hij)
    have hfun : (∑ i ∈ range n, X i) = fun ω => ∑ i ∈ range n, X i ω := by
      ext ω; simp
    rw [hfun] at hsum
    rw [hsum, sum_congr rfl fun i _ => by
      rw [variance_of_integral_eq_zero (hX i).aemeasurable (h0 i), hv i]]
    simp
  have hmF : ∀ n : ℕ, Measurable fun ω => ENNReal.ofReal ((∑ i ∈ range n, X i ω) ^ 2) :=
    fun n => ENNReal.measurable_ofReal.comp
      ((Finset.measurable_sum _ fun i _ => hX i).pow_const 2)
  have hterm : ∀ (n : ℕ) {g : (ℕ → ℝ) → ℝ≥0∞}, Measurable g →
      ∫⁻ ω in {ω | N ω = n}, g (fun i => X i ω) ∂P =
        P {ω | N ω = n} * ∫⁻ ω, g (fun i => X i ω) ∂P := by
    intro n g hg
    have hs : MeasurableSet {ω | N ω = n} := hN (measurableSet_singleton n)
    have hi := hind.comp (φ := fun k : ℕ => if k = n then (1 : ℝ≥0∞) else 0)
      (ψ := g) (_mγ := ENNReal.measurableSpace) measurable_from_nat hg
    have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (measurable_from_nat.comp hN) (hg.comp (measurable_pi_lambda _ hX)) hi
    rw [← lintegral_indicator hs]
    convert h using 1
    · refine lintegral_congr fun ω => ?_
      by_cases hω : N ω = n <;> simp [Set.indicator, hω]
    · congr 1
      rw [← lintegral_indicator_one hs]
      refine lintegral_congr fun ω => ?_
      by_cases hω : N ω = n <;> simp [Set.indicator, hω]
  calc ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ range (N ω), X i ω) ^ 2) ∂P
      = ∑' n, ∫⁻ ω in {ω | N ω = n}, ENNReal.ofReal ((∑ i ∈ range n, X i ω) ^ 2) ∂P :=
        lintegral_comp_eq_tsum_setLIntegral (F := fun n ω =>
          ENNReal.ofReal ((∑ i ∈ range n, X i ω) ^ 2)) hN hmF
    _ = ∑' n, P {ω | N ω = n} * ENNReal.ofReal (n * v) := by
        refine tsum_congr fun n => ?_
        rw [hterm n (g := fun x => ENNReal.ofReal ((∑ i ∈ range n, x i) ^ 2))
          (ENNReal.measurable_ofReal.comp ((Finset.measurable_sum _ fun i _ =>
            measurable_pi_apply i).pow_const 2)), hfix n]
    _ = ENNReal.ofReal v * ∑' n, ∫⁻ ω in {ω | N ω = n}, (n : ℝ≥0∞) ∂P := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [setLIntegral_const, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
        ring
    _ = ENNReal.ofReal v * ∫⁻ ω, (N ω : ℝ≥0∞) ∂P := by
        rw [lintegral_comp_eq_tsum_setLIntegral (F := fun n _ => (n : ℝ≥0∞)) hN
          fun n => measurable_const]

end ProbabilityTheory

namespace ENNReal

/-- For `m > 1`, the number of `k` with `m ^ k < j` is at most `1 + log j / log m`. -/
theorem tsum_ite_pow_lt_le {m : ℝ} (hm : 1 < m) (j : ℕ) :
    ∑' k : ℕ, (if m ^ k < j then 1 else 0 : ℝ≥0∞) ≤
      ENNReal.ofReal (1 + Real.log j / Real.log m) := by
  classical
  set F := ⌊Real.log j / Real.log m⌋₊
  have hsub : ∀ k, m ^ k < j → k ∈ range (F + 1) := by
    intro k hk
    have hj : (0 : ℝ) < j := lt_of_le_of_lt (pow_nonneg (by linarith) k) hk
    rw [Real.pow_lt_iff_lt_log (by linarith) hj] at hk
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.le_floor ((le_div_iff₀ (Real.log_pos hm)).2 hk.le)
  rw [tsum_eq_sum (s := range (F + 1)) fun k hk => if_neg fun h => hk (hsub k h)]
  have hx : 0 ≤ Real.log j / Real.log m :=
    div_nonneg (Real.log_natCast_nonneg j) (Real.log_pos hm).le
  calc ∑ k ∈ range (F + 1), (if m ^ k < j then 1 else 0 : ℝ≥0∞)
      ≤ ∑ k ∈ range (F + 1), (1 : ℝ≥0∞) := sum_le_sum fun k _ => by split_ifs <;> simp
    _ = ENNReal.ofReal ((F : ℝ) + 1) := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
        push_cast
        rfl
    _ ≤ ENNReal.ofReal (1 + Real.log j / Real.log m) := by
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [Nat.floor_le hx]

/-- For `m > 1`, the sum of `j² / m ^ k` over the `k` with `j ≤ m ^ k` is at most
`m j / (m - 1)`. -/
theorem tsum_ite_le_pow_le {m : ℝ} (hm : 1 < m) (j : ℕ) :
    ∑' k : ℕ, (if (j : ℝ) ≤ m ^ k then ENNReal.ofReal ((j : ℝ) ^ 2 / m ^ k) else 0) ≤
      ENNReal.ofReal (m * j / (m - 1)) := by
  classical
  have hm0 : 0 < m := by linarith
  have hex : ∃ k, (j : ℝ) ≤ m ^ k := (pow_unbounded_of_one_lt (j : ℝ) hm).imp fun _ h => h.le
  set K := Nat.find hex
  have hK : (j : ℝ) ≤ m ^ K := Nat.find_spec hex
  have hle : ∀ k, (if (j : ℝ) ≤ m ^ k then ENNReal.ofReal ((j : ℝ) ^ 2 / m ^ k) else 0) ≤
      if K ≤ k then ENNReal.ofReal ((j : ℝ) ^ 2 / m ^ k) else 0 := fun k => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Nat.find_min' hex h1) h2
    · exact zero_le
    · exact le_rfl
  refine (ENNReal.tsum_le_tsum hle).trans ?_
  have hshift : ∑' k, (if K ≤ k then ENNReal.ofReal ((j : ℝ) ^ 2 / m ^ k) else 0) =
      ∑' i, ENNReal.ofReal ((j : ℝ) ^ 2 / m ^ K) * ENNReal.ofReal m⁻¹ ^ i := by
    rw [← (add_left_injective K).tsum_eq]
    · refine tsum_congr fun i => ?_
      rw [if_pos (Nat.le_add_left K i), ← ENNReal.ofReal_pow (inv_nonneg.2 hm0.le),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_add, inv_pow]
      field_simp
    · intro k hk
      by_cases h : K ≤ k
      · exact ⟨k - K, Nat.sub_add_cancel h⟩
      · exact absurd (if_neg h) hk
  have hgeom : (1 - ENNReal.ofReal m⁻¹)⁻¹ = ENNReal.ofReal (m / (m - 1)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (inv_nonneg.2 hm0.le),
      ← ENNReal.ofReal_inv_of_pos (by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hm)]
    congr 1
    field_simp
  rw [hshift, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hgeom,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm1 : 0 < m - 1 := by linarith
  have hmK : 0 < m ^ K := pow_pos hm0 K
  rw [div_mul_div_comm, div_le_div_iff₀ (_root_.mul_pos hmK hm1) hm1]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_le_mul_of_nonneg_left hK (mul_nonneg hj0 hm0.le), _root_.mul_pos hmK hm1]

end ENNReal

namespace GaltonWatson

open ProbabilityTheory

section Truncation

/-- The part of an offspring count `j` at most the level `c`: `j` when `j ≤ c`, else `0`. -/
def lowerPart (c : ℝ) (j : ℕ) : ℕ := if (j : ℝ) ≤ c then j else 0

/-- The part of an offspring count `j` above the level `c`: `0` when `j ≤ c`, else `j`. -/
def upperPart (c : ℝ) (j : ℕ) : ℕ := if (j : ℝ) ≤ c then 0 else j

theorem lowerPart_add_upperPart (c : ℝ) (j : ℕ) : lowerPart c j + upperPart c j = j := by
  unfold lowerPart upperPart
  split_ifs <;> simp

theorem natCast_lowerPart_le {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : (lowerPart c j : ℝ) ≤ c := by
  unfold lowerPart
  split_ifs with h
  · exact h
  · simpa using hc

variable {μ : Measure ℕ} [IsProbabilityMeasure μ]

/-- A function of one entry of the offspring array has the integral of that function under the
offspring law. -/
theorem integral_comp_offspring (F : ℕ → ℝ) (n i : ℕ) :
    ∫ ω, F (ω n i) ∂(offspringArrayLaw μ) = ∫ j, F j ∂μ := by
  conv_rhs => rw [← map_offspring μ n i]
  rw [integral_map (φ := fun ω : ℕ → ℕ → ℕ => ω n i)
    ((measurable_pi_apply i).comp (measurable_pi_apply n)).aemeasurable
    (measurable_from_nat (f := F)).aestronglyMeasurable]

/-- **Wald's identity for a function of the offspring counts**, on an event known at time `n`:
for every `g : ℕ → ℕ`, `𝔼[∑_{i < Z n} g (ω n i); A] = (∫⁻ g dμ) · 𝔼[Z n; A]`, in `ℝ≥0∞`. -/
theorem setLIntegral_sum_range_offspring (g : ℕ → ℕ) {n : ℕ} {A : Set (ℕ → ℕ → ℕ)}
    (hA : MeasurableSet[filtration n] A) :
    ∫⁻ ω in A, ∑ i ∈ range (generationSize n ω), (g (ω n i) : ℝ≥0∞) ∂(offspringArrayLaw μ) =
      (∫⁻ k, (g k : ℝ≥0∞) ∂μ) *
        ∫⁻ ω in A, (generationSize n ω : ℝ≥0∞) ∂(offspringArrayLaw μ) := by
  have hA' : MeasurableSet A := filtration.le n A hA
  have hind : Indep (filtration n)
      (MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => fun i => g (ω n i)) MeasurableSpace.pi)
      (offspringArrayLaw μ) := by
    refine indep_of_indep_of_le_right (indep_filtration_row μ n) ?_
    have h : (fun ω : ℕ → ℕ → ℕ => fun i => g (ω n i)) =
        (fun r : ℕ → ℕ => fun i => g (r i)) ∘ fun ω => ω n := rfl
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_lambda _ fun i =>
      measurable_from_nat.comp (measurable_pi_apply i)).comap_le
  have hX : ∀ i, Measurable fun ω : ℕ → ℕ → ℕ => g (ω n i) := fun i =>
    measurable_from_nat.comp ((measurable_pi_apply i).comp (measurable_pi_apply n))
  have hmean : ∀ i, ∫⁻ ω, (g (ω n i) : ℝ≥0∞) ∂(offspringArrayLaw μ) =
      ∫⁻ k, (g k : ℝ≥0∞) ∂μ := fun i => by
    rw [← lintegral_map (f := fun k : ℕ => (g k : ℝ≥0∞)) measurable_from_nat
      ((measurable_pi_apply i).comp (measurable_pi_apply n)), map_offspring]
  have key := lintegral_mul_sum_range_eq_of_indep (𝓖 := filtration n) (filtration.le n)
    (X := fun i ω => g (ω n i)) hX hind (measurable_generationSize_filtration n)
    (g := A.indicator 1) (measurable_const.indicator hA) hmean
  have e1 : ∀ ω, A.indicator (fun ω => ∑ i ∈ range (generationSize n ω), (g (ω n i) : ℝ≥0∞))
      ω = A.indicator 1 ω * ∑ i ∈ range (generationSize n ω), (g (ω n i) : ℝ≥0∞) :=
    fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
  have e2 : ∀ ω, A.indicator (fun ω => (generationSize n ω : ℝ≥0∞)) ω =
      A.indicator 1 ω * (generationSize n ω : ℝ≥0∞) := fun ω => by
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [← lintegral_indicator hA', ← lintegral_indicator hA', lintegral_congr e1,
    lintegral_congr e2]
  exact key

omit [IsProbabilityMeasure μ] in
/-- The sum over a generation of a function of the offspring counts is measurable at the next
time. -/
theorem measurable_sum_range_offspring (g : ℕ → ℕ) (n : ℕ) :
    Measurable[filtration (n + 1)]
      fun ω : ℕ → ℕ → ℕ => ∑ i ∈ range (generationSize n ω), g (ω n i) :=
  Measurable.sum_range_nat (mΩ := filtration (n + 1))
    ((measurable_generationSize_filtration n).mono (filtration.mono n.le_succ) le_rfl)
    fun i => measurable_from_nat.comp
      ((measurable_pi_apply i).comp (measurable_filtration_apply n.lt_succ_self))

/-- **Wald's identity for a function of the offspring counts**, real form: on an event `A`
known at time `n`, `𝔼[∑_{i < Z n} g (ω n i); A] = (∫⁻ g dμ).toReal · 𝔼[Z n; A]`. -/
theorem setIntegral_sum_range_offspring (g : ℕ → ℕ) {n : ℕ} {A : Set (ℕ → ℕ → ℕ)}
    (hA : MeasurableSet[filtration n] A) :
    ∫ ω in A, ((∑ i ∈ range (generationSize n ω), g (ω n i) : ℕ) : ℝ) ∂(offspringArrayLaw μ) =
      (∫⁻ k, (g k : ℝ≥0∞) ∂μ).toReal *
        ∫ ω in A, (generationSize n ω : ℝ) ∂(offspringArrayLaw μ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => Nat.cast_nonneg _)
    (measurable_from_nat.comp ((measurable_sum_range_offspring g n).mono (filtration.le _)
      le_rfl)).aestronglyMeasurable, setIntegral_generationSize μ]
  simp only [ENNReal.ofReal_natCast]
  simp only [Nat.cast_sum]
  rw [setLIntegral_sum_range_offspring g hA, ENNReal.toReal_mul]

end Truncation

section TruncatedMartingale

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : ℕ → ℝ} {m : ℝ}

/-- The mean of the part of an offspring count at most the level `c`. -/
def lowerMean (μ : Measure ℕ) (c : ℝ) : ℝ := (∫⁻ j, (lowerPart c j : ℝ≥0∞) ∂μ).toReal

/-- The mean of the part of an offspring count above the level `c`. JUNK VALUE: `0` where the mean
is infinite. -/
def upperMean (μ : Measure ℕ) (c : ℝ) : ℝ := (∫⁻ j, (upperPart c j : ℝ≥0∞) ∂μ).toReal

/-- The truncated increment of generation `k`: the offspring counts of generation `k`, each cut
at the level `m ^ k`, summed, centred and normalised,
`(∑_{i < Z k} lowerPart (m ^ k) (ω k i) - lowerMean μ (m ^ k) · Z k) / m ^ (k + 1)`. JUNK VALUE: `0`
at `m = 0`. -/
def truncatedIncrement (μ : Measure ℕ) (m : ℝ) (k : ℕ) (ω : ℕ → ℕ → ℕ) : ℝ :=
  (((∑ i ∈ range (generationSize k ω), lowerPart (m ^ k) (ω k i) : ℕ) : ℝ) -
    lowerMean μ (m ^ k) * generationSize k ω) / m ^ (k + 1)

/-- The truncated martingale: the sum of the truncated increments of the generations before
`n`. -/
def truncatedMartingale (μ : Measure ℕ) (m : ℝ) (n : ℕ) (ω : ℕ → ℕ → ℕ) : ℝ :=
  ∑ k ∈ range n, truncatedIncrement μ m k ω

/-- Under a finite mean `m`, the means of the two parts of the offspring count add up to `m`. -/
theorem lowerMean_add_upperMean (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (c : ℝ) :
    lowerMean μ c + upperMean μ c = m := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hm0 : 0 ≤ m := hm.nonneg fun k => mul_nonneg k.cast_nonneg (hp k)
  have hsum : ∫⁻ j, (lowerPart c j : ℝ≥0∞) ∂μ + ∫⁻ j, (upperPart c j : ℝ≥0∞) ∂μ =
      ENNReal.ofReal m := by
    rw [← lintegral_add_left measurable_from_nat, ← lintegral_natCast_eq_ofReal μ hμ hm]
    refine lintegral_congr fun j => ?_
    rw [← Nat.cast_add, lowerPart_add_upperPart]
  have hne : ∫⁻ j, (lowerPart c j : ℝ≥0∞) ∂μ + ∫⁻ j, (upperPart c j : ℝ≥0∞) ∂μ ≠ ∞ :=
    hsum ▸ ENNReal.ofReal_ne_top
  rw [lowerMean, upperMean, ← ENNReal.toReal_add (ENNReal.add_ne_top.1 hne).1
    (ENNReal.add_ne_top.1 hne).2, hsum, ENNReal.toReal_ofReal hm0]

omit [IsProbabilityMeasure μ] in
theorem lowerMean_nonneg (c : ℝ) : 0 ≤ lowerMean μ c := ENNReal.toReal_nonneg

omit [IsProbabilityMeasure μ] in
theorem upperMean_nonneg (c : ℝ) : 0 ≤ upperMean μ c := ENNReal.toReal_nonneg

/-- The lower part has a finite mean, the real number `lowerMean μ c`. Here `μ` is a probability law
on `ℕ` and `0 ≤ c`. -/
theorem lintegral_lowerPart {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ j, (lowerPart c j : ℝ≥0∞) ∂μ = ENNReal.ofReal (lowerMean μ c) := by
  have hle : ∫⁻ j, (lowerPart c j : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal c := by
    calc ∫⁻ j, (lowerPart c j : ℝ≥0∞) ∂μ ≤ ∫⁻ _, ENNReal.ofReal c ∂μ :=
          lintegral_mono fun j => by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (natCast_lowerPart_le hc j)
      _ = ENNReal.ofReal c := by simp
  rw [lowerMean, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)]

/-- The lower part, as a real function on `ℕ`, is integrable with integral `lowerMean μ c`. Here `μ`
is a probability law on `ℕ` and `0 ≤ c`. -/
theorem integral_lowerPart {c : ℝ} (hc : 0 ≤ c) :
    ∫ j, (lowerPart c j : ℝ) ∂μ = lowerMean μ c := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun j => Nat.cast_nonneg _)
    measurable_from_nat.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [lintegral_lowerPart hc, ENNReal.toReal_ofReal (lowerMean_nonneg c)]

theorem integrable_lowerPart {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun j => (lowerPart c j : ℝ)) μ :=
  Integrable.of_bound (C := c) measurable_from_nat.aestronglyMeasurable
    (ae_of_all _ fun j => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact natCast_lowerPart_le hc j)

omit [IsProbabilityMeasure μ] in
/-- The truncated increment of generation `k` is known at time `k + 1`. -/
theorem measurable_truncatedIncrement (k : ℕ) :
    Measurable[filtration (k + 1)] (truncatedIncrement μ m k) :=
  ((measurable_from_nat.comp (measurable_sum_range_offspring (lowerPart (m ^ k)) k)).sub
    (measurable_const.mul (measurable_from_nat.comp ((measurable_generationSize_filtration
      k).mono (filtration.mono k.le_succ) le_rfl)))).div_const _

omit [IsProbabilityMeasure μ] in
/-- The truncated increment as a centred random sum. -/
theorem truncatedIncrement_eq (k : ℕ) (ω : ℕ → ℕ → ℕ) :
    truncatedIncrement μ m k ω = (∑ i ∈ range (generationSize k ω),
      ((lowerPart (m ^ k) (ω k i) : ℝ) - lowerMean μ (m ^ k))) / m ^ (k + 1) := by
  rw [truncatedIncrement, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_sum,
    mul_comm]

/-- **The second moment of a truncated increment**: under a finite mean `m > 0`, the truncated
increment `d_k` of generation `k` is square-integrable with
`𝔼[d_k²] = Var(lowerPart (m ^ k)) / m ^ (k + 2)`. -/
theorem memLp_truncatedIncrement_and_integral_sq (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) (k : ℕ) :
    MemLp (truncatedIncrement μ m k) 2 (offspringArrayLaw μ) ∧
      ∫ ω, truncatedIncrement μ m k ω ^ 2 ∂(offspringArrayLaw μ) =
        (∫ j, ((lowerPart (m ^ k) j : ℝ) - lowerMean μ (m ^ k)) ^ 2 ∂μ) / m ^ (k + 2) := by
  set c := m ^ k
  have hc : 0 ≤ c := pow_nonneg hm0.le k
  set a := lowerMean μ c
  set v := ∫ j, ((lowerPart c j : ℝ) - a) ^ 2 ∂μ
  set X : ℕ → (ℕ → ℕ → ℕ) → ℝ := fun i ω => (lowerPart c (ω k i) : ℝ) - a
  have hXm : ∀ i, Measurable (X i) := fun i =>
    (measurable_from_nat (f := fun j => (lowerPart c j : ℝ) - a)).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply k))
  have hXi : iIndepFun X (offspringArrayLaw μ) :=
    (iIndepFun_offspring μ k).comp (fun _ j => (lowerPart c j : ℝ) - a)
      fun _ => measurable_from_nat
  have hX2 : ∀ i, MemLp (X i) 2 (offspringArrayLaw μ) := fun i =>
    MemLp.of_bound (hXm i).aestronglyMeasurable (c + a) (ae_of_all _ fun ω => by
      have h1 := natCast_lowerPart_le hc (ω k i)
      have h2 : (0 : ℝ) ≤ lowerPart c (ω k i) := Nat.cast_nonneg _
      have h3 := lowerMean_nonneg (μ := μ) c
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith)
  have h0 : ∀ i, ∫ ω, X i ω ∂(offspringArrayLaw μ) = 0 := fun i => by
    rw [integral_comp_offspring (fun j => (lowerPart c j : ℝ) - a) k i,
      integral_sub (integrable_lowerPart hc) (integrable_const a), integral_lowerPart hc]
    simp [a]
  have hv : ∀ i, ∫ ω, X i ω ^ 2 ∂(offspringArrayLaw μ) = v := fun i =>
    integral_comp_offspring (fun j => ((lowerPart c j : ℝ) - a) ^ 2) k i
  have hind : IndepFun (generationSize k) (fun ω i => X i ω) (offspringArrayLaw μ) :=
    (indepFun_generationSize_row μ k).comp (φ := id)
      (ψ := fun r : ℕ → ℕ => fun i => (lowerPart c (r i) : ℝ) - a) measurable_id
      (measurable_pi_lambda _ fun i =>
        (measurable_from_nat (f := fun j => (lowerPart c j : ℝ) - a)).comp
          (measurable_pi_apply i))
  have hkey := lintegral_ofReal_sq_sum_range_eq_of_indepFun hXm hXi hX2 h0 hv
    (measurable_generationSize k) hind
  rw [lintegral_generationSize, lintegral_natCast_eq_ofReal μ hμ hm,
    ← ENNReal.ofReal_pow hm0.le, ← ENNReal.ofReal_mul (hv 0 ▸ integral_nonneg fun ω =>
      sq_nonneg _)] at hkey
  set S : (ℕ → ℕ → ℕ) → ℝ := fun ω => ∑ i ∈ range (generationSize k ω), X i ω
  have hSm : Measurable S := by
    have h : S = fun ω => ((∑ i ∈ range (generationSize k ω), lowerPart c (ω k i) : ℕ) : ℝ) -
        a * generationSize k ω := by
      ext ω
      simp only [S, X]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_sum, mul_comm]
    rw [h]
    exact (measurable_from_nat.comp ((measurable_sum_range_offspring (lowerPart c) k).mono
      (filtration.le _) le_rfl)).sub (measurable_const.mul
        (measurable_from_nat.comp (measurable_generationSize k)))
  have hSint : Integrable (fun ω => S ω ^ 2) (offspringArrayLaw μ) := by
    refine ⟨(hSm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact hkey ▸ ENNReal.ofReal_lt_top
  have hSL2 : MemLp S 2 (offspringArrayLaw μ) :=
    (memLp_two_iff_integrable_sq hSm.aestronglyMeasurable).2 hSint
  have hSsq : ∫ ω, S ω ^ 2 ∂(offspringArrayLaw μ) = v * m ^ k := by
    have h := ofReal_integral_eq_lintegral_ofReal hSint (ae_of_all _ fun ω => sq_nonneg _)
    rw [hkey] at h
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun ω => sq_nonneg (S ω)), h,
      ENNReal.toReal_ofReal (mul_nonneg (hv 0 ▸ integral_nonneg fun ω => sq_nonneg _)
        (pow_nonneg hm0.le k))]
  have hfun : truncatedIncrement μ m k = fun ω => S ω / m ^ (k + 1) := by
    ext ω
    rw [truncatedIncrement_eq]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    simpa [div_eq_mul_inv, mul_comm] using hSL2.const_mul (m ^ (k + 1))⁻¹
  rw [hfun]
  simp_rw [div_pow]
  rw [integral_div, hSsq]
  field_simp
  ring

/-- The cut offspring of a generation is integrable under a finite mean. Here `0 ≤ c`. -/
theorem integrable_sum_range_lowerPart (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    Integrable (fun ω : ℕ → ℕ → ℕ =>
      ((∑ i ∈ range (generationSize k ω), lowerPart c (ω k i) : ℕ) : ℝ))
      (offspringArrayLaw μ) := by
  refine Integrable.mono' ((integrable_generationSize μ hμ hm k).const_mul c)
    (measurable_from_nat.comp ((measurable_sum_range_offspring (lowerPart c) k).mono
      (filtration.le _) le_rfl)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_sum]
  calc ∑ i ∈ range (generationSize k ω), (lowerPart c (ω k i) : ℝ)
      ≤ ∑ _i ∈ range (generationSize k ω), c := sum_le_sum fun i _ => natCast_lowerPart_le hc _
    _ = c * generationSize k ω := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- **The truncated martingale is a martingale**: under a finite mean `m > 0`, the sum of the
truncated increments is a martingale for the filtration by generations. -/
theorem martingale_truncatedMartingale (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) :
    Martingale (truncatedMartingale μ m) filtration (offspringArrayLaw μ) := by
  have hL2 := fun k => (memLp_truncatedIncrement_and_integral_sq hμ hm hm0 k).1
  have hint : ∀ n, Integrable (truncatedMartingale μ m n) (offspringArrayLaw μ) := fun n => by
    have h : truncatedMartingale μ m n = fun ω => ∑ k ∈ range n, truncatedIncrement μ m k ω :=
      rfl
    rw [h]
    exact integrable_finsetSum _ fun k _ => (hL2 k).integrable one_le_two
  have hmeas : ∀ n, Measurable[filtration n] (truncatedMartingale μ m n) := fun n =>
    Finset.measurable_sum _ fun k hk => (measurable_truncatedIncrement k).mono
      (filtration.mono (mem_range.1 hk)) le_rfl
  refine martingale_nat (fun n => (hmeas n).stronglyMeasurable) hint fun n => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (filtration.le n) (hint (n + 1))
    (fun A _ _ => (hint n).integrableOn) (fun A hA _ => ?_)
    (hmeas n).stronglyMeasurable.aestronglyMeasurable
  have hsplit : truncatedMartingale μ m (n + 1) =
      fun ω => truncatedMartingale μ m n ω + truncatedIncrement μ m n ω := by
    ext ω
    simp only [truncatedMartingale, sum_range_succ]
  have hc : 0 ≤ m ^ n := pow_nonneg hm0.le n
  have hzero : ∫ ω in A, truncatedIncrement μ m n ω ∂(offspringArrayLaw μ) = 0 := by
    simp only [truncatedIncrement]
    rw [integral_div, integral_sub (integrable_sum_range_lowerPart hμ hm hc n).integrableOn
      ((integrable_generationSize μ hμ hm n).const_mul _).integrableOn, integral_const_mul,
      setIntegral_sum_range_offspring _ hA, lintegral_lowerPart hc,
      ENNReal.toReal_ofReal (lowerMean_nonneg _)]
    simp
  rw [hsplit, integral_add (hint n).integrableOn ((hL2 n).integrable one_le_two).integrableOn,
    hzero, add_zero]

/-- The truncated martingale is square-integrable under a finite mean `m > 0`. -/
theorem memLp_truncatedMartingale (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) (n : ℕ) :
    MemLp (truncatedMartingale μ m n) 2 (offspringArrayLaw μ) :=
  memLp_finsetSum (range n) fun k _ => (memLp_truncatedIncrement_and_integral_sq hμ hm hm0 k).1

/-- **The second moment of the truncated martingale `M`** is the sum of the second moments of its
increments, `𝔼[M n²] = ∑_{k < n} Var(lowerPart (m ^ k)) / m ^ (k + 2)`. Here the offspring law has a
finite mean, and `m > 0` is that mean. -/
theorem integral_sq_truncatedMartingale (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) (n : ℕ) :
    ∫ ω, truncatedMartingale μ m n ω ^ 2 ∂(offspringArrayLaw μ) =
      ∑ k ∈ range n,
        (∫ j, ((lowerPart (m ^ k) j : ℝ) - lowerMean μ (m ^ k)) ^ 2 ∂μ) / m ^ (k + 2) := by
  induction n with
  | zero => simp [truncatedMartingale]
  | succ n ih =>
    have h := (martingale_truncatedMartingale hμ hm hm0).integral_sub_sq_eq
      (memLp_truncatedMartingale hμ hm hm0) n.le_succ
    have hd : ∀ ω, truncatedMartingale μ m (n + 1) ω - truncatedMartingale μ m n ω =
        truncatedIncrement μ m n ω := fun ω => by
      simp only [truncatedMartingale, sum_range_succ, add_sub_cancel_left]
    simp_rw [hd] at h
    rw [sum_range_succ, ← ih, ← (memLp_truncatedIncrement_and_integral_sq hμ hm hm0 n).2, h]
    ring

/-- **The truncated martingale is bounded in `L²`** at a finite mean `m > 1`: the variances of
the cut offspring counts, divided by `m ^ k`, have a finite sum. -/
theorem exists_integral_sq_truncatedMartingale_le (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m) :
    ∃ R : ℝ, ∀ n, ∫ ω, truncatedMartingale μ m n ω ^ 2 ∂(offspringArrayLaw μ) ≤ R := by
  have hm0 : 0 < m := by linarith
  set x : ℕ → ℝ := fun k =>
    (∫ j, ((lowerPart (m ^ k) j : ℝ) - lowerMean μ (m ^ k)) ^ 2 ∂μ) / m ^ (k + 2)
  have hx0 : ∀ k, 0 ≤ x k := fun k =>
    div_nonneg (integral_nonneg fun j => sq_nonneg _) (pow_nonneg hm0.le _)
  have hxle : ∀ k, ENNReal.ofReal (x k) ≤
      ∫⁻ j, ENNReal.ofReal ((lowerPart (m ^ k) j : ℝ) ^ 2 / m ^ k) ∂μ := fun k => by
    have hc : 0 ≤ m ^ k := pow_nonneg hm0.le k
    have hmk : 0 < m ^ k := pow_pos hm0 k
    have hint2 : Integrable (fun j => (lowerPart (m ^ k) j : ℝ) ^ 2 / m ^ k) μ :=
      Integrable.of_bound (C := (m ^ k) ^ 2 / m ^ k) measurable_from_nat.aestronglyMeasurable
        (ae_of_all _ fun j => by
          rw [Real.norm_of_nonneg (by positivity)]
          gcongr
          exact natCast_lowerPart_le hc j)
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun j => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvar : ∫ j, ((lowerPart (m ^ k) j : ℝ) - lowerMean μ (m ^ k)) ^ 2 ∂μ ≤
        ∫ j, (lowerPart (m ^ k) j : ℝ) ^ 2 ∂μ := by
      have h1 := variance_le_expectation_sq (μ := μ)
        (measurable_from_nat (f := fun j => (lowerPart (m ^ k) j : ℝ))).aestronglyMeasurable
      rw [variance_eq_integral measurable_from_nat.aemeasurable, integral_lowerPart hc] at h1
      exact h1
    rw [integral_div]
    calc x k ≤ (∫ j, ((lowerPart (m ^ k) j : ℝ) - lowerMean μ (m ^ k)) ^ 2 ∂μ) / m ^ k :=
          div_le_div_of_nonneg_left (integral_nonneg fun j => sq_nonneg _) hmk
            (pow_le_pow_right₀ hm1.le (by omega))
      _ ≤ (∫ j, (lowerPart (m ^ k) j : ℝ) ^ 2 ∂μ) / m ^ k := by gcongr
  have hpt : ∀ j : ℕ, ∑' k, ENNReal.ofReal ((lowerPart (m ^ k) j : ℝ) ^ 2 / m ^ k) ≤
      ENNReal.ofReal (m / (m - 1)) * (j : ℝ≥0∞) := fun j => by
    refine le_of_eq_of_le (tsum_congr fun k => ?_) ((ENNReal.tsum_ite_le_pow_le hm1 j).trans
      (le_of_eq ?_))
    · unfold lowerPart
      split_ifs <;> simp
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg hm0.le (by linarith))]
      congr 1
      ring
  have hfin : ∑' k, ENNReal.ofReal (x k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hxle)
    rw [← lintegral_tsum fun k => measurable_from_nat.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [lintegral_const_mul _ measurable_from_nat, lintegral_natCast_eq_ofReal μ hμ hm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨(∑' k, ENNReal.ofReal (x k)).toReal, fun n => ?_⟩
  rw [integral_sq_truncatedMartingale hμ hm hm0 n,
    ← ENNReal.toReal_ofReal (sum_nonneg fun k _ => hx0 k), ENNReal.ofReal_sum_of_nonneg
      fun k _ => hx0 k]
  exact ENNReal.toReal_mono hfin (ENNReal.sum_le_tsum _)

end TruncatedMartingale

section UniformIntegrability

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : ℕ → ℝ} {m : ℝ}

/-- A nonnegative `f` with `∑ f j · p j` summable has a finite lower integral under the offspring
law `p`. -/
theorem lintegral_ofReal_ne_top (hμ : ∀ k, μ.real {k} = p k) {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hs : Summable fun j => f j * p j) : ∫⁻ j, ENNReal.ofReal (f j) ∂μ ≠ ∞ := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  rw [lintegral_countable']
  have h : ∀ j, ENNReal.ofReal (f j) * μ {j} = ENNReal.ofReal (f j * p j) := fun j => by
    rw [ENNReal.ofReal_mul (hf j), ← hμ j, ofReal_measureReal]
  rw [tsum_congr h, ← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hf j) (hp j)) hs]
  exact ENNReal.ofReal_ne_top

/-- **The large offspring counts have a summable mean** under `L log L`: at a finite mean `m > 1`
with `∑ j log j p j < ∞`, `∑_k 𝔼[ξ; ξ > m ^ k] < ∞`. Here `p` is the offspring law and `ξ` an
offspring count. -/
theorem tsum_lintegral_upperPart_ne_top (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m)
    (hlog : Summable fun j : ℕ => (j : ℝ) * Real.log j * p j) :
    ∑' k, ∫⁻ j, (upperPart (m ^ k) j : ℝ≥0∞) ∂μ ≠ ∞ := by
  have hlm : 0 < Real.log m := Real.log_pos hm1
  rw [← lintegral_tsum fun k => measurable_from_nat.aemeasurable]
  have hpt : ∀ j : ℕ, ∑' k, (upperPart (m ^ k) j : ℝ≥0∞) ≤
      ENNReal.ofReal (j + j * Real.log j / Real.log m) := fun j => by
    have h : ∀ k, (upperPart (m ^ k) j : ℝ≥0∞) =
        (j : ℝ≥0∞) * if m ^ k < j then 1 else 0 := fun k => by
      unfold upperPart
      by_cases hk : (j : ℝ) ≤ m ^ k
      · rw [if_pos hk, if_neg (not_lt.2 hk)]
        simp
      · rw [if_neg hk, if_pos (not_le.1 hk)]
        simp
    rw [tsum_congr h, ENNReal.tsum_mul_left]
    calc (j : ℝ≥0∞) * ∑' k, (if m ^ k < j then 1 else 0 : ℝ≥0∞)
        ≤ (j : ℝ≥0∞) * ENNReal.ofReal (1 + Real.log j / Real.log m) := by
          gcongr
          exact ENNReal.tsum_ite_pow_lt_le hm1 j
      _ = ENNReal.ofReal (j + j * Real.log j / Real.log m) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
          congr 1
          ring
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
  refine lintegral_ofReal_ne_top hμ (fun j => ?_) ?_
  · have := Real.log_natCast_nonneg j
    positivity
  · have h2 := hlog.div_const (Real.log m)
    refine (hm.summable.add h2).congr fun j => ?_
    ring

/-- The large offspring counts of a generation are integrable under a finite mean. -/
theorem integrable_sum_range_upperPart (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (c : ℝ) (k : ℕ) :
    Integrable (fun ω : ℕ → ℕ → ℕ =>
      ((∑ i ∈ range (generationSize k ω), upperPart c (ω k i) : ℕ) : ℝ))
      (offspringArrayLaw μ) := by
  refine Integrable.mono' (integrable_generationSize μ hμ hm (k + 1))
    (measurable_from_nat.comp ((measurable_sum_range_offspring (upperPart c) k).mono
      (filtration.le _) le_rfl)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), generationSize_succ, Nat.cast_le]
  refine sum_le_sum fun i _ => ?_
  have := lowerPart_add_upperPart c (ω k i)
  omega

/-- The bound of the untruncated part at generation `k`: the large offspring counts and their
mean, `(∑_{i < Z k} upperPart (m ^ k) (ω k i) + upperMean μ (m ^ k) · Z k) / m ^ (k + 1)`. -/
def largePartBound (μ : Measure ℕ) (m : ℝ) (k : ℕ) (ω : ℕ → ℕ → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((((∑ i ∈ range (generationSize k ω), upperPart (m ^ k) (ω k i) : ℕ) : ℝ) +
    upperMean μ (m ^ k) * generationSize k ω) / m ^ (k + 1))

omit [IsProbabilityMeasure μ] in
theorem measurable_largePartBound (k : ℕ) : Measurable (largePartBound μ m k) :=
  ENNReal.measurable_ofReal.comp (((measurable_from_nat.comp
    ((measurable_sum_range_offspring (upperPart (m ^ k)) k).mono (filtration.le _)
      le_rfl)).add (measurable_const.mul (measurable_from_nat.comp
        (measurable_generationSize k)))).div_const _)

/-- The mean of the bound of the untruncated part: `2 · upperMean μ (m ^ k) / m`. Here the offspring
law has a finite mean, and `m > 0` is that mean. -/
theorem lintegral_largePartBound (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) (k : ℕ) :
    ∫⁻ ω, largePartBound μ m k ω ∂(offspringArrayLaw μ) =
      ENNReal.ofReal (2 / m) * ENNReal.ofReal (upperMean μ (m ^ k)) := by
  have hint : Integrable (fun ω : ℕ → ℕ → ℕ =>
      (((∑ i ∈ range (generationSize k ω), upperPart (m ^ k) (ω k i) : ℕ) : ℝ) +
        upperMean μ (m ^ k) * generationSize k ω) / m ^ (k + 1)) (offspringArrayLaw μ) :=
    ((integrable_sum_range_upperPart hμ hm _ k).add
      ((integrable_generationSize μ hμ hm k).const_mul _)).div_const _
  unfold largePartBound
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by
    have := upperMean_nonneg (μ := μ) (m ^ k)
    positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hB := setIntegral_sum_range_offspring (μ := μ) (upperPart (m ^ k)) (n := k)
    (A := Set.univ) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_generationSize μ hμ hm] at hB
  rw [integral_div, integral_add (integrable_sum_range_upperPart hμ hm _ k)
    ((integrable_generationSize μ hμ hm k).const_mul _), integral_const_mul, hB,
    integral_generationSize μ hμ hm, upperMean]
  field_simp
  ring

/-- One step of `Z n / m ^ n`, split at the level `m ^ k`: the truncated increment plus the centred,
normalised large offspring counts. Here the offspring law has a finite mean, and `m > 0` is that
mean. -/
theorem generationSize_div_succ_sub_eq (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) (k : ℕ) (ω : ℕ → ℕ → ℕ) :
    (generationSize (k + 1) ω : ℝ) / m ^ (k + 1) - generationSize k ω / m ^ k =
      truncatedIncrement μ m k ω +
        (((∑ i ∈ range (generationSize k ω), upperPart (m ^ k) (ω k i) : ℕ) : ℝ) -
          upperMean μ (m ^ k) * generationSize k ω) / m ^ (k + 1) := by
  have hZ : (generationSize (k + 1) ω : ℝ) =
      ((∑ i ∈ range (generationSize k ω), lowerPart (m ^ k) (ω k i) : ℕ) : ℝ) +
        ((∑ i ∈ range (generationSize k ω), upperPart (m ^ k) (ω k i) : ℕ) : ℝ) := by
    rw [← Nat.cast_add, ← sum_add_distrib, generationSize_succ]
    simp only [lowerPart_add_upperPart]
  have hae := lowerMean_add_upperMean hμ hm (m ^ k)
  have hmk : m ^ k ≠ 0 := pow_ne_zero k hm0.ne'
  unfold truncatedIncrement
  rw [hZ, pow_succ]
  field_simp
  linear_combination (generationSize k ω : ℝ) * hae

omit [IsProbabilityMeasure μ] in
/-- `Z n / m ^ n` as `1` plus the sum of its increments. -/
theorem generationSize_div_eq_one_add_sum (n : ℕ) (ω : ℕ → ℕ → ℕ) :
    (generationSize n ω : ℝ) / m ^ n = 1 + ∑ k ∈ range n,
      ((generationSize (k + 1) ω : ℝ) / m ^ (k + 1) - generationSize k ω / m ^ k) := by
  rw [sum_range_sub (fun k => (generationSize k ω : ℝ) / m ^ k)]
  simp

/-- **The untruncated part is dominated**: `Z n / m ^ n` minus the truncated martingale is at most
`1 + ∑_k largePartBound μ m k`, uniformly in `n`. Here the offspring law has a finite mean, and
`m > 0` is that mean. -/
theorem enorm_generationSize_div_sub_truncatedMartingale_le (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) (n : ℕ) (ω : ℕ → ℕ → ℕ) :
    ‖(generationSize n ω : ℝ) / m ^ n - truncatedMartingale μ m n ω‖ₑ ≤
      1 + ∑' k, largePartBound μ m k ω := by
  have heq : (generationSize n ω : ℝ) / m ^ n - truncatedMartingale μ m n ω =
      1 + ∑ k ∈ range n,
        (((∑ i ∈ range (generationSize k ω), upperPart (m ^ k) (ω k i) : ℕ) : ℝ) -
          upperMean μ (m ^ k) * generationSize k ω) / m ^ (k + 1) := by
    rw [generationSize_div_eq_one_add_sum, truncatedMartingale]
    simp_rw [generationSize_div_succ_sub_eq hμ hm hm0]
    rw [sum_add_distrib]
    ring
  rw [heq]
  refine (enorm_add_le _ _).trans ?_
  rw [enorm_one]
  gcongr
  refine (enorm_sum_le _ _).trans ((sum_le_sum fun k _ => ?_).trans (ENNReal.sum_le_tsum _))
  rw [Real.enorm_eq_ofReal_abs, largePartBound]
  refine ENNReal.ofReal_le_ofReal ?_
  have he := upperMean_nonneg (μ := μ) (m ^ k)
  have hB : (0 : ℝ) ≤ ((∑ i ∈ range (generationSize k ω), upperPart (m ^ k) (ω k i) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hZ : (0 : ℝ) ≤ generationSize k ω := Nat.cast_nonneg _
  rw [abs_div, abs_of_pos (pow_pos hm0 _)]
  gcongr
  rw [abs_le]
  constructor <;> nlinarith

/-- Under a finite mean `m > 0`, `Z n / m ^ n` has `L¹` norm `1`. -/
theorem eLpNorm_one_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) (n : ℕ) :
    eLpNorm (fun ω => (generationSize n ω : ℝ) / m ^ n) 1 (offspringArrayLaw μ) = 1 := by
  have hnn : ∀ ω, 0 ≤ (generationSize n ω : ℝ) / m ^ n := fun ω =>
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm0.le n)
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [Real.enorm_of_nonneg (hnn _)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_generationSize μ hμ hm n).div_const _) (Eventually.of_forall hnn),
    integral_div, integral_generationSize μ hμ hm, div_self (pow_ne_zero n hm0.ne'),
    ENNReal.ofReal_one]

/-- **Uniform integrability under `L log L`**: at a finite mean `m > 1` with `∑ j log j p j < ∞`,
the martingale `Z n / m ^ n` is uniformly integrable — the sum of a family dominated by an
integrable function and of the truncated martingale, bounded in `L²`. Here `p` is the offspring law.
-/
theorem uniformIntegrable_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m)
    (hlog : Summable fun j : ℕ => (j : ℝ) * Real.log j * p j) :
    UniformIntegrable (fun n ω => (generationSize n ω : ℝ) / m ^ n) 1 (offspringArrayLaw μ) := by
  have hm0 : 0 < m := by linarith
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  set W : ℕ → (ℕ → ℕ → ℕ) → ℝ := fun n ω => (generationSize n ω : ℝ) / m ^ n
  set M := truncatedMartingale μ m
  have hWm : ∀ n, AEStronglyMeasurable (W n) (offspringArrayLaw μ) := fun n =>
    ((measurable_from_nat.comp (measurable_generationSize n)).div_const _).aestronglyMeasurable
  have hMm : ∀ n, AEStronglyMeasurable (M n) (offspringArrayLaw μ) := fun n =>
    (memLp_truncatedMartingale hμ hm hm0 n).1
  have hupper : ∀ k, ENNReal.ofReal (upperMean μ (m ^ k)) =
      ∫⁻ j, (upperPart (m ^ k) j : ℝ≥0∞) ∂μ := fun k => by
    refine ENNReal.ofReal_toReal (ne_top_of_le_ne_top (lintegral_natCast_eq_ofReal μ hμ hm ▸
      ENNReal.ofReal_ne_top) (lintegral_mono fun j => ?_))
    have := lowerPart_add_upperPart (m ^ k) j
    exact Nat.cast_le.2 (by omega)
  have hH : ∫⁻ ω, (1 + ∑' k, largePartBound μ m k ω) ∂(offspringArrayLaw μ) ≠ ∞ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun k => (measurable_largePartBound k).aemeasurable]
    simp_rw [lintegral_largePartBound hμ hm hm0, hupper]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (tsum_lintegral_upperPart_ne_top hμ hm hm1 hlog)⟩
  have hG : UnifIntegrable (fun n => W n - M n) 1 (offspringArrayLaw μ) :=
    unifIntegrable_of_enorm_le hH fun n => ae_of_all _ fun ω =>
      enorm_generationSize_div_sub_truncatedMartingale_le hμ hm hm0 n ω
  obtain ⟨R, hR⟩ := exists_integral_sq_truncatedMartingale_le hμ hm hm1
  have hM : UnifIntegrable M 1 (offspringArrayLaw μ) :=
    unifIntegrable_one_of_eLpNorm_two_le hMm (C := (ENNReal.ofReal √R).toNNReal) fun n => by
      rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
        (memLp_truncatedMartingale hμ hm hm0 n).eLpNorm_two_eq_ofReal_sqrt]
      gcongr
      exact hR n
  have hsum : (fun n => W n - M n) + M = W := by
    ext n ω
    simp
  exact ⟨hWm, hsum ▸ hG.add hM le_rfl (fun n => (hWm n).sub (hMm n)) hMm, 1, fun n =>
    (eLpNorm_one_generationSize_div hμ hm hm0 n).trans_le (by simp)⟩

/-- **Kesten–Stigum, convergence in `L¹`**: at a finite mean `m > 1` with `∑ j log j p j < ∞`,
`Z n / m ^ n` converges in `L¹` to its almost-sure limit `W`. Here `p` is the offspring law. -/
theorem tendsto_eLpNorm_one_generationSize_div_sub_limitProcess (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m)
    (hlog : Summable fun j : ℕ => (j : ℝ) * Real.log j * p j) :
    Tendsto (fun n => eLpNorm ((fun ω => (generationSize n ω : ℝ) / m ^ n) -
      filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
        (offspringArrayLaw μ)) 1 (offspringArrayLaw μ)) atTop (𝓝 0) :=
  (martingale_generationSize_div μ hμ hm (by linarith : (0 : ℝ) < m).ne'
    ).submartingale.tendsto_eLpNorm_one_limitProcess
    (uniformIntegrable_generationSize_div hμ hm hm1 hlog)

/-- **The Kesten–Stigum theorem, `𝔼 W = 1`**: at a finite mean `m > 1` with `∑ j log j p j < ∞`, the
limit `W` of `Z n / m ^ n` has mean `1`. Here `p` is the offspring law. -/
theorem integral_limitProcess_generationSize_div_of_summable_mul_log
    (hμ : ∀ k, μ.real {k} = p k) (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m)
    (hlog : Summable fun j : ℕ => (j : ℝ) * Real.log j * p j) :
    ∫ ω, filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = 1 := by
  have h := (martingale_generationSize_div μ hμ hm (by linarith : (0 : ℝ) < m).ne'
    ).ae_eq_condExp_limitProcess (uniformIntegrable_generationSize_div hμ hm hm1 hlog) 0
  have h2 := integral_congr_ae h
  rw [integral_condExp (filtration.le 0)] at h2
  rw [← h2]
  simp

end UniformIntegrability

section Identification

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : ℕ → ℝ} {m : ℝ}

/-- **The null set of a nondegenerate limit**: at a finite mean `m > 1`, if the limit `W` of
`Z n / m ^ n` has nonzero mean, then `ℙ(W = 0) = extinctionProb p`, as a fixed point of the
generating function other than `1`. Here `p` is the offspring law. -/
theorem measure_limitProcess_generationSize_div_eq_zero_of_integral_ne_zero
    (hμ : ∀ k, μ.real {k} = p k) (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m)
    (hW : ∫ ω, filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) ≠ 0) :
    offspringArrayLaw μ {ω | filtration.limitProcess
      (fun n ω => (generationSize n ω : ℝ) / m ^ n) (offspringArrayLaw μ) ω = 0} =
      ENNReal.ofReal (extinctionProb p) := by
  have hm0 : 0 < m := by linarith
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  set W := filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
    (offspringArrayLaw μ)
  set ψ := (offspringArrayLaw μ).real {ω | W ω = 0}
  have hWm : Measurable W := Filtration.stronglyMeasurable_limit_process'.measurable
  have hψ : ψ ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hW0 : ∀ᵐ ω ∂(offspringArrayLaw μ), 0 ≤ W ω :=
    ae_nonneg_limitProcess_generationSize_div hμ hm hm0
  have hφ : ∀ t : ℝ, 0 ≤ t →
      ∫ ω, Real.exp (-t * W ω) ∂(offspringArrayLaw μ) ∈ Set.Icc (0 : ℝ) 1 := fun t ht => by
    refine ⟨integral_nonneg fun ω => (Real.exp_pos _).le, ?_⟩
    have hb := norm_integral_le_of_norm_le_const (μ := offspringArrayLaw μ) (C := 1)
      (f := fun ω => Real.exp (-t * W ω)) (by
        filter_upwards [hW0] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
        exact mul_nonneg ht hω)
    rw [probReal_univ, mul_one] at hb
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
  have hT := tendsto_integral_exp_neg_mul_limitProcess_atTop hμ hm hm0
  have hA := hT.comp (tendsto_id.const_mul_atTop hm0)
  have hC := ((continuousOn_genFun hp hp1) _ hψ).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hT, (eventually_ge_atTop 0).mono fun t ht => hφ t ht⟩)
  have hfix : genFun p ψ = ψ := by
    refine tendsto_nhds_unique hC (hA.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact integral_exp_neg_mul_limitProcess_mul hμ hm hm0 ht
  have hψ1 : ψ < 1 := by
    refine lt_of_le_of_ne hψ.2 fun h1 => hW ?_
    have hZ : MeasurableSet {ω | W ω = 0} := hWm (measurableSet_singleton 0)
    have h1' : offspringArrayLaw μ {ω | W ω = 0} = 1 := by
      rw [← ofReal_measureReal]
      exact (congrArg ENNReal.ofReal h1).trans ENNReal.ofReal_one
    have hae : W =ᵐ[offspringArrayLaw μ] 0 := by
      rw [EventuallyEq, ae_iff]
      exact (prob_compl_eq_zero_iff hZ).2 h1'
    rw [integral_congr_ae hae]
    simp
  have hq := eq_extinctionProb_of_genFun_eq hp hp1 hm hm1 ⟨hψ.1, hψ1⟩ hfix
  rw [← ofReal_measureReal, ← hq]

/-- **A nondegenerate limit vanishes exactly on extinction**: at a finite mean `m > 1`, if the
limit `W` has nonzero mean, then `{W > 0}` equals the survival event `{∀ n, Z n > 0}` up to a
null set. -/
theorem setOf_limitProcess_generationSize_div_pos_ae_eq_of_integral_ne_zero
    (hμ : ∀ k, μ.real {k} = p k) (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m)
    (hW : ∫ ω, filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) ≠ 0) :
    {ω | 0 < filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω} =ᵐ[offspringArrayLaw μ] {ω | ∀ n, 0 < generationSize n ω} := by
  have hm0 : 0 < m := by linarith
  set W := filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
    (offspringArrayLaw μ)
  have hW0 : ∀ᵐ ω ∂(offspringArrayLaw μ), 0 ≤ W ω :=
    ae_nonneg_limitProcess_generationSize_div hμ hm hm0
  have hlim : ∀ᵐ ω ∂(offspringArrayLaw μ),
      Tendsto (fun n => (generationSize n ω : ℝ) / m ^ n) atTop (𝓝 (W ω)) :=
    ae_tendsto_generationSize_div μ hμ hm hm0.ne'
  have hE : MeasurableSet {ω | ∃ n, generationSize n ω = 0} := by
    rw [show {ω | ∃ n, generationSize n ω = 0} = ⋃ n, {ω | generationSize n ω = 0} by
      ext; simp]
    exact MeasurableSet.iUnion fun n => measurable_generationSize n (measurableSet_singleton 0)
  have hsub : {ω | ∃ n, generationSize n ω = 0} ≤ᵐ[offspringArrayLaw μ] {ω | W ω = 0} := by
    filter_upwards [hlim] with ω hω hex
    obtain ⟨n, hn⟩ := hex
    refine tendsto_nhds_unique hω (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with k hk
    have : generationSize k ω = 0 := monotone_setOf_generationSize_eq_zero hk hn
    simp [this]
  have heq := ae_eq_of_ae_subset_of_measure_ge hsub
    (by rw [measure_limitProcess_generationSize_div_eq_zero_of_integral_ne_zero hμ hm hm1 hW,
      measure_exists_generationSize_eq_zero μ hμ]) hE.nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [heq, hW0] with ω h1 h2
  have h1' : (∃ n, generationSize n ω = 0) ↔ W ω = 0 := Iff.of_eq h1
  refine propext ⟨?_, ?_⟩
  · intro hpos n
    change 0 < W ω at hpos
    by_contra hn
    exact hpos.ne' (h1'.1 ⟨n, Nat.eq_zero_of_not_pos hn⟩)
  · intro hall
    change ∀ n, 0 < generationSize n ω at hall
    change 0 < W ω
    refine lt_of_le_of_ne h2 fun h0 => ?_
    obtain ⟨n, hn⟩ := h1'.2 h0.symm
    exact (hall n).ne' hn

/-- **Kesten–Stigum, the null set of the limit**: at a finite mean `m > 1` with `∑ j log j p j < ∞`,
`ℙ(W = 0) = extinctionProb p`. Here `p` is the offspring law and `W` the limit of `Z n / m ^ n`. -/
theorem measure_limitProcess_generationSize_div_eq_zero_of_summable_mul_log
    (hμ : ∀ k, μ.real {k} = p k) (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m)
    (hlog : Summable fun j : ℕ => (j : ℝ) * Real.log j * p j) :
    offspringArrayLaw μ {ω | filtration.limitProcess
      (fun n ω => (generationSize n ω : ℝ) / m ^ n) (offspringArrayLaw μ) ω = 0} =
      ENNReal.ofReal (extinctionProb p) :=
  measure_limitProcess_generationSize_div_eq_zero_of_integral_ne_zero hμ hm hm1
    ((integral_limitProcess_generationSize_div_of_summable_mul_log hμ hm hm1 hlog).symm ▸
      one_ne_zero)

/-- **Kesten–Stigum, `{W > 0}` is survival**: at a finite mean `m > 1` with `∑ j log j p j < ∞`, the
event `{W > 0}` equals the survival event `{∀ n, Z n > 0}` up to a null set. Here `p` is the
offspring law and `W` the limit of `Z n / m ^ n`. -/
theorem setOf_limitProcess_generationSize_div_pos_ae_eq_of_summable_mul_log
    (hμ : ∀ k, μ.real {k} = p k) (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m)
    (hlog : Summable fun j : ℕ => (j : ℝ) * Real.log j * p j) :
    {ω | 0 < filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω} =ᵐ[offspringArrayLaw μ] {ω | ∀ n, 0 < generationSize n ω} :=
  setOf_limitProcess_generationSize_div_pos_ae_eq_of_integral_ne_zero hμ hm hm1
    ((integral_limitProcess_generationSize_div_of_summable_mul_log hμ hm hm1 hlog).symm ▸
      one_ne_zero)

end Identification

section ChordSlope

variable {p : ℕ → ℝ} {m : ℝ}

/-- The slope of the chord of the generating function between `1 - s` and `1`,
`(1 - f(1 - s)) / s`, as the series `∑ p k ∑_{i < k} (1 - s) ^ i`. JUNK VALUE: `0` where the series
diverges. -/
def chordSlope (p : ℕ → ℝ) (s : ℝ) : ℝ := ∑' k, p k * ∑ i ∈ range k, (1 - s) ^ i

/-- `1 - f(1 - s) = s · chordSlope p s` on `[0, 1]`. Here `f` is the generating function of `p`,
which is nonnegative, sums to one and has a finite mean. -/
theorem one_sub_genFun_one_sub_eq (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 - genFun p (1 - s) = s * chordSlope p s := by
  rw [one_sub_genFun_eq hp hp1 hm (Set.Icc.mem_iff_one_sub_mem.1 hs), chordSlope, sub_sub_cancel]

theorem chordSlope_nonneg (hp : ∀ k, 0 ≤ p k) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ chordSlope p s :=
  tsum_nonneg fun k => mul_nonneg (hp k) (sum_nonneg fun i _ =>
    pow_nonneg (Set.Icc.mem_iff_one_sub_mem.1 hs).1 i)

/-- The chord slope is at most the mean. Here `p` is nonnegative with a finite mean, and
`s ∈ [0, 1]`. -/
theorem chordSlope_le (hp : ∀ k, 0 ≤ p k) (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : chordSlope p s ≤ m := by
  rw [chordSlope, ← hm.tsum_eq]
  refine (summable_mul_geom_sum hp hm (Set.Icc.mem_iff_one_sub_mem.1 hs)).tsum_le_tsum (fun k => ?_)
    hm.summable
  rw [mul_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left (geom_sum_le_natCast (Set.Icc.mem_iff_one_sub_mem.1 hs) k) (hp k)

/-- The chord slope decreases on `[0, 1]`. Here `p` is nonnegative and has a finite mean `m`. -/
theorem chordSlope_antitoneOn (hp : ∀ k, 0 ≤ p k) (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) :
    AntitoneOn (chordSlope p) (Set.Icc 0 1) := fun s hs t ht hst => by
  have ht' := Set.Icc.mem_iff_one_sub_mem.1 ht
  exact (summable_mul_geom_sum hp hm ht').tsum_le_tsum (fun k =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => pow_le_pow_left₀ ht'.1 (by linarith) i)
      (hp k)) (summable_mul_geom_sum hp hm (Set.Icc.mem_iff_one_sub_mem.1 hs))

/-- **The defect of the chord slope sees the large counts**: for `0 < s ≤ 1`,
`∑_{k s ≥ 2} k p k / 2 ≤ m - chordSlope p s`. Here `p` is nonnegative and has a finite mean `m`. -/
theorem tsum_ite_le_sub_chordSlope (hp : ∀ k, 0 ≤ p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    ∑' k : ℕ, (if 2 ≤ (k : ℝ) * s then (k : ℝ) * p k / 2 else 0) ≤ m - chordSlope p s := by
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hK := summable_mul_geom_sum hp hm (Set.Icc.mem_iff_one_sub_mem.1 hs')
  rw [chordSlope, ← hm.tsum_eq, ← hm.summable.tsum_sub hK]
  have hle : ∀ k : ℕ, (if 2 ≤ (k : ℝ) * s then (k : ℝ) * p k / 2 else 0) ≤
      (k : ℝ) * p k - p k * ∑ i ∈ range k, (1 - s) ^ i := fun k => by
    have hg := geom_sum_le_natCast (Set.Icc.mem_iff_one_sub_mem.1 hs') k
    split_ifs with h
    · have hgeom : ∑ i ∈ range k, (1 - s) ^ i ≤ s⁻¹ := by
        have h1 : 1 - s < 1 := by linarith [hs.1]
        have h0 := (Set.Icc.mem_iff_one_sub_mem.1 hs').1
        have := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (range k)
          (fun i _ => pow_nonneg h0 i)
        rwa [tsum_geometric_of_lt_one h0 h1, sub_sub_cancel] at this
      have hks : s⁻¹ ≤ (k : ℝ) / 2 := by
        rw [inv_le_iff_one_le_mul₀' hs.1]
        linarith
      nlinarith [hp k]
    · nlinarith [hp k]
  have hkp : ∀ k : ℕ, 0 ≤ (k : ℝ) * p k / 2 := fun k =>
    div_nonneg (mul_nonneg k.cast_nonneg (hp k)) two_pos.le
  have hsum : Summable fun k : ℕ => if 2 ≤ (k : ℝ) * s then (k : ℝ) * p k / 2 else 0 :=
    (hm.summable.div_const 2).of_nonneg_of_le
      (fun k => by split_ifs; exacts [hkp k, le_rfl])
      (fun k => by split_ifs; exacts [le_rfl, hkp k])
  exact Summable.tsum_le_tsum hle hsum (hm.summable.sub hK)

/-- **From the large counts to `L log L`**: if, for some `δ > 0` and a mean `m > 1`, the sums
`∑_{j < n} ∑_{k δ ≥ 2 m ^ (j + 1)} k p k / 2` are bounded, then `∑ k log k p k < ∞`. Here `p` is
nonnegative. -/
theorem summable_mul_log_of_sum_range_le (hp : ∀ k, 0 ≤ p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m) {δ B : ℝ} (hδ : 0 < δ)
    (h : ∀ n, ∑ j ∈ range n, ∑' k : ℕ,
      (if 2 ≤ (k : ℝ) * (δ / m ^ (j + 1)) then (k : ℝ) * p k / 2 else 0) ≤ B) :
    Summable fun k : ℕ => (k : ℝ) * Real.log k * p k := by
  have hm0 : 0 < m := by linarith
  have hlm : 0 < Real.log m := Real.log_pos hm1
  set A : ℕ → ℕ → ℝ := fun j k =>
    if 2 ≤ (k : ℝ) * (δ / m ^ (j + 1)) then (k : ℝ) * p k / 2 else 0
  have hkp : ∀ k : ℕ, 0 ≤ (k : ℝ) * p k / 2 := fun k =>
    div_nonneg (mul_nonneg k.cast_nonneg (hp k)) two_pos.le
  have hA0 : ∀ j k, 0 ≤ A j k := fun j k => by
    simp only [A]; split_ifs; exacts [hkp k, le_rfl]
  have hAs : ∀ j, Summable (A j) := fun j =>
    (hm.summable.div_const 2).of_nonneg_of_le (hA0 j) fun k => by
      simp only [A]; split_ifs; exacts [le_rfl, hkp k]
  set L : ℕ → ℕ := fun k => ⌊Real.log (k * δ / 2) / Real.log m⌋₊
  -- the count of the `j` with `2 m ^ (j + 1) ≤ k δ` is at least `L k`
  have hcount : ∀ k : ℕ, ENNReal.ofReal ((k : ℝ) * p k / 2) * (L k : ℝ≥0∞) ≤
      ∑' j, ENNReal.ofReal (A j k) := fun k => by
    calc ENNReal.ofReal ((k : ℝ) * p k / 2) * (L k : ℝ≥0∞)
        = ∑ j ∈ range (L k), ENNReal.ofReal ((k : ℝ) * p k / 2) := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      _ = ∑ j ∈ range (L k), ENNReal.ofReal (A j k) := by
          refine sum_congr rfl fun j hj => ?_
          have hjL : j + 1 ≤ L k := mem_range.1 hj
          have hx1 : 1 ≤ Real.log (k * δ / 2) / Real.log m :=
            Nat.one_le_floor_iff _ |>.1 ((Nat.succ_le_succ (Nat.zero_le j)).trans hjL)
          have hx : ((j + 1 : ℕ) : ℝ) ≤ Real.log (k * δ / 2) / Real.log m :=
            (Nat.cast_le.2 hjL).trans (Nat.floor_le (by linarith))
          have hlogpos : 0 < Real.log (k * δ / 2) := by
            have := (le_div_iff₀ hlm).1 hx1
            linarith
          have hkd : 0 < (k : ℝ) * δ / 2 := lt_trans one_pos ((Real.log_pos_iff
            (div_nonneg (mul_nonneg k.cast_nonneg hδ.le) two_pos.le)).1 hlogpos)
          have hpow : m ^ (j + 1) ≤ (k : ℝ) * δ / 2 := by
            rw [← Real.exp_log hkd, ← Real.exp_log (pow_pos hm0 _), Real.exp_le_exp,
              Real.log_pow]
            rwa [le_div_iff₀ hlm] at hx
          have hcond : 2 ≤ (k : ℝ) * (δ / m ^ (j + 1)) := by
            rw [← mul_div_assoc, le_div_iff₀ (pow_pos hm0 _)]
            linarith
          simp only [A, if_pos hcond]
      _ ≤ ∑' j, ENNReal.ofReal (A j k) := ENNReal.sum_le_tsum _
  have hfin : ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * p k / 2) * (L k : ℝ≥0∞) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B))
      ((ENNReal.tsum_le_tsum hcount).trans ?_)
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    calc ∑ j ∈ range n, ∑' k, ENNReal.ofReal (A j k)
        = ∑ j ∈ range n, ENNReal.ofReal (∑' k, A j k) := sum_congr rfl fun j _ =>
          (ENNReal.ofReal_tsum_of_nonneg (hA0 j) (hAs j)).symm
      _ = ENNReal.ofReal (∑ j ∈ range n, ∑' k, A j k) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => tsum_nonneg (hA0 j)).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (h n)
  have hsL : Summable fun k : ℕ => (k : ℝ) * p k / 2 * L k := by
    have := ENNReal.summable_toReal hfin
    refine this.congr fun k => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hkp k), ENNReal.toReal_natCast]
  set C := Real.log m + |Real.log (δ / 2)|
  refine ((hsL.mul_left (2 * Real.log m)).add (hm.summable.mul_left C)).of_nonneg_of_le
    (fun k => mul_nonneg (mul_nonneg k.cast_nonneg (Real.log_natCast_nonneg k)) (hp k))
    fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hlog : Real.log k ≤ Real.log m * (L k + 1) + |Real.log (δ / 2)| := by
    have h1 : Real.log (k * δ / 2) = Real.log k + Real.log (δ / 2) := by
      rw [mul_div_assoc, Real.log_mul hk'.ne' (by positivity)]
    have h2 : Real.log (k * δ / 2) / Real.log m < L k + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hlm] at h2
    have h3 := neg_abs_le (Real.log (δ / 2))
    nlinarith
  have hkp : 0 ≤ (k : ℝ) * p k := mul_nonneg hk'.le (hp k)
  calc (k : ℝ) * Real.log k * p k = (k * p k) * Real.log k := by ring
    _ ≤ (k * p k) * (Real.log m * (L k + 1) + |Real.log (δ / 2)|) :=
        mul_le_mul_of_nonneg_left hlog hkp
    _ = 2 * Real.log m * ((k : ℝ) * p k / 2 * L k) + C * ((k : ℝ) * p k) := by
        simp only [C]; ring

end ChordSlope

section Converse

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : ℕ → ℝ} {m : ℝ}

/-- Under a finite mean `m > 0`, the limit `W` of `Z n / m ^ n` is integrable. -/
theorem integrable_limitProcess_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) :
    Integrable (filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ)) (offspringArrayLaw μ) :=
  (Filtration.memLp_limitProcess_of_eLpNorm_bdd (R := 1) (fun n =>
    ((measurable_from_nat.comp (measurable_generationSize n)).div_const _).aestronglyMeasurable)
    fun n => (eLpNorm_one_generationSize_div hμ hm hm0 n).le.trans
      (by simp)).integrable le_rfl

/-- **The converse of Kesten–Stigum**: at a finite mean `m > 1`, if the limit `W` of `Z n / m ^ n`
has nonzero mean, then `∑ j log j p j < ∞`; by the functional equation of the Laplace transform of
`W`, iterated towards `0` against the chord slope of the generating function. Here `p` is the
offspring law. -/
theorem summable_mul_log_of_integral_limitProcess_ne_zero (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m)
    (hW : ∫ ω, filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) ≠ 0) :
    Summable fun j : ℕ => (j : ℝ) * Real.log j * p j := by
  have hm0 : 0 < m := by linarith
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  set P := offspringArrayLaw μ
  set W := filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n) P
  have hWm : Measurable W := Filtration.stronglyMeasurable_limit_process'.measurable
  have hW0 : ∀ᵐ ω ∂P, 0 ≤ W ω := ae_nonneg_limitProcess_generationSize_div hμ hm hm0
  have hWi : Integrable W P := integrable_limitProcess_generationSize_div hμ hm hm0
  set c := ∫ ω, W ω ∂P
  have hc : 0 < c := lt_of_le_of_ne (integral_nonneg_of_ae hW0) (Ne.symm hW)
  set u : ℝ → ℝ := fun t => 1 - ∫ ω, Real.exp (-t * W ω) ∂P
  have hexpi : ∀ t, 0 ≤ t → Integrable (fun ω => Real.exp (-t * W ω)) P := fun t ht =>
    Integrable.of_bound (C := 1) (Real.measurable_exp.comp (measurable_const.mul
      hWm)).aestronglyMeasurable (by
        filter_upwards [hW0] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
        exact mul_nonneg ht hω)
  have hu01 : ∀ t, 0 ≤ t → u t ∈ Set.Icc (0 : ℝ) 1 := fun t ht => by
    have h1 : ∫ ω, Real.exp (-t * W ω) ∂P ≤ 1 := by
      have hb := norm_integral_le_of_norm_le_const (μ := P) (C := 1)
        (f := fun ω => Real.exp (-t * W ω)) (by
          filter_upwards [hW0] with ω hω
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul,
            neg_nonpos]
          exact mul_nonneg ht hω)
      rw [probReal_univ, mul_one] at hb
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
    have h0 : 0 ≤ ∫ ω, Real.exp (-t * W ω) ∂P := integral_nonneg fun ω => (Real.exp_pos _).le
    constructor <;> simp only [u] <;> linarith
  -- `u t ≤ c t`
  have hule : ∀ t, 0 ≤ t → u t ≤ c * t := fun t ht => by
    have h : ∫ ω, (1 - t * W ω) ∂P ≤ ∫ ω, Real.exp (-t * W ω) ∂P :=
      integral_mono ((integrable_const 1).sub (hWi.const_mul t)) (hexpi t ht) fun ω => by
        have := Real.add_one_le_exp (-t * W ω)
        simp only
        linarith
    rw [integral_sub (integrable_const 1) (hWi.const_mul t), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h
    simp only [u, c]
    linarith
  -- `λ u t ≤ u (λ t)` for `λ ∈ [0, 1]`
  have hugeq : ∀ l t, 0 ≤ l → l ≤ 1 → 0 ≤ t → l * u t ≤ u (l * t) := fun l t hl0 hl1 ht => by
    have h : ∫ ω, Real.exp (-(l * t) * W ω) ∂P ≤
        ∫ ω, (l * Real.exp (-t * W ω) + (1 - l)) ∂P :=
      integral_mono (hexpi _ (mul_nonneg hl0 ht))
        (((hexpi t ht).const_mul l).add (integrable_const _)) fun ω => by
          have := convexOn_exp.2 (Set.mem_univ (-t * W ω)) (Set.mem_univ 0) hl0
            (by linarith : 0 ≤ 1 - l) (by ring)
          simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at this
          calc Real.exp (-(l * t) * W ω) = Real.exp (l * (-t * W ω)) := by ring_nf
            _ ≤ l * Real.exp (-t * W ω) + (1 - l) := this
    rw [integral_add ((hexpi t ht).const_mul l) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h
    simp only [u]
    nlinarith
  -- `u 1 > 0`
  have hu1 : 0 < u 1 := by
    refine lt_of_le_of_ne (hu01 1 zero_le_one).1 fun h0 => hW ?_
    have hint : ∫ ω, (1 - Real.exp (-1 * W ω)) ∂P = 0 := by
      rw [integral_sub (integrable_const 1) (hexpi 1 zero_le_one), integral_const,
        probReal_univ, one_smul]
      simp only [u] at h0
      linarith
    have hnn : 0 ≤ᵐ[P] fun ω => 1 - Real.exp (-1 * W ω) := by
      filter_upwards [hW0] with ω hω
      simp only [Pi.zero_apply, sub_nonneg, Real.exp_le_one_iff]
      linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
      ((integrable_const 1).sub (hexpi 1 zero_le_one))).1 hint
    have hW' : W =ᵐ[P] 0 := by
      filter_upwards [hae] with ω hω
      simp only [Pi.zero_apply, sub_eq_zero] at hω
      have := Real.exp_eq_one_iff (-1 * W ω) |>.1 hω.symm
      simp only [Pi.zero_apply]
      linarith
    change ∫ ω, W ω ∂P = 0
    rw [integral_congr_ae hW']
    simp
  -- the functional equation in the form `u (m t) = u t · chordSlope p (u t)`
  have hfe : ∀ t, 0 ≤ t → u (m * t) = u t * chordSlope p (u t) := fun t ht => by
    have h := integral_exp_neg_mul_limitProcess_mul hμ hm hm0 ht
    rw [← one_sub_genFun_one_sub_eq hp hp1 hm (hu01 t ht)]
    simp only [u, sub_sub_cancel]
    exact congrArg (1 - ·) h
  set δ := u 1
  set K : ℕ → ℝ := fun j => chordSlope p (u (1 / m ^ (j + 1)))
  have hinvpow : ∀ j : ℕ, 0 ≤ 1 / m ^ j := fun j => by positivity
  have hiter : ∀ n, u 1 = u (1 / m ^ n) * ∏ j ∈ range n, K j := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hfe (1 / m ^ (n + 1)) (hinvpow _)
      rw [show m * (1 / m ^ (n + 1)) = 1 / m ^ n by
        rw [pow_succ]; field_simp] at h
      rw [ih, h, prod_range_succ]
      simp only [K]
      ring
  have hK0 : ∀ j, 0 ≤ K j := fun j => chordSlope_nonneg hp (hu01 _ (hinvpow _))
  have hsumK : ∀ n, ∑ j ∈ range n, (m - K j) ≤ m * Real.log (c / δ) := fun n => by
    have h1 : δ ≤ c * ∏ j ∈ range n, (K j / m) := by
      have hprod : ∏ j ∈ range n, (K j / m) = (∏ j ∈ range n, K j) / m ^ n := by
        rw [prod_div_distrib, prod_const, card_range]
      rw [hprod]
      calc δ = u (1 / m ^ n) * ∏ j ∈ range n, K j := hiter n
        _ ≤ (c * (1 / m ^ n)) * ∏ j ∈ range n, K j :=
            mul_le_mul_of_nonneg_right (hule _ (hinvpow n)) (prod_nonneg fun j _ => hK0 j)
        _ = c * ((∏ j ∈ range n, K j) / m ^ n) := by ring
    have h2 : ∏ j ∈ range n, (K j / m) ≤ Real.exp (∑ j ∈ range n, (K j / m - 1)) := by
      rw [Real.exp_sum]
      refine prod_le_prod (fun j _ => div_nonneg (hK0 j) hm0.le) fun j _ => ?_
      have := Real.add_one_le_exp (K j / m - 1)
      linarith
    have h3 : δ / c ≤ Real.exp (∑ j ∈ range n, (K j / m - 1)) := by
      rw [div_le_iff₀ hc]
      nlinarith
    have h4 := (Real.log_le_iff_le_exp (div_pos hu1 hc)).2 h3
    rw [Real.log_div hu1.ne' hc.ne'] at h4
    rw [Real.log_div hc.ne' hu1.ne']
    have h5 : ∑ j ∈ range n, (m - K j) = m * ∑ j ∈ range n, (1 - K j / m) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      field_simp
    rw [h5, sum_sub_distrib] at *
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h4 ⊢
    nlinarith
  refine summable_mul_log_of_sum_range_le hp hm hm1 hu1 (B := m * Real.log (c / δ))
    fun n => (sum_le_sum fun j _ => ?_).trans (hsumK n)
  have hs : δ / m ^ (j + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hu1 (pow_pos hm0 _), div_le_one_of_le₀ ((hu01 1 zero_le_one).2.trans
      (one_le_pow₀ hm1.le)) (pow_pos hm0 _).le⟩
  refine (tsum_ite_le_sub_chordSlope hp hm hs).trans ?_
  have hlow : δ / m ^ (j + 1) ≤ u (1 / m ^ (j + 1)) := by
    have := hugeq (1 / m ^ (j + 1)) 1 (hinvpow _) (div_le_one_of_le₀ (one_le_pow₀ hm1.le)
      (pow_pos hm0 _).le) zero_le_one
    rw [mul_one] at this
    calc δ / m ^ (j + 1) = 1 / m ^ (j + 1) * u 1 := by ring
      _ ≤ u (1 / m ^ (j + 1)) := this
  have := chordSlope_antitoneOn hp hm ⟨hs.1.le, hs.2⟩ (hu01 _ (hinvpow _)) hlow
  simp only [K]
  linarith

/-- **The Kesten–Stigum theorem**: at a finite mean `m > 1`, the limit `W` of `Z n / m ^ n` has mean
`1` if and only if `∑ j log j p j < ∞`. Here `p` is the offspring law. -/
theorem integral_limitProcess_generationSize_div_eq_one_iff (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m) :
    ∫ ω, filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = 1 ↔
      Summable fun j : ℕ => (j : ℝ) * Real.log j * p j :=
  ⟨fun h => summable_mul_log_of_integral_limitProcess_ne_zero hμ hm hm1 (h.symm ▸ one_ne_zero),
    integral_limitProcess_generationSize_div_of_summable_mul_log hμ hm hm1⟩

/-- **Kesten–Stigum, the degenerate case**: at a finite mean `m > 1` with `∑ j log j p j = ∞` (the
series not summable), the limit `W` of `Z n / m ^ n` is `0` almost surely. Here `p` is the offspring
law. -/
theorem limitProcess_generationSize_div_ae_eq_zero (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m)
    (hlog : ¬Summable fun j : ℕ => (j : ℝ) * Real.log j * p j) :
    filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n) (offspringArrayLaw μ)
      =ᵐ[offspringArrayLaw μ] 0 := by
  have hm0 : 0 < m := by linarith
  have h0 : ∫ ω, filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = 0 := by
    by_contra h
    exact hlog (summable_mul_log_of_integral_limitProcess_ne_zero hμ hm hm1 h)
  exact (integral_eq_zero_iff_of_nonneg_ae (ae_nonneg_limitProcess_generationSize_div hμ hm hm0)
    (integrable_limitProcess_generationSize_div hμ hm hm0)).1 h0

end Converse

end GaltonWatson
