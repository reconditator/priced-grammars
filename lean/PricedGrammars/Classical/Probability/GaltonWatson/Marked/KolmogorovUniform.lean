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
import PricedGrammars.Classical.NonnegKernel.LeftEigenvectorPotential
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale

/-!
# Kolmogorov's estimate, uniform in the type, at countably many types

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types,
probability laws `μ R` and offspring vectors of degree at most `bd`, whose mean kernel `M` has a
bounded Perron vector `v` (bounded below by a positive constant) at eigenvalue `1` and satisfies a
Doeblin condition, and which has a finishing floor, this module proves Kolmogorov's estimate
uniformly in the type: `n (1 − T^n(0)(R)) → v_R / B` uniformly in `R`, with `T` the tree system, `u`
the left fixed vector normalised by `⟨u, v⟩ = 1` and `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`, positive when
there is at least one type. Here `1 − T^n(0)(R)` is the probability that generation `n` of the tree
from a type-`R` root is nonempty (`MarkedGaltonWatson.measure_generation_eq_empty`).

## Main results

* `MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun` — **Kolmogorov's
  estimate, uniform in the type**: bounded offspring counts, a bounded Perron vector of `M` at
  eigenvalue `1`, a Doeblin condition `M^n(R, S) ≥ c 𝔡(S)`, a finishing floor, and
  `uM = u`, `⟨u, v⟩ = 1`.
* `MarkedGaltonWatson.pos_tsum_mul_hessianOne` — under the same hypotheses (at least one type),
  `B > 0`.
* `MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_eq` — both, with
  the mean kernel given under a name `K` (equal to the mean kernel of the process).
* `MarkedGaltonWatson.tendsto_iterate_weightedGenFun_of_radius_eq_one` — with a bounded Perron
  vector at eigenvalue `1` and a finishing floor, `T^n(0)(R) → 1` at every type (the process dies
  out).
* `MarkedGaltonWatson.tendstoUniformly_div_of_gap` — a sequence squeezed around `v · a n` by a
  uniform geometric gap has `y n / a n → v` uniformly, and the scale `σ n` of its error is `O(a n)`.
* `MarkedGaltonWatson.tendstoUniformly_natCast_mul_of_decrement` — the reciprocal telescope in the
  uniform form: decrements `a n − a (n + 1)` that are `½⟨u, H(y n)⟩` up to a cubic error give, when
  `a n → 0`, `y n / a n → v` uniformly and `B > 0`, `n y n → v / B` uniformly.

## Modeling decisions

* The survival probabilities are read in `ℝ` as `1 − T^n(0)(R)`, `T = weightedGenFun c μ 1`, the
  iteration from `0` of the tree system; the mean kernel is
  `MultitypeGaltonWatson.meanKernel (offspringLaw c μ)`, a `[0, ∞]`-valued kernel.
* Joffe and Spitzer's scheme: the expansion `y_{n+1} = M y_n − ½ 𝔉″(𝟙)[y_n, y_n] + O(‖y_n‖³)`
  (`MarkedGaltonWatson.abs_one_sub_integral_prod_sub_le`) with the multiplicative bounds
  `(1 − bd ‖y_n‖ / 2) M y_n ≤ y_{n+1} ≤ M y_n`; the Perron direction is supplied by the uniform
  geometric gap `M^m y = v ⟨u, y⟩ + O(g^m ‖y‖)` that a bounded Perron vector with a Doeblin
  condition gives (`NonnegKernel.BoundedPerronVector.exists_pow_smul_le_add`), in place of
  Perron–Frobenius on a finite primitive matrix.
* The left fixed vector `u` is a hypothesis; with a Doeblin condition it is summable and unique
  (`NonnegKernel.BoundedPerronVector.eq_of_transpose_smul_eq`).
* No irreducibility is assumed: `B > 0` is proved from the finishing floor (a law with no type of
  positive left weight having two children would keep `⟨u, 1 − T^n(0)⟩` constant).

## Scope

* Only eigenvalue `1` of the bounded Perron vector (the critical case) is treated.
* Bounded offspring counts are assumed; offspring laws with only finite second or third moments
  are not covered.
* No rate of convergence is stated, and the Yaglom limit law is not stated here.

## References

* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967).
* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.

## Tags

multitype branching process, countably many types, critical branching, Kolmogorov's estimate,
Doeblin condition, Perron vector
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace MarkedGaltonWatson

/-! ### The direction of a sequence squeezed by a uniform gap -/

/-- **The direction of a sequence squeezed by a uniform gap.** Let `y n ≥ 0`, `σ n ≥ 0`, `a n > 0`
and `0 ≤ v ≤ V` for a constant `V ≥ 0`, and suppose that `m` steps after `n` the sequence is
squeezed around `v · a n` up to an error `C g ^ m σ n` (`C ≥ 0`, `0 ≤ g < 1`), from below up to a
factor `θ n ^ m` with `0 ≤ θ n ≤ 1` and `θ n → 1`; that `σ (n + m) ≤ V a n + C g ^ m σ n`; and that
`a` does not increase and decreases by at most the same factor. Then `σ n = O(a n)` and
`y n / a n → v` uniformly. -/
theorem tendstoUniformly_div_of_gap {ι : Type*} {y : ℕ → ι → ℝ} {v : ι → ℝ} {a σ θ : ℕ → ℝ}
    {C g V : ℝ} (hy0 : ∀ n i, 0 ≤ y n i) (hσ0 : ∀ n, 0 ≤ σ n) (ha : ∀ n, 0 < a n)
    (hv0 : ∀ i, 0 ≤ v i) (hvV : ∀ i, v i ≤ V) (hV : 0 ≤ V) (hC : 0 ≤ C) (hg0 : 0 ≤ g)
    (hg1 : g < 1) (hθ0 : ∀ n, 0 ≤ θ n) (hθ1 : ∀ n, θ n ≤ 1) (hθ : Tendsto θ atTop (𝓝 1))
    (hup : ∀ n m i, y (n + m) i ≤ v i * a n + C * g ^ m * σ n)
    (hlow : ∀ n m i, θ n ^ m * (v i * a n) ≤ y (n + m) i + C * g ^ m * σ n)
    (hσup : ∀ n m, σ (n + m) ≤ V * a n + C * g ^ m * σ n)
    (haup : ∀ n m, a (n + m) ≤ a n) (halow : ∀ n m, θ n ^ m * a n ≤ a (n + m)) :
    (∃ K, 0 ≤ K ∧ ∀ᶠ n in atTop, σ n ≤ K * a n) ∧
      TendstoUniformly (fun n i => y n i / a n) v atTop := by
  have hgm : Tendsto (fun m : ℕ => C * g ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg1).const_mul C
  have hθm : ∀ m : ℕ, Tendsto (fun n => θ n ^ m) atTop (𝓝 1) := fun m => by
    simpa using hθ.pow m
  -- part one: `σ = O(a)`
  have part1 : ∃ K, 0 ≤ K ∧ ∀ᶠ n in atTop, σ n ≤ K * a n := by
    obtain ⟨m₀, hm₀, hm₀1⟩ := ((hgm.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (eventually_ge_atTop 1)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hθm m₀).eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    set K₀ := ∑ k ∈ range (N + m₀), σ k / a k with hK₀
    have hK₀le : ∀ k < N + m₀, σ k ≤ K₀ * a k := fun k hk => by
      have h := Finset.single_le_sum (f := fun k => σ k / a k)
        (fun k _ => div_nonneg (hσ0 k) (ha k).le) (Finset.mem_range.2 hk)
      rwa [div_le_iff₀ (ha k)] at h
    have hK₀0 : 0 ≤ K₀ := Finset.sum_nonneg fun k _ => div_nonneg (hσ0 k) (ha k).le
    refine ⟨max (4 * V) K₀, le_max_of_le_right hK₀0, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n (N + m₀) with h | h
      · exact (hK₀le n h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (ha n).le)
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + m₀ := ⟨n - m₀, by omega⟩
        have hn' : N ≤ n' := by omega
        have h1 := ih n' (by omega) hn'
        have h2 := hσup n' m₀
        have h3 := halow n' m₀
        have h4 := hN n' hn'
        set K := max (4 * V) K₀
        have hK4 : 4 * V ≤ K := le_max_left _ _
        have hK0 : 0 ≤ K := le_max_of_le_right hK₀0
        have ha' : a n' ≤ 2 * a (n' + m₀) := by nlinarith [ha n']
        have hσn : 0 ≤ σ n' := hσ0 n'
        calc σ (n' + m₀) ≤ V * a n' + C * g ^ m₀ * σ n' := h2
          _ ≤ V * (2 * a (n' + m₀)) + 1 / 4 * (K * a n') := by
              gcongr
          _ ≤ V * (2 * a (n' + m₀)) + 1 / 4 * (K * (2 * a (n' + m₀))) := by gcongr
          _ ≤ K * a (n' + m₀) := by nlinarith [ha (n' + m₀)]
  refine ⟨part1, ?_⟩
  obtain ⟨K, hK0, hK⟩ := part1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hK
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := (((hgm.mul_const K).const_mul 2).eventually
    (gt_mem_nhds (show (2 * (0 * K) : ℝ) < ε / 2 by simp; linarith))).exists
  have hlim : Tendsto (fun n => 2 * V * (1 - θ n ^ m)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hθm m)).const_mul (2 * V)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((hlim.eventually (gt_mem_nhds (half_pos hε))).and
    ((hθm m).eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
  refine eventually_atTop.2 ⟨max N₁ N₂ + m, fun n hn i => ?_⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + m := ⟨n - m, by omega⟩
  have hn1 : N₁ ≤ n' := by omega
  have hn2 : N₂ ≤ n' := by omega
  obtain ⟨hε2, ht2⟩ := hN₂ n' hn2
  have hD0 : 0 ≤ C * g ^ m * K := mul_nonneg (mul_nonneg hC (pow_nonneg hg0 m)) hK0
  have hD : 2 * (C * g ^ m * K) < ε / 2 := hm
  have ht1 : θ n' ^ m ≤ 1 := pow_le_one₀ (hθ0 n') (hθ1 n')
  have hσK := hN₁ n' hn1
  have han := ha n'
  have hann := ha (n' + m)
  have hup' := hup n' m i
  have hlow' := hlow n' m i
  have haup' := haup n' m
  have halow' := halow n' m
  have hCσ : C * g ^ m * σ n' ≤ (C * g ^ m * K) * a n' := by
    calc C * g ^ m * σ n' ≤ C * g ^ m * (K * a n') :=
          mul_le_mul_of_nonneg_left hσK (mul_nonneg hC (pow_nonneg hg0 m))
      _ = (C * g ^ m * K) * a n' := by ring
  generalize θ n' ^ m = t at hε2 ht2 ht1 hlow' halow'
  generalize C * g ^ m * K = D at hD0 hD hCσ
  generalize C * g ^ m * σ n' = E at hup' hlow' hCσ
  have hvi := hv0 i
  have hviV := hvV i
  have hyi := hy0 (n' + m) i
  have ht0 : 0 < t := by linarith
  rw [dist_comm, Real.dist_eq, abs_sub_lt_iff]
  constructor
  · -- from above
    have h1 : t * y (n' + m) i ≤ (v i + D) * a (n' + m) := by
      have h2 : y (n' + m) i ≤ (v i + D) * a n' := by nlinarith
      calc t * y (n' + m) i ≤ t * ((v i + D) * a n') := mul_le_mul_of_nonneg_left h2 ht0.le
        _ = (v i + D) * (t * a n') := by ring
        _ ≤ (v i + D) * a (n' + m) := mul_le_mul_of_nonneg_left halow' (by linarith)
    have h3 : v i + D ≤ t * (2 * V * (1 - t) + 2 * D + v i) := by
      nlinarith [mul_nonneg hvi (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hviV)
        (sub_nonneg.2 ht1)]
    have h4 : y (n' + m) i ≤ (2 * V * (1 - t) + 2 * D + v i) * a (n' + m) := by
      have h5 : t * y (n' + m) i ≤ t * ((2 * V * (1 - t) + 2 * D + v i) * a (n' + m)) := by
        calc t * y (n' + m) i ≤ (v i + D) * a (n' + m) := h1
          _ ≤ t * (2 * V * (1 - t) + 2 * D + v i) * a (n' + m) :=
              mul_le_mul_of_nonneg_right h3 hann.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h5 ht0
    have h6 : y (n' + m) i / a (n' + m) - v i ≤ 2 * V * (1 - t) + 2 * D := by
      rw [sub_le_iff_le_add, div_le_iff₀ hann]; linarith
    linarith
  · -- from below
    have hq : t * v i - D ≤ y (n' + m) i / a (n' + m) := by
      rw [le_div_iff₀ hann]
      rcases le_total 0 (t * v i - D) with h | h
      · have h7 : (t * v i - D) * a n' ≤ y (n' + m) i := by nlinarith
        exact (mul_le_mul_of_nonneg_left haup' h).trans h7
      · nlinarith
    nlinarith [mul_nonneg hvi (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hviV)
        (sub_nonneg.2 ht1)]

/-! ### The survival probabilities -/

section Survival

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  {μ : ∀ R, Measure (P R)} [∀ R, IsProbabilityMeasure (μ R)]

/-- The iterates of the tree system from `0` stay at most `1`. Here every `μ R` is a probability
law. -/
theorem iterate_weightedGenFun_le_one (n : ℕ) (R : V) :
    (weightedGenFun c μ 1)^[n] 0 R ≤ 1 := by
  induction n generalizing R with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc weightedGenFun c μ 1 ((weightedGenFun c μ 1)^[n] 0) R
        ≤ weightedGenFun c μ 1 1 R := (weightedGenFun c μ 1).monotone (fun S => ih S) R
      _ = 1 := by simp [weightedGenFun_apply, Finsupp.prod]

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- The iterates of the tree system from `0` increase. Here every `μ R` is a probability law. -/
theorem monotone_iterate_weightedGenFun : Monotone fun n => (weightedGenFun c μ 1)^[n] 0 := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact fun R => bot_le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (weightedGenFun c μ 1).monotone ih

/-- **The critical process dies out**: with a bounded Perron vector of the mean kernel at
eigenvalue `1` and a finishing floor (generation `m` empty with probability at least `q > 0` from
every type), the probability that generation `n` is empty tends to `1` from every type. -/
theorem tendsto_iterate_weightedGenFun_of_radius_eq_one [Countable V] (hc : MeasurableChildren c)
    (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ : Pv.radius = 1)
    (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R) (R : V) :
    Tendsto (fun n => (weightedGenFun c μ 1)^[n] 0 R) atTop (𝓝 1) := by
  obtain ⟨m, q, hq, hqle⟩ := hfloor
  obtain ⟨a, ha0, ha⟩ := Pv.lower
  have hq1 : q ≤ 1 := (hqle R).trans (iterate_weightedGenFun_le_one m R)
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  have hfl : ∀ S, q.toReal ≤ (markArrayLaw μ).real (Extinct c S) := fun S => by
    have hsub : {ω : Sample P | generation c m S ω = ∅} ⊆ Extinct c S := fun ω h => ⟨m, h⟩
    calc q.toReal ≤ ((weightedGenFun c μ 1)^[m] 0 S).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
            (iterate_weightedGenFun_le_one m S)) (hqle S)
      _ = (markArrayLaw μ).real {ω : Sample P | generation c m S ω = ∅} := by
          rw [measureReal_def, measure_generation_eq_empty μ hc]
      _ ≤ _ := measureReal_mono hsub
  have hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • Pv.vec = Pv.vec := by
    rw [Pv.eq, hρ, one_smul]
  have hext := ae_mem_extinct_of_eigen_one μ hc hv Pv.vec_ne_top (a := a)
    (by exact_mod_cast ha0) ha (ENNReal.toReal_pos hq.ne' hqt) hfl R
  have h1 : markArrayLaw μ (Extinct c R) = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_extinct hc R)]
    exact ae_iff.1 hext
  have hsup : ⨆ n, (weightedGenFun c μ 1)^[n] 0 R = 1 := by
    rw [← measure_extinct_eq_iSup μ hc R, h1]
  rw [← hsup]
  exact tendsto_atTop_iSup fun i j hij => monotone_iterate_weightedGenFun hij R

end Survival

/-! ### Kolmogorov's estimate -/

section Kolmogorov

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  {μ : ∀ R, Measure (P R)} [∀ R, IsProbabilityMeasure (μ R)]

/-- **From the decrement to Kolmogorov's limit.** Let `u ≥ 0` be summable, let `a n > 0` tend to
`0`, let `y n ≥ 0` be bounded by `σ n`, with `σ n ≤ K₁ a n` eventually and `y n / a n → v`
uniformly, and let the decrements of `a` be the `u`-pairing of `D n`, where `D n` is bounded and
agrees with `½ H(y n)` up to `L₀ σ n ^ 3`, for a form `H`, homogeneous of degree two, bounded at `v`
and Lipschitz at `v` on the vectors `0 ≤ w ≤ W`, `K₁ ≤ W`. If `B = ½ Σ_i u_i H(v)_i` is positive,
then `n · y n → v / B` uniformly (the reciprocal telescope). -/
theorem tendstoUniformly_natCast_mul_of_decrement {ι : Type*} {y D : ℕ → ι → ℝ} {v u : ι → ℝ}
    {a σ : ℕ → ℝ} {H : (ι → ℝ) → ι → ℝ} {K₁ W Λ L₀ M M' : ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hus : Summable u) (ha : ∀ n, 0 < a n)
    (halim : Tendsto a atTop (𝓝 0)) (hy0 : ∀ n i, 0 ≤ y n i) (hyσ : ∀ n i, y n i ≤ σ n)
    (hσ0 : ∀ n, 0 ≤ σ n) (hK : ∀ᶠ n in atTop, σ n ≤ K₁ * a n) (hK₁ : 0 ≤ K₁) (hKW : K₁ ≤ W)
    (hunif : TendstoUniformly (fun n i => y n i / a n) v atTop)
    (hdec : ∀ n, a n - a (n + 1) = ∑' i, u i * D n i) (hDM : ∀ n i, |D n i| ≤ M)
    (hD : ∀ n i, |D n i - H (y n) i / 2| ≤ L₀ * σ n ^ 3) (hL₀ : 0 ≤ L₀)
    (hHs : ∀ (t : ℝ) (w : ι → ℝ) i, H (t • w) i = t ^ 2 * H w i)
    (hHlip : ∀ (w : ι → ℝ) (δ : ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ W) → (∀ i, |w i - v i| ≤ δ) →
      ∀ i, |H w i - H v i| ≤ Λ * δ) (hΛ : 0 ≤ Λ)
    (hHv : ∀ i, |H v i / 2| ≤ M') (hB : 0 < ∑' i, u i * H v i / 2) :
    TendstoUniformly (fun (n : ℕ) i => (n : ℝ) * y n i)
      (fun i => v i / ∑' i, u i * H v i / 2) atTop := by
  set B := ∑' i, u i * H v i / 2 with hBdef
  have hsumm : ∀ (Z : ι → ℝ) (C : ℝ), (∀ i, |Z i| ≤ C) → Summable fun i => u i * Z i :=
    fun Z C hZ => Summable.of_norm_bounded (hus.mul_right C) fun i => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu0 i)]
      exact mul_le_mul_of_nonneg_left (hZ i) (hu0 i)
  have hBsumm : Summable fun i => u i * H v i / 2 := (hsumm _ _ hHv).congr fun i => by ring
  set w : ℕ → ι → ℝ := fun n i => y n i / a n with hwdef
  have hyw : ∀ n, y n = a n • w n := fun n => by
    funext i; simp only [hwdef, Pi.smul_apply, smul_eq_mul]; field_simp [(ha n).ne']
  have hw0 : ∀ n i, 0 ≤ w n i := fun n i => div_nonneg (hy0 n i) (ha n).le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hK
  have hwW : ∀ n, N₁ ≤ n → ∀ i, w n i ≤ W := fun n hn i => by
    rw [hwdef, div_le_iff₀ (ha n)]
    exact ((hyσ n i).trans (hN₁ n hn)).trans (mul_le_mul_of_nonneg_right hKW (ha n).le)
  have hW0 : 0 ≤ W := hK₁.trans hKW
  -- the decrement over the square
  have hg : Tendsto (fun n => (a n - a (n + 1)) / a n ^ 2) atTop (𝓝 B) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set U := ∑' i, u i
    have hU0 : 0 ≤ U := tsum_nonneg hu0
    set L : ℝ := Λ / 2 + L₀ * K₁ ^ 3 + 1
    have hL0 : 0 < L := by positivity
    set η : ℝ := ε / (2 * (U + 1) * L) with hηdef
    have hη : 0 < η := by positivity
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hunif) η hη)
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 (halim.eventually (gt_mem_nhds hη))
    refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_of_max_le_left hn
    have hn2 : N₂ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
    have hn3 : N₃ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
    have han := ha n
    have han2 : 0 < a n ^ 2 := pow_pos han 2
    have hηa : a n < η := hN₃ n hn3
    have hδ : ∀ i, |w n i - v i| ≤ η := fun i => by
      rw [abs_sub_comm, ← Real.dist_eq]; exact (hN₂ n hn2 i).le
    have hpt : ∀ i, |D n i / a n ^ 2 - H v i / 2| ≤ L * η := fun i => by
      have hhy : H (y n) i = a n ^ 2 * H (w n) i := by rw [hyw n, hHs]
      have hlip := hHlip (w n) η (hw0 n) (hwW n hn1) hδ i
      have hcube : L₀ * σ n ^ 3 ≤ L₀ * K₁ ^ 3 * η * a n ^ 2 := by
        have h1 : σ n ^ 3 ≤ (K₁ * a n) ^ 3 := pow_le_pow_left₀ (hσ0 n) (hN₁ n hn1) 3
        have h2 : (K₁ * a n) ^ 3 ≤ K₁ ^ 3 * η * a n ^ 2 := by
          rw [mul_pow]
          have h3 : a n ^ 3 = a n * a n ^ 2 := by ring
          rw [h3, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hηa.le han2.le)
            (pow_nonneg hK₁ 3)
        calc L₀ * σ n ^ 3 ≤ L₀ * (K₁ ^ 3 * η * a n ^ 2) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) hL₀
          _ = _ := by ring
      have hsplit : D n i / a n ^ 2 - H v i / 2 =
          (H (w n) i - H v i) / 2 + (D n i - H (y n) i / 2) / a n ^ 2 := by
        rw [hhy]; field_simp; ring
      rw [hsplit]
      have h1 : |(H (w n) i - H v i) / 2| ≤ Λ / 2 * η := by
        rw [abs_div, abs_two]; linarith
      have h2 : |(D n i - H (y n) i / 2) / a n ^ 2| ≤ L₀ * K₁ ^ 3 * η := by
        rw [abs_div, abs_of_pos han2, div_le_iff₀ han2]
        exact (hD n i).trans hcube
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ Λ / 2 * η + L₀ * K₁ ^ 3 * η := add_le_add h1 h2
        _ ≤ L * η := by
            have : L * η = (Λ / 2 + L₀ * K₁ ^ 3) * η + η := by ring
            nlinarith
    have hdiff : (a n - a (n + 1)) / a n ^ 2 - B =
        ∑' i, u i * (D n i / a n ^ 2 - H v i / 2) := by
      have e1 : (∑' i, u i * D n i) / a n ^ 2 = ∑' i, u i * D n i / a n ^ 2 :=
        tsum_div_const.symm
      have h1 : Summable fun i => u i * D n i / a n ^ 2 := (hsumm _ M (hDM n)).div_const _
      rw [hdec, e1, ← Summable.tsum_sub h1 hBsumm]
      exact tsum_congr fun i => by ring
    have hsF : Summable fun i => u i * (D n i / a n ^ 2 - H v i / 2) := hsumm _ _ hpt
    rw [Real.dist_eq, hdiff]
    calc |∑' i, u i * (D n i / a n ^ 2 - H v i / 2)|
        ≤ ∑' i, |u i * (D n i / a n ^ 2 - H v i / 2)| := by
          have h := norm_tsum_le_tsum_norm hsF.norm
          simp only [Real.norm_eq_abs] at h
          exact h
      _ ≤ ∑' i, u i * (L * η) := hsF.abs.tsum_le_tsum (fun i => by
            rw [abs_mul, abs_of_nonneg (hu0 i)]
            exact mul_le_mul_of_nonneg_left (hpt i) (hu0 i)) (hus.mul_right _)
      _ = U * (L * η) := tsum_mul_right
      _ < ε := by
          have h1 : U * (L * η) = U / (U + 1) * (ε / 2) := by
            rw [hηdef]; field_simp
          have h2 : U / (U + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
          rw [h1]; nlinarith
  -- the reciprocal telescope
  have hna := Real.tendsto_natCast_mul_of_tendsto_sub_div_sq ha halim hB.ne' hg
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set η₁ : ℝ := ε * B / 4 with hη₁
  set η₂ : ℝ := ε / (4 * (W + 1)) with hη₂
  have hη₁0 : 0 < η₁ := by positivity
  have hη₂0 : 0 < η₂ := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hunif) η₁ hη₁0)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hna) η₂ hη₂0)
  refine eventually_atTop.2 ⟨max N₁ (max N₂ N₃), fun n hn i => ?_⟩
  have hn1 : N₁ ≤ n := le_of_max_le_left hn
  have hn2 : N₂ ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn3 : N₃ ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have h2 := hN₂ n hn2 i
  have h3 := hN₃ n hn3
  rw [Real.dist_eq] at h2 h3
  have hyi : (n : ℝ) * y n i = ((n : ℝ) * a n) * w n i := by
    rw [hyw n]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [Real.dist_eq, hyi]
  have hsplit : v i / B - (n : ℝ) * a n * w n i =
      B⁻¹ * (v i - w n i) + (B⁻¹ - (n : ℝ) * a n) * w n i := by ring
  rw [hsplit]
  have hwle := hwW n hn1 i
  have hw0' := hw0 n i
  calc |B⁻¹ * (v i - w n i) + (B⁻¹ - (n : ℝ) * a n) * w n i|
      ≤ B⁻¹ * |v i - w n i| + |B⁻¹ - (n : ℝ) * a n| * W := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (inv_pos.2 hB)]
        · rw [abs_mul, abs_of_nonneg hw0']
          exact mul_le_mul_of_nonneg_left hwle (abs_nonneg _)
    _ ≤ B⁻¹ * η₁ + η₂ * W := by
        gcongr
        rw [abs_sub_comm]; exact h3.le
    _ < ε := by
        have e1 : B⁻¹ * η₁ = ε / 4 := by rw [hη₁]; field_simp
        have e2 : η₂ * W ≤ ε / 4 := by
          rw [hη₂, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

/-- A nonnegative summable family `f` has a positive sum if a sequence `a` with `a 0 ≠ 0` that
tends to `0` has decrements `a n - a (n + 1) = Σ_i E n i` with `E n i = 0` wherever
`f i = 0`. -/
private theorem tsum_pos_of_sub_succ_eq_tsum {ι : Type*} {f : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hf : Summable f) {a : ℕ → ℝ} (ha0 : a 0 ≠ 0) (ha : Tendsto a atTop (𝓝 0))
    {E : ℕ → ι → ℝ} (hdec : ∀ n, a n - a (n + 1) = ∑' i, E n i)
    (hE : ∀ n i, f i = 0 → E n i = 0) : 0 < ∑' i, f i := by
  refine lt_of_le_of_ne (tsum_nonneg hf0) fun h0 => ?_
  have hf' : f = 0 := by
    have h := hf.hasSum
    rw [← h0] at h
    exact (hasSum_zero_iff_of_nonneg hf0).1 h
  have hconst : ∀ n, a n = a 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := hdec n
      have hEn : ∀ i, E n i = 0 := fun i => hE n i (by rw [hf']; rfl)
      simp only [hEn, tsum_zero, sub_eq_zero] at h
      rw [← h, ih]
  have hlim0 : Tendsto a atTop (𝓝 (a 0)) := tendsto_const_nhds.congr fun n => (hconst n).symm
  exact ha0 (tendsto_nhds_unique hlim0 ha)

/-- **The two gap bounds along a sequence with one-step bounds**. Let `K` have a bounded Perron
vector `v` at eigenvalue `1`, a Doeblin condition and `uK = u`, `⟨u, v⟩ = 1`. Let
`0 ≤ y n ≤ σ n`, `y (n + 1) ≤ K (y n)` and
`θ n (K (y n)) ≤ y (n + 1)`, `θ` nondecreasing with values in `[0, 1]`. Then there are `C ≥ 0`
and `g ∈ [0, 1)` with `y (n + m) ≤ v ⟨u, y n⟩ + C g ^ m σ n` and
`θ n ^ m v ⟨u, y n⟩ ≤ y (n + m) + C g ^ m σ n`. -/
private theorem exists_gap_bounds_of_mul_smul_le_succ {ι : Type*} {K : NonnegKernel ι}
    (Pv : K.BoundedPerronVector) (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF ι}
    (hD : K.IsDoeblin n₀ c₀ 𝔡) {u : ι → ℝ≥0∞} (hu : NonnegKernel.transpose K • u = u)
    (huv : ∑' R, u R * Pv.vec R = 1) {y : ℕ → ι → ℝ} (hy0 : ∀ n R, 0 ≤ y n R) {σ θ : ℕ → ℝ}
    (hyσ : ∀ n R, y n R ≤ σ n)
    (hθ0 : ∀ n, 0 ≤ θ n) (hθ1 : ∀ n, θ n ≤ 1) (hθ : Monotone θ)
    (hUe : ∀ n, (fun R => ENNReal.ofReal (y (n + 1) R)) ≤
      K • fun R => ENNReal.ofReal (y n R))
    (hLe : ∀ n R, ENNReal.ofReal (θ n) * (K • fun S => ENNReal.ofReal (y n S)) R ≤
      ENNReal.ofReal (y (n + 1) R)) :
    ∃ C g : ℝ, 0 ≤ C ∧ 0 ≤ g ∧ g < 1 ∧
      (∀ n m R, y (n + m) R ≤ (Pv.vec R).toReal *
        (∑' S, u S * ENNReal.ofReal (y n S)).toReal + C * g ^ m * σ n) ∧
      ∀ n m R, θ n ^ m * ((Pv.vec R).toReal * (∑' S, u S * ENNReal.ofReal (y n S)).toReal) ≤
        y (n + m) R + C * g ^ m * σ n := by
  have hρ' : Pv.radius ≠ ⊤ := by rw [hρ]; exact ENNReal.one_ne_top
  have hu' : NonnegKernel.transpose K • u = Pv.radius • u := by rw [hρ, one_smul]; exact hu
  set Y : ℕ → ι → ℝ≥0∞ := fun n R => ENNReal.ofReal (y n R) with hYdef
  have hYt : ∀ n R, Y n R ≠ ⊤ := fun n R => ENNReal.ofReal_ne_top
  set A : ℕ → ℝ≥0∞ := fun n => ∑' R, u R * Y n R with hAdef
  have hAt : ∀ n, A n ≠ ⊤ := fun n => by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (Pv.tsum_ne_top_of_transpose_smul_eq hρ' hD hu' huv) (ENNReal.ofReal_ne_top (r := σ n))) ?_
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun R =>
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hyσ n R))
  have hUit : ∀ n m, Y (n + m) ≤ K ^ m • Y n := NonnegKernel.le_pow_smul_of_succ_le_smul hUe
  have hLit : ∀ n m R, ENNReal.ofReal (θ n) ^ m * (K ^ m • Y n) R ≤ Y (n + m) R :=
    NonnegKernel.pow_mul_pow_smul_le_of_mul_smul_le_succ
      (fun _ _ h => ENNReal.ofReal_le_ofReal (hθ h)) hLe
  -- the gap
  obtain ⟨C, g, hC, hg, hgap⟩ := Pv.exists_pow_smul_le_add hρ' hD
  have hgt : g ≠ ⊤ := (hg.trans ENNReal.one_lt_top).ne
  set Cr := C.toReal
  set gr := g.toReal
  have hgr1 : gr < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hgt ENNReal.one_ne_top).2 hg
  set vr : ι → ℝ := fun R => (Pv.vec R).toReal with hvrdef
  set a : ℕ → ℝ := fun n => (A n).toReal with hadef
  have hG : ∀ n m R, Y (n + m) R ≤ Pv.vec R * A n + C * g ^ m * ENNReal.ofReal (σ n) ∧
      Pv.vec R * A n ≤ (K ^ m • Y n) R + C * g ^ m * ENNReal.ofReal (σ n) := fun n m R => by
    obtain ⟨h1, h2⟩ := hgap u hu' huv (Y n) (ENNReal.ofReal (σ n))
      (fun S => ENNReal.ofReal_le_ofReal (hyσ n S)) m R
    simp only [hρ, one_pow, one_mul] at h1 h2
    exact ⟨(hUit n m R).trans h1, h2⟩
  have hrhs : ∀ n m R, Pv.vec R * A n + C * g ^ m * ENNReal.ofReal (σ n) ≠ ⊤ := fun n m R =>
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (Pv.vec_ne_top R) (hAt n),
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hgt)) ENNReal.ofReal_ne_top⟩
  have htr : ∀ n m R, (Pv.vec R * A n + C * g ^ m * ENNReal.ofReal (σ n)).toReal =
      vr R * a n + Cr * gr ^ m * σ n := fun n m R => by
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (Pv.vec_ne_top R) (hAt n))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hgt)) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ((hy0 n R).trans (hyσ n R))]
  refine ⟨Cr, gr, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, hgr1, ?_, ?_⟩
  · intro n m R
    have h := ENNReal.toReal_mono (hrhs n m R) (hG n m R).1
    rwa [htr, ENNReal.toReal_ofReal (hy0 _ R)] at h
  · intro n m R
    have hθle : ENNReal.ofReal (θ n) ^ m ≤ 1 := pow_le_one₀ bot_le (ENNReal.ofReal_le_one.2 (hθ1 n))
    have h : ENNReal.ofReal (θ n) ^ m * (Pv.vec R * A n) ≤
        Y (n + m) R + C * g ^ m * ENNReal.ofReal (σ n) := by
      calc ENNReal.ofReal (θ n) ^ m * (Pv.vec R * A n)
          ≤ ENNReal.ofReal (θ n) ^ m * ((K ^ m • Y n) R + C * g ^ m * ENNReal.ofReal (σ n)) :=
            mul_le_mul' le_rfl (hG n m R).2
        _ = ENNReal.ofReal (θ n) ^ m * (K ^ m • Y n) R +
              ENNReal.ofReal (θ n) ^ m * (C * g ^ m * ENNReal.ofReal (σ n)) := mul_add _ _ _
        _ ≤ Y (n + m) R + 1 * (C * g ^ m * ENNReal.ofReal (σ n)) := by
            gcongr
            exact hLit n m R
        _ = _ := by rw [one_mul]
    have hr : Y (n + m) R + C * g ^ m * ENNReal.ofReal (σ n) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hYt _ R,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hgt)) ENNReal.ofReal_ne_top⟩
    have h' := ENNReal.toReal_mono hr h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hθ0 n),
      ENNReal.toReal_mul, ENNReal.toReal_add (hYt _ R) (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC
      (ENNReal.pow_ne_top hgt)) ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal (hy0 _ R),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ((hy0 n R).trans (hyσ n R))] at h'

/-- **Kolmogorov's estimate with the mean kernel named `K`.** Let there be at least one type, let
the offspring vectors have degree at most `bd`, let the mean kernel of the process equal `K`, let
`K` have a bounded Perron vector `v` at eigenvalue `1` and satisfy a Doeblin condition, let there be
a finishing floor (generation `m` empty with probability at least `q > 0` from every type), and let
`u` be a left fixed vector of `K` with `⟨u, v⟩ = 1`. Then the constant `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`
is positive and `n (1 − T^n(0)(R)) → v_R / B` uniformly in `R`, `T` the tree system. Here every
`μ R` is a probability law. -/
theorem tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_eq [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd) {K : NonnegKernel V}
    (hK : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) = K) (Pv : K.BoundedPerronVector)
    (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF V} (hD : K.IsDoeblin n₀ c₀ 𝔡)
    (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R)
    {u : V → ℝ≥0∞} (hu : NonnegKernel.transpose K • u = u) (huv : ∑' R, u R * Pv.vec R = 1)
    [Nonempty V] :
    0 < ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2 ∧
    TendstoUniformly (fun (n : ℕ) R => (n : ℝ) * (1 - ((weightedGenFun c μ 1)^[n] 0 R).toReal))
      (fun R => (Pv.vec R).toReal /
        (∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2)) atTop := by
  classical
  obtain ⟨R₀⟩ := ‹Nonempty V›
  have hρ' : Pv.radius ≠ ⊤ := by rw [hρ]; exact ENNReal.one_ne_top
  have hu' : NonnegKernel.transpose K • u = Pv.radius • u := by rw [hρ, one_smul]; exact hu
  -- the left vector
  have husum : ∑' R, u R ≠ ⊤ := Pv.tsum_ne_top_of_transpose_smul_eq hρ' hD hu' huv
  have hut : ∀ R, u R ≠ ⊤ := fun R => ENNReal.ne_top_of_tsum_ne_top husum R
  set ur : V → ℝ := fun R => (u R).toReal with hurdef
  have hur0 : ∀ R, 0 ≤ ur R := fun R => ENNReal.toReal_nonneg
  have hursum : Summable ur := ENNReal.summable_toReal husum
  -- the right vector
  obtain ⟨vlow, vup, hvlow0, hvrlow, hvrup⟩ := Pv.exists_le_toReal_vec_and_toReal_vec_le
  set vr : V → ℝ := fun R => (Pv.vec R).toReal with hvrdef
  have hvr0 : ∀ R, 0 ≤ vr R := fun R => ENNReal.toReal_nonneg
  -- the iterates
  set X : ℕ → V → ℝ≥0∞ := fun n => (weightedGenFun c μ 1)^[n] 0 with hXdef
  have hX1 : ∀ n R, X n R ≤ 1 := iterate_weightedGenFun_le_one
  have hXt : ∀ n R, X n R ≠ ⊤ := fun n R => ne_top_of_le_ne_top ENNReal.one_ne_top (hX1 n R)
  set y : ℕ → V → ℝ := fun n R => 1 - (X n R).toReal with hydef
  have hy0 : ∀ n R, 0 ≤ y n R := fun n R => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (hX1 n R)
    simp only [hydef, ENNReal.toReal_one] at this ⊢; linarith
  have hy1 : ∀ n R, y n R ≤ 1 := fun n R => by
    simp only [hydef]; linarith [ENNReal.toReal_nonneg (a := X n R)]
  have hyanti : ∀ n m R, y (n + m) R ≤ y n R := fun n m R => by
    have := ENNReal.toReal_mono (hXt (n + m) R)
      (monotone_iterate_weightedGenFun (c := c) (μ := μ) (Nat.le_add_right n m) R)
    simp only [hydef]; linarith
  have hXeq : ∀ n S, ENNReal.ofReal (1 - y n S) = X n S := fun n S => by
    simp only [hydef, sub_sub_cancel, ENNReal.ofReal_toReal (hXt n S)]
  have hrec : ∀ n R,
      y (n + 1) R = 1 - ∫ x, (c R x).prod (fun S k => (1 - y n S) ^ k) ∂μ R := by
    intro n R
    rw [integral_prod_pow_eq_toReal_weightedGenFun hc (fun S => by linarith [hy1 n S])
      (fun S => by linarith [hy0 n S]) R]
    simp only [hXeq]
    simp only [hydef, hXdef, Function.iterate_succ_apply']
  have hy00 : ∀ R, y 0 R = 1 := fun R => by simp [hydef, hXdef]
  -- the sup norm
  have hbdd : ∀ n, BddAbove (Set.range (y n)) := fun n => ⟨1, by
    rintro _ ⟨R, rfl⟩; exact hy1 n R⟩
  set σ : ℕ → ℝ := fun n => ⨆ R, y n R with hσdef
  have hyσ : ∀ n R, y n R ≤ σ n := fun n R => le_ciSup (hbdd n) R
  have hσ0 : ∀ n, 0 ≤ σ n := fun n => (hy0 n R₀).trans (hyσ n R₀)
  have hσ1 : ∀ n, σ n ≤ 1 := fun n => ciSup_le (hy1 n)
  have hσanti : ∀ n m, σ (n + m) ≤ σ n := fun n m =>
    ciSup_le fun R => (hyanti n m R).trans (hyσ n R)
  -- one step
  set mm : ℕ → V → ℝ := fun n R => NonnegKernel.realAction K (y n) R with hmmdef
  have hmm : ∀ n R, mm n R = ∫ x, (c R x).sum (fun S k => (k : ℝ) * y n S) ∂μ R :=
    fun n R => by
      simp only [hmmdef, ← hK]; exact realAction_meanKernel_eq_integral hc hbd (hy0 n) (hy1 n) R
  have hmm0 : ∀ n R, 0 ≤ mm n R := fun n R => by
    rw [hmm]; exact integral_nonneg fun x => Finsupp.sum_mul_nonneg _ (hy0 n)
  have hU : ∀ n R, y (n + 1) R ≤ mm n R := fun n R => by
    rw [hrec]; simp only [hmmdef, ← hK]
    exact one_sub_integral_prod_le_realAction hc hbd (hy0 n) (hy1 n) R
  have hL : ∀ n R, (1 - bd * σ n / 2) * mm n R ≤ y (n + 1) R := fun n R => by
    rw [hrec]; simp only [hmmdef, ← hK]
    exact mul_realAction_le_one_sub_integral_prod hc hbd (hy0 n) (hy1 n) (hyσ n) R
  have hDg : ∀ n R, mm n R ≤ bd * y (n + 1) R := fun n R => by
    rw [hrec]; simp only [hmmdef, ← hK]
    exact realAction_le_mul_one_sub_integral_prod hc hbd (hy0 n) (hy1 n) R
  have hE : ∀ n R, |y (n + 1) R - mm n R + hessianOne c μ (y n) R / 2| ≤ (bd * σ n) ^ 3 :=
    fun n R => by
      have h := abs_one_sub_integral_prod_sub_le (μ := μ) hc hbd (hy0 n) (hy1 n) (hyσ n) R
      rw [← hrec, hK] at h; exact h
  -- the same in `[0, ∞]`
  set Y : ℕ → V → ℝ≥0∞ := fun n R => ENNReal.ofReal (y n R) with hYdef
  have hKY : ∀ n R, (K • Y n) R = ENNReal.ofReal (mm n R) := fun n R => by
    rw [hmm, ← meanKernel_smul_ofReal_apply hc hbd (hy0 n) (hy1 n) R, hK]
  set θ : ℕ → ℝ := fun n => max (1 - bd * σ n / 2) 0 with hθdef
  have hθ0 : ∀ n, 0 ≤ θ n := fun n => le_max_right _ _
  have hθ1 : ∀ n, θ n ≤ 1 := fun n =>
    max_le (by nlinarith [hσ0 n, (Nat.cast_nonneg bd : (0 : ℝ) ≤ bd)]) zero_le_one
  have hθmono : Monotone θ := monotone_nat_of_le_succ fun n => by
    have := hσanti n 1
    exact max_le_max (by nlinarith [(Nat.cast_nonneg bd : (0 : ℝ) ≤ bd)]) le_rfl
  have hθy : ∀ n R, θ n * mm n R ≤ y (n + 1) R := fun n R => by
    rcases le_total (1 - bd * σ n / 2) 0 with h | h
    · simp only [hθdef]; rw [max_eq_right h, zero_mul]; exact hy0 _ R
    · simp only [hθdef]; rw [max_eq_left h]; exact hL n R
  have hUe : ∀ n, Y (n + 1) ≤ K • Y n := fun n R => by
    rw [hKY]; exact ENNReal.ofReal_le_ofReal (hU n R)
  have hLe : ∀ n R, ENNReal.ofReal (θ n) * (K • Y n) R ≤ Y (n + 1) R := fun n R => by
    rw [hKY, ← ENNReal.ofReal_mul (hθ0 n)]; exact ENNReal.ofReal_le_ofReal (hθy n R)
  have hDe : ∀ n R, (K • Y n) R ≤ bd * Y (n + 1) R := fun n R => by
    rw [hKY]
    calc ENNReal.ofReal (mm n R) ≤ ENNReal.ofReal (bd * y (n + 1) R) :=
          ENNReal.ofReal_le_ofReal (hDg n R)
      _ = bd * Y (n + 1) R := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  -- the pairing with `u`
  have hpair : ∀ m (x : V → ℝ≥0∞), ∑' R, u R * (K ^ m • x) R = ∑' R, u R * x R := fun m x => by
    rw [NonnegKernel.tsum_mul_pow_smul_eq_of_transpose_smul_eq hu' m x, hρ, one_pow, one_mul]
  have hY1 : ∀ n R, Y n R ≤ 1 := fun n R => ENNReal.ofReal_le_one.2 (hy1 n R)
  have hYt : ∀ n R, Y n R ≠ ⊤ := fun n R => ENNReal.ofReal_ne_top
  set A : ℕ → ℝ≥0∞ := fun n => ∑' R, u R * Y n R with hAdef
  have hAt : ∀ n, A n ≠ ⊤ := fun n => ne_top_of_le_ne_top husum
    (ENNReal.tsum_le_tsum fun R => mul_le_of_le_one_right' (hY1 n R))
  set a : ℕ → ℝ := fun n => (A n).toReal with hadef
  have ha_eq : ∀ n, a n = ∑' R, ur R * y n R := fun n => by
    simp only [hadef, hAdef]
    rw [ENNReal.tsum_toReal_eq fun R => ENNReal.mul_ne_top (hut R) (hYt n R)]
    exact tsum_congr fun R => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hy0 n R)]
  have hAup : ∀ n m, A (n + m) ≤ A n := fun n m => by
    calc A (n + m) ≤ ∑' R, u R * (K ^ m • Y n) R :=
          ENNReal.tsum_le_tsum fun R =>
            mul_le_mul' le_rfl (NonnegKernel.le_pow_smul_of_succ_le_smul hUe n m R)
      _ = A n := hpair m (Y n)
  have hAlow : ∀ n m, ENNReal.ofReal (θ n) ^ m * A n ≤ A (n + m) := fun n m => by
    calc ENNReal.ofReal (θ n) ^ m * A n
        = ∑' R, u R * (ENNReal.ofReal (θ n) ^ m * (K ^ m • Y n) R) := by
          change ENNReal.ofReal (θ n) ^ m * ∑' R, u R * Y n R = _
          rw [← hpair m (Y n), ← ENNReal.tsum_mul_left]
          exact tsum_congr fun R => by ring
      _ ≤ A (n + m) := ENNReal.tsum_le_tsum fun R => mul_le_mul' le_rfl
          (NonnegKernel.pow_mul_pow_smul_le_of_mul_smul_le_succ
            (fun _ _ h => ENNReal.ofReal_le_ofReal (hθmono h)) hLe n m R)
  have hupos : 0 < ∑' R, u R := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨b, hb⟩ := Pv.upper
    have : ∑' R, u R * Pv.vec R ≤ ∑' R, u R * b :=
      ENNReal.tsum_le_tsum fun R => mul_le_mul' le_rfl (hb R)
    rw [ENNReal.tsum_mul_right, h0, zero_mul, huv] at this
    exact absurd this (by norm_num)
  have hApos : ∀ n, A n ≠ 0 := fun n hA0 => by
    have h1 : ∑' R, u R ≤ (bd : ℝ≥0∞) ^ n * A n := by
      calc ∑' R, u R = ∑' R, u R * (K ^ n • Y 0) R := by
            rw [hpair n (Y 0)]; simp [hYdef, hy00]
        _ ≤ ∑' R, u R * ((bd : ℝ≥0∞) ^ n * Y n R) :=
            ENNReal.tsum_le_tsum fun R => mul_le_mul' le_rfl
              (NonnegKernel.pow_smul_le_pow_mul_of_smul_le_succ hDe n R)
        _ = (bd : ℝ≥0∞) ^ n * A n := by
            rw [hAdef, ← ENNReal.tsum_mul_left]; exact tsum_congr fun R => by ring
    rw [hA0, mul_zero] at h1
    exact hupos.ne' (le_antisymm h1 bot_le)
  have ha : ∀ n, 0 < a n := fun n => ENNReal.toReal_pos (hApos n) (hAt n)
  have haup : ∀ n m, a (n + m) ≤ a n := fun n m => ENNReal.toReal_mono (hAt n) (hAup n m)
  have halow : ∀ n m, θ n ^ m * a n ≤ a (n + m) := fun n m => by
    have h := ENNReal.toReal_mono (hAt (n + m)) (hAlow n m)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hθ0 n)] at h
  -- the gap
  obtain ⟨Cr, gr, hCr0, hgr0, hgr1, hup, hlow⟩ := exists_gap_bounds_of_mul_smul_le_succ
    Pv hρ hD hu huv hy0 hyσ hθ0 hθ1 hθmono hUe hLe
  have hσup : ∀ n m, σ (n + m) ≤ vup * a n + Cr * gr ^ m * σ n := fun n m =>
    ciSup_le fun R => (hup n m R).trans (by gcongr; exact hvrup R)
  -- the limits
  have hXlim : ∀ R, Tendsto (fun n => X n R) atTop (𝓝 1) := by
    subst hK; exact fun R => tendsto_iterate_weightedGenFun_of_radius_eq_one hc Pv hρ hfloor R
  have hylim : ∀ R, Tendsto (fun n => y n R) atTop (𝓝 0) := fun R => by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (hXlim R))
    simpa [hydef] using h
  have halim : Tendsto a atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := fun n R => ur R * y n R)
      (g := fun _ => 0) (bound := ur) hursum
      (fun R => by simpa using (hylim R).const_mul (ur R))
      (Eventually.of_forall fun n R => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hur0 R) (hy0 n R))]
        exact mul_le_of_le_one_right (hur0 R) (hy1 n R))
    simp only [tsum_zero] at h
    exact h.congr fun n => (ha_eq n).symm
  have hσlim : Tendsto σ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hgr0 hgr1).const_mul Cr).eventually
      (gt_mem_nhds (show Cr * 0 < ε / 2 by simp; linarith))).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((halim.const_mul (vup : ℝ)).eventually
      (gt_mem_nhds (show (vup : ℝ) * 0 < ε / 2 by simp; linarith)))
    refine ⟨N + m, fun n hn => ?_⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + m := ⟨n - m, by omega⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hσ0 _)]
    have h1 := hσup n' m
    have h2 := hN n' (by omega)
    have h3 : Cr * gr ^ m * σ n' ≤ Cr * gr ^ m :=
      mul_le_of_le_one_right (mul_nonneg hCr0 (pow_nonneg hgr0 m)) (hσ1 n')
    linarith
  have hθlim : Tendsto θ atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hσlim.const_mul (bd : ℝ)).div_const 2)).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [hθdef] using h
  -- the direction
  obtain ⟨⟨K₁, hK₁0, hK₁⟩, hunif⟩ := tendstoUniformly_div_of_gap hy0 hσ0 ha hvr0 hvrup
    (NNReal.coe_nonneg vup) hCr0 hgr0 hgr1 hθ0 hθ1 hθlim hup hlow hσup haup halow
  set W : ℝ := max K₁ vup with hWdef
  have hvW : ∀ R, vr R ≤ W := fun R => (hvrup R).trans (le_max_right _ _)
  -- summability of bounded multiples of `u`
  have hsumm : ∀ (Z : V → ℝ) (M : ℝ), (∀ R, |Z R| ≤ M) → Summable fun R => ur R * Z R :=
    fun Z M hZ => Summable.of_norm_bounded (hursum.mul_right M) fun R => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hur0 R)]
      exact mul_le_mul_of_nonneg_left (hZ R) (hur0 R)
  -- the decrement
  have hmmle : ∀ n R, mm n R ≤ bd := fun n R =>
    (hDg n R).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (hy1 _ R))
  have hpairR : ∀ n, ∑' R, ur R * mm n R = a n := fun n => by
    have h := congrArg ENNReal.toReal (hpair 1 (Y n))
    rw [pow_one] at h
    rw [ENNReal.tsum_toReal_eq fun R => ENNReal.mul_ne_top (hut R) (by rw [hKY]; simp)] at h
    simp only [hKY, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hmm0 _ _)] at h
    exact h
  set Dd : ℕ → V → ℝ := fun n R => mm n R - y (n + 1) R with hDddef
  have hDdle : ∀ n R, |Dd n R| ≤ bd := fun n R => by
    rw [abs_of_nonneg (sub_nonneg.2 (hU n R))]; linarith [hmmle n R, hy0 (n + 1) R]
  have hdec : ∀ n, a n - a (n + 1) = ∑' R, ur R * Dd n R := fun n => by
    rw [← hpairR n, ha_eq (n + 1), ← Summable.tsum_sub (hsumm _ bd fun R => by
      rw [abs_of_nonneg (hmm0 n R)]; exact hmmle n R) (hsumm _ 1 fun R => by
      rw [abs_of_nonneg (hy0 _ R)]; exact hy1 _ R)]
    exact tsum_congr fun R => by rw [hDddef]; ring
  have hDE : ∀ n R, |Dd n R - hessianOne c μ (y n) R / 2| ≤ (bd : ℝ) ^ 3 * σ n ^ 3 :=
    fun n R => by
      have h := hE n R
      rw [mul_pow] at h
      rw [← abs_neg]; convert h using 2; rw [hDddef]; ring
  -- the curvature constant
  have hhv0 : ∀ R, 0 ≤ hessianOne c μ vr R := fun R => hessianOne_nonneg (μ := μ) hvr0 R
  have hhvle : ∀ R, |hessianOne c μ vr R / 2| ≤ (bd * vup) ^ 2 / 2 := fun R => by
    rw [abs_of_nonneg (div_nonneg (hhv0 R) zero_le_two)]
    have := hessianOne_le (μ := μ) hc hbd hvr0 hvrup R
    linarith
  have hBsumm : Summable fun S => ur S * hessianOne c μ vr S / 2 :=
    (hsumm _ _ hhvle).congr fun S => by ring
  have hBpos : 0 < ∑' S, ur S * hessianOne c μ vr S / 2 := by
    refine tsum_pos_of_sub_succ_eq_tsum (fun S => by
      have := mul_nonneg (hur0 S) (hhv0 S); positivity) hBsumm (ha 0).ne' halim
      (E := fun n R => ur R * Dd n R) hdec fun n R h0 => ?_
    by_cases hur : ur R = 0
    · rw [hur, zero_mul]
    have hR : hessianOne c μ vr R = 0 := by
      rcases mul_eq_zero.1 (div_eq_zero_iff.1 h0 |>.resolve_right two_ne_zero) with h' | h'
      · exact absurd h' hur
      · exact h'
    have hvpos : ∀ S, 0 < vr S := fun S => lt_of_lt_of_le (by exact_mod_cast hvlow0) (hvrlow S)
    have h := one_sub_integral_prod_eq_realAction_of_hessianOne_eq_zero (μ := μ) hc hbd
      hvpos hvrup hR (hy0 n) (hy1 n)
    rw [← hrec, hK] at h
    simp only [hDddef, hmmdef, h, sub_self, mul_zero]
  refine ⟨hBpos, ?_⟩
  exact tendstoUniformly_natCast_mul_of_decrement hur0 hursum ha halim hy0 hyσ hσ0 hK₁ hK₁0
    (le_max_left _ _) hunif hdec hDdle hDE (by positivity)
    (fun t w R => hessianOne_smul μ t w R) (Λ := 2 * W * ((bd : ℝ) + 1) ^ 2)
    (fun w δ hw0 hwW hδ R => (abs_hessianOne_sub_le (μ := μ) hc hbd hw0 hwW hvr0 hvW hδ R).trans
      (le_of_eq (by ring)))
    (by have : 0 ≤ W := hK₁0.trans (le_max_left _ _); positivity) hhvle hBpos

/-- **Kolmogorov's estimate, uniform in the type, at countably many types** (Joffe and Spitzer's
scheme with a uniform gap). Let the marked branching process have countably many types, offspring
vectors of degree at most `bd`, a bounded Perron vector `v` of its mean kernel `M` at eigenvalue `1`
(bounded below by a positive constant), a Doeblin condition for `M`, and a finishing floor
(generation `m` is empty with probability at least `q > 0` from every type). Let `u` be the left
fixed vector of `M` normalised by `⟨u, v⟩ = 1`. Then the survival probabilities `1 − T^n(0)`, `T`
the tree system, satisfy `n (1 − T^n(0)(R)) → v_R / B` uniformly in `R`, with
`B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`. Here every `μ R` is a probability law. -/
theorem tendstoUniformly_mul_one_sub_iterate_weightedGenFun [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin n₀ c₀ 𝔡)
    (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R)
    {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) • u = u)
    (huv : ∑' R, u R * Pv.vec R = 1) :
    TendstoUniformly (fun (n : ℕ) R => (n : ℝ) * (1 - ((weightedGenFun c μ 1)^[n] 0 R).toReal))
      (fun R => (Pv.vec R).toReal /
        (∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2)) atTop := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Metric.tendstoUniformly_iff]
    exact fun ε _ => Eventually.of_forall fun _ R => isEmptyElim R
  exact (tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_eq hc hbd rfl Pv hρ hD hfloor hu
    huv).2

/-- **The curvature constant is positive**: with at least one type, offspring vectors of degree at
most `bd`, a bounded Perron vector `v` of the mean kernel at eigenvalue `1`, a Doeblin condition for
that kernel, a finishing floor and a left fixed vector `u` of it with `⟨u, v⟩ = 1`, the constant
`B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]` is positive (some type of positive left weight has two children with
positive probability). Here every `μ R` is a probability law. -/
theorem pos_tsum_mul_hessianOne [Countable V] [Nonempty V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin n₀ c₀ 𝔡)
    (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R)
    {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) • u = u)
    (huv : ∑' R, u R * Pv.vec R = 1) :
    0 < ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2 :=
  (tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_eq hc hbd rfl Pv hρ hD hfloor hu
    huv).1

end Kolmogorov

end MarkedGaltonWatson
