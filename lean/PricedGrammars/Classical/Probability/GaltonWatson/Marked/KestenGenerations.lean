/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.GenFun
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Finsupp.Encodable
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ClassCounts
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovUniform
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Multiplicative
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ZeroOne
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.KestenTreeSizes

/-!
# Kesten's tree at the level of generations, countably many types

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types,
this module proves, for every family of laws, the branching identity at a fixed depth, the joint
law of survival to generation `n` and the generation vector `Z_k` (or the mark of the root), and
the Perron weights `Σ_j ⟨j, v⟩ ℙ(Z_k = j) = v_R`. Under the hypotheses of Kolmogorov's estimate
(`MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun`) it proves Kesten's
limit: given that generation `n` is nonempty, `Z_k` converges in law to its `v`-size-biased law
and the root mark to its size-biased law.

## Main results

* `MarkedGaltonWatson.lintegral_mul_indicator_generation_eq_empty` — for `g ≥ 0` known at time
  `k`, `𝔼[g; generation k + m empty] = 𝔼[g Π_S T^m(0)(S) ^ Z_k(S)]`; every family of laws.
* `MarkedGaltonWatson.measureReal_generationVector_eq_inter_ne_empty`,
  `MarkedGaltonWatson.measureReal_cond_generationVector_eq` — `ℙ(Z_k = j, Z_n ≠ 0)` and
  `ℙ(Z_k = j | Z_n ≠ 0)` in closed form; every family of laws.
* `MarkedGaltonWatson.tsum_sum_mul_measure_generationVector_eq` — for `M v = v` in `[0, ∞]`,
  `Σ_j ⟨j, v⟩ ℙ(Z_k = j) = v_R`.
* `MarkedGaltonWatson.tendsto_cond_generationVector_eq_critical`,
  `MarkedGaltonWatson.tendsto_tsum_abs_cond_generationVector_sub_critical` — **Kesten's limit**,
  pointwise and in `ℓ¹` over the count vectors, under the hypotheses of Kolmogorov's estimate.
* `MarkedGaltonWatson.measureReal_root_mem_inter_ne_empty`,
  `MarkedGaltonWatson.tendsto_cond_root_mem_critical` — the root mark and survival, and **the
  root of Kesten's tree**: `ℙ(root mark ∈ A | Z_n ≠ 0) → ∫_A ⟨c R x, v⟩ dμ_R(x) / v_R` for every
  measurable `A`, under the same hypotheses.
* `MarkedGaltonWatson.tendsto_one_sub_prod_pow_div` — the ratio of one minus a product to a
  survival probability, from pointwise Kolmogorov limits.

## Modeling decisions

* "Generation `n` is nonempty" is the event `{generation c n R ω ≠ ∅}`; conditioning is Mathlib's
  `ProbabilityTheory.cond`, read as a real number through `Measure.real`.
* A count vector is `j : V →₀ ℕ`, `⟨j, v⟩ = Σ_S j_S v_S` is `j.sum fun S i => i * v S`; the
  total-variation statement is the `ℓ¹` distance over the countable set `V →₀ ℕ`, obtained from
  the pointwise limit since both sides are laws (Scheffé's argument).
* The root's law is stated on measurable sets of marks; for countable marks with the discrete
  σ-algebra the singletons give the size-biased law pointwise.

## Scope

* Only generation sizes and the root mark are treated: no spine and no tree-level form of
  Kesten's theorem.
* The limit theorems are proved under the hypotheses of Kolmogorov's estimate (bounded offspring
  counts, a bounded Perron vector at eigenvalue `1`, a Doeblin condition, a finishing floor); the
  identities hold for every family of laws.
* The total-variation form is stated for the generations; for the root mark only the convergence
  on every measurable set is stated.

## References

* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H. Poincaré
  Probab. Statist. 22 (1986).
* T. Kurtz, R. Lyons, R. Pemantle and Y. Peres, *A conceptual proof of the Kesten–Stigum theorem
  for multi-type branching processes*, 1997.

## Tags

multitype branching process, countably many types, Kesten's tree, size-biased law, critical
branching, conditioned on survival
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace MarkedGaltonWatson

/-- **The ratio of one minus a product to a survival probability.** If `n · y n i → w i` at every
index, then for a count vector `f`, a shift `k` and an index `i₀` with
`w i₀ ≠ 0`, `(1 − Π_i (1 − y m i) ^ f i) / y (m + k) i₀ → (Σ_i f i · w i) / w i₀`. -/
theorem tendsto_one_sub_prod_pow_div {ι : Type*} {y : ℕ → ι → ℝ} {w : ι → ℝ}
    (hw : ∀ i, Tendsto (fun n : ℕ => (n : ℝ) * y n i) atTop (𝓝 (w i))) (f : ι →₀ ℕ) (k : ℕ)
    {i₀ : ι} (hw0 : w i₀ ≠ 0) :
    Tendsto (fun m : ℕ => (1 - f.prod (fun i n => (1 - y m i) ^ n)) / y (m + k) i₀) atTop
      (𝓝 ((f.sum fun i n => (n : ℝ) * w i) / w i₀)) := by
  have hnum : Tendsto (fun m : ℕ => (m : ℝ) * (1 - f.prod (fun i n => (1 - y m i) ^ n))) atTop
      (𝓝 (f.sum fun i n => (n : ℝ) * w i)) := by
    have h := tendsto_natCast_mul_one_sub_prod_pow (ι := f.support) (y := fun n i => y n i)
      (w := fun i => w i)
      (tendsto_pi_nhds.2 fun i => by simpa only [Pi.smul_apply, smul_eq_mul] using hw i)
      (fun i => f i)
    have e1 : ∀ m, f.prod (fun i n => (1 - y m i) ^ n) =
        ∏ i : f.support, (1 - y m i) ^ f i := fun m =>
      (Finset.prod_coe_sort f.support fun i => (1 - y m i) ^ f i).symm
    have e2 : (f.sum fun i n => (n : ℝ) * w i) = ∑ i : f.support, (f i : ℝ) * w i :=
      (Finset.sum_coe_sort f.support fun i => (f i : ℝ) * w i).symm
    simp_rw [e1, e2]
    exact h
  have hden : Tendsto (fun m : ℕ => (m : ℝ) * y (m + k) i₀) atTop (𝓝 (w i₀)) := by
    have hK : Tendsto (fun m : ℕ => ((m + k : ℕ) : ℝ) * y (m + k) i₀) atTop (𝓝 (w i₀)) :=
      (tendsto_add_atTop_iff_nat k).2 (hw i₀)
    have h := hK.mul (tendsto_natCast_div_add_atTop (k : ℝ))
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hmk : (m : ℝ) + k ≠ 0 := by positivity
    push_cast
    field_simp
  refine (hnum.div hden hw0).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ hm']

section Kesten

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  {μ : ∀ R, Measure (P R)} [∀ R, IsProbabilityMeasure (μ R)]

omit [∀ R, MeasurableSpace (P R)] in
/-- A product over generation `n` of a function of the type is the product over the generation
vector. -/
theorem prod_generation_typeAt_eq_prod_generationVector {M : Type*} [CommMonoid M] (h : V → M)
    (n : ℕ) (R : V) (ω : Sample P) :
    ∏ u ∈ generation c n R ω, h (typeAt R u) =
      (generationVector c n R ω).prod fun S i => h S ^ i := by
  classical
  rw [generationVector,
    ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
  exact Finset.prod_congr rfl fun u _ => by simp

omit [∀ R, MeasurableSpace (P R)] in
/-- Generation `k + m` is empty exactly when every subtree rooted at generation `k` has an empty
generation `m`. -/
theorem generation_add_eq_empty_iff {k m : ℕ} {R : V} {ω : Sample P} :
    generation c (k + m) R ω = ∅ ↔
      ∀ u ∈ generation c k R ω, generation c m (typeAt R u) (shift u ω) = ∅ := by
  constructor
  · intro h u hu
    refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    have : u ++ v ∈ generation c (k + m) R ω := mem_generation_add.2 ⟨u, hu, v, hv, rfl⟩
    rw [h] at this
    exact Finset.notMem_empty _ this
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨u, hu, v, hv, -⟩ := mem_generation_add.1 hw
    rw [h u hu] at hv
    exact Finset.notMem_empty _ hv

/-- **The branching identity at a fixed depth**: for `g ≥ 0` known at time `k`,
`𝔼[g; generation k + m empty] = 𝔼[g · Π_S T^m(0)(S) ^ (Z_k S)]`, `Z_k` the generation vector. Here
`T` is the tree system and every `μ R` is a probability law. -/
theorem lintegral_mul_indicator_generation_eq_empty [Countable V] (hc : MeasurableChildren c)
    (k m : ℕ) (R : V) {g : Sample P → ℝ≥0∞} (hg : Measurable[filtration k] g) :
    ∫⁻ ω, g ω * {ω | generation c (k + m) R ω = ∅}.indicator 1 ω ∂markArrayLaw μ =
      ∫⁻ ω, g ω * (generationVector c k R ω).prod
        (fun S i => (weightedGenFun c μ 1)^[m] 0 S ^ i) ∂markArrayLaw μ := by
  classical
  set f : Address V → Sample P → ℝ≥0∞ := fun u ω' =>
    {ω' : Sample P | generation c m (typeAt R u) ω' = ∅}.indicator 1 ω' with hf
  have hfm : ∀ u, Measurable (f u) := fun u =>
    measurable_one.indicator (filtration.le m _ (measurableSet_generation_eq hc m _ ∅))
  have hfi : ∀ u, ∫⁻ ω', f u ω' ∂markArrayLaw μ = (weightedGenFun c μ 1)^[m] 0 (typeAt R u) :=
    fun u => by
      rw [hf, lintegral_indicator_one (filtration.le m _ (measurableSet_generation_eq hc m _ ∅)),
        measure_generation_eq_empty μ hc]
  have e : ∀ ω, {ω | generation c (k + m) R ω = ∅}.indicator (1 : Sample P → ℝ≥0∞) ω =
      ∏ u ∈ generation c k R ω, f u (shift u ω) := by
    intro ω
    simp only [hf, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [Finset.prod_boole]
    exact if_congr generation_add_eq_empty_iff rfl rfl
  simp_rw [e]
  rw [lintegral_mul_prod_generation_shift μ hc k R hg hfm]
  simp_rw [hfi, prod_generation_typeAt_eq_prod_generationVector]

/-- Generation `n` of the tree from `R` is nonempty with probability `1 − T^n(0)(R)`. Here `T` is
the tree system and every `μ R` is a probability law. -/
theorem measureReal_generation_ne_empty [Countable V] (hc : MeasurableChildren c) (n : ℕ)
    (R : V) :
    (markArrayLaw μ).real {ω | generation c n R ω ≠ ∅} =
      1 - ((weightedGenFun c μ 1)^[n] 0 R).toReal := by
  have hE := filtration.le n _ (measurableSet_generation_eq hc n R ∅)
  rw [show {ω : Sample P | generation c n R ω ≠ ∅} = {ω | generation c n R ω = ∅}ᶜ from rfl,
    measureReal_compl hE, probReal_univ, measureReal_def, measure_generation_eq_empty μ hc]

/-- **The joint law of survival and an earlier generation**: for every family of laws,
`ℙ(Z_k = j, generation k + m nonempty) = ℙ(Z_k = j) · (1 − Π_S T^m(0)(S) ^ j_S)`. Here `T` is the
tree system and `Z_k` the vector of generation `k`. -/
theorem measureReal_generationVector_eq_inter_ne_empty [Countable V] (hc : MeasurableChildren c)
    (k m : ℕ) (R : V) (j : V →₀ ℕ) :
    (markArrayLaw μ).real ({ω | generationVector c k R ω = j} ∩
        {ω | generation c (k + m) R ω ≠ ∅}) =
      (markArrayLaw μ).real {ω | generationVector c k R ω = j} *
        (1 - j.prod fun S i => ((weightedGenFun c μ 1)^[m] 0 S).toReal ^ i) := by
  classical
  set A := {ω : Sample P | generationVector c k R ω = j} with hAdef
  set E := {ω : Sample P | generation c (k + m) R ω = ∅} with hEdef
  have hA : MeasurableSet[filtration k] A := measurableSet_generationVector_eq hc k R j
  have hA' : MeasurableSet A := filtration.le k _ hA
  have hE : MeasurableSet E := filtration.le _ _ (measurableSet_generation_eq hc (k + m) R ∅)
  have hAE : markArrayLaw μ (A ∩ E) =
      markArrayLaw μ A * j.prod fun S i => (weightedGenFun c μ 1)^[m] 0 S ^ i := by
    have h := lintegral_mul_indicator_generation_eq_empty (μ := μ) hc k m R
      (g := A.indicator 1) (measurable_const.indicator hA)
    rw [← lintegral_indicator_one (hA'.inter hE), Set.inter_indicator_one]
    simp only [Pi.mul_apply]
    rw [h, mul_comm, ← lintegral_indicator_const hA']
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply, one_mul,
        show generationVector c k R ω = j from hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
  have hd : A ∩ {ω | generation c (k + m) R ω ≠ ∅} = A \ E := rfl
  have h1 := measureReal_sdiff_add_inter (μ := markArrayLaw μ) (s := A) hE
  have hprod : (j.prod fun S i => (weightedGenFun c μ 1)^[m] 0 S ^ i).toReal =
      j.prod fun S i => ((weightedGenFun c μ 1)^[m] 0 S).toReal ^ i := by
    simp only [Finsupp.prod, ENNReal.toReal_prod, ENNReal.toReal_pow]
  rw [hd]
  rw [measureReal_def (s := A ∩ E), hAE, ENNReal.toReal_mul, ← measureReal_def, hprod] at h1
  linarith

/-- **The conditional law of an earlier generation given survival**: for every family of laws and
`k ≤ n`,
`ℙ(Z_k = j | generation n nonempty) = ℙ(Z_k = j) (1 − Π_S T^{n−k}(0)(S) ^ j_S) / (1 − T^n(0)(R))`
(both sides `0` when survival to generation `n` has probability `0`). Here `T` is the tree system
and `Z_k` the vector of generation `k`. -/
theorem measureReal_cond_generationVector_eq [Countable V] (hc : MeasurableChildren c) {k n : ℕ}
    (hkn : k ≤ n) (R : V) (j : V →₀ ℕ) :
    ((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]).real {ω | generationVector c k R ω = j} =
      (markArrayLaw μ).real {ω | generationVector c k R ω = j} *
        (1 - j.prod fun S i => ((weightedGenFun c μ 1)^[n - k] 0 S).toReal ^ i) /
          (1 - ((weightedGenFun c μ 1)^[n] 0 R).toReal) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hB : MeasurableSet {ω : Sample P | generation c (k + m) R ω ≠ ∅} :=
    (filtration.le _ _ (measurableSet_generation_eq hc (k + m) R ∅)).compl
  rw [measureReal_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, measureReal_generation_ne_empty hc, Set.inter_comm,
    measureReal_generationVector_eq_inter_ne_empty hc, Nat.add_sub_cancel_left, div_eq_inv_mul]

/-- **Kesten's limit at the level of generations, countably many types** (pointwise). Under the
hypotheses of `MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun` (bounded
offspring counts, a bounded Perron vector `v` of the mean kernel at eigenvalue `1`, a Doeblin
condition, a finishing floor, the normalised left fixed vector `u`), from a type-`R` root,
`ℙ(Z_k = j | generation n nonempty) → ⟨j, v⟩ · ℙ(Z_k = j) / v_R` for every `k` and every count
vector `j`. Here `Z_k` is the vector of generation `k` and every `μ R` is a probability law. -/
theorem tendsto_cond_generationVector_eq_critical [Countable V] (hc : MeasurableChildren c)
    {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin n₀ c₀ 𝔡)
    (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R)
    {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) • u = u)
    (huv : ∑' R, u R * Pv.vec R = 1) (R : V) (k : ℕ) (j : V →₀ ℕ) :
    Tendsto (fun n => ((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]).real
        {ω | generationVector c k R ω = j}) atTop
      (𝓝 ((j.sum fun S i => (i : ℝ) * (Pv.vec S).toReal) *
        (markArrayLaw μ).real {ω | generationVector c k R ω = j} / (Pv.vec R).toReal)) := by
  have : Nonempty V := ⟨R⟩
  set B := ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2
  have hB := pos_tsum_mul_hessianOne hc hbd Pv hρ hD hfloor hu huv
  have hK := tendstoUniformly_mul_one_sub_iterate_weightedGenFun hc hbd Pv hρ hD hfloor hu huv
  set y : ℕ → V → ℝ := fun n S => 1 - ((weightedGenFun c μ 1)^[n] 0 S).toReal with hydef
  have hX1 : ∀ n S, ((weightedGenFun c μ 1)^[n] 0 S).toReal ≤ 1 := fun n S => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (iterate_weightedGenFun_le_one n S)
  have hy0 : ∀ n S, 0 ≤ y n S := fun n S => by simp only [hydef]; linarith [hX1 n S]
  have hy1 : ∀ n S, y n S ≤ 1 := fun n S => by
    simp only [hydef]; linarith [ENNReal.toReal_nonneg (a := (weightedGenFun c μ 1)^[n] 0 S)]
  have hw : ∀ S, Tendsto (fun n : ℕ => (n : ℝ) * y n S) atTop
      (𝓝 ((Pv.vec S).toReal / B)) := fun S => hK.tendsto_at S
  obtain ⟨a, ha0, ha⟩ := Pv.lower
  have hvR : 0 < (Pv.vec R).toReal :=
    lt_of_lt_of_le (by exact_mod_cast ha0)
      (by simpa using ENNReal.toReal_mono (Pv.vec_ne_top R) (ha R))
  have hlim := tendsto_one_sub_prod_pow_div hw j k (div_pos hvR hB).ne'
  set p := (markArrayLaw μ).real {ω | generationVector c k R ω = j}
  have h := (tendsto_const_nhds (x := p)).mul hlim
  have hval : p * ((j.sum fun S i => (i : ℝ) * ((Pv.vec S).toReal / B)) /
      ((Pv.vec R).toReal / B)) = (j.sum fun S i => (i : ℝ) * (Pv.vec S).toReal) * p /
        (Pv.vec R).toReal := by
    have hs : (j.sum fun S i => (i : ℝ) * ((Pv.vec S).toReal / B)) =
        (j.sum fun S i => (i : ℝ) * (Pv.vec S).toReal) / B := by
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by ring
    have hB0 : B ≠ 0 := hB.ne'
    rw [hs]
    field_simp
  rw [hval] at h
  rw [← tendsto_add_atTop_iff_nat k]
  refine h.congr fun m => ?_
  rw [measureReal_cond_generationVector_eq hc (Nat.le_add_left k m), Nat.add_sub_cancel]
  simp only [hydef, sub_sub_cancel]
  ring

/-- **The Perron weights of a generation form a law**: for a fixed vector `v ∈ [0, ∞]^V` of the mean
kernel, `M v = v`, from a type-`R` root, `Σ_j ⟨j, v⟩ ℙ(Z_k = j) = v_R` at every `k`. Here `Z_k` is
the vector of generation `k` and every `μ R` is a probability law. -/
theorem tsum_sum_mul_measure_generationVector_eq [Countable V] (hc : MeasurableChildren c)
    {v : V → ℝ≥0∞} (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = v) (R : V)
    (k : ℕ) :
    ∑' j : V →₀ ℕ, (j.sum fun S i => (i : ℝ≥0∞) * v S) *
        markArrayLaw μ {ω | generationVector c k R ω = j} = v R := by
  classical
  have hA : ∀ j, MeasurableSet {ω : Sample P | generationVector c k R ω = j} :=
    fun j => filtration.le _ _ (measurableSet_generationVector_eq hc k R j)
  have hpt : ∀ ω, ∑' j : V →₀ ℕ,
      {ω : Sample P | generationVector c k R ω = j}.indicator
        (fun _ => j.sum fun S i => (i : ℝ≥0∞) * v S) ω =
      ∑ u ∈ generation c k R ω, v (typeAt R u) := by
    intro ω
    rw [tsum_eq_single (generationVector c k R ω) fun j hj =>
      Set.indicator_of_notMem (fun h => hj h.symm) _,
      Set.indicator_of_mem (show ω ∈ {ω' : Sample P |
        generationVector c k R ω' = generationVector c k R ω} from rfl), generationVector,
      ← Finsupp.sum_finsetSum_index (fun _ => by simp) fun _ _ _ => by push_cast; ring]
    exact Finset.sum_congr rfl fun u _ => by simp
  have hlin : ∫⁻ ω, ∑ u ∈ generation c k R ω, v (typeAt R u) ∂markArrayLaw μ = v R := by
    have h := lintegral_sum_generation μ hc (f := fun S (_ : P S) => v S)
      (fun _ => measurable_const) k R
    simp only [lintegral_const, measure_univ, mul_one] at h
    rw [h]
    have hpow : ∀ k : ℕ, MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ k • v = v := by
      intro k
      induction k with
      | zero => rw [pow_zero, one_smul]
      | succ k ih => rw [pow_succ, mul_smul, hv, ih]
    rw [hpow]
  rw [← hlin]
  simp_rw [← hpt]
  rw [lintegral_tsum fun j => (measurable_const.indicator (hA j)).aemeasurable]
  exact tsum_congr fun j => (lintegral_indicator_const (hA j) _).symm

/-- **Kesten's limit in total variation, countably many types**: under offspring counts at most
`bd`, a bounded Perron vector `v` of the mean kernel at eigenvalue `1`, a Doeblin condition, a
finishing floor and a left fixed vector `u` with `⟨u, v⟩ = 1`,
`Σ_j |ℙ(Z_k = j | generation n nonempty) − ⟨j, v⟩ · ℙ(Z_k = j) / v_R| → 0`, the sum over the count
vectors `j : V →₀ ℕ` (twice the total-variation distance). Here `Z_k` is the vector of generation
`k` and every `μ R` is a probability law. -/
theorem tendsto_tsum_abs_cond_generationVector_sub_critical [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin n₀ c₀ 𝔡)
    (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R)
    {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) • u = u)
    (huv : ∑' R, u R * Pv.vec R = 1) (R : V) (k : ℕ) :
    Tendsto (fun n => ∑' j : V →₀ ℕ, |((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]).real
        {ω | generationVector c k R ω = j} -
          (j.sum fun S i => (i : ℝ) * (Pv.vec S).toReal) *
            (markArrayLaw μ).real {ω | generationVector c k R ω = j} / (Pv.vec R).toReal|)
      atTop (𝓝 0) := by
  classical
  have : Nonempty V := ⟨R⟩
  set Pm := markArrayLaw μ (P := P)
  set b : (V →₀ ℕ) → ℝ := fun j => (j.sum fun S i => (i : ℝ) * (Pv.vec S).toReal) *
    Pm.real {ω | generationVector c k R ω = j} / (Pv.vec R).toReal with hbdef
  set a : ℕ → (V →₀ ℕ) → ℝ := fun n j =>
    (Pm[|{ω | generation c n R ω ≠ ∅}]).real {ω | generationVector c k R ω = j} with hadef
  obtain ⟨vl, hvl0, hvl⟩ := Pv.lower
  have hvR : 0 < (Pv.vec R).toReal :=
    lt_of_lt_of_le (by exact_mod_cast hvl0)
      (by simpa using ENNReal.toReal_mono (Pv.vec_ne_top R) (hvl R))
  have hvr0 : ∀ S, 0 ≤ (Pv.vec S).toReal := fun S => ENNReal.toReal_nonneg
  have hsum0 : ∀ j : V →₀ ℕ, 0 ≤ j.sum fun S i => (i : ℝ) * (Pv.vec S).toReal :=
    fun j => Finsupp.sum_mul_nonneg j hvr0
  have hb0 : ∀ j, 0 ≤ b j := fun j =>
    div_nonneg (mul_nonneg (hsum0 j) measureReal_nonneg) hvR.le
  -- the Perron weights sum to one
  have hb : HasSum b 1 := by
    have hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • Pv.vec = Pv.vec := by
      rw [Pv.eq, hρ, one_smul]
    have hE := tsum_sum_mul_measure_generationVector_eq (μ := μ) hc hv R k
    have hfin : ∀ j : V →₀ ℕ, (j.sum fun S i => (i : ℝ≥0∞) * Pv.vec S) *
        Pm {ω | generationVector c k R ω = j} ≠ ⊤ := fun j =>
      ENNReal.mul_ne_top (by
        rw [Finsupp.sum]
        exact ENNReal.sum_ne_top.2 fun S _ =>
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (Pv.vec_ne_top S))
        (measure_ne_top _ _)
    have hreal : ∀ j : V →₀ ℕ, ((j.sum fun S i => (i : ℝ≥0∞) * Pv.vec S) *
        Pm {ω | generationVector c k R ω = j}).toReal =
          (j.sum fun S i => (i : ℝ) * (Pv.vec S).toReal) *
            Pm.real {ω | generationVector c k R ω = j} := fun j => by
      rw [ENNReal.toReal_mul, ← measureReal_def, Finsupp.sum, Finsupp.sum,
        ENNReal.toReal_sum fun S _ =>
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (Pv.vec_ne_top S)]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have hs : Summable fun j : V →₀ ℕ => (j.sum fun S i => (i : ℝ) * (Pv.vec S).toReal) *
        Pm.real {ω | generationVector c k R ω = j} := by
      simp_rw [← hreal]
      exact ENNReal.summable_toReal (by rw [hE]; exact Pv.vec_ne_top R)
    have ht : ∑' j : V →₀ ℕ, (j.sum fun S i => (i : ℝ) * (Pv.vec S).toReal) *
        Pm.real {ω | generationVector c k R ω = j} = (Pv.vec R).toReal := by
      simp_rw [← hreal]
      rw [← ENNReal.tsum_toReal_eq hfin, hE]
    have h := (hs.div_const (Pv.vec R).toReal).hasSum
    rwa [tsum_div_const, ht, div_self hvR.ne'] at h
  -- survival has positive probability eventually
  have hK := tendstoUniformly_mul_one_sub_iterate_weightedGenFun hc hbd Pv hρ hD hfloor hu huv
  have hB := pos_tsum_mul_hessianOne hc hbd Pv hρ hD hfloor hu huv
  have hpos : ∀ᶠ n in atTop, Pm {ω | generation c n R ω ≠ ∅} ≠ 0 := by
    filter_upwards [(hK.tendsto_at R).eventually (lt_mem_nhds (div_pos hvR hB)),
      eventually_ne_atTop 0] with n hn hn0
    intro h0
    have h1 := measureReal_generation_ne_empty (μ := μ) hc n R
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h1
    rw [← h1, mul_zero] at hn
    exact absurd hn (by norm_num)
  have ha : ∀ᶠ n in atTop, HasSum (a n) 1 := by
    filter_upwards [hpos] with n hn
    have := cond_isProbabilityMeasure (μ := Pm) hn
    have hs : ∀ j : V →₀ ℕ, MeasurableSet {ω : Sample P | generationVector c k R ω = j} :=
      fun j => filtration.le _ _ (measurableSet_generationVector_eq hc k R j)
    have hd : Pairwise (Function.onFun Disjoint
        fun j : V →₀ ℕ => {ω : Sample P | generationVector c k R ω = j}) :=
      fun i j hij => Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
    have hU : (⋃ j : V →₀ ℕ, {ω : Sample P | generationVector c k R ω = j}) = Set.univ :=
      Set.iUnion_eq_univ_iff.2 fun ω => ⟨generationVector c k R ω, rfl⟩
    have h := hasSum_integral_iUnion (μ := Pm[|{ω | generation c n R ω ≠ ∅}])
      hs hd (f := fun _ => (1 : ℝ)) (integrable_const _).integrableOn
    simp only [hU, setIntegral_const, smul_eq_mul, mul_one, probReal_univ] at h
    exact h
  have hmax : Tendsto (fun n => ∑' j, max (b j - a n j) 0) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := fun n j => max (b j - a n j) 0)
      (g := fun _ => 0) hb.summable (fun j => by
        have h := ((tendsto_const_nhds (x := b j)).sub
          (tendsto_cond_generationVector_eq_critical hc hbd Pv hρ hD hfloor hu huv R k j)).max
            (tendsto_const_nhds (x := (0 : ℝ)))
        simpa [b, a, Pm] using h)
      (Eventually.of_forall fun n j => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ measureReal_nonneg) (hb0 j))
    simpa using h
  have habs : ∀ x y : ℝ, |x - y| = x - y + 2 * max (y - x) 0 := fun x y => by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  have h2 := hmax.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [ha] with n hn
  have hsm : Summable fun j => max (b j - a n j) 0 :=
    hb.summable.of_nonneg_of_le (fun _ => le_max_right _ _) fun j =>
      max_le (sub_le_self _ measureReal_nonneg) (hb0 j)
  have h := (hn.sub hb).add (hsm.hasSum.mul_left 2)
  rw [sub_self, zero_add] at h
  refine (h.tsum_eq.symm.trans (tsum_congr fun j => (habs _ _).symm)).symm.trans ?_ |>.symm
  rfl

/-- The mark of the root of the tree from `R` has law `μ R`. -/
theorem measurePreserving_root (R : V) :
    MeasurePreserving (fun ω : Sample P => ω [] R) (markArrayLaw μ) (μ R) :=
  (measurePreserving_eval_infinitePi μ R).comp
    (measurePreserving_eval_infinitePi (fun _ : Address V => Measure.infinitePi μ) [])

/-- **The root mark and survival**: for a measurable set `A` of marks of type `R`,
`ℙ(root mark ∈ A, generation 1 + m nonempty) = ∫_A (1 − Π_S T^m(0)(S) ^ c_S) dμ_R`. Here `T` is the
tree system and every `μ R` is a probability law. -/
theorem measureReal_root_mem_inter_ne_empty [Countable V] (hc : MeasurableChildren c) (m : ℕ)
    (R : V) {A : Set (P R)} (hA : MeasurableSet A) :
    (markArrayLaw μ).real ({ω | ω [] R ∈ A} ∩ {ω | generation c (1 + m) R ω ≠ ∅}) =
      ∫ x in A, (1 - (c R x).prod
        (fun S i => ((weightedGenFun c μ 1)^[m] 0 S).toReal ^ i)) ∂μ R := by
  classical
  set X := (weightedGenFun c μ 1)^[m] 0 with hXdef
  set A' := {ω : Sample P | ω [] R ∈ A} with hA'def
  set E := {ω : Sample P | generation c (1 + m) R ω = ∅} with hEdef
  have hA'1 : MeasurableSet[filtration 1] A' := measurable_markAt (P := P) R [] hA
  have hA' : MeasurableSet A' := filtration.le 1 _ hA'1
  have hE : MeasurableSet E := filtration.le _ _ (measurableSet_generation_eq hc (1 + m) R ∅)
  have hprodm : Measurable fun x : P R => (c R x).prod fun S i => X S ^ i :=
    measurable_finsuppProd_pow hc R X
  have hroot := measurePreserving_root (μ := μ) R
  have hAE : markArrayLaw μ (A' ∩ E) = ∫⁻ x in A, (c R x).prod (fun S i => X S ^ i) ∂μ R := by
    have h := lintegral_mul_indicator_generation_eq_empty (μ := μ) hc 1 m R
      (g := A'.indicator 1) (measurable_const.indicator hA'1)
    simp only [← hXdef] at h
    rw [← lintegral_indicator_one (hA'.inter hE), Set.inter_indicator_one]
    change ∫⁻ ω, A'.indicator 1 ω * E.indicator 1 ω ∂markArrayLaw μ = _
    rw [h, ← lintegral_indicator hA]
    have e : ∀ ω : Sample P, A'.indicator 1 ω * (generationVector c 1 R ω).prod
        (fun S i => X S ^ i) =
          A.indicator (fun x => (c R x).prod fun S i => X S ^ i) (ω [] R) := by
      intro ω
      rw [generationVector_one]
      by_cases hω : ω [] R ∈ A
      · rw [Set.indicator_of_mem (show ω ∈ A' from hω), Set.indicator_of_mem hω, Pi.one_apply,
          one_mul]
      · rw [Set.indicator_of_notMem (show ω ∉ A' from hω), Set.indicator_of_notMem hω,
          zero_mul]
    simp_rw [e]
    exact hroot.lintegral_comp (hprodm.indicator hA)
  have hA'μ : (markArrayLaw μ).real A' = (μ R).real A := by
    rw [measureReal_def, measureReal_def, ← hroot.measure_preimage hA.nullMeasurableSet]
    rfl
  have hX1 : ∀ S, X S ≤ 1 := iterate_weightedGenFun_le_one m
  have hpr : ∀ x : P R, ((c R x).prod fun S i => X S ^ i).toReal =
      (c R x).prod fun S i => (X S).toReal ^ i := fun x => by
    simp only [Finsupp.prod, ENNReal.toReal_prod, ENNReal.toReal_pow]
  have hint : (∫⁻ x in A, (c R x).prod (fun S i => X S ^ i) ∂μ R).toReal =
      ∫ x in A, (c R x).prod (fun S i => (X S).toReal ^ i) ∂μ R := by
    rw [← integral_toReal hprodm.aemeasurable (ae_of_all _ fun x => ?_)]
    · simp_rw [hpr]
    · refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
      simp only [Finsupp.prod]
      exact Finset.prod_le_one' fun S _ => pow_le_one₀ bot_le (hX1 S)
  have hd : A' ∩ {ω | generation c (1 + m) R ω ≠ ∅} = A' \ E := rfl
  have h1 := measureReal_sdiff_add_inter (μ := markArrayLaw μ) (s := A') hE
  rw [measureReal_def (s := A' ∩ E), hAE, hint, hA'μ] at h1
  have hXr0 : ∀ S, 0 ≤ (X S).toReal := fun S => ENNReal.toReal_nonneg
  have hXr1 : ∀ S, (X S).toReal ≤ 1 := fun S => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hX1 S)
  have hintA : Integrable (fun x => (c R x).prod (fun S i => (X S).toReal ^ i))
      ((μ R).restrict A) :=
    (hc.integrable_comp μ R (G := fun f => f.prod fun S i => (X S).toReal ^ i) (C := 1) fun x => by
      obtain ⟨h0, h1⟩ := finsuppProd_pow_mem_Icc hXr0 hXr1 (c R x)
      rw [abs_of_nonneg h0]; exact h1).restrict
  rw [hd, integral_sub (integrable_const 1) hintA, setIntegral_const, smul_eq_mul, mul_one]
  linarith

/-- **The root of Kesten's tree, countably many types**: under offspring counts at most `bd`, a
bounded Perron vector `v` of the mean kernel at eigenvalue `1`, a Doeblin condition, a finishing
floor and a left fixed vector `u` with `⟨u, v⟩ = 1`, given that generation `n` is nonempty the mark
of the type-`R` root has in the limit the size-biased law `dν(x) = ⟨c R x, v⟩ dμ_R(x) / v_R`: for
every measurable set `A` of marks,
`ℙ(root mark ∈ A | generation n nonempty) → ∫_A ⟨c R x, v⟩ dμ_R(x) / v_R`. Here every `μ R` is a
probability law. -/
theorem tendsto_cond_root_mem_critical [Countable V] (hc : MeasurableChildren c)
    {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin n₀ c₀ 𝔡)
    (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R)
    {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) • u = u)
    (huv : ∑' R, u R * Pv.vec R = 1) (R : V) {A : Set (P R)} (hA : MeasurableSet A) :
    Tendsto (fun n => ((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]).real
        {ω | ω [] R ∈ A}) atTop
      (𝓝 ((∫ x in A, (c R x).sum (fun S i => (i : ℝ) * (Pv.vec S).toReal) ∂μ R) /
        (Pv.vec R).toReal)) := by
  classical
  have : Nonempty V := ⟨R⟩
  set B := ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2
  have hB : 0 < B := pos_tsum_mul_hessianOne hc hbd Pv hρ hD hfloor hu huv
  have hK := tendstoUniformly_mul_one_sub_iterate_weightedGenFun hc hbd Pv hρ hD hfloor hu huv
  set vr : V → ℝ := fun S => (Pv.vec S).toReal with hvrdef
  set y : ℕ → V → ℝ := fun n S => 1 - ((weightedGenFun c μ 1)^[n] 0 S).toReal with hydef
  have hX1 : ∀ n S, ((weightedGenFun c μ 1)^[n] 0 S).toReal ≤ 1 := fun n S => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (iterate_weightedGenFun_le_one n S)
  have hy0 : ∀ n S, 0 ≤ y n S := fun n S => by simp only [hydef]; linarith [hX1 n S]
  have hy1 : ∀ n S, y n S ≤ 1 := fun n S => by
    simp only [hydef]; linarith [ENNReal.toReal_nonneg (a := (weightedGenFun c μ 1)^[n] 0 S)]
  have hw : ∀ S, Tendsto (fun n : ℕ => (n : ℝ) * y n S) atTop (𝓝 (vr S / B)) :=
    fun S => hK.tendsto_at S
  obtain ⟨vl, hvl0, hvl⟩ := Pv.lower
  obtain ⟨vup, hvup⟩ := Pv.upper
  have hvR : 0 < vr R := lt_of_lt_of_le (by exact_mod_cast hvl0)
    (by simpa using ENNReal.toReal_mono (Pv.vec_ne_top R) (hvl R))
  have hvr0 : ∀ S, 0 ≤ vr S := fun S => ENNReal.toReal_nonneg
  have hvup' : ∀ S, vr S ≤ vup := fun S => by
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hvup S)
  -- a uniform bound on the ratios `y m S / y (m + 1) R`
  set Kb : ℝ := 4 * B * (vup / B + 1) / vr R with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  have hratio : ∀ᶠ m in atTop, ∀ S, y m S ≤ Kb * y (m + 1) R := by
    have h1 : ∀ᶠ m : ℕ in atTop, ∀ S, (m : ℝ) * y m S ≤ vup / B + 1 := by
      filter_upwards [(Metric.tendstoUniformly_iff.1 hK) 1 one_pos] with m hm S
      have h := hm S
      rw [Real.dist_eq, abs_lt] at h
      have : vr S / B ≤ vup / B := div_le_div_of_nonneg_right (hvup' S) hB.le
      change (m : ℝ) * y m S ≤ _
      linarith
    have h2 : ∀ᶠ m : ℕ in atTop, vr R / (2 * B) ≤ ((m + 1 : ℕ) : ℝ) * y (m + 1) R := by
      have h := (tendsto_add_atTop_iff_nat 1).2 (hw R)
      exact h.eventually (le_mem_nhds (by
        rw [div_lt_div_iff_of_pos_left hvR (by positivity) hB]; linarith))
    filter_upwards [h1, h2, eventually_ge_atTop 1] with m hm1 hm2 hm S
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hyR : 0 < y (m + 1) R := by
      have : 0 < vr R / (2 * B) := by positivity
      push_cast at hm2
      nlinarith
    have hS : y m S ≤ (vup / B + 1) / m := by
      rw [le_div_iff₀ hmpos]; linarith [hm1 S]
    have hR : vr R / (2 * B) / (m + 1) ≤ y (m + 1) R := by
      push_cast at hm2
      rw [div_le_iff₀ (by positivity)]; linarith
    calc y m S ≤ (vup / B + 1) / m := hS
      _ ≤ Kb * (vr R / (2 * B) / (m + 1)) := by
          rw [hKb]
          have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm
          have hm2' : (m : ℝ) + 1 ≤ 2 * m := by linarith
          rw [div_le_iff₀ hmpos]
          field_simp
          nlinarith [hvR, hB]
      _ ≤ Kb * y (m + 1) R := mul_le_mul_of_nonneg_left hR hKb0
  -- the conditional law of the root as an integral
  have hval : ∀ m, ((markArrayLaw μ)[|{ω | generation c (m + 1) R ω ≠ ∅}]).real
      {ω | ω [] R ∈ A} = ∫ x in A, (1 - (c R x).prod (fun S i => (1 - y m S) ^ i)) /
        y (m + 1) R ∂μ R := by
    intro m
    have hB' : MeasurableSet {ω : Sample P | generation c (m + 1) R ω ≠ ∅} :=
      (filtration.le _ _ (measurableSet_generation_eq hc (m + 1) R ∅)).compl
    rw [measureReal_def, cond_apply hB', ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, measureReal_generation_ne_empty hc, Set.inter_comm,
      Nat.add_comm m 1, measureReal_root_mem_inter_ne_empty hc m R hA, integral_div,
      ← Nat.add_comm m 1]
    simp only [hydef, sub_sub_cancel]
    ring
  have hlimv : (∫ x in A, (c R x).sum (fun S i => (i : ℝ) * vr S) ∂μ R) / vr R =
      ∫ x in A, ((c R x).sum fun S i => (i : ℝ) * (vr S / B)) / (vr R / B) ∂μ R := by
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hs : ((c R x).sum fun S i => (i : ℝ) * (vr S / B)) =
        ((c R x).sum fun S i => (i : ℝ) * vr S) / B := by
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by ring
    have hB0 : B ≠ 0 := hB.ne'
    simp only
    rw [hs]
    field_simp
  rw [show (∫ x in A, (c R x).sum (fun S i => (i : ℝ) * (Pv.vec S).toReal) ∂μ R) /
      (Pv.vec R).toReal = (∫ x in A, (c R x).sum (fun S i => (i : ℝ) * vr S) ∂μ R) / vr R from rfl,
    hlimv, ← tendsto_add_atTop_iff_nat 1]
  simp_rw [hval]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (bd : ℝ) * Kb)
    (Eventually.of_forall fun m => (hc.measurable_comp R
      (fun f => (1 - f.prod fun S i => (1 - y m S) ^ i) / y (m + 1) R)).aestronglyMeasurable)
    ?_ (integrable_const _) (ae_of_all _ fun x =>
      tendsto_one_sub_prod_pow_div hw (c R x) 1 (div_pos hvR hB).ne')
  filter_upwards [hratio] with m hm
  refine ae_of_all _ fun x => ?_
  have hz0 : ∀ S, 0 ≤ 1 - y m S := fun S => by linarith [hy1 m S]
  have hz1 : ∀ S, 1 - y m S ≤ 1 := fun S => by linarith [hy0 m S]
  have hP0 : 0 ≤ 1 - (c R x).prod (fun S i => (1 - y m S) ^ i) := by
    linarith [(finsuppProd_pow_mem_Icc hz0 hz1 (c R x)).2]
  have hW := Finsupp.one_sub_prod_pow_one_sub_le (c R x) (hy0 m) (hy1 m)
  have hsum := Finsupp.sum_mul_le_degree_mul (c R x) hm
  have hdeg : ((c R x).degree : ℝ) ≤ bd := by exact_mod_cast hbd R x
  rw [Real.norm_eq_abs, abs_div]
  rcases (hy0 (m + 1) R).eq_or_lt with h0 | hpos
  · rw [← h0, abs_zero, div_zero]; positivity
  · rw [abs_of_nonneg hP0, abs_of_pos hpos, div_le_iff₀ hpos]
    calc 1 - (c R x).prod (fun S i => (1 - y m S) ^ i)
        ≤ (c R x).sum fun S i => (i : ℝ) * y m S := hW
      _ ≤ (c R x).degree * (Kb * y (m + 1) R) := hsum
      _ ≤ bd * Kb * y (m + 1) R := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdeg hKb0) hpos.le

end Kesten

end MarkedGaltonWatson
