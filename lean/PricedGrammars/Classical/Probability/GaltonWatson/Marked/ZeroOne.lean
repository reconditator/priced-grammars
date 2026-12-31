/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process
import Mathlib.Data.Finsupp.Encodable
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.StoppingLine
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The zero-one law of avoidance and the fixed-point martingale

For the marked branching process of
`PricedGrammars/Classical/Probability/GaltonWatson/Marked/Process.lean` with countably many types
and measurable children counts: on the event that no node of generation `≥ n` has its type in a set
`A`, the product over generation `m` of the probabilities that the trees from the nodes' types avoid
`A` tends to one almost surely (Lévy's upward theorem and the Markov property at generation `m`).
Two zero-one statements follow: a type whose tree avoids `A` with probability below one occurs at
finitely many generations almost surely on that event, and under a uniform floor on the probability
of meeting `A` the tree is almost surely finite or meets `A` at infinitely many generations. A fixed
point `s : V → [0, 1]` of the one-step generating map gives the martingale `∏_{u ∈ generation n} s
(type u)`, which converges almost surely.

## Main results

Countably many types, measurable children counts (`MarkedGaltonWatson.MeasurableChildren`), mark
laws probability measures.

* `MarkedGaltonWatson.ae_tendsto_prod_avoid` — almost surely, if no node of generation `≥ n` has
  its type in `A`, then `∏_{u ∈ gen m} ℙ(AvoidsFrom A 0 from type u) → 1` as `m → ∞`.
* `MarkedGaltonWatson.ae_mem_locallyExtinct_of_avoid_lt_one` — if `ℙ(AvoidsFrom A 0 from R) < 1`,
  then almost surely, if no node of generation `≥ n` has its type in `A`, the type `R` occurs at
  finitely many generations.
* `MarkedGaltonWatson.ae_mem_extinct_or_not_mem_locallyExtinct` — if `ℙ(AvoidsFrom A 0 from S) ≤ q`
  for every type `S`, with `q < 1`, then almost surely the tree from `R₀` is extinct or types of
  `A` occur at infinitely many generations.
* `MarkedGaltonWatson.martingale_prod_generation_of_fixedPoint`,
  `MarkedGaltonWatson.ae_tendsto_prod_generation_of_fixedPoint` — for `s : V → [0, 1]` with
  `s R = ∫ ∏_S s S ^ (c R x S) dμ_R(x)` for every type, `∏_{u ∈ gen n} s (type u)` is a
  martingale for the filtration by depth and converges almost surely to its limit process.

## Modeling decisions

* Avoidance is `MarkedGaltonWatson.AvoidsFrom` (no node of generation `≥ n` with type in `A`; at
  `n = 0`, none at all).
* The avoidance probabilities enter as real numbers `(ℙ(AvoidsFrom A 0 from S)).toReal`.
* The fixed-point hypothesis is written as the one-step integral (a Bochner integral of a
  function with values in `[0, 1]`), with no reference to a named generating map.

## Scope

* The limit of the fixed-point martingale is named only as the martingale's limit process;
  nothing is said about its law or its relation to events of the tree.
* The zero-one statements concern avoidance of a set of types; other tail events are not
  treated.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.

## Tags

branching process, zero-one law, local survival, martingale, fixed point
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}

theorem prod_le_of_mem {ι : Type*} {s : Finset ι} {F : ι → ℝ} (hF0 : ∀ u, 0 ≤ F u)
    (hF1 : ∀ u, F u ≤ 1) {u : ι} (hu : u ∈ s) : ∏ v ∈ s, F v ≤ F u := by
  classical
  rw [← Finset.mul_prod_erase s F hu]
  exact mul_le_of_le_one_right (hF0 u) (Finset.prod_le_one (fun v _ => hF0 v) fun v _ => hF1 v)

section ZeroOne

variable [Countable V] (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **The avoidance products tend to one on the event of avoidance**: almost surely, if no node
of generation `≥ n` has its type in `A`, the product over generation `m` of the probabilities
that the trees from the nodes' types avoid `A` tends to one as `m → ∞`. -/
theorem ae_tendsto_prod_avoid (hc : MeasurableChildren c) (A : Set V) (n : ℕ) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, ω ∈ AvoidsFrom c A n R₀ →
      Tendsto (fun m => ∏ u ∈ generation c m R₀ ω,
        (markArrayLaw μ (AvoidsFrom c A 0 (typeAt R₀ u))).toReal) atTop (𝓝 1) := by
  set L := markArrayLaw μ
  set B := (AvoidsFrom c A n R₀ : Set (Sample P))
  set C := fun m => {ω : Sample P | ∀ k, n ≤ k → k < m → ∀ w ∈ generation c k R₀ ω,
    typeAt R₀ w ∉ A}
  set a : V → ℝ := fun S => (L (AvoidsFrom c A 0 S)).toReal
  have hB : MeasurableSet B := measurableSet_avoidsFrom hc A n R₀
  have hC : ∀ m, MeasurableSet[filtration m] (C m) := measurableSet_forall_generation_Ico hc A R₀ n
  set X := fun m (ω : Sample P) => ∏ u ∈ generation c m R₀ ω,
    (AvoidsFrom c A 0 (typeAt R₀ u)).indicator (1 : Sample P → ℝ) (shift u ω)
  have hsplit : ∀ m, n ≤ m → B.indicator (1 : Sample P → ℝ) = (C m).indicator 1 * X m := by
    intro m hm
    funext ω
    classical
    have hXω : X m ω = if ∀ u ∈ generation c m R₀ ω, shift u ω ∈ AvoidsFrom c A 0 (typeAt R₀ u)
        then 1 else 0 := by
      simp only [X, Set.indicator_apply, Pi.one_apply]
      exact Finset.prod_boole
    rw [Pi.mul_apply, hXω]
    have : ω ∈ B ↔ ω ∈ C m ∧
        ∀ u ∈ generation c m R₀ ω, shift u ω ∈ AvoidsFrom c A 0 (typeAt R₀ u) := by
      rw [← mem_avoidsFrom_iff_shift]
      simp only [B, C, AvoidsFrom, Set.mem_ofPred_eq]
      constructor
      · exact fun h => ⟨fun k hk _ => h k hk, fun k hk => h k (hm.trans hk)⟩
      · intro h k hk
        by_cases hkm : k < m
        · exact h.1 k hk hkm
        · exact h.2 k (not_lt.1 hkm)
    by_cases hB' : ω ∈ B
    · obtain ⟨h3, h4⟩ := this.1 hB'
      rw [Set.indicator_of_mem hB', Set.indicator_of_mem h3, if_pos h4]
      simp
    · rw [Set.indicator_of_notMem hB']
      by_cases h3 : ω ∈ C m
      · rw [Set.indicator_of_mem h3, if_neg fun h4 => hB' (this.2 ⟨h3, h4⟩)]
        simp
      · rw [Set.indicator_of_notMem h3]
        simp
  have hf : ∀ u, Measurable ((AvoidsFrom c A 0 (typeAt R₀ u)).indicator (1 : Sample P → ℝ)) :=
    fun u => measurable_const.indicator (measurableSet_avoidsFrom hc A 0 _)
  have hf0 : ∀ u ω, 0 ≤ (AvoidsFrom c A 0 (typeAt R₀ u)).indicator (1 : Sample P → ℝ) ω :=
    fun u ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hf1 : ∀ u ω, (AvoidsFrom c A 0 (typeAt R₀ u)).indicator (1 : Sample P → ℝ) ω ≤ 1 :=
    fun u ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω
  have hint : ∀ u, ∫ ω', (AvoidsFrom c A 0 (typeAt R₀ u)).indicator (1 : Sample P → ℝ) ω' ∂L =
      a (typeAt R₀ u) := fun u => by
    rw [integral_indicator_one (measurableSet_avoidsFrom hc A 0 _), measureReal_def]
  have hXi : ∀ m, Integrable (X m) L := fun m =>
    integrable_prod_shift μ (isStoppingLine_generation hc m R₀) hf hf0 hf1
  have hCm : ∀ m, StronglyMeasurable[filtration m] ((C m).indicator (1 : Sample P → ℝ)) :=
    fun m => (measurable_const.indicator (hC m)).stronglyMeasurable
  have hce : ∀ m, n ≤ m → L[B.indicator (1 : Sample P → ℝ) | filtration m] =ᵐ[L]
      fun ω => (C m).indicator 1 ω * ∏ u ∈ generation c m R₀ ω, a (typeAt R₀ u) := by
    intro m hm
    rw [hsplit m hm]
    have hCX : Integrable ((C m).indicator (1 : Sample P → ℝ) * X m) L := by
      rw [← hsplit m hm]
      exact (integrable_const 1).indicator hB
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hCm m) hCX (hXi m),
      condExp_prod_shift_generation μ hc m R₀ hf hf0 hf1] with ω h1 h2
    rw [h1, Pi.mul_apply, h2]
    exact congrArg _ (Finset.prod_congr rfl fun u _ => hint u)
  have h1 : ∀ᵐ ω ∂L, ∀ m, n ≤ m → L[B.indicator (1 : Sample P → ℝ) | filtration m] ω =
      (C m).indicator 1 ω * ∏ u ∈ generation c m R₀ ω, a (typeAt R₀ u) := by
    rw [ae_all_iff]
    intro m
    by_cases hm : n ≤ m
    · exact (hce m hm).mono fun ω h _ => h
    · exact ae_of_all _ fun ω h => absurd h hm
  have h2 := tendsto_ae_condExp_filtration μ (g := B.indicator (1 : Sample P → ℝ))
    ((integrable_const (1 : ℝ)).indicator hB)
  filter_upwards [h1, h2] with ω h1 h2 hω
  have hω1 : B.indicator (1 : Sample P → ℝ) ω = 1 := by
    rw [Set.indicator_of_mem (show ω ∈ B from hω), Pi.one_apply]
  rw [hω1] at h2
  refine h2.congr' ((eventually_ge_atTop n).mono fun m hm => ?_)
  rw [h1 m hm]
  have : ω ∈ C m := fun k hk _ => hω k hk
  rw [Set.indicator_of_mem this, Pi.one_apply, one_mul]

/-- **The zero-one law of avoidance** (the hub step): let the tree from a type `R` avoid `A`
with probability below one. Then almost surely, if no node of generation `≥ n` has its type in
`A`, the type `R` occurs at finitely many generations. -/
theorem ae_mem_locallyExtinct_of_avoid_lt_one (hc : MeasurableChildren c) (A : Set V) (n : ℕ)
    (R₀ R : V) (hR : markArrayLaw μ (AvoidsFrom c A 0 R) < 1) :
    ∀ᵐ ω ∂markArrayLaw μ, ω ∈ AvoidsFrom c A n R₀ →
      ω ∈ LocallyExtinct c {R} R₀ := by
  filter_upwards [ae_tendsto_prod_avoid μ hc A n R₀] with ω h hω
  have haR : (markArrayLaw μ (AvoidsFrom c A 0 R)).toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hR
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h hω).eventually (lt_mem_nhds haR))
  by_contra hne
  simp only [LocallyExtinct, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_exists,
    not_forall, not_not] at hne
  obtain ⟨m, hm, u, hu, hR'⟩ := hne N
  refine absurd (hN m hm) (not_lt.2 ?_)
  calc ∏ v ∈ generation c m R₀ ω, (markArrayLaw μ (AvoidsFrom c A 0 (typeAt R₀ v))).toReal
      ≤ (markArrayLaw μ (AvoidsFrom c A 0 (typeAt R₀ u))).toReal :=
        prod_le_of_mem (fun v => (toReal_measure_avoids_mem_Icc μ A _).1)
          (fun v => (toReal_measure_avoids_mem_Icc μ A _).2) hu
    _ = (markArrayLaw μ (AvoidsFrom c A 0 R)).toReal := by rw [hR']

/-- **The zero-one law under a floor**: if the tree from every type meets `A` with probability
at least `1 - q > 0`, then almost surely the tree from `R₀` is finite or types of `A` occur at
infinitely many generations. -/
theorem ae_mem_extinct_or_not_mem_locallyExtinct (hc : MeasurableChildren c) (A : Set V)
    (R₀ : V) {q : ℝ≥0∞} (hq : q < 1) (hfloor : ∀ S, markArrayLaw μ (AvoidsFrom c A 0 S) ≤ q) :
    ∀ᵐ ω ∂markArrayLaw μ, ω ∈ Extinct c R₀ ∨ ω ∉ LocallyExtinct c A R₀ := by
  have h := ae_all_iff.2 fun n => ae_tendsto_prod_avoid μ hc A n R₀
  filter_upwards [h] with ω h
  by_cases hE : ω ∈ Extinct c R₀
  · exact Or.inl hE
  refine Or.inr fun ⟨n, hn⟩ => ?_
  have hqt : q.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hq
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h n hn).eventually (lt_mem_nhds hqt))
  have hne : (generation c N R₀ ω).Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h0 => hE ⟨N, h0⟩
  obtain ⟨u, hu⟩ := hne
  refine absurd (hN N le_rfl) (not_lt.2 ?_)
  calc ∏ v ∈ generation c N R₀ ω, (markArrayLaw μ (AvoidsFrom c A 0 (typeAt R₀ v))).toReal
      ≤ (markArrayLaw μ (AvoidsFrom c A 0 (typeAt R₀ u))).toReal :=
        prod_le_of_mem (fun v => (toReal_measure_avoids_mem_Icc μ A _).1)
          (fun v => (toReal_measure_avoids_mem_Icc μ A _).2) hu
    _ ≤ q.toReal := ENNReal.toReal_mono (ne_top_of_lt hq) (hfloor _)

end ZeroOne

/-! ### The fixed-point martingale -/

section FixedPoint

variable [Countable V] (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]
  {s : V → ℝ}

omit [∀ R, MeasurableSpace (P R)] [Countable V] in
theorem finsuppProd_pow_mem_Icc (hs0 : ∀ S, 0 ≤ s S) (hs1 : ∀ S, s S ≤ 1) (f : V →₀ ℕ) :
    0 ≤ f.prod (fun S k => s S ^ k) ∧ f.prod (fun S k => s S ^ k) ≤ 1 :=
  ⟨Finset.prod_nonneg fun S _ => pow_nonneg (hs0 S) _,
    Finset.prod_le_one (fun S _ => pow_nonneg (hs0 S) _) fun S _ => pow_le_one₀ (hs0 S) (hs1 S)⟩

/-- **The fixed-point martingale**: for `s : V → [0, 1]` with
`s R = ∫ ∏_S s S ^ (c R x S) dμ_R(x)` for every type (a fixed point of the tree system), the
products `∏_{u ∈ generation n} s (type u)` form a martingale for the filtration by depth. -/
theorem martingale_prod_generation_of_fixedPoint (hc : MeasurableChildren c) (R₀ : V)
    (hs0 : ∀ S, 0 ≤ s S) (hs1 : ∀ S, s S ≤ 1)
    (hfix : ∀ R, ∫ x, (c R x).prod (fun S k => s S ^ k) ∂μ R = s R) :
    Martingale (fun n ω => ∏ u ∈ generation c n R₀ ω, s (typeAt R₀ u)) filtration
      (markArrayLaw μ) := by
  have hg : ∀ R, Measurable fun x : P R => (c R x).prod (fun S k => s S ^ k) := fun R =>
    measurable_apply_of_measurableSet_eq measurable_id (hc.measurableSet_eq R id)
      (F := fun f (_ : P R) => f.prod fun S k => s S ^ k) fun _ => measurable_const
  have hroot : ∀ R, MeasurePreserving (fun ω : Sample P => ω [] R) (markArrayLaw μ) (μ R) :=
    fun R => (measurePreserving_eval_infinitePi μ R).comp (measurePreserving_eval_infinitePi _ [])
  set h : Address V → Sample P → ℝ := fun u ω' =>
    (c (typeAt R₀ u) (ω' [] (typeAt R₀ u))).prod fun S k => s S ^ k
  have hh : ∀ u, Measurable (h u) := fun u => (hg _).comp (hroot _).measurable
  have hh0 : ∀ u ω, 0 ≤ h u ω := fun u ω => (finsuppProd_pow_mem_Icc hs0 hs1 _).1
  have hh1 : ∀ u ω, h u ω ≤ 1 := fun u ω => (finsuppProd_pow_mem_Icc hs0 hs1 _).2
  have hhi : ∀ u, ∫ ω', h u ω' ∂markArrayLaw μ = s (typeAt R₀ u) := fun u => by
    rw [← hfix, ← (hroot (typeAt R₀ u)).map_eq,
      integral_map (hroot _).measurable.aemeasurable (hg _).aestronglyMeasurable]
  have hM : ∀ n, Measurable[filtration n]
      fun ω => ∏ u ∈ generation c n R₀ ω, s (typeAt R₀ u) := fun n =>
    measurable_prod_real_of_measurableSet_eq (measurableSet_generation_eq hc n R₀)
      fun _ => measurable_const
  refine martingale_nat (fun n => (hM n).stronglyMeasurable) (fun n => Integrable.of_bound
    ((hM n).mono (filtration.le n) le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_))
    fun n => ?_
  · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun u _ => hs0 _)]
    exact Finset.prod_le_one (fun u _ => hs0 _) fun u _ => hs1 _
  · have e : (fun ω => ∏ u ∈ generation c (n + 1) R₀ ω, s (typeAt R₀ u)) =
        fun ω => ∏ u ∈ generation c n R₀ ω, h u (shift u ω) := by
      funext ω
      exact prod_generation_succ_eq_prod_shift s n R₀ ω
    rw [e]
    filter_upwards [condExp_prod_shift_generation μ hc n R₀ hh hh0 hh1] with ω hω
    rw [hω]
    exact Finset.prod_congr rfl fun u _ => (hhi u).symm

/-- **Convergence of the fixed-point martingale**: for `s : V → [0, 1]` with
`s R = ∫ ∏_S s S ^ (c R x S) dμ_R(x)` at every type (the setting of
`martingale_prod_generation_of_fixedPoint`), `∏_{u ∈ generation n} s (type u)` converges almost
surely, to the limit process of the martingale. -/
theorem ae_tendsto_prod_generation_of_fixedPoint (hc : MeasurableChildren c) (R₀ : V)
    (hs0 : ∀ S, 0 ≤ s S) (hs1 : ∀ S, s S ≤ 1)
    (hfix : ∀ R, ∫ x, (c R x).prod (fun S k => s S ^ k) ∂μ R = s R) :
    ∀ᵐ ω ∂markArrayLaw μ, Tendsto (fun n => ∏ u ∈ generation c n R₀ ω, s (typeAt R₀ u)) atTop
      (𝓝 (filtration.limitProcess (fun n ω => ∏ u ∈ generation c n R₀ ω, s (typeAt R₀ u))
        (markArrayLaw μ) ω)) := by
  refine (martingale_prod_generation_of_fixedPoint μ hc R₀ hs0 hs1 hfix).submartingale
    |>.ae_tendsto_limitProcess (R := 1) fun n => ?_
  refine (eLpNorm_le_of_ae_bound (C := 1) (ae_of_all _ fun ω => ?_)).trans (by simp)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun u _ => hs0 _)]
  exact Finset.prod_le_one (fun u _ => hs0 _) fun u _ => hs1 _

end FixedPoint

end MarkedGaltonWatson
