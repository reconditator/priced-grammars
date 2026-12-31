/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.GenFun
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.CountableTypeSurvival

/-!
# The fixed points of the tree system under a Doeblin condition

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types,
bounded offspring counts (`(c R x).degree ≤ bd`), an irreducible mean kernel `M` satisfying a
Doeblin condition `M ^ n (R, S) ≥ c 𝔡(S)` and an extinction floor (`ℙ_S(extinct) ≥ q > 0` at every
type), the fixed points of the tree system `T = weightedGenFun c μ 1` in `[0, 1]^V` are exactly the
constant `1` and the extinction probabilities `R ↦ ℙ_R(extinct)`. With a finite eigenvector
`M • v = ρ • v` bounded below, `1` is the only fixed point when `ρ ≤ 1` under the floor, and the
extinction probabilities lie below `1` when `1 < ρ < ∞` under the second-moment bound of the
additive martingale, which bounded offspring counts and `v` bounded above give
(`MarkedGaltonWatson.lintegral_sq_sum_le_of_degree_le`,
`MarkedGaltonWatson.measure_extinct_lt_one_of_one_lt`).

## Main results

* `MarkedGaltonWatson.card_generation_le_pow` — under offspring counts at most `bd`, generation
  `n` has at most `bd ^ n` nodes.
* `MarkedGaltonWatson.pow_apply_le_pow_mul_measure_generationVector_ne_zero` — under offspring
  counts at most `bd`, `M ^ n (R, S) ≤ bd ^ n · ℙ_R(a type-`S` node at depth `n`)`.
* `MarkedGaltonWatson.one_sub_mul_measure_generationVector_ne_zero_le` — at a fixed point `s` of
  `T` in `[0, 1]^V`, `(1 - s S) · ℙ_R(a type-`S` node at depth `n`) ≤ 1 - s R`; no further
  hypothesis.
* `MarkedGaltonWatson.eq_one_or_eq_measure_extinct_of_fixedPoint`,
  `MarkedGaltonWatson.setOf_fixedPoint_eq` — under bounded offspring counts, an irreducible mean
  kernel with a Doeblin condition and an extinction floor, every fixed point of `T` in `[0, 1]^V`
  is `1` or `R ↦ ℙ_R(extinct)`, and these two are fixed points.
* `MarkedGaltonWatson.ae_mem_extinct_of_radius_lt_one`,
  `MarkedGaltonWatson.ae_mem_extinct_of_radius_le_one` — for a finite eigenvector
  `M • v = ρ • v` with `v ≥ a > 0`, the tree is finite almost surely when `ρ < 1`, and when
  `ρ ≤ 1` under an extinction floor.
* `MarkedGaltonWatson.eq_one_of_fixedPoint_of_radius_le_one` — under the hypotheses of the
  previous item, `1` is the only fixed point of `T` in `[0, 1]^V`; no Doeblin condition, no
  irreducibility, no bound on the offspring counts.
* `MarkedGaltonWatson.lintegral_sq_sum_le_of_degree_le` — bounded offspring counts and
  `a ≤ v ≤ b` give the second-moment bound of the additive martingale's `L²` theory.
* `MarkedGaltonWatson.measure_extinct_lt_one_of_one_lt` — under that `L²` theory at `ρ > 1`, with
  `v ≥ a > 0`, `ℙ_R(extinct) < 1` at every type.

## Modeling decisions

* The tree system is `MarkedGaltonWatson.weightedGenFun c μ 1` on `[0, ∞]^V`, its fixed points
  in `[0, 1]^V` are the `s ≤ 1` with `T s = s`, and the extinction probabilities are the measures
  `markArrayLaw μ (Extinct c R)` in `[0, ∞]` (their least fixed point,
  `MarkedGaltonWatson.measure_extinct`).
* The Doeblin condition is `NonnegKernel.IsDoeblin` of the mean kernel
  `MultitypeGaltonWatson.meanKernel (offspringLaw c μ)`, with any probability `𝔡`; a hub `o` is
  the case `𝔡 = δ_o`. Irreducibility is `NonnegKernel.IsIrreducible`.
* The extinction floor is stated on extinction probabilities, as in
  `MarkedGaltonWatson.ae_mem_extinct_of_frequently_card_generation_le`.

## Scope

* The dichotomy uses all four hypotheses: bounded offspring counts and the Doeblin condition give
  a uniform bound `s ≤ 1 - δ` from `s < 1` at one type, irreducibility carries `s < 1` at
  one type to the Doeblin law's support, and the floor makes the generations grow without bound
  on survival. No statement is made here without them; whether each is needed is not settled in
  this module.
* The eigenvector statements assume `v` bounded below and finite; the case `ρ = 1` also assumes
  the floor.

## Tags

branching process, fixed point, generating function, extinction probability, Doeblin condition,
countably many types
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-! ### Bounded offspring counts -/

omit [∀ R, MeasurableSpace (P R)] in
/-- **Generations under bounded offspring counts**: if every node has at most `bd` children,
generation `n` has at most `bd ^ n` nodes. -/
theorem card_generation_le_pow {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd) (n : ℕ) (R₀ : V)
    (ω : Sample P) : (generation c n R₀ ω).card ≤ bd ^ n := by
  induction n generalizing R₀ ω with
  | zero => simp
  | succ n ih =>
    rw [Finset.card_eq_sum_ones, sum_generation_succ]
    calc ∑ s ∈ slots (c R₀ (ω [] R₀)), ∑ _v ∈ generation c n s.1 (shift [s] ω), 1
        = ∑ s ∈ slots (c R₀ (ω [] R₀)), (generation c n s.1 (shift [s] ω)).card :=
          Finset.sum_congr rfl fun s _ => (Finset.card_eq_sum_ones _).symm
      _ ≤ ∑ _s ∈ slots (c R₀ (ω [] R₀)), bd ^ n := Finset.sum_le_sum fun s _ => ih _ _
      _ = (slots (c R₀ (ω [] R₀))).card * bd ^ n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ bd * bd ^ n := by
          gcongr
          rw [Finset.card_eq_sum_ones, sum_slots (g := fun _ => 1)]
          have h := hbd R₀ (ω [] R₀)
          rw [Finsupp.degree_apply] at h
          simpa [Finsupp.sum] using h
      _ = bd ^ (n + 1) := by ring

omit [∀ R, MeasurableSpace (P R)] in
/-- A type-`S` count of generation `n` is at most the size of the generation. -/
theorem generationVector_apply_le_card (n : ℕ) (R₀ S : V) (ω : Sample P) :
    generationVector c n R₀ ω S ≤ (generation c n R₀ ω).card := by
  classical
  rw [generationVector, Finsupp.finsetSum_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun u _ => by
    rw [Finsupp.single_apply]
    split_ifs <;> omega

/-- The event that generation `n` has a type-`S` node is measurable. -/
theorem measurableSet_generationVector_apply_ne_zero [Countable V] (hc : MeasurableChildren c)
    (n : ℕ) (R₀ S : V) :
    MeasurableSet {ω : Sample P | generationVector c n R₀ ω S ≠ 0} := by
  classical
  have h : Measurable fun ω : Sample P => generationVector c n R₀ ω S := by
    simp_rw [generationVector, Finsupp.finsetSum_apply]
    exact measurable_sum_generation hc n R₀ fun _ => measurable_const
  exact (h (measurableSet_singleton 0)).compl

/-- **A positive mean entry is seen with positive probability**: under offspring counts at most
`bd`, `M ^ n (R₀, S) ≤ bd ^ n · ℙ_{R₀}(generation `n` has a type-`S` node)`. Here `M` is the mean
kernel and every `μ R` is a probability law. -/
theorem pow_apply_le_pow_mul_measure_generationVector_ne_zero [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd) (n : ℕ)
    (R₀ S : V) :
    (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) ^ n) R₀ S ≤
      (bd : ℝ≥0∞) ^ n * markArrayLaw μ {ω | generationVector c n R₀ ω S ≠ 0} := by
  have hE : MeasurableSet {ω : Sample P | generationVector c n R₀ ω S ≠ 0} :=
    (measurableSet_generationVector_apply_ne_zero hc n R₀ S)
  rw [← lintegral_generationVector μ hc n R₀ S, ← lintegral_indicator_const hE]
  refine lintegral_mono fun ω => ?_
  by_cases h : generationVector c n R₀ ω S = 0
  · simp [h]
  · rw [Set.indicator_of_mem (show ω ∈ {ω | generationVector c n R₀ ω S ≠ 0} from h)]
    calc ((generationVector c n R₀ ω S : ℕ) : ℝ≥0∞)
        ≤ ((bd ^ n : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (generationVector_apply_le_card n R₀ S ω).trans
            (card_generation_le_pow hbd n R₀ ω)
      _ = (bd : ℝ≥0∞) ^ n := by push_cast; rfl

/-! ### A fixed point at most one -/

/-- At a fixed point `s` of the tree system, the product of `s` over generation `n` has mean `s R₀`.
Here every `μ R` is a probability law. -/
theorem lintegral_prod_generation_of_fixedPoint [Countable V] (hc : MeasurableChildren c)
    {s : V → ℝ≥0∞} (hs : weightedGenFun c μ 1 s = s) (n : ℕ) (R₀ : V) :
    ∫⁻ ω, ∏ u ∈ generation c n R₀ ω, s (typeAt R₀ u) ∂markArrayLaw μ = s R₀ := by
  have h := lintegral_prod_weight_mul_prod_generation μ hc (w := 1) (fun _ => measurable_const)
    s n R₀
  simp only [Pi.one_apply, prod_const_one, one_mul] at h
  rw [h, Function.iterate_fixed hs]

/-- **A fixed point bounded by one propagates**: at a fixed point `s ≤ 1` of the tree system,
`(1 - s S) · ℙ_{R₀}(generation `n` has a type-`S` node) ≤ 1 - s R₀`. Here every `μ R` is a
probability law. -/
theorem one_sub_mul_measure_generationVector_ne_zero_le [Countable V]
    (hc : MeasurableChildren c) {s : V → ℝ≥0∞} (hs1 : s ≤ 1) (hs : weightedGenFun c μ 1 s = s)
    (n : ℕ) (R₀ S : V) :
    (1 - s S) * markArrayLaw μ {ω | generationVector c n R₀ ω S ≠ 0} ≤ 1 - s R₀ := by
  classical
  set E := {ω : Sample P | generationVector c n R₀ ω S ≠ 0} with hEdef
  have hE : MeasurableSet E := (measurableSet_generationVector_apply_ne_zero hc n R₀ S)
  set g : Sample P → ℝ≥0∞ := fun ω => ∏ u ∈ generation c n R₀ ω, s (typeAt R₀ u) with hg
  have hgm : Measurable g :=
    measurable_prod_generation hc n R₀ fun _ => measurable_const
  have hg1 : ∀ ω, g ω ≤ 1 := fun ω => Finset.prod_le_one' fun u _ => hs1 _
  have hpt : ∀ ω, E.indicator (fun _ => 1 - s S) ω ≤ 1 - g ω := fun ω => by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hω' : generationVector c n R₀ ω S ≠ 0 := hω
      obtain ⟨u, hu, hut⟩ : ∃ u ∈ generation c n R₀ ω, typeAt R₀ u = S := by
        by_contra hne
        push Not at hne
        apply hω'
        rw [generationVector, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun u hu => by simp [hne u hu]
      refine tsub_le_tsub_left ?_ 1
      calc g ω = s (typeAt R₀ u) * ∏ w ∈ (generation c n R₀ ω).erase u, s (typeAt R₀ w) :=
            (Finset.mul_prod_erase _ _ hu).symm
        _ ≤ s (typeAt R₀ u) * 1 := by gcongr; exact Finset.prod_le_one' fun w _ => hs1 _
        _ = s S := by rw [mul_one, hut]
    · simp [hω]
  calc (1 - s S) * markArrayLaw μ E = ∫⁻ ω, E.indicator (fun _ => 1 - s S) ω ∂markArrayLaw μ := by
        rw [lintegral_indicator_const hE]
    _ ≤ ∫⁻ ω, (1 - g ω) ∂markArrayLaw μ := lintegral_mono hpt
    _ = 1 - s R₀ := by
        have h := lintegral_sub (μ := markArrayLaw μ) (f := fun _ => (1 : ℝ≥0∞)) hgm
          (ne_top_of_le_ne_top (by simp) (lintegral_mono hg1)) (ae_of_all _ hg1)
        simp only [lintegral_const, measure_univ, mul_one] at h
        rw [h, lintegral_prod_generation_of_fixedPoint μ hc hs]

/-- **A uniform bound below one under a Doeblin condition**: under offspring counts at most `bd`, an
irreducible mean kernel with a Doeblin condition, a fixed point `s ≤ 1` of the tree system other
than `1` lies uniformly below `1`: `s R ≤ r` at every type for some `r < 1`. Here every `μ R` is a
probability law. -/
theorem exists_lt_one_forall_le_of_fixedPoint [Countable V] (hc : MeasurableChildren c)
    {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (hirr : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsIrreducible)
    {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin nD cD 𝔡)
    {s : V → ℝ≥0∞} (hs1 : s ≤ 1) (hs : weightedGenFun c μ 1 s = s) (hne : s ≠ 1) :
    ∃ r < 1, ∀ R, s R ≤ r := by
  set M := MultitypeGaltonWatson.meanKernel (offspringLaw c μ) with hM
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, s R₁ ≠ 1 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hR₁' : s R₁ < 1 := lt_of_le_of_ne (hs1 R₁) hR₁
  obtain ⟨o, ho⟩ := 𝔡.support_nonempty
  have ho' : 𝔡 o ≠ 0 := (PMF.mem_support_iff 𝔡 o).1 ho
  obtain ⟨k, hk⟩ := hirr.exists_pow_apply_ne_zero o R₁
  -- `s o < 1`
  have hPk : markArrayLaw μ {ω | generationVector c k o ω R₁ ≠ 0} ≠ 0 := by
    intro h0
    apply hk
    have := pow_apply_le_pow_mul_measure_generationVector_ne_zero μ hc hbd k o R₁
    rw [h0, mul_zero] at this
    exact le_antisymm this bot_le
  have hso : 1 - s o ≠ 0 := by
    intro h0
    have h := one_sub_mul_measure_generationVector_ne_zero_le μ hc hs1 hs k o R₁
    rw [h0] at h
    exact mul_ne_zero (tsub_pos_of_lt hR₁').ne' hPk (le_antisymm h bot_le)
  -- the uniform bound below one through the Doeblin condition at `o`
  set δ := (1 - s o) * (cD * 𝔡 o) / (bd : ℝ≥0∞) ^ nD with hδ
  have hδpos : 0 < δ := by
    refine ENNReal.div_pos_iff.2 ⟨mul_ne_zero hso (mul_ne_zero hD.2.1.ne' ho'), ?_⟩
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top bd)
  have hδR : ∀ R, δ ≤ 1 - s R := fun R => by
    refine ENNReal.div_le_of_le_mul ?_
    calc (1 - s o) * (cD * 𝔡 o) ≤ (1 - s o) * (M ^ nD) R o := by gcongr; exact hD.2.2 R o
      _ ≤ (1 - s o) * ((bd : ℝ≥0∞) ^ nD *
            markArrayLaw μ {ω | generationVector c nD R ω o ≠ 0}) := by
          gcongr; exact pow_apply_le_pow_mul_measure_generationVector_ne_zero μ hc hbd nD R o
      _ = (bd : ℝ≥0∞) ^ nD * ((1 - s o) *
            markArrayLaw μ {ω | generationVector c nD R ω o ≠ 0}) := by ring
      _ ≤ (bd : ℝ≥0∞) ^ nD * (1 - s R) := by
          gcongr; exact one_sub_mul_measure_generationVector_ne_zero_le μ hc hs1 hs nD R o
      _ = (1 - s R) * (bd : ℝ≥0∞) ^ nD := mul_comm _ _
  refine ⟨1 - δ, ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδpos.ne', fun R => ?_⟩
  calc s R = 1 - (1 - s R) := (ENNReal.sub_sub_cancel ENNReal.one_ne_top (hs1 R)).symm
    _ ≤ 1 - δ := tsub_le_tsub_left (hδR R) 1

/-- On survival, under an extinction floor, the generations grow without bound almost surely. Here
every `μ R` is a probability law. -/
theorem ae_tendsto_card_generation_of_notMem_extinct [Countable V] (hc : MeasurableChildren c)
    {q : ℝ} (hq : 0 < q) (hfloor : ∀ S, q ≤ (markArrayLaw μ).real (Extinct c S)) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, ω ∉ Extinct c R₀ →
      Tendsto (fun n => (generation c n R₀ ω).card) atTop atTop := by
  filter_upwards [ae_mem_extinct_of_frequently_card_generation_le μ hc hq hfloor R₀]
    with ω hext hne
  refine tendsto_atTop.2 fun K => ?_
  by_contra hK'
  refine hne (hext K ?_)
  simp only [eventually_atTop, not_exists, not_forall, not_le] at hK'
  exact frequently_atTop.2 fun N => by
    obtain ⟨n, hn, hlt⟩ := hK' N
    exact ⟨n, hn, by omega⟩

/-- **The fixed points of the tree system under a Doeblin condition**: under offspring counts at
most `bd`, an irreducible mean kernel with a Doeblin condition and an extinction floor, a fixed
point `s ≤ 1` of the tree system is `1` or the vector of extinction probabilities. Here every `μ R`
is a probability law. -/
theorem eq_one_or_eq_measure_extinct_of_fixedPoint [Countable V] (hc : MeasurableChildren c)
    {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (hirr : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsIrreducible)
    {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin nD cD 𝔡)
    {q : ℝ} (hq : 0 < q) (hfloor : ∀ S, q ≤ (markArrayLaw μ).real (Extinct c S))
    {s : V → ℝ≥0∞} (hs1 : s ≤ 1) (hs : weightedGenFun c μ 1 s = s) :
    s = 1 ∨ s = fun R => markArrayLaw μ (Extinct c R) := by
  classical
  by_cases hne : s = 1
  · exact Or.inl hne
  refine Or.inr (funext fun R₀ => ?_)
  obtain ⟨r, hr1, hsr⟩ := exists_lt_one_forall_le_of_fixedPoint μ hc hbd hirr hD hs1 hs hne
  set g : ℕ → Sample P → ℝ≥0∞ := fun n ω => ∏ u ∈ generation c n R₀ ω, s (typeAt R₀ u) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    measurable_prod_generation hc n R₀ fun _ => measurable_const
  have hlim : ∀ᵐ ω ∂markArrayLaw μ,
      Tendsto (fun n => g n ω) atTop (𝓝 ((Extinct c R₀).indicator 1 ω)) := by
    filter_upwards [ae_tendsto_card_generation_of_notMem_extinct μ hc hq hfloor R₀]
      with ω hcard
    by_cases hω : ω ∈ Extinct c R₀
    · obtain ⟨N, hN⟩ := hω
      rw [Set.indicator_of_mem (show ω ∈ Extinct c R₀ from ⟨N, hN⟩), Pi.one_apply]
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      simp [hg, generation_eq_empty_of_le hn hN]
    · rw [Set.indicator_of_notMem hω]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr1).comp (hcard hω))
        (fun n => bot_le) fun n => ?_
      calc g n ω ≤ ∏ _u ∈ generation c n R₀ ω, r := Finset.prod_le_prod' fun u _ => hsr _
        _ = r ^ (generation c n R₀ ω).card := Finset.prod_const r
  have h := tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞)) hgm
    (fun n => ae_of_all _ fun ω => Finset.prod_le_one' fun u _ => hs1 _) (by simp) hlim
  simp only [hg, lintegral_prod_generation_of_fixedPoint μ hc hs] at h
  rw [lintegral_indicator_one (measurableSet_extinct hc R₀)] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- The constant `1` is a fixed point of the tree system. Here every `μ R` is a probability law. -/
theorem weightedGenFun_one_one : weightedGenFun c μ 1 1 = 1 := by
  funext R
  simp [weightedGenFun_apply]

/-- The extinction probabilities are a fixed point of the tree system in `[0, 1]^V`. Here every
`μ R` is a probability law. -/
theorem weightedGenFun_measure_extinct [Countable V] (hc : MeasurableChildren c) :
    weightedGenFun c μ 1 (fun R => markArrayLaw μ (Extinct c R)) =
      fun R => markArrayLaw μ (Extinct c R) := by
  simp_rw [measure_extinct μ hc]
  exact OrderHom.map_lfp _

/-- **The fixed points of the tree system in `[0, 1]^V` are exactly `1` and the extinction
probabilities**, under offspring counts at most `bd`, an irreducible mean kernel with a Doeblin
condition and an extinction floor. Here every `μ R` is a probability law. -/
theorem setOf_fixedPoint_eq [Countable V] (hc : MeasurableChildren c)
    {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (hirr : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsIrreducible)
    {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin nD cD 𝔡)
    {q : ℝ} (hq : 0 < q) (hfloor : ∀ S, q ≤ (markArrayLaw μ).real (Extinct c S)) :
    {s : V → ℝ≥0∞ | s ≤ 1 ∧ weightedGenFun c μ 1 s = s} =
      {1, fun R => markArrayLaw μ (Extinct c R)} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h => eq_one_or_eq_measure_extinct_of_fixedPoint μ hc hbd hirr hD hq hfloor h.1 h.2,
    ?_⟩
  rintro (rfl | rfl)
  · exact ⟨le_rfl, weightedGenFun_one_one μ⟩
  · exact ⟨fun R => prob_le_one, weightedGenFun_measure_extinct μ hc⟩

/-! ### At an eigenvalue at most one -/

/-- **Below rate one the tree is finite**: for a finite eigenvector `M • v = ρ • v` with `v ≥ a > 0`
and `ρ < 1`, the tree is finite almost surely; no floor, no bound on the offspring counts. Here `M`
is the mean kernel and every `μ R` is a probability law. -/
theorem ae_mem_extinct_of_radius_lt_one [Countable V] (hc : MeasurableChildren c)
    {v : V → ℝ≥0∞} {ρ : ℝ≥0∞}
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤) {a : ℝ≥0∞} (ha : 0 < a) (hva : ∀ S, a ≤ v S) (hρ : ρ < 1)
    (R₀ : V) : ∀ᵐ ω ∂markArrayLaw μ, ω ∈ Extinct c R₀ := by
  classical
  rw [ae_iff]
  set E := {ω : Sample P | ¬ ω ∈ Extinct c R₀}
  have hle : ∀ n, a * markArrayLaw μ E ≤ ρ ^ n * v R₀ := fun n => by
    have hEn : E ⊆ {ω | generation c n R₀ ω ≠ ∅} := fun ω hω h0 => hω ⟨n, h0⟩
    have hmn : MeasurableSet {ω : Sample P | generation c n R₀ ω ≠ ∅} :=
      (filtration.le n _ (measurableSet_generation_eq hc n R₀ ∅)).compl
    calc a * markArrayLaw μ E ≤ a * markArrayLaw μ {ω | generation c n R₀ ω ≠ ∅} := by
          gcongr
      _ = ∫⁻ ω, {ω | generation c n R₀ ω ≠ ∅}.indicator (fun _ => a) ω ∂markArrayLaw μ := by
          rw [lintegral_indicator_const hmn]
      _ ≤ ∫⁻ ω, ∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u) ∂markArrayLaw μ := by
          refine lintegral_mono fun ω => ?_
          by_cases h : generation c n R₀ ω = ∅
          · simp [h]
          · rw [Set.indicator_of_mem (show ω ∈ {ω | generation c n R₀ ω ≠ ∅} from h)]
            obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 h
            exact (hva _).trans (Finset.single_le_sum (f := fun u => v (typeAt R₀ u))
              (fun _ _ => bot_le) hu)
      _ = ρ ^ n * v R₀ := lintegral_sum_generation_of_eigen μ hc hv n R₀
  have hlim : Tendsto (fun n => ρ ^ n * v R₀) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ)
      (Or.inr (hvtop R₀))
  have h0 : a * markArrayLaw μ E = 0 := le_antisymm (ge_of_tendsto' hlim hle) bot_le
  exact (mul_eq_zero.1 h0).resolve_left ha.ne'

/-- **At rate at most one the tree is finite**: for a finite eigenvector `M • v = ρ • v` with
`v ≥ a > 0`, `ρ ≤ 1` and an extinction floor, the tree is finite almost surely. Here `M` is the mean
kernel and every `μ R` is a probability law. -/
theorem ae_mem_extinct_of_radius_le_one [Countable V] (hc : MeasurableChildren c)
    {v : V → ℝ≥0∞} {ρ : ℝ≥0∞}
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤) {a : ℝ≥0∞} (ha : 0 < a) (hva : ∀ S, a ≤ v S) (hρ : ρ ≤ 1)
    {q : ℝ} (hq : 0 < q) (hfloor : ∀ S, q ≤ (markArrayLaw μ).real (Extinct c S)) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, ω ∈ Extinct c R₀ := by
  rcases hρ.lt_or_eq with hlt | rfl
  · exact ae_mem_extinct_of_radius_lt_one μ hc hv hvtop ha hva hlt R₀
  · rw [one_smul] at hv
    exact ae_mem_extinct_of_eigen_one μ hc hv hvtop ha hva hq hfloor R₀

/-- **At rate at most one, `1` is the only fixed point**: for a finite eigenvector `M • v = ρ • v`
with `v ≥ a > 0`, `ρ ≤ 1` and an extinction floor, the only fixed point of the tree system in
`[0, 1]^V` is `1`. Here `M` is the mean kernel and every `μ R` is a probability law. -/
theorem eq_one_of_fixedPoint_of_radius_le_one [Countable V] (hc : MeasurableChildren c)
    {v : V → ℝ≥0∞} {ρ : ℝ≥0∞}
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤) {a : ℝ≥0∞} (ha : 0 < a) (hva : ∀ S, a ≤ v S) (hρ : ρ ≤ 1)
    {q : ℝ} (hq : 0 < q) (hfloor : ∀ S, q ≤ (markArrayLaw μ).real (Extinct c S))
    {s : V → ℝ≥0∞} (hs1 : s ≤ 1) (hs : weightedGenFun c μ 1 s = s) : s = 1 := by
  refine le_antisymm hs1 fun R => ?_
  have hext : markArrayLaw μ (Extinct c R) = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_extinct hc R)]
    exact ae_iff.1 (ae_mem_extinct_of_radius_le_one μ hc hv hvtop ha hva hρ hq hfloor R)
  rw [Pi.one_apply, ← hext, measure_extinct μ hc]
  exact OrderHom.lfp_le_fixed _ hs R

/-! ### Above rate one -/

/-- **Bounded offspring counts give the second-moment bound** of the additive martingale: under
offspring counts at most `bd` and `a ≤ v ≤ b` with `0 < a < ∞`,
`∫ (∑_S c R x S v S)² dμ_R ≤ (ρ v R)² + K v R` with `K = (bd b)² / a`. Here every `μ R` is a
probability law. -/
theorem lintegral_sq_sum_le_of_degree_le {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    {v : V → ℝ≥0∞} {a b : ℝ≥0∞} (ha : 0 < a) (hat : a ≠ ⊤) (hva : ∀ S, a ≤ v S)
    (hvb : ∀ S, v S ≤ b) (ρ : ℝ≥0∞) (R : V) :
    ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤
      (ρ * v R) ^ 2 + ((bd : ℝ≥0∞) * b) ^ 2 / a * v R := by
  have hpt : ∀ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ≤ ((bd : ℝ≥0∞) * b) ^ 2 := fun x => by
    gcongr
    calc ∑' S, (c R x S : ℝ≥0∞) * v S ≤ ∑' S, (c R x S : ℝ≥0∞) * b :=
          ENNReal.tsum_le_tsum fun S => by gcongr; exact hvb S
      _ = (∑' S, (c R x S : ℝ≥0∞)) * b := ENNReal.tsum_mul_right
      _ ≤ (bd : ℝ≥0∞) * b := by
          rw [Finsupp.tsum_natCast_eq_degree]
          gcongr
          exact_mod_cast hbd R x
  calc ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤ ∫⁻ _x, ((bd : ℝ≥0∞) * b) ^ 2 ∂μ R :=
        lintegral_mono hpt
    _ = ((bd : ℝ≥0∞) * b) ^ 2 / a * a := by
        rw [lintegral_const, measure_univ, mul_one, ENNReal.div_mul_cancel ha.ne' hat]
    _ ≤ ((bd : ℝ≥0∞) * b) ^ 2 / a * v R := by gcongr; exact hva R
    _ ≤ (ρ * v R) ^ 2 + ((bd : ℝ≥0∞) * b) ^ 2 / a * v R := le_add_self

/-- **Above rate one the tree survives with positive probability**: under the hypotheses of
`MarkedGaltonWatson.limitProcess_sum_generation_div_eq_zero_ae_eq_extinct` (a finite eigenvector
`M • v = ρ • v` with `1 < ρ < ∞` and `v ≥ a > 0`, the second-moment bound with `K < ∞`),
`ℙ_{R₀}(extinct) < 1`. Here `M` is the mean kernel and every `μ R` is a probability law. -/
theorem measure_extinct_lt_one_of_one_lt [Countable V] (hc : MeasurableChildren c)
    {v : V → ℝ≥0∞} {ρ K : ℝ≥0∞}
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤)
    (h2 : ∀ R, ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤ (ρ * v R) ^ 2 + K * v R)
    (hK : K ≠ ⊤) (hρ1 : 1 < ρ) (hρtop : ρ ≠ ⊤) {a : ℝ≥0∞} (ha : 0 < a) (hva : ∀ S, a ≤ v S)
    (R₀ : V) :
    markArrayLaw μ (Extinct c R₀) < 1 := by
  set W := filtration.limitProcess
    (fun n ω => ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal)
    (markArrayLaw μ) with hW
  have hZ := limitProcess_sum_generation_div_eq_zero_ae_eq_extinct μ hc hv hvtop h2 hK hρ1 hρtop
    ha hva R₀
  have hmean := integral_limitProcess_sum_generation_div μ hc hv hvtop h2 hK hρ1 hρtop R₀
  refine lt_of_le_of_ne prob_le_one fun h1 => ?_
  have h0 : W =ᵐ[markArrayLaw μ] 0 := by
    have hfull : markArrayLaw μ {ω | W ω = 0} = 1 := by rw [measure_congr hZ, h1]
    have hc0 : markArrayLaw μ {ω | W ω = 0}ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff ?_]
      · exact hfull
      · exact (Filtration.stronglyMeasurable_limitProcess.mono
          (iSup_le fun n => filtration.le n)).measurable (measurableSet_singleton 0)
    exact measure_eq_zero_iff_ae_notMem.1 hc0 |>.mono fun ω hω => by simpa using hω
  rw [← hW, integral_congr_ae h0] at hmean
  simp only [Pi.zero_apply, integral_zero] at hmean
  have hpos : 0 < (v R₀).toReal := ENNReal.toReal_pos (ha.trans_le (hva R₀)).ne' (hvtop R₀)
  linarith

end MarkedGaltonWatson
