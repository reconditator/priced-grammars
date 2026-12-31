/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Multiplicative
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum
import PricedGrammars.Classical.Topology.NatCastLimit

/-!
# The limit of the generation sizes when the mean offspring is at most one

For the marked Galton–Watson process with countably many types whose mean kernel `M` does not
increase the constant `1` (`M • 1 ≤ 1`: every type has at most one child in mean), the generation
size `|Z_n|` from a root is a nonnegative supermartingale for the filtration by depth, bounded in
`L¹` by one. It converges almost surely, and being integer valued it is eventually constant: the
limit `N_∞ := lim_n |Z_n|` exists almost surely and is finite. For every `s ∈ [0, 1]` the products
`s^{|Z_n|}` therefore converge almost surely, and their limit `s^{N_∞}` is a multiplicative
functional: almost surely it is the product of its values at the subtrees of the root's children.

## Main results

* `MarkedGaltonWatson.isMultiplicative_prodGenerationLimit_of_ae_tendsto` — for `s ≤ 1`, if the
  products of `s` over the generations converge almost surely from every root, their upper limit
  is multiplicative (no fixed-point hypothesis).
* `MarkedGaltonWatson.supermartingale_card_generation` — with `M • 1 ≤ 1` and countably many types,
  `|Z_n|` is a supermartingale.
* `MarkedGaltonWatson.ae_exists_forall_ge_card_generation_eq` — under the same hypotheses, almost
  surely `|Z_n|` is eventually constant.
* `MarkedGaltonWatson.tendsto_prod_generation_const_of_forall_ge` — where `|Z_n|` settles at
  `N_∞`, the limit of `s^{|Z_n|}` is `s^{N_∞}`.
* `MarkedGaltonWatson.isMultiplicative_prodGenerationLimit_const` — for `s ∈ [0, 1]` the limit of
  `s^{|Z_n|}` is multiplicative.

## Modeling decisions

* The generation size is the cardinality of the finite set of addresses of generation `n`
  (`MarkedGaltonWatson.generation`); the supermartingale is its real cast.
* The limit `s^{N_∞}` is `MarkedGaltonWatson.prodGenerationLimit c (fun _ => s)`, the upper limit
  of the products, defined everywhere; it is the limit wherever `|Z_n|` is eventually constant.

## Scope

* The hypothesis `M • 1 ≤ 1` is what makes `|Z_n|` a supermartingale; without it no limit is
  claimed.
* Nothing is said about the law of `N_∞`.

## Tags

Galton–Watson process, generation size, supermartingale, almost sure convergence, multiplicative
functional
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology

open scoped ENNReal

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-! ### Multiplicativity of a convergent product -/

/-- **The limit of convergent generation products is multiplicative**: for `s ≤ 1`, if from every
root the products of `s` over the generations converge almost surely (to their upper limit), then
that limit is a multiplicative functional. No fixed-point hypothesis is needed. Here every `μ R` is
a probability law. -/
theorem isMultiplicative_prodGenerationLimit_of_ae_tendsto [Countable V] {s : V → ℝ≥0∞}
    (hs : ∀ S, s S ≤ 1)
    (h : ∀ R, ∀ᵐ ω ∂markArrayLaw μ, Tendsto (fun n => ∏ u ∈ generation c n R ω, s (typeAt R u))
      atTop (𝓝 (prodGenerationLimit c s R ω))) :
    IsMultiplicative c μ (prodGenerationLimit c s) := by
  intro R
  have hall : ∀ᵐ ω ∂markArrayLaw μ, ∀ x : V × ℕ,
      Tendsto (fun n => ∏ u ∈ generation c n x.1 (shift [x] ω), s (typeAt x.1 u)) atTop
        (𝓝 (prodGenerationLimit c s x.1 (shift [x] ω))) := by
    rw [ae_all_iff]
    intro x
    exact (measurePreserving_shift μ [x]).quasiMeasurePreserving.ae (h x.1)
  filter_upwards [h R, hall] with ω hR hx
  refine tendsto_nhds_unique (hR.comp (tendsto_add_atTop_nat 1)) ?_
  have h' := ENNReal.tendsto_finsetProd_of_ne_top (slots (c R (ω [] R))) (fun x _ => hx x)
    fun x _ => ne_top_of_le_ne_top ENNReal.one_ne_top (prodGenerationLimit_le_one hs _ _)
  refine h'.congr fun n => ?_
  rw [Function.comp_apply, prod_generation_succ]
  rfl

/-! ### The generation size as a supermartingale -/

omit [∀ R, MeasurableSpace (P R)] in
/-- The generation size, read in `[0, ∞]`, as a sum of ones. -/
theorem card_generation_eq_sum (n : ℕ) (R₀ : V) (ω : Sample P) :
    ((generation c n R₀ ω).card : ℝ≥0∞) = ∑ u ∈ generation c n R₀ ω, (1 : V → ℝ≥0∞) (typeAt R₀ u) :=
  by simp

/-- The generation size is known at depth `n`. -/
theorem measurable_card_generation [Countable V] (hc : MeasurableChildren c) (n : ℕ) (R₀ : V) :
    Measurable[filtration n] fun ω : Sample P => ((generation c n R₀ ω).card : ℝ≥0∞) :=
  measurable_apply_of_measurableSet_eq (Z := fun _ : Sample P => ()) measurable_const
    (measurableSet_generation_eq hc n R₀) (F := fun t (_ : Unit) => (t.card : ℝ≥0∞))
    fun _ => measurable_const

/-- **One step of the generation size under `M • 1 ≤ 1`**: for `g ≥ 0` known at depth `n`,
`𝔼[g·|Z_{n+1}|] ≤ 𝔼[g·|Z_n|]`. Here `M` is the mean kernel and every `μ R` is a probability law. -/
theorem lintegral_mul_card_generation_succ_le [Countable V] (hc : MeasurableChildren c)
    (hM : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • (1 : V → ℝ≥0∞) ≤ 1) (n : ℕ)
    (R₀ : V) {g : Sample P → ℝ≥0∞} (hg : Measurable[filtration n] g) :
    ∫⁻ ω, g ω * ((generation c (n + 1) R₀ ω).card : ℝ≥0∞) ∂markArrayLaw μ ≤
      ∫⁻ ω, g ω * ((generation c n R₀ ω).card : ℝ≥0∞) ∂markArrayLaw μ := by
  simp only [card_generation_eq_sum]
  rw [lintegral_mul_sum_generation_succ μ hc n R₀ hg]
  exact lintegral_mono fun ω => mul_le_mul' le_rfl (Finset.sum_le_sum fun u _ => hM _)

/-- **The mean generation size is at most one** under `M • 1 ≤ 1`. Here `M` is the mean kernel and
every `μ R` is a probability law. -/
theorem lintegral_card_generation_le_one [Countable V] (hc : MeasurableChildren c)
    (hM : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • (1 : V → ℝ≥0∞) ≤ 1) (n : ℕ)
    (R₀ : V) : ∫⁻ ω, ((generation c n R₀ ω).card : ℝ≥0∞) ∂markArrayLaw μ ≤ 1 := by
  induction n with
  | zero => simp [generation_zero]
  | succ n ih =>
    have h := lintegral_mul_card_generation_succ_le μ hc hM n R₀
      (g := fun _ => 1) (@measurable_const _ _ _ (filtration n) _)
    simp only [one_mul] at h
    exact h.trans ih

/-- **The generation size is a supermartingale** under `M • 1 ≤ 1`, for the filtration by depth.
Here `M` is the mean kernel and every `μ R` is a probability law. -/
theorem supermartingale_card_generation [Countable V] (hc : MeasurableChildren c)
    (hM : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • (1 : V → ℝ≥0∞) ≤ 1) (R₀ : V) :
    Supermartingale (fun n ω => ((generation c n R₀ ω).card : ℝ)) filtration
      (markArrayLaw μ) := by
  set X : ℕ → Sample P → ℝ≥0∞ := fun n ω => ((generation c n R₀ ω).card : ℝ≥0∞) with hX
  have hXm : ∀ n, Measurable[filtration n] (X n) := fun n => measurable_card_generation hc n R₀
  have hreal : ∀ n ω, ((generation c n R₀ ω).card : ℝ) = (X n ω).toReal := fun n ω => by simp [X]
  have hint : ∀ n, Integrable (fun ω => (X n ω).toReal) (markArrayLaw μ) := fun n =>
    integrable_toReal_of_lintegral_ne_top ((hXm n).mono (filtration.le n) le_rfl).aemeasurable
      (ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_card_generation_le_one μ hc hM n R₀))
  simp_rw [hreal]
  refine supermartingale_of_setIntegral_succ_le
    (fun n => (hXm n).ennreal_toReal.stronglyMeasurable) hint fun n s hs => ?_
  have hs' := filtration.le n s hs
  rw [integral_toReal ((hXm n).mono (filtration.le n) le_rfl).aemeasurable.restrict
      (ae_of_all _ fun ω => ENNReal.natCast_lt_top _),
    integral_toReal ((hXm (n + 1)).mono (filtration.le _) le_rfl).aemeasurable.restrict
      (ae_of_all _ fun ω => ENNReal.natCast_lt_top _)]
  have e : ∀ k, ∫⁻ ω in s, X k ω ∂markArrayLaw μ =
      ∫⁻ ω, s.indicator 1 ω * X k ω ∂markArrayLaw μ := fun k => by
    rw [← lintegral_indicator hs']
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ s <;> simp [h]
  have hgs : Measurable[filtration n] (s.indicator (1 : Sample P → ℝ≥0∞)) :=
    Measurable.indicator (@measurable_const _ _ _ (filtration n) _) hs
  refine ENNReal.toReal_mono ?_ ?_
  · rw [e]
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (lintegral_mono fun ω => ?_)
      (lintegral_card_generation_le_one μ hc hM n R₀))
    by_cases h : ω ∈ s <;> simp [h, X]
  · rw [e, e]
    exact lintegral_mul_card_generation_succ_le μ hc hM n R₀ hgs

/-- **The generation size is eventually constant almost surely** under `M • 1 ≤ 1`: the limit
`N_∞ = lim_n |Z_n|` exists and is finite. Here `M` is the mean kernel and every `μ R` is a
probability law. -/
theorem ae_exists_forall_ge_card_generation_eq [Countable V] (hc : MeasurableChildren c)
    (hM : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • (1 : V → ℝ≥0∞) ≤ 1) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, ∃ N, ∀ n ≥ N,
      (generation c n R₀ ω).card = (generation c N R₀ ω).card := by
  have hsub := (supermartingale_card_generation μ hc hM R₀).neg
  have hbdd : ∀ n, eLpNorm ((-(fun n ω => ((generation c n R₀ ω).card : ℝ))) n) 1
      (markArrayLaw μ) ≤ ((1 : NNReal) : ℝ≥0∞) := fun n => by
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_enorm, ENNReal.coe_one]
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_))
      (lintegral_card_generation_le_one μ hc hM n R₀)
    simp
  filter_upwards [hsub.ae_tendsto_limitProcess hbdd] with ω hω
  have h2 : Tendsto (fun n => ((generation c n R₀ ω).card : ℝ)) atTop
      (𝓝 (-(filtration.limitProcess (-(fun n ω => ((generation c n R₀ ω).card : ℝ)))
        (markArrayLaw μ) ω))) := by
    simpa using hω.neg
  exact Nat.exists_forall_ge_eq_of_tendsto_cast h2

omit [∀ R, MeasurableSpace (P R)] in
/-- **Where the generation sizes settle, `s^{|Z_n|}` converges to `s^{N_∞}`**: if `|Z_n|` equals
`|Z_N|` from `N` on, the products of a constant `s` over the generations tend to `s^{|Z_N|}`, which
is then their upper limit. -/
theorem tendsto_prod_generation_const_of_forall_ge {s : ℝ≥0∞} {R₀ : V} {ω : Sample P} {N : ℕ}
    (hN : ∀ n ≥ N, (generation c n R₀ ω).card = (generation c N R₀ ω).card) :
    Tendsto (fun n => ∏ u ∈ generation c n R₀ ω, (fun _ : V => s) (typeAt R₀ u)) atTop
        (𝓝 (s ^ (generation c N R₀ ω).card)) ∧
      prodGenerationLimit c (fun _ => s) R₀ ω = s ^ (generation c N R₀ ω).card := by
  have ht : Tendsto (fun n => ∏ u ∈ generation c n R₀ ω, (fun _ : V => s) (typeAt R₀ u)) atTop
      (𝓝 (s ^ (generation c N R₀ ω).card)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => by
      simp only [Finset.prod_const, hN n hn]⟩)
  exact ⟨ht, ht.limsup_eq⟩

/-- **The products `s^{|Z_n|}` converge almost surely** to their upper limit, for every `s`, under
`M • 1 ≤ 1`. Here `M` is the mean kernel and every `μ R` is a probability law. -/
theorem ae_tendsto_prod_generation_const [Countable V] (hc : MeasurableChildren c)
    (hM : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • (1 : V → ℝ≥0∞) ≤ 1)
    (s : ℝ≥0∞) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, Tendsto
      (fun n => ∏ u ∈ generation c n R₀ ω, (fun _ : V => s) (typeAt R₀ u)) atTop
      (𝓝 (prodGenerationLimit c (fun _ => s) R₀ ω)) := by
  filter_upwards [ae_exists_forall_ge_card_generation_eq μ hc hM R₀] with ω ⟨N, hN⟩
  obtain ⟨ht, he⟩ := tendsto_prod_generation_const_of_forall_ge (s := s) hN
  rwa [he]

/-- **The limit of `s^{|Z_n|}` is multiplicative**, for `s ≤ 1`, under `M • 1 ≤ 1`. Here `M` is the
mean kernel and every `μ R` is a probability law. -/
theorem isMultiplicative_prodGenerationLimit_const [Countable V] (hc : MeasurableChildren c)
    (hM : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • (1 : V → ℝ≥0∞) ≤ 1) {s : ℝ≥0∞}
    (hs : s ≤ 1) : IsMultiplicative c μ (prodGenerationLimit c fun _ => s) :=
  isMultiplicative_prodGenerationLimit_of_ae_tendsto μ (fun _ => hs)
    (ae_tendsto_prod_generation_const μ hc hM s)

end MarkedGaltonWatson
