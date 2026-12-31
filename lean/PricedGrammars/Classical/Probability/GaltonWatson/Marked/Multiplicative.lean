/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.GenFun
import Mathlib.Data.Finsupp.Encodable
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.StoppingLine
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ZeroOne
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# Fixed points at most one of the tree system are multiplicative functionals

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types
and measurable children counts, let `s : V → [0, 1]` be a fixed point of the tree system
`MarkedGaltonWatson.weightedGenFun c μ 1`. The product of `s` over the types of generation `n` is a
martingale (`MarkedGaltonWatson.martingale_prod_generation_of_fixedPoint`); this module identifies
its limit `F`: `F` is a multiplicative functional (almost surely, `F` at the tree from `R` is the
product of `F` at the subtrees of the root's children) with mean `s`. Conversely the means of a
multiplicative functional with values in `[0, 1]` form a fixed point, and a multiplicative
functional is almost surely the limit of the product martingale of its means. So `s ↦ F` and
`F ↦ (R ↦ 𝔼_R F)` are inverse bijections between the fixed points in `[0, 1]^V` and the
almost-sure classes of measurable multiplicative functionals with values in `[0, 1]`. The
indicators of extinction and of local extinction at a set of types are the instances whose fixed
points are the extinction and the local extinction probabilities.

## Main definitions

* `MarkedGaltonWatson.prodGenerationLimit` — the upper limit of `∏_{u ∈ generation n} s (type u)`.
* `MarkedGaltonWatson.IsMultiplicative` — a multiplicative functional.

## Main results

Throughout: countably many types, measurable children counts
(`MarkedGaltonWatson.MeasurableChildren`), the laws `μ R` probability measures.

* `MarkedGaltonWatson.ae_tendsto_prodGenerationLimit` — for a fixed point `s ≤ 1`, the products
  over generation `n` converge almost surely to `prodGenerationLimit c s R`.
* `MarkedGaltonWatson.isMultiplicative_prodGenerationLimit`,
  `MarkedGaltonWatson.lintegral_prodGenerationLimit` — for a fixed point `s ≤ 1`, the limit is
  multiplicative with mean `s R`.
* `MarkedGaltonWatson.IsMultiplicative.weightedGenFun_lintegral` — the means of a measurable
  multiplicative functional form a fixed point (no bound on `F` needed).
* `MarkedGaltonWatson.IsMultiplicative.ae_eq_prod_generation` — a multiplicative functional is,
  almost surely, the product of its values at the subtrees of generation `n`.
* `MarkedGaltonWatson.IsMultiplicative.ae_tendsto_prod_generation`,
  `MarkedGaltonWatson.IsMultiplicative.ae_eq_prodGenerationLimit` — a measurable multiplicative
  functional with values in `[0, 1]` is the almost-sure limit of the products of its means over
  generation `n`.
* `MarkedGaltonWatson.IsMultiplicative.ae_eq_of_lintegral_eq` — two such functionals with the
  same means agree almost surely.
* `MarkedGaltonWatson.ae_eq_prodGenerationLimit_extinct`,
  `MarkedGaltonWatson.ae_eq_prodGenerationLimit_locallyExtinct` — at the extinction probabilities
  (respectively the local extinction probabilities at `A`) the limit is the indicator of
  extinction (respectively of local extinction at `A`), almost surely.

## Modeling decisions

* A functional is a family `F : V → Sample P → [0, ∞]` indexed by the root type, read on the
  sample; multiplicativity is required almost surely, for every root type. A functional of the
  labelled tree (`MarkedGaltonWatson.tree`) is the special case of a function of the tree; the
  converse and the injectivity hold for every measurable functional of the sample, so in
  particular for functionals of the tree.
* The fixed point is taken in `[0, ∞]` with `s ≤ 1` and the tree system written as
  `MarkedGaltonWatson.weightedGenFun c μ 1`; the real martingale of
  `MarkedGaltonWatson.martingale_prod_generation_of_fixedPoint` is read at `s.toReal`
  (`MarkedGaltonWatson.integral_finsuppProd_toReal`).
* The limit is defined as an upper limit, so that it is defined everywhere, measurable and at most
  one when `s ≤ 1`; that it is the limit is proved only almost surely, and only at a fixed point
  (`MarkedGaltonWatson.ae_tendsto_prodGenerationLimit`).

## Scope

* The limit is identified for fixed points in `[0, 1]^V` only; fixed points with values above one
  and the weighted tree systems (`weightedGenFun c μ w`, `w ≠ 1`) are not treated.
* Multiplicativity is almost sure; no statement is made that the limit is multiplicative at every
  sample.
* Which multiplicative functionals exist (the classification of the fixed points) is not treated.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972.

## Tags

branching process, multiplicative functional, fixed point, martingale, generating function
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace MarkedGaltonWatson

section Limit

variable {V : Type*} {P : V → Type*}

variable (c : ∀ R, P R → V →₀ ℕ) in
/-- **The limit of the product martingale** of `s : V → [0, ∞]`: the upper limit, as the depth `n`
grows, of the product of `s` over the types of generation `n` of the tree from `R`. At a fixed point
`s ≤ 1` of the tree system it is the almost-sure limit (`ae_tendsto_prodGenerationLimit`). -/
def prodGenerationLimit (s : V → ℝ≥0∞) (R : V) (ω : Sample P) : ℝ≥0∞ :=
  limsup (fun n => ∏ u ∈ generation c n R ω, s (typeAt R u)) atTop

variable {c : ∀ R, P R → V →₀ ℕ} {s : V → ℝ≥0∞}

theorem prodGenerationLimit_le_one (hs : ∀ S, s S ≤ 1) (R : V) (ω : Sample P) :
    prodGenerationLimit c s R ω ≤ 1 :=
  limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall fun _ => prod_le_one' fun _ _ => hs _)

theorem measurable_prodGenerationLimit [∀ R, MeasurableSpace (P R)] [Countable V]
    (hc : MeasurableChildren c) (R : V) : Measurable (prodGenerationLimit (P := P) c s R) :=
  Measurable.limsup fun n => measurable_prod_generation hc n R fun _ => measurable_const

end Limit

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}

variable (c) in
/-- **A multiplicative functional** of the marked branching process: a family `F R` of functions
of the sample, one for each root type, such that almost surely `F` at the tree from `R` is the
product of `F` at the subtrees of the root's children. -/
def IsMultiplicative (μ : ∀ R, Measure (P R)) (F : V → Sample P → ℝ≥0∞) : Prop :=
  ∀ R, ∀ᵐ ω ∂markArrayLaw μ, F R ω = ∏ x ∈ slots (c R (ω [] R)), F x.1 (shift [x] ω)

variable (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)] {s : V → ℝ≥0∞}

/-! ### The limit of the product martingale at a fixed point -/

/-- The finite products of `s` over the children of a mark are measurable in the mark. -/
theorem measurable_finsuppProd_pow [Countable V] (hc : MeasurableChildren c) (R : V)
    (s : V → ℝ≥0∞) : Measurable fun x : P R => (c R x).prod fun S k => s S ^ k :=
  measurable_apply_of_measurableSet_eq measurable_id (hc.measurableSet_eq R id)
    (F := fun f (_ : P R) => f.prod fun S k => s S ^ k) fun _ => measurable_const

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- A fixed point `s ≤ 1` of the tree system, read in real numbers: the one-step integral of
`∏_S s(S) ^ (c R x S)` is `s R`. Here every `μ R` is a probability law. -/
theorem integral_finsuppProd_toReal [Countable V] (hc : MeasurableChildren c)
    (hs : ∀ S, s S ≤ 1) (hfix : weightedGenFun c μ 1 s = s) (R : V) :
    ∫ x, (c R x).prod (fun S k => (s S).toReal ^ k) ∂μ R = (s R).toReal := by
  have e : ∀ x : P R, (c R x).prod (fun S k => (s S).toReal ^ k) =
      ((c R x).prod fun S k => s S ^ k).toReal := fun x => by
    simp only [Finsupp.prod, ENNReal.toReal_prod, ENNReal.toReal_pow]
  simp_rw [e]
  rw [integral_toReal (measurable_finsuppProd_pow hc R s).aemeasurable
    (ae_of_all _ fun x => ?_)]
  · congr 1
    have h := congrFun hfix R
    rw [weightedGenFun_apply] at h
    simpa only [Pi.one_apply, one_mul] using h
  · refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
    exact prod_le_one' fun S _ => pow_le_one₀ zero_le (hs S)

/-- **The product martingale converges** to `prodGenerationLimit` almost surely, for a fixed
point `s ≤ 1` of the tree system. -/
theorem ae_tendsto_prodGenerationLimit [Countable V] (hc : MeasurableChildren c)
    (hs : ∀ S, s S ≤ 1) (hfix : weightedGenFun c μ 1 s = s) (R : V) :
    ∀ᵐ ω ∂markArrayLaw μ, Tendsto (fun n => ∏ u ∈ generation c n R ω, s (typeAt R u)) atTop
      (𝓝 (prodGenerationLimit c s R ω)) := by
  have hreal := ae_tendsto_prod_generation_of_fixedPoint μ hc R (s := fun S => (s S).toReal)
    (fun S => ENNReal.toReal_nonneg)
    (fun S => (ENNReal.toReal_mono ENNReal.one_ne_top (hs S)).trans_eq ENNReal.toReal_one)
    (integral_finsuppProd_toReal μ hc hs hfix)
  filter_upwards [hreal] with ω hω
  have h := ENNReal.tendsto_ofReal hω
  have e : ∀ n, ENNReal.ofReal (∏ u ∈ generation c n R ω, (s (typeAt R u)).toReal) =
      ∏ u ∈ generation c n R ω, s (typeAt R u) := fun n => by
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact prod_congr rfl fun u _ =>
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hs _))
  simp_rw [e] at h
  rwa [prodGenerationLimit, h.limsup_eq]

/-- **The mean of the limit** of the product martingale of a fixed point `s ≤ 1` of the tree system
is `s`. -/
theorem lintegral_prodGenerationLimit [Countable V] (hc : MeasurableChildren c)
    (hs : ∀ S, s S ≤ 1) (hfix : weightedGenFun c μ 1 s = s) (R : V) :
    ∫⁻ ω, prodGenerationLimit c s R ω ∂markArrayLaw μ = s R := by
  have hmean : ∀ n, ∫⁻ ω, ∏ u ∈ generation c n R ω, s (typeAt R u) ∂markArrayLaw μ = s R := by
    intro n
    have h := lintegral_prod_weight_mul_prod_generation (μ := μ) hc (w := 1)
      (fun _ => measurable_const) s n R
    simp only [Pi.one_apply, prod_const_one, one_mul] at h
    rw [h, Function.iterate_fixed hfix]
  refine tendsto_nhds_unique (tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => measurable_prod_generation hc n R fun _ => measurable_const)
    (fun _ => ae_of_all _ fun _ => prod_le_one' fun _ _ => hs _) (by simp)
    (ae_tendsto_prodGenerationLimit μ hc hs hfix R)) ?_
  simp only [hmean]
  exact tendsto_const_nhds

/-- **The limit of the product martingale is multiplicative**, for a fixed point `s ≤ 1` of the tree
system: almost surely it is the product of the limits at the subtrees of the root's children. -/
theorem isMultiplicative_prodGenerationLimit [Countable V] (hc : MeasurableChildren c)
    (hs : ∀ S, s S ≤ 1) (hfix : weightedGenFun c μ 1 s = s) :
    IsMultiplicative c μ (prodGenerationLimit c s) := by
  intro R
  have hall : ∀ᵐ ω ∂markArrayLaw μ, ∀ x : V × ℕ,
      Tendsto (fun n => ∏ u ∈ generation c n x.1 (shift [x] ω), s (typeAt x.1 u)) atTop
        (𝓝 (prodGenerationLimit c s x.1 (shift [x] ω))) := by
    rw [ae_all_iff]
    intro x
    exact (measurePreserving_shift μ [x]).quasiMeasurePreserving.ae
      (ae_tendsto_prodGenerationLimit μ hc hs hfix x.1)
  filter_upwards [ae_tendsto_prodGenerationLimit μ hc hs hfix R, hall] with ω hR hx
  refine tendsto_nhds_unique (hR.comp (tendsto_add_atTop_nat 1)) ?_
  have h := ENNReal.tendsto_finsetProd_of_ne_top (slots (c R (ω [] R))) (fun x _ => hx x)
    fun x _ => ne_top_of_le_ne_top ENNReal.one_ne_top (prodGenerationLimit_le_one hs _ _)
  refine h.congr fun n => ?_
  rw [Function.comp_apply, prod_generation_succ]
  rfl

/-! ### Multiplicative functionals -/

/-- **A multiplicative functional is a product over every generation**: almost surely `F` at the
tree from `R` is the product over the nodes `u` of generation `n` of `F` at the subtree at `u`. -/
theorem IsMultiplicative.ae_eq_prod_generation [Countable V] {F : V → Sample P → ℝ≥0∞}
    (hF : IsMultiplicative c μ F) (n : ℕ) (R : V) :
    ∀ᵐ ω ∂markArrayLaw μ, F R ω = ∏ u ∈ generation c n R ω, F (typeAt R u) (shift u ω) := by
  induction n with
  | zero => exact ae_of_all _ fun ω => by simp
  | succ n ih =>
    have hall : ∀ᵐ ω ∂markArrayLaw μ, ∀ u : Address V,
        F (typeAt R u) (shift u ω) = ∏ x ∈ slots (c (typeAt R u) (shift u ω [] (typeAt R u))),
          F x.1 (shift [x] (shift u ω)) := by
      rw [ae_all_iff]
      intro u
      exact (measurePreserving_shift μ u).quasiMeasurePreserving.ae (hF (typeAt R u))
    filter_upwards [ih, hall] with ω h1 h2
    rw [h1, prod_generation_add n 1]
    refine prod_congr rfl fun u _ => ?_
    rw [h2 u, prod_generation_one]
    refine prod_congr rfl fun x _ => ?_
    rw [shift_shift, typeAt_append]
    rfl

/-- **The means of a multiplicative functional form a fixed point of the tree system.** -/
theorem IsMultiplicative.weightedGenFun_lintegral [Countable V] (hc : MeasurableChildren c)
    {F : V → Sample P → ℝ≥0∞} (hF : IsMultiplicative c μ F) (hFm : ∀ R, Measurable (F R)) :
    weightedGenFun c μ 1 (fun R => ∫⁻ ω, F R ω ∂markArrayLaw μ) =
      fun R => ∫⁻ ω, F R ω ∂markArrayLaw μ := by
  funext R
  rw [weightedGenFun_apply, lintegral_congr_ae (hF R)]
  have h := lintegral_mul_prod_slots μ hc R (g := fun _ => 1) measurable_const
    (f := fun x => F x.1) fun x => hFm x.1
  simp only [one_mul] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  simp only [Pi.one_apply, one_mul]
  exact (prod_slots (c R x) fun S => ∫⁻ ω, F S ω ∂markArrayLaw μ).symm

/-- The mean of a functional with values in `[0, 1]` is at most one. -/
theorem lintegral_le_one_of_le_one {F : Sample P → ℝ≥0∞} (hF1 : ∀ ω, F ω ≤ 1) :
    ∫⁻ ω, F ω ∂markArrayLaw μ ≤ 1 :=
  (lintegral_mono hF1).trans_eq (by simp)

/-- **A multiplicative functional is the limit of the products of its means**: for `F` with values
in `[0, 1]`, almost surely the product over generation `n` of the means of `F` at the nodes' types
tends to `F` (Lévy's upward theorem and the Markov property at generation `n`). -/
theorem IsMultiplicative.ae_tendsto_prod_generation [Countable V] (hc : MeasurableChildren c)
    {F : V → Sample P → ℝ≥0∞} (hF : IsMultiplicative c μ F) (hFm : ∀ R, Measurable (F R))
    (hF1 : ∀ R ω, F R ω ≤ 1) (R : V) :
    ∀ᵐ ω ∂markArrayLaw μ, Tendsto
      (fun n => ∏ u ∈ generation c n R ω, ∫⁻ ω', F (typeAt R u) ω' ∂markArrayLaw μ) atTop
      (𝓝 (F R ω)) := by
  have hf0 : ∀ (u : Address V) ω, 0 ≤ (F (typeAt R u) ω).toReal := fun _ _ => ENNReal.toReal_nonneg
  have hf1 : ∀ (u : Address V) ω, (F (typeAt R u) ω).toReal ≤ 1 := fun _ _ =>
    (ENNReal.toReal_mono ENNReal.one_ne_top (hF1 _ _)).trans_eq ENNReal.toReal_one
  have hint : Integrable (fun ω => (F R ω).toReal) (markArrayLaw μ) :=
    Integrable.of_bound (hFm R).ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (hF1 _ _)).trans_eq ENNReal.toReal_one)
  have hce : ∀ n, (markArrayLaw μ)[fun ω => (F R ω).toReal | filtration n] =ᵐ[markArrayLaw μ]
      fun ω => ∏ u ∈ generation c n R ω, ∫ ω', (F (typeAt R u) ω').toReal ∂markArrayLaw μ :=
    fun n => (condExp_congr_ae (by
      filter_upwards [hF.ae_eq_prod_generation μ n R] with ω h
      rw [h, ENNReal.toReal_prod])).trans
      (condExp_prod_shift_generation μ hc n R (f := fun u ω' => (F (typeAt R u) ω').toReal)
        (fun u => (hFm _).ennreal_toReal) hf0 hf1)
  filter_upwards [tendsto_ae_condExp_filtration μ hint, ae_all_iff.2 hce] with ω hlim hce'
  simp_rw [hce'] at hlim
  have h := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hF1 R ω))] at h
  refine h.congr fun n => ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun u _ => integral_nonneg (hf0 u)]
  refine prod_congr rfl fun u _ => ?_
  rw [integral_toReal (hFm _).aemeasurable (ae_of_all _ fun ω' =>
    lt_of_le_of_lt (hF1 _ ω') ENNReal.one_lt_top), ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_le_one_of_le_one μ (hF1 _)))]

/-- **Injectivity**: two multiplicative functionals with values in `[0, 1]` and the same means agree
almost surely. -/
theorem IsMultiplicative.ae_eq_of_lintegral_eq [Countable V] (hc : MeasurableChildren c)
    {F F' : V → Sample P → ℝ≥0∞} (hF : IsMultiplicative c μ F) (hF' : IsMultiplicative c μ F')
    (hFm : ∀ R, Measurable (F R)) (hFm' : ∀ R, Measurable (F' R)) (hF1 : ∀ R ω, F R ω ≤ 1)
    (hF1' : ∀ R ω, F' R ω ≤ 1)
    (h : ∀ R, ∫⁻ ω, F R ω ∂markArrayLaw μ = ∫⁻ ω, F' R ω ∂markArrayLaw μ) (R : V) :
    F R =ᵐ[markArrayLaw μ] F' R := by
  filter_upwards [hF.ae_tendsto_prod_generation μ hc hFm hF1 R,
    hF'.ae_tendsto_prod_generation μ hc hFm' hF1' R] with ω h1 h2
  simp only [h] at h1
  exact tendsto_nhds_unique h1 h2

/-- **A multiplicative functional is the limit of the product martingale of its means**: for `F`
with values in `[0, 1]`, `F R` agrees almost surely with `prodGenerationLimit` of `R ↦ 𝔼 F R`. -/
theorem IsMultiplicative.ae_eq_prodGenerationLimit [Countable V] (hc : MeasurableChildren c)
    {F : V → Sample P → ℝ≥0∞} (hF : IsMultiplicative c μ F) (hFm : ∀ R, Measurable (F R))
    (hF1 : ∀ R ω, F R ω ≤ 1) (R : V) :
    F R =ᵐ[markArrayLaw μ]
      prodGenerationLimit c (fun S => ∫⁻ ω, F S ω ∂markArrayLaw μ) R := by
  filter_upwards [hF.ae_tendsto_prod_generation μ hc hFm hF1 R] with ω h
  exact h.limsup_eq.symm

/-! ### Multiplicative events -/

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- **The indicator of a multiplicative event is multiplicative**: events `E R` with
`ω ∈ E R ↔ ∀ x ∈ slots, shift [x] ω ∈ E x.1`. -/
theorem isMultiplicative_indicator {E : V → Set (Sample P)}
    (hE : ∀ R ω, ω ∈ E R ↔ ∀ x ∈ slots (c R (ω [] R)), shift [x] ω ∈ E x.1) :
    IsMultiplicative c μ fun R => (E R).indicator 1 := by
  classical
  intro R
  refine ae_of_all _ fun ω => ?_
  simp only [Set.indicator_apply, Pi.one_apply, prod_boole]
  exact if_congr (hE R ω) rfl rfl

/-- **Finishing is multiplicative** (`MarkedGaltonWatson.isMultiplicative_indicator` with
`MarkedGaltonWatson.mem_extinct_iff_slots`), and the limit of the product martingale of the
finishing probabilities is the indicator of finishing almost surely. -/
theorem ae_eq_prodGenerationLimit_extinct [Countable V] (hc : MeasurableChildren c) (R : V) :
    (Extinct c R).indicator (1 : Sample P → ℝ≥0∞) =ᵐ[markArrayLaw μ]
      prodGenerationLimit c (fun S => markArrayLaw μ (Extinct c S)) R := by
  have h := (isMultiplicative_indicator μ (E := Extinct c) fun _ _ => mem_extinct_iff_slots)
    |>.ae_eq_prodGenerationLimit μ hc
    (fun R => measurable_one.indicator (measurableSet_extinct hc R))
    (fun R ω => Set.indicator_le_self' (fun _ _ => zero_le) ω |>.trans (by simp)) R
  simpa only [lintegral_indicator_one (measurableSet_extinct hc _)] using h

/-- **Local extinction at `A` is multiplicative** (`MarkedGaltonWatson.isMultiplicative_indicator`
with `MarkedGaltonWatson.mem_locallyExtinct_iff_slots`), and the limit of the product martingale of
the local extinction probabilities is the indicator of local extinction almost surely. -/
theorem ae_eq_prodGenerationLimit_locallyExtinct [Countable V] (hc : MeasurableChildren c)
    (A : Set V) (R : V) :
    (LocallyExtinct c A R).indicator (1 : Sample P → ℝ≥0∞) =ᵐ[markArrayLaw μ]
      prodGenerationLimit c (fun S => markArrayLaw μ (LocallyExtinct c A S)) R := by
  have h := (isMultiplicative_indicator μ (E := LocallyExtinct c A)
    fun _ _ => mem_locallyExtinct_iff_slots).ae_eq_prodGenerationLimit μ hc
    (fun R => measurable_one.indicator (measurableSet_locallyExtinct hc A R))
    (fun R ω => Set.indicator_le_self' (fun _ _ => zero_le) ω |>.trans (by simp)) R
  simpa only [lintegral_indicator_one (measurableSet_locallyExtinct hc A _)] using h

end MarkedGaltonWatson
