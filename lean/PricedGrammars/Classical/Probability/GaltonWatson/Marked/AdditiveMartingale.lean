/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Probability.Independence.Integration
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigumVariance
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.StoppingLine
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum
import PricedGrammars.Classical.Probability.SecondMomentMethod

/-!
# The additive martingale of the marked branching process

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` and a finite eigenvector
`M • v = ρ • v` of its mean kernel `M = MultitypeGaltonWatson.meanKernel (offspringLaw c μ)`
(`v < ∞` everywhere, `ρ ∈ (0, ∞)`), the additive martingale
`W_n = ∑_{u ∈ gen n} v (type u) / ρ ^ n` is a martingale that converges almost surely. When
`ρ > 1`, with a second-moment bound, it also converges in `L²` with `𝔼 W = v R₀`; when moreover
`v` is bounded below, `{W = 0}` is extinction up to a null set, whatever the extinction
probabilities.
At `ρ = 1`, under `v` bounded below and an extinction floor, the tree dies out almost surely.

## Main results

Throughout: countably many types, measurable children counts
(`MarkedGaltonWatson.MeasurableChildren`), the laws `μ R` probability measures,
`M • v = ρ • v` with `v < ∞` and `0 < ρ < ∞`.

* `MarkedGaltonWatson.lintegral_mul_sum_generation_succ` — the branching property in mean form:
  for `g` known at time `n`, `𝔼[g ∑_{gen (n+1)} f] = 𝔼[g ∑_{gen n} M • f]` (any `f ≥ 0`, no
  eigenvector).
* `MarkedGaltonWatson.martingale_sum_generation_div`,
  `MarkedGaltonWatson.integral_sum_generation_div`,
  `MarkedGaltonWatson.ae_tendsto_limitProcess_sum_generation_div` — `W_n` is a martingale of mean
  `v R₀` and converges almost surely to `W`, its limit process; no moment hypothesis.
* `MarkedGaltonWatson.ae_mem_extinct_of_frequently_card_generation_le` — under an extinction
  floor `q ≤ ℙ_S(extinct)`, `q > 0`, at every type, a tree whose generations have at most `K`
  nodes at infinitely many depths is finite almost surely.
* `MarkedGaltonWatson.ae_mem_extinct_of_eigen_one` — at `ρ = 1`, with `v ≥ a > 0` and an
  extinction floor, the tree is finite almost surely.
* `MarkedGaltonWatson.lintegral_sq_sum_generation_succ_le`,
  `MarkedGaltonWatson.lintegral_sq_sum_generation_div_le`,
  `MarkedGaltonWatson.memLp_sum_generation_div`,
  `MarkedGaltonWatson.tendsto_eLpNorm_sum_generation_div_sub_limitProcess`,
  `MarkedGaltonWatson.integral_limitProcess_sum_generation_div` — at `1 < ρ < ∞`, under the
  bound `∫ (∑_S c R x S v S)² dμ_R ≤ (ρ v R)² + K v R` (variance of the children's sum of `v` at
  most `K v R`, `K < ∞`): `𝔼 W_n² ≤ v R₀² + K v R₀ ρ⁻² (1 − ρ⁻¹)⁻¹`, `W_n → W` in `L²` and
  `𝔼 W = v R₀`.
* `MarkedGaltonWatson.limitProcess_sum_generation_div_eq_zero_ae_eq_extinct` — under the `L²`
  hypotheses and `v ≥ a > 0`, `{W = 0} = extinction` up to a null set.
* `MarkedGaltonWatson.ae_mem_extinct_of_forall_measureReal_le` — an event that splits over the
  subtrees at every generation and has probability at most `η < 1` at every type lies in extinction
  up to a null set.
* `MarkedGaltonWatson.condExp_indicator_of_forall_mem_shift`,
  `MarkedGaltonWatson.condExp_indicator_extinct`,
  `MarkedGaltonWatson.tendsto_sum_generation_div_zero_iff`
  — the conditional probability of an event that splits over the subtrees at generation `n` is
  the product of the subtree probabilities; extinction and `W_n → 0` are such events.

## Modeling decisions

* `⟨Z_n, v⟩` is the sum of `v` over the nodes of generation `n`. The martingale is
  `(∑_{gen n} v / ρ ^ n).toReal`, computed in `[0, ∞]` and read as a real number. That is
  faithful because `v` and `ρ` are finite. Its limit is
  `MeasureTheory.Filtration.limitProcess`.
* The eigen-equation is the action of the mean kernel as a `NonnegKernel` (entries in `[0, ∞]`,
  rows possibly infinite), so a bounded Perron vector supplies `v` and `ρ` directly.
* The floor is stated on extinction probabilities. A floor on the probability of dying out
  within a fixed number of generations implies it.
* The event `W_n → 0` is used in `[0, ∞]`; it splits exactly over the subtrees and agrees with
  `{W = 0}` almost surely.

## Scope

* The critical statement asks for no second moment and no bounded bodies: only `v ≥ a > 0` and
  the floor. Its converse and the expected size are not stated here.
* `{W = 0} = extinction` is proved under `v` bounded below; no statement is made without it.
* The variance of `W`, the Kesten–Stigum `L log L` theorem, convergence of `Z_n / ρ ^ n` as a
  vector, and the multiplicative functionals of the fixed points are not covered.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.
* R. Lyons, Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016.

## Tags

branching process, additive martingale, Harris's theorem, extinction, critical branching,
countably many types
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-! ### The mean form of the branching property -/

/-- **The branching property in mean form**: for `g ≥ 0` known at time `n` and `f : V → [0, ∞]`, the
expectation of `g` times the sum of `f` over the types of generation `n + 1` is that of `g` times
the sum over generation `n` of `M • f`, `M` the mean kernel. Here every `μ R` is a probability law.
-/
theorem lintegral_mul_sum_generation_succ [Countable V] (hc : MeasurableChildren c) (n : ℕ)
    (R₀ : V) {g : Sample P → ℝ≥0∞} (hg : Measurable[filtration n] g) (f : V → ℝ≥0∞) :
    ∫⁻ ω, g ω * ∑ w ∈ generation c (n + 1) R₀ ω, f (typeAt R₀ w) ∂markArrayLaw μ =
      ∫⁻ ω, g ω * ∑ u ∈ generation c n R₀ ω,
        (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • f) (typeAt R₀ u)
          ∂markArrayLaw μ := by
  classical
  set H : V → Sample P → ℝ≥0∞ := fun T ω' => ∑ w ∈ generation c 1 T ω', f (typeAt T w) with hH
  have hHm : ∀ T, Measurable (H T) := fun T => measurable_sum_generation hc 1 T fun _ =>
    measurable_const
  have hHi : ∀ T, ∫⁻ ω', H T ω' ∂markArrayLaw μ =
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • f) T := fun T => by
    have h := lintegral_sum_generation μ hc (f := fun S (_ : P S) => f S)
      (fun _ => measurable_const) 1 T
    simp only [lintegral_const, measure_univ, mul_one, pow_one] at h
    exact h
  set F : Finset (Address V) → ({u : Address V | u.length = n} → Sample P) → ℝ≥0∞ :=
    fun t η => ∑ u ∈ t, if h : u.length = n then H (typeAt R₀ u) (η ⟨u, h⟩) else 0 with hF
  have hFm : ∀ t, Measurable (F t) := fun t => Finset.measurable_sum t fun u _ => by
    by_cases h : u.length = n
    · simp only [h, dite_true]
      exact (hHm _).comp (measurable_pi_apply _)
    · simp only [h, dite_false]
      exact measurable_const
  have hpt : ∀ ω : Sample P, ∑ w ∈ generation c (n + 1) R₀ ω, f (typeAt R₀ w) =
      F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω) := fun ω => by
    rw [sum_generation_add]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [dif_pos (length_of_mem_generation hu)]
    simp only [hH, typeAt_append]
    rfl
  simp_rw [hpt]
  rw [lintegral_mul_comp_generation_subtreeSamples μ hc n R₀ hg hFm]
  refine lintegral_congr fun ω => ?_
  congr 1
  rw [hF, lintegral_finsetSum _ fun u _ => by
    by_cases h : u.length = n
    · simp only [h, dite_true]
      exact (hHm _).comp ((measurable_pi_apply _).comp (measurable_subtreeSamples _))
    · simp only [h, dite_false]
      exact measurable_const]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [dif_pos (length_of_mem_generation hu)]
  rw [← hHi]
  exact (measurePreserving_shift μ u).lintegral_comp (hHm _)

/-! ### The additive martingale -/

section Eigen

variable {v : V → ℝ≥0∞} {ρ : ℝ≥0∞}

/-- **One step of the mean along an eigenvector**: for `M • v = ρ • v` and `g ≥ 0` known at time
`n`, `𝔼[g · ∑_{gen (n+1)} v] = ρ · 𝔼[g · ∑_{gen n} v]`. Here `M` is the mean kernel and every `μ R`
is a probability law. -/
theorem lintegral_mul_sum_generation_succ_of_eigen [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v) (n : ℕ) (R₀ : V)
    {g : Sample P → ℝ≥0∞} (hg : Measurable[filtration n] g) :
    ∫⁻ ω, g ω * ∑ w ∈ generation c (n + 1) R₀ ω, v (typeAt R₀ w) ∂markArrayLaw μ =
      ρ * ∫⁻ ω, g ω * ∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u) ∂markArrayLaw μ := by
  have hm : Measurable fun ω => g ω * ∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u) :=
    (hg.mono (filtration.le n) le_rfl).mul (measurable_sum_generation hc n R₀ fun _ =>
      measurable_const)
  rw [lintegral_mul_sum_generation_succ μ hc n R₀ hg, hv, ← lintegral_const_mul ρ hm]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- **The additive martingale in `[0, ∞]`, one step**: for `M • v = ρ • v` with `ρ ∈ (0, ∞)` and
`g ≥ 0` known at time `n`, `𝔼[g · W_{n+1}] = 𝔼[g · W_n]`, `W_n = ∑_{gen n} v / ρ ^ n`. Here `M` is
the mean kernel and every `μ R` is a probability law. -/
theorem lintegral_mul_sum_generation_div_succ [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v) (hρ0 : ρ ≠ 0)
    (hρtop : ρ ≠ ⊤) (n : ℕ) (R₀ : V) {g : Sample P → ℝ≥0∞} (hg : Measurable[filtration n] g) :
    ∫⁻ ω, g ω * ((∑ w ∈ generation c (n + 1) R₀ ω, v (typeAt R₀ w)) / ρ ^ (n + 1))
        ∂markArrayLaw μ =
      ∫⁻ ω, g ω * ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n) ∂markArrayLaw μ := by
  have hg' : Measurable[filtration n] fun ω => g ω * (ρ ^ (n + 1))⁻¹ := hg.mul_const _
  have h := lintegral_mul_sum_generation_succ_of_eigen μ hc hv n R₀ hg'
  simp only [div_eq_mul_inv]
  calc ∫⁻ ω, g ω * ((∑ w ∈ generation c (n + 1) R₀ ω, v (typeAt R₀ w)) * (ρ ^ (n + 1))⁻¹)
        ∂markArrayLaw μ
      = ∫⁻ ω, g ω * (ρ ^ (n + 1))⁻¹ * ∑ w ∈ generation c (n + 1) R₀ ω, v (typeAt R₀ w)
          ∂markArrayLaw μ := lintegral_congr fun ω => by ring
    _ = ρ * ∫⁻ ω, g ω * (ρ ^ (n + 1))⁻¹ * ∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)
          ∂markArrayLaw μ := h
    _ = ∫⁻ ω, g ω * ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) * (ρ ^ n)⁻¹)
          ∂markArrayLaw μ := by
      rw [← lintegral_const_mul' _ _ hρtop]
      refine lintegral_congr fun ω => ?_
      have e : ρ * (ρ ^ (n + 1))⁻¹ = (ρ ^ n)⁻¹ := by
        rw [pow_succ, ENNReal.mul_inv (Or.inr hρtop) (Or.inr hρ0), ← mul_assoc,
          mul_comm ρ, mul_assoc, ENNReal.mul_inv_cancel hρ0 hρtop, mul_one]
      calc ρ * (g ω * (ρ ^ (n + 1))⁻¹ * ∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u))
          = g ω * ((ρ * (ρ ^ (n + 1))⁻¹) * ∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) := by
            ring
        _ = _ := by rw [e]; ring

/-- **The mean of the additive martingale in `[0, ∞]`**: `𝔼[∑_{gen n} v / ρ ^ n] = v R₀`. Here
`M • v = ρ • v` for the mean kernel `M` of the process, with `ρ ∈ (0, ∞)`, and every `μ R` is a
probability law. -/
theorem lintegral_sum_generation_div [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v) (hρ0 : ρ ≠ 0)
    (hρtop : ρ ≠ ⊤) (n : ℕ) (R₀ : V) :
    ∫⁻ ω, (∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n ∂markArrayLaw μ = v R₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := lintegral_mul_sum_generation_div_succ μ hc hv hρ0 hρtop n R₀
      (g := fun _ => 1) measurable_const
    simp only [one_mul] at h
    rw [h, ih]

/-- **The additive martingale**: for a finite eigenvector `M • v = ρ • v` of the mean kernel
(`v < ∞` everywhere, `ρ ∈ (0, ∞)`), `W_n = ∑_{u ∈ gen n} v (type u) / ρ ^ n` is a real martingale
for the filtration by depth; no moment hypothesis beyond the eigen-equation. Here every `μ R` is a
probability law. -/
theorem martingale_sum_generation_div [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤) (hρ0 : ρ ≠ 0) (hρtop : ρ ≠ ⊤) (R₀ : V) :
    Martingale (fun n ω => ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal)
      filtration (markArrayLaw μ) := by
  set X : ℕ → Sample P → ℝ≥0∞ := fun n ω =>
    (∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n with hX
  have hXm : ∀ n, Measurable[filtration n] (X n) := fun n => measurable_sum_generation_div hc n R₀
  have hXtop : ∀ n ω, X n ω ≠ ⊤ := fun n ω =>
    ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun _ _ => hvtop _) (pow_ne_zero _ hρ0)
  have hint : ∀ n, Integrable (fun ω => (X n ω).toReal) (markArrayLaw μ) := fun n =>
    integrable_toReal_of_lintegral_ne_top ((hXm n).mono (filtration.le n) le_rfl).aemeasurable
      (by rw [lintegral_sum_generation_div μ hc hv hρ0 hρtop n R₀]; exact hvtop R₀)
  refine martingale_nat (fun n => (hXm n).ennreal_toReal.stronglyMeasurable) hint fun n => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (filtration.le n) (hint (n + 1))
    (fun s _ _ => (hint n).integrableOn) (fun s hs _ => ?_)
    (hXm n).ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
  have hs' := filtration.le n s hs
  rw [integral_toReal ((hXm n).mono (filtration.le n) le_rfl).aemeasurable.restrict
      (ae_of_all _ fun ω => (hXtop n ω).lt_top),
    integral_toReal ((hXm (n + 1)).mono (filtration.le _) le_rfl).aemeasurable.restrict
      (ae_of_all _ fun ω => (hXtop (n + 1) ω).lt_top)]
  congr 1
  have e : ∀ k, ∫⁻ ω in s, X k ω ∂markArrayLaw μ =
      ∫⁻ ω, s.indicator 1 ω * X k ω ∂markArrayLaw μ := fun k => by
    rw [← lintegral_indicator hs']
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ s <;> simp [h]
  rw [e, e]
  have hgs : Measurable[filtration n] (s.indicator (1 : Sample P → ℝ≥0∞)) :=
    Measurable.indicator (@measurable_const _ _ _ (filtration n) _) hs
  exact (lintegral_mul_sum_generation_div_succ μ hc hv hρ0 hρtop n R₀ hgs).symm

/-- **The mean of the additive martingale**: `𝔼 W_n = v R₀`. Here
`W_n = ∑_{u ∈ gen n} v (type u) / ρ ^ n`, `v` is a finite eigenvector `M • v = ρ • v` of the mean
kernel `M` with `ρ ∈ (0, ∞)`, and every `μ R` is a probability law. -/
theorem integral_sum_generation_div [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤) (hρ0 : ρ ≠ 0) (hρtop : ρ ≠ ⊤) (n : ℕ) (R₀ : V) :
    ∫ ω, ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal ∂markArrayLaw μ =
      (v R₀).toReal := by
  rw [integral_toReal ((measurable_sum_generation_div hc n R₀).mono (filtration.le n)
    le_rfl).aemeasurable (ae_of_all _ fun ω => (ENNReal.div_ne_top
      (ENNReal.sum_ne_top.2 fun _ _ => hvtop _) (pow_ne_zero _ hρ0)).lt_top),
    lintegral_sum_generation_div μ hc hv hρ0 hρtop n R₀]

/-- **The additive martingale converges almost surely**, to its limit process: for a right
eigenvector `M • v = ρ • v` of the mean kernel, finite at every type, with `0 < ρ < ∞`, the sum of
`v` over the types of generation `n`, divided by `ρ ^ n`. -/
theorem ae_tendsto_limitProcess_sum_generation_div [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤) (hρ0 : ρ ≠ 0) (hρtop : ρ ≠ ⊤) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ,
      Tendsto (fun n => ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal) atTop
        (𝓝 (filtration.limitProcess
          (fun n ω => ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal)
          (markArrayLaw μ) ω)) := by
  refine (martingale_sum_generation_div μ hc hv hvtop hρ0 hρtop R₀).submartingale
    |>.ae_tendsto_limitProcess (R := (v R₀).toNNReal) fun n => ?_
  rw [eLpNorm_one_eq_lintegral_enorm, ENNReal.coe_toNNReal (hvtop R₀),
    ← lintegral_sum_generation_div μ hc hv hρ0 hρtop n R₀]
  refine le_of_eq (lintegral_congr fun ω => ?_)
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.div_ne_top
    (ENNReal.sum_ne_top.2 fun _ _ => hvtop _) (pow_ne_zero _ hρ0))]

end Eigen

/-! ### Extinction under a floor -/

/-- **A multiplicative event given the first `n` generations**: for events `E R` with
`ω ∈ E R₀ ↔ ∀ u ∈ gen n, shift u ω ∈ E (type u)`, almost surely
`𝔼[𝟙_{E R₀} | time n] = ∏_{u ∈ gen n} ℙ(E (type u))`. Here every `μ R` is a probability law. -/
theorem condExp_indicator_of_forall_mem_shift [Countable V] (hc : MeasurableChildren c)
    (n : ℕ) (R₀ : V) {E : V → Set (Sample P)} (hE : ∀ R, MeasurableSet (E R))
    (hmul : ∀ ω, ω ∈ E R₀ ↔ ∀ u ∈ generation c n R₀ ω, shift u ω ∈ E (typeAt R₀ u)) :
    (markArrayLaw μ)[(E R₀).indicator (1 : Sample P → ℝ) | filtration n]
      =ᵐ[markArrayLaw μ] fun ω => ∏ u ∈ generation c n R₀ ω,
        (markArrayLaw μ).real (E (typeAt R₀ u)) := by
  classical
  have e : (E R₀).indicator (1 : Sample P → ℝ) = fun ω => ∏ u ∈ generation c n R₀ ω,
      (E (typeAt R₀ u)).indicator (1 : Sample P → ℝ) (shift u ω) := by
    funext ω
    simp only [Set.indicator_apply, Pi.one_apply, Finset.prod_boole]
    exact if_congr (hmul ω) rfl rfl
  rw [e]
  refine (condExp_prod_shift_generation μ hc n R₀
    (f := fun u => (E (typeAt R₀ u)).indicator 1)
    (fun u => measurable_one.indicator (hE _))
    (fun u ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    (fun u ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω |>.trans (by simp))).trans ?_
  refine ae_of_all _ fun ω => Finset.prod_congr rfl fun u _ => ?_
  exact integral_indicator_one (hE _)

/-- **The extinction probability given the first `n` generations**: almost surely
`𝔼[𝟙_{extinct} | time n] = ∏_{u ∈ gen n} ℙ(the tree from type u dies out)`. Here every `μ R` is a
probability law. -/
theorem condExp_indicator_extinct [Countable V] (hc : MeasurableChildren c) (n : ℕ) (R₀ : V) :
    (markArrayLaw μ)[(Extinct c R₀).indicator (1 : Sample P → ℝ) | filtration n]
      =ᵐ[markArrayLaw μ] fun ω => ∏ u ∈ generation c n R₀ ω,
        (markArrayLaw μ).real (Extinct c (typeAt R₀ u)) :=
  condExp_indicator_of_forall_mem_shift μ hc n R₀ (fun R => measurableSet_extinct hc R)
    fun _ => mem_extinct_iff_shift n

/-- **Bounded generations under an extinction floor die out**: if every type's tree dies out with
probability at least `q > 0`, then almost surely a tree whose generations have at most `K` nodes at
infinitely many depths is finite. Here every `μ R` is a probability law. -/
theorem ae_mem_extinct_of_frequently_card_generation_le [Countable V]
    (hc : MeasurableChildren c) {q : ℝ} (hq : 0 < q)
    (hfloor : ∀ S, q ≤ (markArrayLaw μ).real (Extinct c S)) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, ∀ K : ℕ, (∃ᶠ n in atTop, (generation c n R₀ ω).card ≤ K) →
      ω ∈ Extinct c R₀ := by
  have hint : Integrable ((Extinct c R₀).indicator (1 : Sample P → ℝ)) (markArrayLaw μ) :=
    (integrable_const 1).indicator (measurableSet_extinct hc R₀)
  filter_upwards [tendsto_ae_condExp_filtration μ hint,
    ae_all_iff.2 fun n => condExp_indicator_extinct μ hc n R₀] with ω hlim hce K hK
  have hq1 : q ≤ 1 := (hfloor R₀).trans measureReal_le_one
  have hfreq : ∃ᶠ n in atTop, q ^ K ≤ (markArrayLaw μ)[(Extinct c R₀).indicator
      (1 : Sample P → ℝ) | filtration n] ω := hK.mono fun n hn => by
    rw [hce n]
    calc q ^ K ≤ q ^ (generation c n R₀ ω).card := pow_le_pow_of_le_one hq.le hq1 hn
      _ = ∏ _u ∈ generation c n R₀ ω, q := (Finset.prod_const q).symm
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hq.le) fun u _ => hfloor _
  have h := ge_of_tendsto_of_frequently hlim hfreq
  by_contra hω
  rw [Set.indicator_of_notMem hω] at h
  exact absurd h (not_le.2 (pow_pos hq K))

/-- **The critical case dies out**: for an eigenvector `M • v = v` (`ρ = 1`) with `0 < a ≤ v < ∞`
and an extinction floor `q > 0` at every type, the tree is finite almost surely. Here `M` is the
mean kernel and every `μ R` is a probability law. -/
theorem ae_mem_extinct_of_eigen_one [Countable V] (hc : MeasurableChildren c)
    {v : V → ℝ≥0∞} (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = v)
    (hvtop : ∀ S, v S ≠ ⊤) {a : ℝ≥0∞} (ha : 0 < a) (hva : ∀ S, a ≤ v S) {q : ℝ} (hq : 0 < q)
    (hfloor : ∀ S, q ≤ (markArrayLaw μ).real (Extinct c S)) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, ω ∈ Extinct c R₀ := by
  have hv1 : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = (1 : ℝ≥0∞) • v := by
    rw [one_smul]; exact hv
  have hatop : a ≠ ⊤ := ne_top_of_le_ne_top (hvtop R₀) (hva R₀)
  filter_upwards [ae_tendsto_limitProcess_sum_generation_div μ hc hv1 hvtop one_ne_zero
    ENNReal.one_ne_top R₀, ae_mem_extinct_of_frequently_card_generation_le μ hc hq hfloor R₀]
    with ω hlim hext
  obtain ⟨B, hB⟩ := hlim.bddAbove_range
  refine hext ⌈B / a.toReal⌉₊ (Frequently.of_forall fun n => ?_)
  have hsum : (generation c n R₀ ω).card * a.toReal ≤ B := by
    refine le_trans ?_ (hB ⟨n, rfl⟩)
    simp only [one_pow, div_one]
    rw [ENNReal.toReal_sum fun _ _ => hvtop _]
    calc (generation c n R₀ ω).card * a.toReal = ∑ _u ∈ generation c n R₀ ω, a.toReal := by
          simp
      _ ≤ _ := Finset.sum_le_sum fun u _ => ENNReal.toReal_mono (hvtop _) (hva _)
  have hapos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' hatop
  exact Nat.le_ceil _ |>.trans' ((le_div_iff₀ hapos).2 hsum) |> fun h => by exact_mod_cast h

/-! ### Second moments -/

section SecondMoment

variable {v : V → ℝ≥0∞} {ρ K : ℝ≥0∞}

/-- **The generation means along an eigenvector**: `𝔼[∑_{gen n} v] = ρ ^ n · v R₀`. Here
`M • v = ρ • v` for the mean kernel `M` of the process, and every `μ R` is a probability law. -/
theorem lintegral_sum_generation_of_eigen [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v) (n : ℕ) (R₀ : V) :
    ∫⁻ ω, ∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u) ∂markArrayLaw μ = ρ ^ n * v R₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := lintegral_mul_sum_generation_succ_of_eigen μ hc hv n R₀ (g := fun _ => 1)
      measurable_const
    simp only [one_mul] at h
    rw [h, ih, pow_succ]
    ring

/-- **The second moment, one step**: for `M • v = ρ • v` and a bound
`∫ (∑_S c R x S · v S)² dμ_R ≤ (ρ v R)² + K v R` on the second moment of the children's sum of `v`
(variance at most `K v R`), `𝔼[(∑_{gen (n+1)} v)²] ≤ ρ² 𝔼[(∑_{gen n} v)²] + K ρ ^ n v R₀`. Here `M`
is the mean kernel and every `μ R` is a probability law. -/
theorem lintegral_sq_sum_generation_succ_le [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (h2 : ∀ R, ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤ (ρ * v R) ^ 2 + K * v R)
    (n : ℕ) (R₀ : V) :
    ∫⁻ ω, (∑ w ∈ generation c (n + 1) R₀ ω, v (typeAt R₀ w)) ^ 2 ∂markArrayLaw μ ≤
      ρ ^ 2 * ∫⁻ ω, (∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) ^ 2 ∂markArrayLaw μ +
        K * (ρ ^ n * v R₀) := by
  classical
  set Y : V → Sample P → ℝ≥0∞ := fun T ω' => ∑ w ∈ generation c 1 T ω', v (typeAt T w) with hY
  have hYm : ∀ T, Measurable (Y T) := fun T => measurable_sum_generation hc 1 T fun _ =>
    measurable_const
  have hroot : ∀ R, MeasurePreserving (fun ω : Sample P => ω [] R) (markArrayLaw μ) (μ R) :=
    fun R => (measurePreserving_eval_infinitePi μ R).comp (measurePreserving_eval_infinitePi _ [])
  have hYeq : ∀ T ω', Y T ω' = ∑' S, (c T (ω' [] T) S : ℝ≥0∞) * v S := fun T ω' => by
    change ∑ w ∈ generation c 1 T ω', v (typeAt T w) = _
    rw [sum_generation_one]
    exact sum_slots_eq_tsum _ _
  have hY1 : ∀ T, ∫⁻ ω', Y T ω' ∂markArrayLaw μ = ρ * v T := fun T => by
    have h := lintegral_sum_generation μ hc (f := fun S (_ : P S) => v S)
      (fun _ => measurable_const) 1 T
    simp only [lintegral_const, measure_univ, mul_one, pow_one] at h
    rw [h, hv]
    rfl
  have hY2 : ∀ T, ∫⁻ ω', Y T ω' ^ 2 ∂markArrayLaw μ ≤ (ρ * v T) ^ 2 + K * v T := fun T => by
    simp_rw [hYeq]
    have hmeas : Measurable fun x : P T => (∑' S, (c T x S : ℝ≥0∞) * v S) ^ 2 :=
      measurable_apply_of_measurableSet_eq measurable_id (hc.measurableSet_eq T id)
        (F := fun f (_ : P T) => (∑' S, (f S : ℝ≥0∞) * v S) ^ 2) fun _ => measurable_const
    exact ((hroot T).lintegral_comp hmeas).le.trans (h2 T)
  set F : Finset (Address V) → ({u : Address V | u.length = n} → Sample P) → ℝ≥0∞ :=
    fun t η => (∑ u ∈ t, if h : u.length = n then Y (typeAt R₀ u) (η ⟨u, h⟩) else 0) ^ 2
    with hF
  have hFm : ∀ t, Measurable (F t) := fun t => (Finset.measurable_sum t fun u _ => by
    by_cases h : u.length = n
    · simp only [h, dite_true]
      exact (hYm _).comp (measurable_pi_apply _)
    · simp only [h, dite_false]
      exact measurable_const).pow_const 2
  have hpt : ∀ ω : Sample P, (∑ w ∈ generation c (n + 1) R₀ ω, v (typeAt R₀ w)) ^ 2 =
      F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω) := fun ω => by
    rw [sum_generation_add]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [dif_pos (length_of_mem_generation hu)]
    simp only [hY, typeAt_append]
    rfl
  have key := lintegral_mul_comp_generation_subtreeSamples μ hc n R₀ (g := fun _ => 1)
    measurable_const hFm
  simp only [one_mul] at key
  simp_rw [hpt]
  rw [key]
  have hin : ∀ ω, ∫⁻ ω', F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω')
      ∂markArrayLaw μ ≤ ρ ^ 2 * (∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) ^ 2 +
        K * ∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u) := fun ω => by
    set t := generation c n R₀ ω
    have ht : ∀ u ∈ t, u.length = n := fun u hu => length_of_mem_generation hu
    have hFt : ∀ ω', F t (subtreeSamples {u | u.length = n} ω') =
        ∑ u ∈ t, ∑ w ∈ t, Y (typeAt R₀ u) (shift u ω') * Y (typeAt R₀ w) (shift w ω') :=
      fun ω' => by
        simp only [hF, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => ?_
        rw [dif_pos (ht u hu), dif_pos (ht w hw)]
        rfl
    simp_rw [hFt]
    have hm : ∀ u w, Measurable fun ω' : Sample P =>
        Y (typeAt R₀ u) (shift u ω') * Y (typeAt R₀ w) (shift w ω') := fun u w =>
      ((hYm _).comp (measurable_shift u)).mul ((hYm _).comp (measurable_shift w))
    rw [lintegral_finsetSum _ fun u _ => Finset.measurable_sum _ fun w _ => hm u w]
    have hterm : ∀ u ∈ t, ∀ w ∈ t, ∫⁻ ω', Y (typeAt R₀ u) (shift u ω') *
        Y (typeAt R₀ w) (shift w ω') ∂markArrayLaw μ ≤
        ρ * v (typeAt R₀ u) * (ρ * v (typeAt R₀ w)) +
          if u = w then K * v (typeAt R₀ u) else 0 := fun u hu w hw => by
      by_cases huw : u = w
      · subst huw
        rw [if_pos rfl, ← sq]
        simp_rw [← sq]
        rw [(measurePreserving_shift μ u).lintegral_comp ((hYm _).pow_const 2)]
        exact hY2 _
      · rw [if_neg huw, add_zero]
        have hind : IndepFun (shift (P := P) u) (shift w) (markArrayLaw μ) :=
          (iIndepFun_subtreeSamples μ (isPrefixFree_setOf_length_eq n)).indepFun
            (i := ⟨u, ht u hu⟩) (j := ⟨w, ht w hw⟩) (by simpa using huw)
        rw [← hY1, ← hY1, ← (measurePreserving_shift μ u).lintegral_comp (hYm _),
          ← (measurePreserving_shift μ w).lintegral_comp (hYm _)]
        exact le_of_eq (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
          ((hYm _).comp (measurable_shift u)) ((hYm _).comp (measurable_shift w))
          (hind.comp (hYm _) (hYm _)))
    calc ∑ u ∈ t, ∫⁻ ω', ∑ w ∈ t, Y (typeAt R₀ u) (shift u ω') * Y (typeAt R₀ w) (shift w ω')
          ∂markArrayLaw μ
        = ∑ u ∈ t, ∑ w ∈ t, ∫⁻ ω', Y (typeAt R₀ u) (shift u ω') *
            Y (typeAt R₀ w) (shift w ω') ∂markArrayLaw μ :=
          Finset.sum_congr rfl fun u _ => lintegral_finsetSum _ fun w _ => hm u w
      _ ≤ ∑ u ∈ t, ∑ w ∈ t, (ρ * v (typeAt R₀ u) * (ρ * v (typeAt R₀ w)) +
            if u = w then K * v (typeAt R₀ u) else 0) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => hterm u hu w hw
      _ = ρ ^ 2 * (∑ u ∈ t, v (typeAt R₀ u)) ^ 2 + K * ∑ u ∈ t, v (typeAt R₀ u) := by
          rw [Finset.sum_congr rfl fun u _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          · rw [pow_two (∑ u ∈ t, v (typeAt R₀ u)), Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u hu => by simp [hu]
  calc ∫⁻ ω, ∫⁻ ω', F (generation c n R₀ ω) (subtreeSamples {u | u.length = n} ω')
        ∂markArrayLaw μ ∂markArrayLaw μ
      ≤ ∫⁻ ω, ρ ^ 2 * (∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) ^ 2 +
          K * ∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u) ∂markArrayLaw μ := lintegral_mono hin
    _ = _ := by
      have hs : Measurable fun ω : Sample P => ∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u) :=
        measurable_sum_generation hc n R₀ fun _ => measurable_const
      rw [lintegral_add_left ((hs.pow_const 2).const_mul _), lintegral_const_mul _
        (hs.pow_const 2), lintegral_const_mul _ hs, lintegral_sum_generation_of_eigen μ hc hv]

/-- **A bound on the second moments of the additive martingale**, the same at every `n`: for the
mean kernel `M` with `M • v = ρ • v`, `ρ ∈ (0, ∞)`, and the bound
`∫ (∑_S c R x S · v S)² dμ_R ≤ (ρ v R)² + K v R` on the second moment of the children's sum of `v`,
`𝔼[(∑_{gen n} v / ρ ^ n)²] ≤ v R₀² + K v R₀ ρ⁻² (1 − ρ⁻¹)⁻¹`. The right side is finite when `ρ > 1`,
`K < ∞` and `v R₀ < ∞` (`sq_add_mul_inv_ne_top`). Here every `μ R` is a probability law. -/
theorem lintegral_sq_sum_generation_div_le [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (h2 : ∀ R, ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤ (ρ * v R) ^ 2 + K * v R)
    (hρ0 : ρ ≠ 0) (hρtop : ρ ≠ ⊤) (n : ℕ) (R₀ : V) :
    ∫⁻ ω, ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n) ^ 2 ∂markArrayLaw μ ≤
      v R₀ ^ 2 + K * v R₀ * (ρ⁻¹ ^ 2 * (1 - ρ⁻¹)⁻¹) := by
  set r := ρ⁻¹ with hr
  have hrρ : r * ρ = 1 := ENNReal.inv_mul_cancel hρ0 hρtop
  set A : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ ω, (∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) ^ 2 ∂markArrayLaw μ with hA
  have hE : ∀ n, ∫⁻ ω, ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n) ^ 2
      ∂markArrayLaw μ = r ^ (2 * n) * A n := fun n => by
    simp only [hA, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← pow_mul, hr]
    rw [lintegral_mul_const _ ((measurable_sum_generation hc n R₀ fun _ =>
      measurable_const).pow_const 2), mul_comm, mul_comm 2 n]
  have hstep : ∀ n, r ^ (2 * (n + 1)) * A (n + 1) ≤
      r ^ (2 * n) * A n + K * v R₀ * r ^ (n + 2) := fun n => by
    calc r ^ (2 * (n + 1)) * A (n + 1)
        ≤ r ^ (2 * (n + 1)) * (ρ ^ 2 * A n + K * (ρ ^ n * v R₀)) :=
          by gcongr; exact lintegral_sq_sum_generation_succ_le μ hc hv h2 n R₀
      _ = r ^ (2 * n) * A n * (r * ρ) ^ 2 + K * v R₀ * r ^ (n + 2) * (r * ρ) ^ n := by ring
      _ = r ^ (2 * n) * A n + K * v R₀ * r ^ (n + 2) := by
          rw [hrρ, one_pow, one_pow, mul_one, mul_one]
  have hsum : ∀ n, r ^ (2 * n) * A n ≤ v R₀ ^ 2 + K * v R₀ * ∑ k ∈ range n, r ^ (k + 2) := by
    intro n
    induction n with
    | zero => simp [hA]
    | succ n ih =>
      refine (hstep n).trans ?_
      rw [Finset.sum_range_succ, mul_add, ← add_assoc]
      gcongr
  rw [hE]
  refine (hsum n).trans ?_
  gcongr
  calc ∑ k ∈ range n, r ^ (k + 2) ≤ ∑' k, r ^ (k + 2) := ENNReal.sum_le_tsum _
    _ = r ^ 2 * (1 - r)⁻¹ := by
      simp_rw [pow_add, mul_comm _ (r ^ 2), ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- The bound of `lintegral_sq_sum_generation_div_le` is finite when `ρ > 1` and both `v R₀` and `K`
are finite. -/
theorem sq_add_mul_inv_ne_top {a : ℝ≥0∞} (hvtop : a ≠ ⊤) (hK : K ≠ ⊤) (hρ1 : 1 < ρ) :
    a ^ 2 + K * a * (ρ⁻¹ ^ 2 * (1 - ρ⁻¹)⁻¹) ≠ ⊤ := by
  have hr1 : ρ⁻¹ < 1 := ENNReal.inv_lt_one.2 hρ1
  refine ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top hvtop, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hK hvtop) (ENNReal.mul_ne_top (ENNReal.pow_ne_top hr1.ne_top)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne'))⟩

/-- **The additive martingale is square-integrable** for a finite eigenvector `M • v = ρ • v` of the
mean kernel with `1 < ρ < ∞`, under the second-moment bound
`∫ (∑_S c R x S v S)² dμ_R ≤ (ρ v R)² + K v R` with `K < ∞`. Here every `μ R` is a probability law.
-/
theorem memLp_sum_generation_div [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤)
    (h2 : ∀ R, ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤ (ρ * v R) ^ 2 + K * v R)
    (hK : K ≠ ⊤) (hρ1 : 1 < ρ) (hρtop : ρ ≠ ⊤) (R₀ : V) (n : ℕ) :
    MemLp (fun ω => ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal) 2
      (markArrayLaw μ) := by
  have hX := (measurable_sum_generation_div (v := v) (ρ := ρ) hc n R₀).mono
    (filtration.le n) le_rfl
  refine (memLp_two_iff_integrable_sq hX.ennreal_toReal.aestronglyMeasurable).2 ?_
  simp_rw [← ENNReal.toReal_pow]
  exact integrable_toReal_of_lintegral_ne_top (hX.pow_const 2).aemeasurable
    (ne_top_of_le_ne_top (sq_add_mul_inv_ne_top (hvtop R₀) hK hρ1)
      (lintegral_sq_sum_generation_div_le μ hc hv h2 (zero_lt_one.trans hρ1).ne' hρtop n R₀))

/-- **A bound on the second moments of the additive martingale**, the same at every `n` (real form):
`𝔼 W_n² ≤ v R₀² + K v R₀ ρ⁻² (1 − ρ⁻¹)⁻¹` for a finite eigenvector `M • v = ρ • v` of the mean
kernel with `1 < ρ < ∞` and the second-moment bound `∫ (∑_S c R x S v S)² dμ_R ≤ (ρ v R)² + K v R`
with `K < ∞`. Here `W_n = ∑_{u ∈ gen n} v (type u) / ρ ^ n` and every `μ R` is a probability law. -/
theorem integral_sq_sum_generation_div_le [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤)
    (h2 : ∀ R, ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤ (ρ * v R) ^ 2 + K * v R)
    (hK : K ≠ ⊤) (hρ1 : 1 < ρ) (hρtop : ρ ≠ ⊤) (R₀ : V) (n : ℕ) :
    ∫ ω, ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal ^ 2 ∂markArrayLaw μ ≤
      (v R₀ ^ 2 + K * v R₀ * (ρ⁻¹ ^ 2 * (1 - ρ⁻¹)⁻¹)).toReal := by
  have hX := (measurable_sum_generation_div (v := v) (ρ := ρ) hc n R₀).mono
    (filtration.le n) le_rfl
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ1).ne'
  simp_rw [← ENNReal.toReal_pow]
  rw [integral_toReal (hX.pow_const 2).aemeasurable (ae_of_all _ fun ω => (ENNReal.pow_ne_top
    (ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun _ _ => hvtop _) (pow_ne_zero _ hρ0))).lt_top)]
  exact ENNReal.toReal_mono (sq_add_mul_inv_ne_top (hvtop R₀) hK hρ1)
    (lintegral_sq_sum_generation_div_le μ hc hv h2 hρ0 hρtop n R₀)

/-- **Harris's theorem on the tree, convergence in `L²`**: for a finite eigenvector `M • v = ρ • v`
with `1 < ρ < ∞` and the second-moment bound (variance of the children's sum of `v` at most `K v`,
`K < ∞`), the additive martingale converges in `L²` to its limit `W`. Here `M` is the mean kernel
and every `μ R` is a probability law. -/
theorem tendsto_eLpNorm_sum_generation_div_sub_limitProcess [Countable V]
    (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤)
    (h2 : ∀ R, ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤ (ρ * v R) ^ 2 + K * v R)
    (hK : K ≠ ⊤) (hρ1 : 1 < ρ) (hρtop : ρ ≠ ⊤) (R₀ : V) :
    Tendsto (fun n => eLpNorm
      ((fun ω => ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal) -
        filtration.limitProcess
          (fun n ω => ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal)
          (markArrayLaw μ)) 2 (markArrayLaw μ)) atTop (𝓝 0) :=
  (martingale_sum_generation_div μ hc hv hvtop (zero_lt_one.trans hρ1).ne' hρtop R₀
    ).tendsto_eLpNorm_two_limitProcess (memLp_sum_generation_div μ hc hv hvtop h2 hK hρ1 hρtop R₀)
    (integral_sq_sum_generation_div_le μ hc hv hvtop h2 hK hρ1 hρtop R₀)

/-- **Harris's theorem on the tree, the mean of the limit**: `𝔼 W = v R₀` for a finite eigenvector
`M • v = ρ • v` of the mean kernel with `1 < ρ < ∞` and the second-moment bound (variance of the
children's sum of `v` at most `K v`, `K < ∞`). Here `W` is the limit of the additive martingale and
every `μ R` is a probability law. -/
theorem integral_limitProcess_sum_generation_div [Countable V] (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤)
    (h2 : ∀ R, ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤ (ρ * v R) ^ 2 + K * v R)
    (hK : K ≠ ⊤) (hρ1 : 1 < ρ) (hρtop : ρ ≠ ⊤) (R₀ : V) :
    ∫ ω, filtration.limitProcess
      (fun n ω => ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal)
      (markArrayLaw μ) ω ∂markArrayLaw μ = (v R₀).toReal := by
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ1).ne'
  have hL2 := memLp_sum_generation_div μ hc hv hvtop h2 hK hρ1 hρtop R₀
  have hW := Filtration.memLp_limitProcess_of_integral_sq_le (ℱ := filtration) hL2
    (integral_sq_sum_generation_div_le μ hc hv hvtop h2 hK hρ1 hρtop R₀)
  have h := tendsto_integral_of_L1' _ hW.1
    (Eventually.of_forall fun n => (hL2 n).integrable one_le_two)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_sum_generation_div_sub_limitProcess μ hc hv hvtop h2 hK hρ1 hρtop R₀)
      (fun _ => zero_le) fun n => eLpNorm_le_eLpNorm_of_exponent_le one_le_two
        ((hL2 n).1.sub hW.1))
  simp only [integral_sum_generation_div μ hc hv hvtop hρ0 hρtop] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end SecondMoment

/-! ### The zero set of the limit -/

/-- **An event that splits over the subtrees and has probability bounded away from one lies in
extinction**: let the events `E S` be measurable, let `E R₀` hold exactly when, at every generation
`n`, `E` holds at the subtree of every node of generation `n`, and let `ℙ(E S) ≤ η < 1` at every
type. Then almost surely on `E R₀` the tree from `R₀` is finite. Here every `μ R` is a probability
law. -/
theorem ae_mem_extinct_of_forall_measureReal_le [Countable V] (hc : MeasurableChildren c)
    {E : V → Set (Sample P)} (hE : ∀ R, MeasurableSet (E R)) {R₀ : V}
    (hmul : ∀ n ω, ω ∈ E R₀ ↔ ∀ u ∈ generation c n R₀ ω, shift u ω ∈ E (typeAt R₀ u))
    {η : ℝ} (hη : η < 1) (hle : ∀ S, (markArrayLaw μ).real (E S) ≤ η) :
    ∀ᵐ ω ∂markArrayLaw μ, ω ∈ E R₀ → ω ∈ Extinct c R₀ := by
  classical
  have hint : Integrable ((E R₀).indicator (1 : Sample P → ℝ)) (markArrayLaw μ) :=
    (integrable_const 1).indicator (hE R₀)
  filter_upwards [tendsto_ae_condExp_filtration μ hint,
    ae_all_iff.2 fun n => condExp_indicator_of_forall_mem_shift μ hc n R₀ hE (hmul n)]
    with ω hlim hce hω
  by_contra hne
  have hprod : ∀ n, ∏ u ∈ generation c n R₀ ω, (markArrayLaw μ).real (E (typeAt R₀ u)) ≤ η :=
    fun n => by
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 fun h => hne ⟨n, h⟩
      rw [← Finset.mul_prod_erase _ _ hu]
      exact (mul_le_of_le_one_right measureReal_nonneg (Finset.prod_le_one
        (fun _ _ => measureReal_nonneg) fun _ _ => measureReal_le_one)).trans (hle _)
  have h1 : (1 : ℝ) ≤ η := by
    have h := le_of_tendsto' (hlim.congr hce) hprod
    rwa [Set.indicator_of_mem hω, Pi.one_apply] at h
  exact absurd h1 (not_le.2 hη)

section ZeroLimit

variable {v : V → ℝ≥0∞} {ρ K : ℝ≥0∞}

omit [∀ R, MeasurableSpace (P R)] in
/-- **The additive martingale through the subtrees at generation `n`**:
`W_{n+m} = ρ⁻ⁿ ∑_{u ∈ gen n} W_m(subtree at u)`, in `[0, ∞]`. Here `W_n = ∑_{gen n} v / ρ ^ n` with
`ρ ∈ (0, ∞)`. -/
theorem sum_generation_add_div (hρ0 : ρ ≠ 0) (hρtop : ρ ≠ ⊤) (n m : ℕ) (R₀ : V)
    (ω : Sample P) :
    (∑ w ∈ generation c (n + m) R₀ ω, v (typeAt R₀ w)) / ρ ^ (n + m) =
      (ρ ^ n)⁻¹ * ∑ u ∈ generation c n R₀ ω,
        (∑ w ∈ generation c m (typeAt R₀ u) (shift u ω), v (typeAt (typeAt R₀ u) w)) / ρ ^ m := by
  rw [sum_generation_add, div_eq_mul_inv, pow_add, ENNReal.mul_inv
    (Or.inr (ENNReal.pow_ne_top hρtop)) (Or.inr (pow_ne_zero _ hρ0)), Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [typeAt_append, div_eq_mul_inv]
  ring

omit [∀ R, MeasurableSpace (P R)] in
/-- **The event `W_n → 0` splits over the subtrees at generation `n`**: the additive martingale from
`R₀` tends to `0` iff it does in the subtree at every node of generation `n`. Here
`W_n = ∑_{gen n} v / ρ ^ n` with `ρ ∈ (0, ∞)`. -/
theorem tendsto_sum_generation_div_zero_iff (hρ0 : ρ ≠ 0) (hρtop : ρ ≠ ⊤) (n : ℕ) (R₀ : V)
    (ω : Sample P) :
    Tendsto (fun k => (∑ w ∈ generation c k R₀ ω, v (typeAt R₀ w)) / ρ ^ k) atTop (𝓝 0) ↔
      ∀ u ∈ generation c n R₀ ω, Tendsto (fun k =>
        (∑ w ∈ generation c k (typeAt R₀ u) (shift u ω), v (typeAt (typeAt R₀ u) w)) / ρ ^ k)
        atTop (𝓝 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat n]
  simp_rw [add_comm _ n, sum_generation_add_div hρ0 hρtop n _ R₀ ω]
  have hc0 : (ρ ^ n)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top hρtop)
  have hct : (ρ ^ n)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ hρ0)
  constructor
  · intro h u hu
    have h' := (ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.pow_ne_top hρtop)) : Tendsto _ _
      (𝓝 ((ρ ^ n) * 0)))
    rw [mul_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => bot_le)
      fun k => ?_
    rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ hρ0) (ENNReal.pow_ne_top hρtop), one_mul]
    exact Finset.single_le_sum (f := fun u => (∑ w ∈ generation c k (typeAt R₀ u) (shift u ω),
      v (typeAt (typeAt R₀ u) w)) / ρ ^ k) (fun _ _ => bot_le) hu
  · intro h
    have h' := ENNReal.Tendsto.const_mul (tendsto_finsetSum _ h) (Or.inr hct)
    simpa using h'

/-- **`{W = 0}` is extinction (Harris)**: for a finite eigenvector `M • v = ρ • v` with `1 < ρ < ∞`,
`v ≥ a > 0`, and the second-moment bound (variance of the children's sum of `v` at most `K v`,
`K < ∞`), the limit `W` of the additive martingale vanishes exactly on extinction, up to a null set.
Nothing is asked of the extinction probabilities, which may be zero. Here `M` is the mean kernel and
every `μ R` is a probability law. -/
theorem limitProcess_sum_generation_div_eq_zero_ae_eq_extinct [Countable V]
    (hc : MeasurableChildren c)
    (hv : MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v = ρ • v)
    (hvtop : ∀ S, v S ≠ ⊤)
    (h2 : ∀ R, ∫⁻ x, (∑' S, (c R x S : ℝ≥0∞) * v S) ^ 2 ∂μ R ≤ (ρ * v R) ^ 2 + K * v R)
    (hK : K ≠ ⊤) (hρ1 : 1 < ρ) (hρtop : ρ ≠ ⊤) {a : ℝ≥0∞} (ha : 0 < a) (hva : ∀ S, a ≤ v S)
    (R₀ : V) :
    {ω | filtration.limitProcess
      (fun n ω => ((∑ u ∈ generation c n R₀ ω, v (typeAt R₀ u)) / ρ ^ n).toReal)
      (markArrayLaw μ) ω = 0} =ᵐ[markArrayLaw μ] (Extinct c R₀ : Set (Sample P)) := by
  classical
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans hρ1).ne'
  set X : V → ℕ → Sample P → ℝ≥0∞ := fun R n ω =>
    (∑ u ∈ generation c n R ω, v (typeAt R u)) / ρ ^ n with hX
  set Wl : V → Sample P → ℝ := fun R =>
    filtration.limitProcess (fun n ω => (X R n ω).toReal) (markArrayLaw μ) with hWl
  set Z : V → Set (Sample P) := fun R => {ω | Tendsto (fun n => X R n ω) atTop (𝓝 0)} with hZ
  have hXtop : ∀ R n ω, X R n ω ≠ ⊤ := fun R n ω =>
    ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun _ _ => hvtop _) (pow_ne_zero _ hρ0)
  have hXm : ∀ R n, Measurable (X R n) := fun R n =>
    (measurable_sum_generation_div hc n R).mono (filtration.le n) le_rfl
  have hZm : ∀ R, MeasurableSet (Z R) := fun R => measurableSet_tendsto _ (hXm R)
  have hZW : ∀ R, ∀ᵐ ω ∂markArrayLaw μ, (ω ∈ Z R ↔ Wl R ω = 0) := fun R => by
    filter_upwards [ae_tendsto_limitProcess_sum_generation_div μ hc hv hvtop hρ0 hρtop R]
      with ω hω
    have hiff := ENNReal.tendsto_toReal_iff (fi := atTop) (fun n => hXtop R n ω)
      ENNReal.zero_ne_top
    rw [ENNReal.toReal_zero] at hiff
    exact ⟨fun hz => tendsto_nhds_unique hω (hiff.2 hz), fun hw => hiff.1 (hw ▸ hω)⟩
  -- a uniform bound `ℙ(W = 0) ≤ 1 - δ`, by the second-moment method
  set D := ρ⁻¹ ^ 2 * (1 - ρ⁻¹)⁻¹ with hD
  set κ := (K * D).toReal with hκ
  set a' := a.toReal with ha'
  have hatop : a ≠ ⊤ := ne_top_of_le_ne_top (hvtop R₀) (hva R₀)
  have ha'pos : 0 < a' := ENNReal.toReal_pos ha.ne' hatop
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  set δ := a' / (4 * (a' + κ)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]
    linarith
  have hZle : ∀ R, (markArrayLaw μ).real (Z R) ≤ 1 - δ := fun R => by
    have hL2 := memLp_sum_generation_div μ hc hv hvtop h2 hK hρ1 hρtop R
    have hbd := integral_sq_sum_generation_div_le μ hc hv hvtop h2 hK hρ1 hρtop R
    have hW2 := Filtration.memLp_limitProcess_of_integral_sq_le (ℱ := filtration) hL2 hbd
    have hWm : Measurable (Wl R) := (Filtration.stronglyMeasurable_limitProcess.mono
      (iSup_le fun n => filtration.le n)).measurable
    have hnn : 0 ≤ᵐ[markArrayLaw μ] Wl R := by
      filter_upwards [ae_tendsto_limitProcess_sum_generation_div μ hc hv hvtop hρ0 hρtop R]
        with ω hω
      exact ge_of_tendsto' hω fun n => ENNReal.toReal_nonneg
    have hsq : ∫ ω, Wl R ω ^ 2 ∂markArrayLaw μ ≤
        (v R ^ 2 + K * v R * D).toReal :=
      le_of_tendsto' (tendsto_integral_sq_of_tendsto_eLpNorm_two hL2 hW2
        (tendsto_eLpNorm_sum_generation_div_sub_limitProcess μ hc hv hvtop h2 hK hρ1 hρtop R)) hbd
    set m := (v R).toReal with hm
    have hmpos : 0 < m := ENNReal.toReal_pos (ha.trans_le (hva R)).ne' (hvtop R)
    have ham : a' ≤ m := ENNReal.toReal_mono (hvtop R) (hva R)
    have hC : (v R ^ 2 + K * v R * D).toReal = m * (m + κ) := by
      have hKD : K * D ≠ ⊤ := by
        have := sq_add_mul_inv_ne_top (ρ := ρ) (hvtop R) hK hρ1
        exact ENNReal.mul_ne_top hK (ENNReal.mul_ne_top (ENNReal.pow_ne_top
          (ENNReal.inv_lt_one.2 hρ1).ne_top) (ENNReal.inv_ne_top.2
            (tsub_pos_of_lt (ENNReal.inv_lt_one.2 hρ1)).ne'))
      rw [show K * v R * D = K * D * v R by ring, ENNReal.toReal_add
        (ENNReal.pow_ne_top (hvtop R)) (ENNReal.mul_ne_top hKD (hvtop R)), ENNReal.toReal_pow,
        ENNReal.toReal_mul]
      ring
    have hpz := ProbabilityTheory.sq_div_four_mul_le_measureReal_ne_zero hWm hW2 hnn hmpos
      (integral_limitProcess_sum_generation_div μ hc hv hvtop h2 hK hρ1 hρtop R)
      (hsq.trans_eq hC)
    have hpz' : δ ≤ (markArrayLaw μ).real {ω | Wl R ω ≠ 0} := by
      refine le_trans ?_ hpz
      rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left ham hκ0]
    have hsub : Z R ≤ᵐ[markArrayLaw μ] {ω | Wl R ω ≠ 0}ᶜ := by
      filter_upwards [hZW R] with ω hω hz
      change ω ∈ ({ω | Wl R ω ≠ 0} : Set (Sample P))ᶜ
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
      exact hω.1 hz
    have : (markArrayLaw μ).real (Z R) ≤ (markArrayLaw μ).real {ω | Wl R ω ≠ 0}ᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    rw [measureReal_compl (s := {ω | Wl R ω ≠ 0}) (hWm (measurableSet_singleton 0).compl),
      probReal_univ]
      at this
    linarith
  have hmul : ∀ n ω, ω ∈ Z R₀ ↔ ∀ u ∈ generation c n R₀ ω, shift u ω ∈ Z (typeAt R₀ u) :=
    fun n ω => tendsto_sum_generation_div_zero_iff hρ0 hρtop n R₀ ω
  filter_upwards [hZW R₀, ae_mem_extinct_of_forall_measureReal_le μ hc hZm hmul
    (by linarith : 1 - δ < 1) hZle] with ω hzw hext
  refine propext ?_
  change Wl R₀ ω = 0 ↔ ω ∈ Extinct c R₀
  rw [← hzw]
  refine ⟨hext, ?_⟩
  · rintro ⟨N, hN⟩
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    simp [hX, generation_eq_empty_of_le hn hN]

end ZeroLimit

end MarkedGaltonWatson
