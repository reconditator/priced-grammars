/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.ImageLawDiscovery
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Sweep.StageClock
import PricedGrammars.Classical.Calculus.LogExpansion
import PricedGrammars.Classical.Probability.DiscoveryDraws
import PricedGrammars.DerivationLaw.Census.CountingExponentFromDrawnRows
import PricedGrammars.DerivationLaw.Census.CountingExponentLimsup
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.PricedDiscoveryLaw
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.YieldImages

/-!
# Discovery through a map of the derivations

Drawing derivations from the derivation law `μ = G.derivationMeasure Q hQp s` of drawn rows `Q`
(the pricing output of a priced grammar, or the rows a cut pricing draws) and reading each draw
through a map `φ : G.Derivation s → Y` — its yield, a coarser label, any forgetful reading — is
drawing from the image law `P^φ = μ.map φ`. This module compares discovery of images with
discovery of derivations, at every start `s` and every map.

Merging derivations can only slow discovery: run by run the distinct images are at most the distinct
derivations, the image exponent `β^φ` is at most the discovery exponent `β*`, no powered sum of
order in `(0, 1]` grows, and the occupancy ceiling and the almost-sure upper exponent hold at the
image law with `β^φ` in place of `β*`. When at most `K` derivations of positive mass share an image,
merging loses at most a factor `K`: the image exponent equals `β*`, the distinct images keep a `1/K`
share of the distinct derivations almost surely, the counting functions satisfy
`ν(x)/K ≤ ν^φ(x) ≤ ν(K x)`, and on a productive skeleton the limit statements of discovery — the
counting exponent and the almost-sure exponent of the distinct count — hold for images unchanged.
The same three equalities of exponents hold when the largest number of derivations of probability at
least `1/x` that share an image grows slower than every power of `x`; it is enough that, among the
derivations of one size, the number sharing an image grows slower than every exponential of the
size, for instance polynomially.

## Main results

* `PricedGrammars.ImageDiscovery.isProbabilityMeasure_map_derivationMeasure` — the image law is a
  probability law (drawn rows).
* `PricedGrammars.ImageDiscovery.lawExponent_map_le_discoveryExponent` — `β^φ ≤ β*`.
* `PricedGrammars.ImageDiscovery.tsum_map_rpow_le_poweredSum` — `Σ_y P^φ(y)^β ≤ Y_β(s)` for
  `0 < β ≤ 1`.
* `PricedGrammars.ImageDiscovery.lintegral_distinctCount_map_le` — for a countable image type, the
  expected number of distinct images among `N` draws from `P^φ` is at most `N^β · Σ_y P^φ(y)^β`,
  `0 ≤ β ≤ 1`.
* `PricedGrammars.ImageDiscovery.ae_limsup_log_distinctCountUpto_map_le` — for a countable image
  type, almost surely `limsup_N ln U^φ(N) / ln N ≤ β^φ` along draws from `P^φ`.
* `PricedGrammars.ImageDiscovery.lawExponent_map_eq_discoveryExponent` — at bounded fibres,
  `β^φ = β*`.
* `PricedGrammars.ImageDiscovery.ae_distinctCountUpto_comp_bounds` — at bounded fibres, almost
  surely along draws from `μ`, `U(N)/K ≤ U^φ(N) ≤ U(N)` at every `N`.
* `PricedGrammars.ImageDiscovery.countingFunction_map_bounds` — at bounded fibres,
  `ν(x)/K ≤ ν^φ(x) ≤ ν(K x)` at every `x > 0`.
* `PricedGrammars.ImageDiscovery.eventually_countingFunction_pos` — the counting function of the
  derivation law is eventually positive.
* `PricedGrammars.ImageDiscovery.tendsto_log_lawCountingFunction_map`,
  `PricedGrammars.ImageDiscovery.ae_tendsto_log_distinctCountUpto_map`,
  `PricedGrammars.ImageDiscovery.discovery_limits_map` — at bounded fibres on a productive
  skeleton, `ln ν^φ(x) / ln x → β*`, and for a countable image type, almost surely
  `ln U^φ(N) / ln N → β*` (with `limsup` equal to `β*`) along draws from `P^φ`.
* `PricedGrammars.ImageDiscovery.lawExponent_map_eq_discoveryExponent_of_multiplicity`,
  `PricedGrammars.ImageDiscovery.discovery_limits_map_of_multiplicity` — with `K(x)` the largest
  number of derivations of probability at least `1/x` sharing an image
  (`ProbabilityTheory.Occupancy.heavyFiberCard`): if `ln K(x) / ln x → 0`, then `β^φ = β*`, and on a
  productive skeleton with countably many images the two limits above hold.
* `PricedGrammars.ImageDiscovery.discovery_map_of_subexponential_nodeCount`,
  `PricedGrammars.ImageDiscovery.discovery_map_of_polynomial_nodeCount` — the same conclusions when
  at most `C e^{ε n}` derivations of size `n` and positive probability share an image, for every
  `ε > 0` with its own `C`, and when at most `C (n + 1)^d` do;
  `PricedGrammars.ImageDiscovery.tendsto_log_heavyFiberCard_of_nodeCount` — that such a bound gives
  `ln K(x) / ln x → 0`.

Every statement assumes priced rows, and those that form a law from them take its properness as an
argument; the limit statements also assume a productive skeleton.

## Modeling decisions

* **The law and its image.** `μ = G.derivationMeasure Q hQp s` with `Q` drawn rows
  (`Skeleton.IsDrawnRows`), so `μ` is a probability law with subcritical rows; the
  derivations carry the discrete measurable structure, so every map `φ` is measurable and
  `P^φ = μ.map φ`. The image type `Y` needs measurable singletons, and is countable exactly in the
  statements that draw from `P^φ`.
* **The exponents.** `β^φ = Occupancy.lawExponent (μ.map φ)`, `β* = G.discoveryExponent Q s`; the
  powered sum of the derivations is `G.poweredSum Q β s`.
* **Counts.** `U(N)` and `U^φ(N)` are `Occupancy.distinctCountUpto N ω` and
  `Occupancy.distinctCountUpto N (φ ∘ ω)` along draws `ω` from `μ`, or the distinct count along
  draws from `P^φ`; `ν = G.countingFunction Q s`, `ν^φ = StageClock.lawCountingFunction (μ.map φ)`.
* **Bounded fibres** are `Occupancy.BoundedFibers φ μ K`: at most `K` derivations of positive mass
  share an image; derivations of mass zero are not counted, which is why the distinct-count lower
  bound is almost sure.

## Scope

* The lower bounds on the counts and on the counting function at every `x` need bounded fibres.
  The equality of exponents and the limit statements need that few derivations of large probability
  share an image, `ln K(x) / ln x → 0`; where that fails only the one-sided statements are proved,
  and the limits can fail (`PricedGrammars.ImageOscillation.image_oscillation_witness`).
* The limit statements need a productive skeleton (the counting exponent of the derivation law is
  read from it); the one-sided statements do not.
* The occupancy ceiling is stated for `β ∈ [0, 1]` only, and at `β = 0` it counts every image,
  massless ones included.
* No statement here is about strata, pressures or string languages.

## Tags

image law, yield, discovery exponent, counting function, distinct count, bounded fibres
-/
@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars.ImageDiscovery

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}
  {Y : Type*} [MeasurableSpace Y]

/-- **The image law of a priced derivation law is a probability law.** Here `Q` is proper drawn
rows. -/
theorem isProbabilityMeasure_map_derivationMeasure
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (φ : G.Derivation s → Y) :
    IsProbabilityMeasure ((G.derivationMeasure Q hQp s).map φ) := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  exact Measure.isProbabilityMeasure_map (measurable_of_countable φ).aemeasurable

variable [MeasurableSingletonClass Y]

/-- **The image exponent is at most the discovery exponent**: `β^φ ≤ β*` at every map of the
derivations. Here `Q` is proper drawn rows. -/
theorem lawExponent_map_le_discoveryExponent
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    (φ : G.Derivation s → Y) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) ≤ G.discoveryExponent Q s := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  exact (Occupancy.lawExponent_map_le _ φ).trans
    (lawExponent_derivationMeasure hQp (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
      s).le

/-- **Merging derivations lowers the powered sum** at every order `β ∈ (0, 1]`: `Σ_y P^φ(y)^β ≤
Y_β(s)`. Here `Q` is proper drawn rows. -/
theorem tsum_map_rpow_le_poweredSum (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (φ : G.Derivation s → Y) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) :
    ∑' y, (G.derivationMeasure Q hQp s).map φ {y} ^ β ≤ G.poweredSum Q β s :=
  (Occupancy.tsum_map_singleton_rpow_le _ φ hβ0 hβ1).trans_eq
    (PricedDiscoveryLaw.tsum_derivationMeasure_rpow hQ hQp s β)

/-- **The occupancy ceiling at the image law**: the expected number of distinct images among the
first `N` independent draws from the image law is at most `N^β · Σ_y P^φ(y)^β`, `0 ≤ β ≤ 1`. Here
`P^φ` is the image law of the derivation law under the map `φ`, and `Q` is proper drawn rows. -/
theorem lintegral_distinctCount_map_le (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) [Countable Y] (φ : G.Derivation s → Y) (N : ℕ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∫⁻ ω, (Occupancy.distinctCount (Occupancy.prefixSample N ω) : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ) ≤
      (N : ℝ≥0∞) ^ β * ∑' y, (G.derivationMeasure Q hQp s).map φ {y} ^ β := by
  have := isProbabilityMeasure_map_derivationMeasure hQ hQp s φ
  exact Occupancy.lintegral_distinctCount_prefixSample_le _ N hβ0 hβ1

/-- **The almost-sure upper exponent at the image law**: along independent draws from the image law,
`limsup_N ln U^φ(N) / ln N ≤ β^φ` almost surely. Here `U^φ(N)` is the number of distinct images
among the first `N` draws, `β^φ` is the exponent of the image law, and `Q` is proper drawn rows. -/
theorem ae_limsup_log_distinctCountUpto_map_le
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) [Countable Y]
    (φ : G.Derivation s → Y) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
      limsup (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop ≤
        Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  have := isProbabilityMeasure_map_derivationMeasure hQ hQp s φ
  exact Occupancy.ae_limsup_log_distinctCountUpto_le _ (Occupancy.lawExponent_nonneg _)
    ((lawExponent_map_le_discoveryExponent hQ hQp s φ).trans_lt
      (PricedDiscoveryLaw.discoveryExponent_lt_one hQ s))
    fun β hβ _ => Occupancy.tsum_map_rpow_ne_top_of_lawExponent_lt _ φ hβ

/-- **At bounded fibres the image exponent is the discovery exponent**: `β^φ = β*` when at most `K`
derivations of positive mass share an image. Here `Q` is proper drawn rows. -/
theorem lawExponent_map_eq_discoveryExponent
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    (φ : G.Derivation s → Y) {K : ℕ}
    (hK : Occupancy.BoundedFibers φ (G.derivationMeasure Q hQp s) K) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) = G.discoveryExponent Q s := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  exact (hK.lawExponent_map_eq _).trans
    (lawExponent_derivationMeasure hQp (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **At bounded fibres the distinct images keep a `1/K` share of the distinct derivations**: almost
surely along independent draws from the derivation law, at every `N`, `U(N)/K ≤ U^φ(N) ≤ U(N)`. Here
at most `K` derivations of positive mass share an image, `U(N)` and `U^φ(N)` are the numbers of
distinct derivations and of distinct images among the first `N` draws, and `Q` is proper drawn rows.
-/
theorem ae_distinctCountUpto_comp_bounds
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    (φ : G.Derivation s → Y) {K : ℕ}
    (hK : Occupancy.BoundedFibers φ (G.derivationMeasure Q hQp s) K) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s), ∀ N : ℕ,
      Occupancy.distinctCountUpto N ω / K ≤ Occupancy.distinctCountUpto N (φ ∘ ω) ∧
        Occupancy.distinctCountUpto N (φ ∘ ω) ≤ Occupancy.distinctCountUpto N ω := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  filter_upwards [Occupancy.ae_forall_measure_singleton_ne_zero (G.derivationMeasure Q hQp s)]
    with ω hω N
  refine ⟨?_, Occupancy.distinctCountUpto_comp_le φ N ω⟩
  have hKpos := hK.pos
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  rw [div_le_iff₀ hKR]
  have := hK.distinctCount_le_mul (Occupancy.prefixSample N ω) fun i => hω i
  unfold Occupancy.distinctCountUpto
  rw [mul_comm]
  exact_mod_cast this

/-- **The counting-function sandwich at bounded fibres**: when at most `K` derivations of positive
mass share an image, at every horizon `x > 0`, `ν(x)/K ≤ ν^φ(x) ≤ ν(K x)`. Here `Q` is proper drawn
rows. -/
theorem countingFunction_map_bounds (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (φ : G.Derivation s → Y) {K : ℕ}
    (hK : Occupancy.BoundedFibers φ (G.derivationMeasure Q hQp s) K) {x : ℝ} (hx : 0 < x) :
    (G.countingFunction Q s x : ℝ) / K ≤
        StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x ∧
      StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x ≤
        G.countingFunction Q s (K * x) := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  have hKpos := hK.pos
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  rw [PricedDiscoveryLaw.countingFunction_eq_nu hQ hQp s,
    PricedDiscoveryLaw.countingFunction_eq_nu hQ hQp s, StageClock.lawCountingFunction_eq]
  refine ⟨?_, hK.nu_map_le_nu_mul hKpos hx⟩
  rw [div_le_iff₀ hKR, mul_comm]
  exact_mod_cast hK.nu_le_mul_nu_map hx


/-- The counting function of the derivation law is eventually positive. Here `Q` is proper drawn
rows. -/
theorem eventually_countingFunction_pos
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    ∀ᶠ x in atTop, 0 < G.countingFunction Q s x := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  obtain ⟨τ, hτ⟩ := exists_prob_pos hQp (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s
  have hsum := PricedDiscoveryLaw.summable_prob hQ s
  filter_upwards [eventually_ge_atTop (1 / τ.prob Q)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  rw [countingFunction_eq, Occupancy.nu]
  refine (Set.ncard_pos (Occupancy.finite_heavySet hsum hx0)).2 ⟨τ, ?_⟩
  rw [Occupancy.mem_heavySet_iff, div_le_iff₀ hx0]
  rw [div_le_iff₀ hτ] at hx
  linarith

/-- **The counting exponent of the image law at bounded fibres**: `ln ν^φ(x) / ln x → β*` on a
productive skeleton. Here boundedly many derivations of positive mass share an image, `ν^φ(x)` is
the number of images of mass at least `1/x`, `β*` is the discovery exponent, and `Q` is proper drawn
rows. -/
theorem tendsto_log_lawCountingFunction_map (hprod : G.Productive)
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    (φ : G.Derivation s → Y) {K : ℕ}
    (hK : Occupancy.BoundedFibers φ (G.derivationMeasure Q hQp s) K) :
    Tendsto (fun x : ℝ => Real.log
        (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
      atTop (𝓝 (G.discoveryExponent Q s)) := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  refine Occupancy.tendsto_log_div_log_of_sandwich hK.pos
    (tendsto_log_countingFunction_div_log_of_isDrawnRows hprod hQ s)
    (eventually_countingFunction_pos hQ s) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (countingFunction_map_bounds hQ hQp s φ hK hx).1
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (countingFunction_map_bounds hQ hQp s φ hK hx).2

/-- **The almost-sure discovery exponent of the image law at bounded fibres**: along independent
draws from the image law on a countable set, `ln U^φ(N) / ln N → β*` almost surely, on a productive
skeleton. Here boundedly many derivations of positive mass share an image, `U^φ(N)` is the number of
distinct images among the first `N` draws, `β*` is the discovery exponent, and `Q` is proper drawn
rows. -/
theorem ae_tendsto_log_distinctCountUpto_map (hprod : G.Productive)
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) [Countable Y]
    (φ : G.Derivation s → Y) {K : ℕ}
    (hK : Occupancy.BoundedFibers φ (G.derivationMeasure Q hQp s) K) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
      Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
        (𝓝 (G.discoveryExponent Q s)) := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  have := isProbabilityMeasure_map_derivationMeasure hQ hQp s φ
  refine Occupancy.ae_tendsto_log_distinctCountUpto_of_tendsto_log_nu _
    (PricedDiscoveryLaw.discoveryExponent_lt_one hQ s) (fun β hβ => ?_)
    (tendsto_log_lawCountingFunction_map hprod hQ hQp s φ hK)
  rw [← lawExponent_map_eq_discoveryExponent hQ hQp s φ hK] at hβ
  exact Occupancy.tsum_map_rpow_ne_top_of_lawExponent_lt _ φ hβ

/-- **The limit statements of discovery hold for images at bounded fibres**: the image law is a
probability law; the counting exponent `ln ν^φ(x) / ln x` has `limsup` equal to `β*`, `liminf` at
least `β*`, and limit `β*`; and almost surely along independent draws from the image law, `limsup_N
ln U^φ(N) / ln N = β*` and `ln U^φ(N) / ln N → β*`. Here `G` is productive and `Q` is proper drawn
rows. -/
theorem discovery_limits_map (hprod : G.Productive)
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) [Countable Y]
    (φ : G.Derivation s → Y) {K : ℕ}
    (hK : Occupancy.BoundedFibers φ (G.derivationMeasure Q hQp s) K) :
    IsProbabilityMeasure ((G.derivationMeasure Q hQp s).map φ) ∧
    limsup (fun x : ℝ => Real.log
        (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
      atTop = G.discoveryExponent Q s ∧
    G.discoveryExponent Q s ≤
      liminf (fun x : ℝ => Real.log
        (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
        atTop ∧
    Tendsto (fun x : ℝ => Real.log
        (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
      atTop (𝓝 (G.discoveryExponent Q s)) ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
      limsup (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop =
        G.discoveryExponent Q s) ∧
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
      Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
        (𝓝 (G.discoveryExponent Q s)) := by
  have ht := tendsto_log_lawCountingFunction_map hprod hQ hQp s φ hK
  have hae := ae_tendsto_log_distinctCountUpto_map hprod hQ hQp s φ hK
  exact ⟨isProbabilityMeasure_map_derivationMeasure hQ hQp s φ, ht.limsup_eq,
    ht.liminf_eq.ge, ht, hae.mono fun _ h => h.limsup_eq, hae⟩

end PricedGrammars.ImageDiscovery

namespace PricedGrammars.ImageDiscovery

/-! ### Few derivations of large mass to an image -/

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}
  {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **At slowly growing multiplicity the image exponent is the discovery exponent**: let `K(x)` be
the largest number of derivations from `s` of probability at least `1/x` that share an image under
`φ`. If `ln K(x)/ln x → 0` as `x → ∞`, then the image exponent `β^φ` is the discovery exponent `β*`.
Here `Q` is proper drawn rows; the skeleton need not be productive and the set of images need not be
countable. -/
theorem lawExponent_map_eq_discoveryExponent_of_multiplicity
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (φ : G.Derivation s → Y)
    (hK : Tendsto (fun x => Real.log (Occupancy.heavyFiberCard φ (G.derivationMeasure Q hQp s) x) /
      Real.log x) atTop (𝓝 0)) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) = G.discoveryExponent Q s := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  have := isProbabilityMeasure_map_derivationMeasure hQ hQp s φ
  refine le_antisymm (lawExponent_map_le_discoveryExponent hQ hQp s φ) ?_
  refine le_csInf ⟨1, zero_le_one, ?_⟩ fun β hβ => ?_
  · simp_rw [ENNReal.rpow_one]
    rw [Occupancy.tsum_map_singleton]
    exact measure_ne_top _ _
  obtain ⟨c, hc⟩ := Occupancy.exists_log_nu_div_log_le (G.derivationMeasure Q hQp s) φ hβ.1 hβ.2
  have hinv : Tendsto (fun x => (Real.log x)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hlim : Tendsto (fun x =>
      Real.log (Occupancy.heavyFiberCard φ (G.derivationMeasure Q hQp s) x) /
        Real.log x + β + c / Real.log x) atTop (𝓝 β) := by
    simpa [div_eq_mul_inv] using (hK.add_const β).add (hinv.const_mul c)
  rw [← CountingExponentLimsup.limsup_log_countingFunction_div_log hQ s, ← hlim.limsup_eq]
  refine limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 1, eventually_countingFunction_pos hQ s]
      with x hx hp
    rw [PricedDiscoveryLaw.countingFunction_eq_nu hQ hQp s] at hp ⊢
    exact hc x hx hp
  · refine IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_of_eventually_ge (a := 0) ?_)
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (CountingExponentLimsup.log_countingFunction_div_log_mem hQ s hx).1

/-- **The limit statements of discovery hold for images at slowly growing multiplicity**: let `K(x)`
be the largest number of derivations from `s` of probability at least `1/x` that share an image
under `φ`, and let `ln K(x)/ln x → 0`. Then the image law is a probability law, the counting
exponent `ln ν^φ(x)/ln x` tends to the discovery exponent `β*`, and almost surely along independent
draws from the image law `ln U^φ(N)/ln N → β*`, with `ν^φ(x)` the number of images of mass at least
`1/x` and `U^φ(N)` the number of distinct images among the first `N` draws. Here `G` is productive,
`Q` is proper drawn rows and the set of images is countable. -/
theorem discovery_limits_map_of_multiplicity (hprod : G.Productive)
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) [Countable Y]
    (φ : G.Derivation s → Y)
    (hK : Tendsto (fun x => Real.log (Occupancy.heavyFiberCard φ (G.derivationMeasure Q hQp s) x) /
      Real.log x) atTop (𝓝 0)) :
    IsProbabilityMeasure ((G.derivationMeasure Q hQp s).map φ) ∧
    Tendsto (fun x : ℝ => Real.log
        (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
      atTop (𝓝 (G.discoveryExponent Q s)) ∧
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
      Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
        (𝓝 (G.discoveryExponent Q s)) := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  have hP := isProbabilityMeasure_map_derivationMeasure hQ hQp s φ
  have hsum : ∀ β, G.discoveryExponent Q s < β →
      ∑' y, (G.derivationMeasure Q hQp s).map φ {y} ^ β ≠ ⊤ := fun β hβ => by
    rw [← lawExponent_map_eq_discoveryExponent_of_multiplicity hQ hQp s φ hK] at hβ
    exact Occupancy.tsum_map_rpow_ne_top_of_lawExponent_lt _ φ hβ
  have hν := tendsto_log_countingFunction_div_log_of_isDrawnRows hprod hQ s
  simp_rw [PricedDiscoveryLaw.countingFunction_eq_nu hQ hQp s] at hν
  have ht := Occupancy.tendsto_log_nu_map_div_log (G.derivationMeasure Q hQp s) φ hK hν hsum
  exact ⟨hP, ht, Occupancy.ae_tendsto_log_distinctCountUpto_of_tendsto_log_nu _
    (PricedDiscoveryLaw.discoveryExponent_lt_one hQ s) hsum ht⟩

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **Subexponentially many derivations per size give slow growth**: if for every `ε > 0` there is a
constant `C` such that at most `C e^{ε n}` derivations from `s` of size `n` and positive probability
share an image under `φ`, at every `n` and every image, then `ln K(x)/ln x → 0`, `K(x)` the largest
number of derivations of probability at least `1/x` that share an image. Here `Q` is proper drawn
rows. -/
theorem tendsto_log_heavyFiberCard_of_nodeCount
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (φ : G.Derivation s → Y)
    (hcard : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n y,
      ({τ : G.Derivation s | φ τ = y ∧ nodeCount τ = n ∧ 0 < τ.prob Q}.encard : ℝ≥0∞) ≤
        ENNReal.ofReal (C * Real.exp (ε * n))) :
    Tendsto (fun x => Real.log (Occupancy.heavyFiberCard φ (G.derivationMeasure Q hQp s) x) /
      Real.log x) atTop (𝓝 0) := by
  have := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  obtain ⟨t, ht, hmom⟩ := exists_pos_lintegral_exp_nodeCount_ne_top_of_isDrawnRows hQ hQp
  refine Occupancy.tendsto_log_heavyFiberCard_of_lintegral_exp _ φ (fun τ => nodeCount τ) ht
    (hmom s) fun ε hε => ?_
  obtain ⟨C, hC⟩ := hcard ε hε
  refine ⟨C, fun n y => le_trans (ENat.toENNReal_mono (Set.encard_le_encard ?_)) (hC n y)⟩
  rintro τ ⟨⟨h1, h2⟩, h3⟩
  refine ⟨h1, h2, lt_of_not_ge fun h => h3 ?_⟩
  rw [RootConditioning.derivationMeasure_singleton G hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ), ENNReal.ofReal_eq_zero.2 h]

/-- **Discovery of images at subexponential multiplicity**: if for every `ε > 0` there is a constant
`C` such that at most `C e^{ε n}` derivations from `s` of size `n` and positive probability share an
image under `φ`, at every `n` and every image, then the image exponent `β^φ` is the discovery
exponent `β*`; and on a productive skeleton with a countable set of images `ln ν^φ(x)/ln x → β*`
and, almost surely along independent draws from the image law, `ln U^φ(N)/ln N → β*`, with `ν^φ(x)`
the number of images of mass at least `1/x` and `U^φ(N)` the number of distinct images among the
first `N` draws. Here `Q` is proper drawn rows. -/
theorem discovery_map_of_subexponential_nodeCount
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (φ : G.Derivation s → Y)
    (hcard : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n y,
      ({τ : G.Derivation s | φ τ = y ∧ nodeCount τ = n ∧ 0 < τ.prob Q}.encard : ℝ≥0∞) ≤
        ENNReal.ofReal (C * Real.exp (ε * n))) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) = G.discoveryExponent Q s ∧
    (G.Productive → Countable Y →
      Tendsto (fun x : ℝ => Real.log
          (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
        atTop (𝓝 (G.discoveryExponent Q s)) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
        Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
          (𝓝 (G.discoveryExponent Q s))) :=
  have hK := tendsto_log_heavyFiberCard_of_nodeCount hQ hQp s φ hcard
  ⟨lawExponent_map_eq_discoveryExponent_of_multiplicity hQ hQp s φ hK, fun hprod _ =>
    (discovery_limits_map_of_multiplicity hprod hQ hQp s φ hK).2⟩

/-- **Discovery of images at polynomial multiplicity**: if at most `C (n + 1)^d` derivations from
`s` of size `n` and positive probability share an image under `φ`, at every `n` and every image,
then the image exponent `β^φ` is the discovery exponent `β*`; and on a productive skeleton with a
countable set of images `ln ν^φ(x)/ln x → β*` and, almost surely along independent draws from the
image law, `ln U^φ(N)/ln N → β*`, with `ν^φ(x)` the number of images of mass at least `1/x` and
`U^φ(N)` the number of distinct images among the first `N` draws. Here `Q` is proper drawn rows. -/
theorem discovery_map_of_polynomial_nodeCount
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (φ : G.Derivation s → Y)
    (C d : ℕ) (hcard : ∀ n y,
      {τ : G.Derivation s | φ τ = y ∧ nodeCount τ = n ∧ 0 < τ.prob Q}.encard ≤
        ((C * (n + 1) ^ d : ℕ) : ℕ∞)) :
    Occupancy.lawExponent ((G.derivationMeasure Q hQp s).map φ) = G.discoveryExponent Q s ∧
    (G.Productive → Countable Y →
      Tendsto (fun x : ℝ => Real.log
          (StageClock.lawCountingFunction ((G.derivationMeasure Q hQp s).map φ) x) / Real.log x)
        atTop (𝓝 (G.discoveryExponent Q s)) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (G.derivationMeasure Q hQp s).map φ),
        Tendsto (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop
          (𝓝 (G.discoveryExponent Q s))) := by
  refine discovery_map_of_subexponential_nodeCount hQ hQp s φ fun ε hε => ?_
  refine ⟨C * (d.factorial / ε ^ d * Real.exp ε), fun n y =>
    (ENat.toENNReal_mono (hcard n y)).trans ?_⟩
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left (Real.add_one_pow_le_exp (Nat.cast_nonneg n) hε d)
    (Nat.cast_nonneg C)).trans_eq (mul_assoc _ _ _).symm

end PricedGrammars.ImageDiscovery
