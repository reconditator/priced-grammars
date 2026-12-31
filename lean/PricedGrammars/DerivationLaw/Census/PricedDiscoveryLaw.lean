/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.KarlinOccupancy
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Pricing.ComponentPassSolve
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.DiscoveryDraws
import PricedGrammars.Classical.Probability.KarlinAlmostSure
import PricedGrammars.DerivationLaw.Census.PressureWeightForm

/-!
# Drawing derivations: the counting ceiling and the exponent of the distinct count

A skeleton with a drawn row assignment has, from each start rule, a law on its
derivations. Drawing from that law again and again, this file reads the two discovery numbers of
the run: the **counting function** `ν(x)`, the number of derivations of probability at least
`1/x`, and the number `U(N)` of distinct derivations among the first `N` draws.

Everything is carried by one quantity, the **powered derivation sum** `Y(β)`, and by the abscissa
past which it is finite, the **discovery exponent**. Past that abscissa Markov's inequality caps the
counting function by `x^β Y(β)` and the occupancy bounds sandwich the expected distinct count
between `(1 − e⁻¹) ν(N)` and `N^β Y(β)`; below one the abscissa is therefore an almost-sure ceiling
on the exponent of `U(N)`, and where the counting function has a matching polynomial floor it is the
exponent itself. With the counting function regularly varying of that index, the occupancy limit,
where the census grows exponentially and a cycle is reachable, turns the ceiling into the ratio
limit `U(N)/ν(N) → Γ(1 − β*)`.

## Main results

* `PricedDiscoveryLaw.atomMass_derivationMeasure`,
  `PricedDiscoveryLaw.tsum_derivationMeasure_rpow` — the derivation law's atoms are the derivation
  probabilities, and its powered atom sum is the powered derivation sum.
* `PricedDiscoveryLaw.countingFunction_le_rpow_mul_poweredSum` — **the counting ceiling**
  `ν(x) ≤ x^β Y(β)` at every positive horizon and every nonnegative order.
* `PricedDiscoveryLaw.mul_countingFunction_le_lintegral`,
  `PricedDiscoveryLaw.lintegral_le_rpow_mul_poweredSum`, `PricedDiscoveryLaw.batch_bounds` — **the
  batch sandwich** on the expected distinct count of the first `N` draws, and the horizon ceiling
  and batch sandwich together past the discovery exponent and below one.
* `PricedDiscoveryLaw.ae_limsup_log_distinctCountUpto_le` — **the almost-sure ceiling** on the
  exponent of the distinct count.
* `PricedDiscoveryLaw.ae_tendsto_log_distinctCountUpto` — **the almost-sure exponent**, under a
  counting floor.
* `PricedDiscoveryLaw.ae_tendsto_distinctCountUpto_div_countingFunctionReal` — **the ratio limit**,
  under regular variation of the counting function, with positive census growth and a reachable
  cycle.

## Modeling decisions

* **The assignment is drawn.** Every statement carries the hypothesis that the rows
  are a pricing's output or a cut pricing's drawn rows, on a skeleton; nothing is
  assumed of the charge, the shares or the solved charges beyond what that hypothesis gives, and
  no probability is formed or edited here. That the discovery exponent lies in `[0,1)` at a drawn
  assignment and the powered sum is finite strictly past it are another module's lemmas
  (`PricedDiscoveryLaw.discoveryExponent_nonneg`, `PricedDiscoveryLaw.discoveryExponent_lt_one`,
  `PricedDiscoveryLaw.poweredSum_ne_top_of_lt`, of `PressureWeightForm`), used here.
* **The draws are the coordinates of the infinite product.** A batch of `N` draws is the first `N`
  coordinates of the infinite product of the derivation law with itself, so the batch statements
  and the almost-sure statements are read against one and the same measure.
* **The expected distinct count is a lower integral.** The batch sandwich is stated in `[0, ∞]`,
  where it needs no integrability side condition; the real-valued reading is used only inside the
  almost-sure arguments, where the count is bounded by the batch size.
* **A vanishing discovery exponent is included.** Where the census does not grow the exponent is
  zero, and the almost-sure ceiling is still stated and still proved, with no hypothesis excluding
  that case; the ratio limit asks for positive census growth.

## Scope

1. **No counting floor is produced.** The almost-sure exponent and the ratio limit both consume a
   hypothesis on the counting function — an eventual polynomial floor, or regular variation. This
   file proves neither; it only transports them.
2. **No sharpness of the ceiling.** Nothing here says the almost-sure ceiling is attained without
   such a hypothesis.
3. **No rate.** Nothing is said about the speed of any convergence, nor about fluctuations of the
   distinct count around its mean.
4. **Nothing about other statistics of the run.** Only the distinct count and the counting
   function are treated; the size, the cost and the visitation of the drawn derivations are not.

## Tags

derivation law, distinct count, counting function, discovery exponent, powered sum, occupancy
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace PricedDiscoveryLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-! ### The derivation law read as a law on a countable set -/

/-- The atom weights of the derivation law are the derivation probabilities. Here `Q` is proper
drawn rows. -/
theorem atomMass_derivationMeasure (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) :
    ProbabilityTheory.Occupancy.atomMass (G.derivationMeasure Q hQp s)
      = fun τ : G.Derivation s => τ.prob Q := by
  funext τ
  have hone : G.derivationMeasure Q hQp s {τ} = ENNReal.ofReal (τ.prob Q) :=
    RootConditioning.derivationMeasure_singleton G hQp
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) τ
  change (G.derivationMeasure Q hQp s {τ}).toReal = τ.prob Q
  rw [hone, ENNReal.toReal_ofReal (EntropyLedger.prob_nonneg hQp τ)]

/-- The powered atom sum of the derivation law is the powered derivation sum. Here `Q` is proper
drawn rows. -/
theorem tsum_derivationMeasure_rpow (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (β : ℝ) :
    ∑' τ : G.Derivation s, (G.derivationMeasure Q hQp s) {τ} ^ β = G.poweredSum Q β s := by
  rw [G.poweredSum_eq Q β s]
  refine tsum_congr fun τ => ?_
  rw [RootConditioning.derivationMeasure_singleton G hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) τ]

/-- The counting function of the derivation law is the counting function of its atom weights. Here
`Q` is proper drawn rows. -/
theorem countingFunction_eq_nu (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (x : ℝ) :
    G.countingFunction Q s x
      = ProbabilityTheory.Occupancy.nu (ProbabilityTheory.Occupancy.atomMass (G.derivationMeasure Q
          hQp s)) x := by
  rw [atomMass_derivationMeasure hQ hQp s, G.countingFunction_eq Q s x]

/-- The real counting function of the derivation law is the guarded counting function of its atom
weights. -/
theorem countingFunctionReal_eq_nuR (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) (x : ℝ) :
    G.countingFunctionReal Q s x
      = ProbabilityTheory.Occupancy.nuR (ProbabilityTheory.Occupancy.atomMass (G.derivationMeasure Q
          hQp s)) x := by
  rw [atomMass_derivationMeasure hQ hQp s, G.countingFunctionReal_eq Q s x]

/-! ### The discovery exponent of a drawn assignment -/

/-- The powered atom sum of the derivation law is finite at every order past the discovery exponent
— the hypothesis the almost-sure ceiling consumes. Here `Q` is proper drawn rows. -/
theorem tsum_derivationMeasure_rpow_ne_top
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) {β : ℝ}
    (hβ : G.discoveryExponent Q s < β) :
    ∑' τ : G.Derivation s, (G.derivationMeasure Q hQp s) {τ} ^ β ≠ ⊤ := by
  rw [tsum_derivationMeasure_rpow hQ hQp s β]
  exact poweredSum_ne_top_of_lt hQ hβ

/-! ### The counting ceiling and the batch sandwich -/

/-- **The counting ceiling**: at every positive horizon and every nonnegative order the number of
derivations of probability at least `1/x` is at most `x^β` times the powered derivation sum. Here
`Q` is priced rows. -/
theorem countingFunction_le_rpow_mul_poweredSum
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) {β : ℝ} (hβ : 0 ≤ β)
    {x : ℝ} (hx : 0 < x) :
    (G.countingFunction Q s x : ℝ≥0∞) ≤ ENNReal.ofReal x ^ β * G.poweredSum Q β s := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hprob : IsProbabilityMeasure (G.derivationMeasure Q hQp s) :=
    BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  rw [countingFunction_eq_nu hQ hQp s x, ← tsum_derivationMeasure_rpow hQ hQp s β]
  exact ProbabilityTheory.Occupancy.nu_le_rpow_mul_tsum (G.derivationMeasure Q hQp s) hx hβ

/-- **The occupancy floor on a batch**: the expected number of distinct derivations among the first
`N` draws is at least `(1 − e⁻¹)` times the number of derivations of probability at least `1/N`.
Here `Q` is proper drawn rows and `1 ≤ N`. -/
theorem mul_countingFunction_le_lintegral
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal (1 - Real.exp (-1)) * (G.countingFunction Q s (N : ℝ) : ℝ≥0∞) ≤
      ∫⁻ ω, (ProbabilityTheory.Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample N
          ω) : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) := by
  have hprob : IsProbabilityMeasure (G.derivationMeasure Q hQp s) :=
    BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  rw [countingFunction_eq_nu hQ hQp s (N : ℝ),
    ProbabilityTheory.Occupancy.lintegral_prefixSample_distinctCount (G.derivationMeasure Q hQp s)
        N]
  exact ProbabilityTheory.Occupancy.mul_nu_le_lintegral_distinctCount (G.derivationMeasure Q hQp s)
      hN

/-- **The occupancy ceiling on a batch**: at every order in `(0,1]` the expected number of distinct
derivations among the first `N` draws is at most `N^β` times the powered derivation sum. Here `Q` is
proper drawn rows. -/
theorem lintegral_le_rpow_mul_poweredSum
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (N : ℕ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∫⁻ ω, (ProbabilityTheory.Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample N ω)
        : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s)
      ≤ (N : ℝ≥0∞) ^ β * G.poweredSum Q β s := by
  have hprob : IsProbabilityMeasure (G.derivationMeasure Q hQp s) :=
    BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  rw [ProbabilityTheory.Occupancy.lintegral_prefixSample_distinctCount (G.derivationMeasure Q hQp s)
      N,
    ← tsum_derivationMeasure_rpow hQ hQp s β]
  exact ProbabilityTheory.Occupancy.lintegral_distinctCount_le_rpow_mul_tsum (G.derivationMeasure Q
      hQp s)
    hβ0 hβ1

/-- The derivation probabilities are summable. Here `Q` is priced rows. -/
theorem summable_prob (hQ : Skeleton.IsDrawnRows G Q) (s : V) : Summable fun τ :
    G.Derivation s => τ.prob Q := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hprob : IsProbabilityMeasure (G.derivationMeasure Q hQp s) :=
    BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  have := ProbabilityTheory.Occupancy.summable_atomMass (G.derivationMeasure Q hQp s)
  rwa [atomMass_derivationMeasure hQ hQp s] at this

/-- **The horizon and batch bounds together**: past the discovery exponent and below one, the
counting ceiling at every positive horizon and the occupancy sandwich at every positive batch size.
Here `Q` is proper drawn rows. -/
theorem batch_bounds (hQ : Skeleton.IsDrawnRows G Q)
    (hQp : G.IsProperLaw Q) (s : V) :
    ∀ β : ℝ, G.discoveryExponent Q s < β → β < 1 →
      (∀ x : ℝ, 0 < x →
        (G.countingFunction Q s x : ℝ≥0∞) ≤ ENNReal.ofReal x ^ β * G.poweredSum Q β s) ∧
      ∀ N : ℕ, 1 ≤ N →
        ENNReal.ofReal (1 - Real.exp (-1)) * (G.countingFunction Q s N : ℝ≥0∞) ≤
            ∫⁻ ω, (ProbabilityTheory.Occupancy.distinctCount
                (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞)
              ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) ∧
          ∫⁻ ω, (ProbabilityTheory.Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample
              N ω) : ℝ≥0∞)
              ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) ≤
            (N : ℝ≥0∞) ^ β * G.poweredSum Q β s := by
  intro β hβ hβ1
  have hβ0 : 0 < β := lt_of_le_of_lt (discoveryExponent_nonneg hQ s) hβ
  exact ⟨fun x hx => countingFunction_le_rpow_mul_poweredSum hQ s hβ0.le hx,
    fun N hN => ⟨mul_countingFunction_le_lintegral hQ hQp s hN,
      lintegral_le_rpow_mul_poweredSum hQ hQp s N hβ0 hβ1.le⟩⟩

/-! ### The almost-sure exponent of the distinct count -/

/-- **The almost-sure ceiling**: almost every run of draws has upper exponent of the distinct count
at most the discovery exponent. Here `Q` is proper drawn rows. -/
theorem ae_limsup_log_distinctCountUpto_le
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      limsup (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N) atTop
        ≤ G.discoveryExponent Q s := by
  have hprob : IsProbabilityMeasure (G.derivationMeasure Q hQp s) :=
    BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  exact ProbabilityTheory.Occupancy.ae_limsup_log_distinctCountUpto_le (G.derivationMeasure Q hQp s)
    (discoveryExponent_nonneg hQ s) (discoveryExponent_lt_one hQ s)
    fun β hβ _ => tsum_derivationMeasure_rpow_ne_top hQ hQp s hβ

/-- Counting regularity, read as the polynomial floor on the counting function that the almost-sure
layer consumes. Here `Q` is proper drawn rows, `0 < β` and `β` is below the discovery exponent. -/
theorem eventually_rpow_le_nuR_of_countingRegular
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    (hCR : G.CountingRegular Q s) {β : ℝ} (hβ0 : 0 < β) (hβγ : β < G.discoveryExponent Q s) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ β ≤
      ProbabilityTheory.Occupancy.nuR (ProbabilityTheory.Occupancy.atomMass (G.derivationMeasure Q
          hQp s))
        (N : ℝ) := by
  have hev : ∀ᶠ N : ℕ in atTop,
      β ≤ Real.log (G.countingFunction Q s (N : ℝ)) / Real.log (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (hCR β hβγ)
  filter_upwards [hev, eventually_ge_atTop 2] with N hN hN2
  have hNR : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hN2
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hNR
  have hmul : β * Real.log (N : ℝ) ≤ Real.log (G.countingFunction Q s (N : ℝ)) := by
    rw [le_div_iff₀ hlog] at hN
    exact hN
  have hpos : 0 < (G.countingFunction Q s (N : ℝ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (G.countingFunction Q s (N : ℝ)) with hz | hp
    · rw [hz] at hmul
      simp only [Nat.cast_zero, Real.log_zero] at hmul
      nlinarith
    · exact_mod_cast hp
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  rw [← countingFunctionReal_eq_nuR hQ hQp s (N : ℝ),
    G.countingFunctionReal_eq Q s (N : ℝ), ProbabilityTheory.Occupancy.nuR_of_pos hN0,
    ← G.countingFunction_eq Q s (N : ℝ), Real.rpow_def_of_pos hN0]
  calc Real.exp (Real.log (N : ℝ) * β) = Real.exp (β * Real.log (N : ℝ)) := by
        rw [mul_comm]
    _ ≤ Real.exp (Real.log (G.countingFunction Q s (N : ℝ))) := Real.exp_le_exp.2 hmul
    _ = (G.countingFunction Q s (N : ℝ) : ℝ) := Real.exp_log hpos

/-- **The almost-sure exponent**: under counting regularity the exponent of the distinct count tends
to the discovery exponent almost surely. Here `Q` is proper drawn rows. -/
theorem ae_tendsto_log_distinctCountUpto
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    (hCR : G.CountingRegular Q s) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      Tendsto (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N)
        atTop (𝓝 (G.discoveryExponent Q s)) := by
  have hprob : IsProbabilityMeasure (G.derivationMeasure Q hQp s) :=
    BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  rcases (discoveryExponent_nonneg hQ s).lt_or_eq with hγ | hγ
  · exact ProbabilityTheory.Occupancy.ae_tendsto_log_distinctCountUpto (G.derivationMeasure Q hQp s)
        hγ
      (discoveryExponent_lt_one hQ s)
      (fun β hβ _ => tsum_derivationMeasure_rpow_ne_top hQ hQp s hβ)
      fun β hβ0 hβγ => eventually_rpow_le_nuR_of_countingRegular hQ hQp s hCR hβ0 hβγ
  · rw [← hγ]
    refine ProbabilityTheory.Occupancy.ae_tendsto_log_distinctCountUpto_of_zero (G.derivationMeasure
        Q hQp s)
      fun β hβ0 _ => tsum_derivationMeasure_rpow_ne_top hQ hQp s ?_
    rw [← hγ]
    exact hβ0

/-- **The ratio limit**: where the counting function is regularly varying of index the discovery
exponent `β*`, the distinct count of the first `N` draws is almost surely asymptotic to `Γ(1 − β*)`
times the counting function at `N`. Here `Q` is proper drawn rows, a cyclic component is reachable
from `s` and the census growth rate from `s` is positive. -/
theorem ae_tendsto_distinctCountUpto_div_countingFunctionReal
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V)
    (hb : 0 < G.censusGrowth Q s) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    (hRV : G.CountingRegularlyVarying Q s) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      Tendsto (fun N : ℕ =>
          ProbabilityTheory.Occupancy.distinctCountUpto N ω / G.countingFunctionReal Q s N)
        atTop (𝓝 (Real.Gamma (1 - G.discoveryExponent Q s))) := by
  have hprob : IsProbabilityMeasure (G.derivationMeasure Q hQp s) :=
    BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩⟩
  obtain ⟨hγ0, hγ1, -⟩ := Skeleton.discoveryExponent_root hQ hb hcyc
  have hnuR : G.countingFunctionReal Q s
      = ProbabilityTheory.Occupancy.nuR (ProbabilityTheory.Occupancy.atomMass (G.derivationMeasure Q
          hQp s)) :=
    funext fun x => countingFunctionReal_eq_nuR hQ hQp s x
  have hRV' : RegularVariation.RegularlyVarying
      (ProbabilityTheory.Occupancy.nuR (ProbabilityTheory.Occupancy.atomMass (G.derivationMeasure Q
          hQp s)))
      (G.discoveryExponent Q s) := by
    rw [← hnuR]
    exact hRV
  have := ProbabilityTheory.Occupancy.ae_tendsto_distinctCountUpto_div_nuR
    (G.derivationMeasure Q hQp s) hγ0 hγ1 hRV'
  filter_upwards [this] with ω hω
  rw [hnuR]
  exact hω

end PricedDiscoveryLaw

end PricedGrammars
