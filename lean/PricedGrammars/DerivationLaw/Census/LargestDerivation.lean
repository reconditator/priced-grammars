/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.SampleMaximum
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.CriticalSizeSeries
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.SizeTailReducible
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Skeleton.DownClosureSize

/-!
# The largest of `N` independent derivations

Draw `N` independent derivations from a rule and keep the size of the largest. At a safe law with a
cyclic component below the rule the largest size grows like `(1/r) ln N`, where `r` is the size
decay rate, almost surely. At a finishing law of spectral radius one in which no critical class
reaches another, the largest size over `N²`, from a rule that reaches a critical class, converges in
law to a Fréchet law of shape `1/2`, whose constant is the constant of the size tail.

## Main results

* `PricedGrammars.Skeleton.ae_tendsto_prefixMax_nodeCount_div_log` — the safe law, a cyclic
  component below the rule: the limit `1/r`.
* `PricedGrammars.Skeleton.ae_tendsto_prefixMax_nodeCount_div_log_of_isAcyclicBelow` — a proper
  subcritical law, no cyclic component below the rule: the limit is zero.
* `PricedGrammars.Skeleton.ae_tendsto_prefixMax_nodeCount_div_sq` — at every proper subcritical law
  the largest size is `o(N²)` almost surely.
* `PricedGrammars.Skeleton.tendsto_measureReal_sampleMax_nodeCount_le` — the critical law, at every
  rule: the limit `exp (-(κ^size_R / √x))`, `κ^size_R` the constant of the size tail, of the
  probability that the largest size is at most `x N²`, for every `x > 0`.
* `PricedGrammars.Skeleton.tendsto_cdf_sampleMax_nodeCount` — the same as convergence in law to
  `ProbabilityTheory.frechetMeasure (1/2) κ^size_R`, at the rules that reach a critical class.
* `PricedGrammars.Skeleton.tendsto_cdf_sampleMax_nodeCount_of_forall_eq` — one critical class, with
  `κ^size_R = ṽ_R √(Σ_T ũ_T / (π B_C))`, where `ũ`, `ṽ` are the entrance vectors of the class and
  `B_C` its class constant.
* `PricedGrammars.Skeleton.tendsto_measureReal_sampleMax_nodeCount_le_mul_log` — at the critical
  law, at a rule that reaches a critical class, no multiple of `ln N` bounds the largest size.

## Modeling decisions

* Almost sure statements are on the infinite product of the derivation law, with the largest of the
  first `N` draws. Statements in law are on the `N`-fold product.
* Convergence in law is the convergence of the distribution functions at every real number.
* `r` is `PricedGrammars.Skeleton.sizeDecayRate`, an extended real; the first theorem exhibits it as
  a positive real number.

## Scope

A critical class that reaches another critical class is excluded from the statements at spectral
radius one, and `PricedGrammars.LargestDerivationWitness` shows that the order `N²` fails there.
No rate of convergence is given.

## Tags

extreme values, largest derivation, critical branching, Fréchet law
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology PricedGrammars.DepthTail
open scoped ENNReal

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-! ### At a safe law -/

/-- **The largest derivation at a safe law, a cyclic component below the rule.** Along an infinite
sequence of independent draws from `s`, almost surely the largest size among the first `N`, over
`ln N`, tends to `1/r`, with `r` the size decay rate, a positive real number. -/
theorem ae_tendsto_prefixMax_nodeCount_div_log (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} (hs : ¬ Condensation.IsAcyclicBelow G s) :
    ∃ r : ℝ, 0 < r ∧ (r : EReal) = G.sizeDecayRate Q s ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQ s),
        Tendsto (fun N : ℕ =>
          (prefixMax (fun i => DerivationLaw.nodeCount (ω i)) N : ℝ) / Real.log N) atTop
          (𝓝 (1 / r)) := by
  have hG := ImportedLaw.productive_of_importable (γ := fun _ _ => 1) (fun _ _ => one_pos)
    hQ hpos hsub
  have hD := isDrawnRows_of_laws hQ hpos hsub
  have := G.isProbabilityMeasure_derivationMeasure hQ hsub s
  have : Nonempty ((R : V) × G.Production R) := by
    cases hG s with | step p _ => exact ⟨⟨s, p⟩⟩
  have hbot := G.pressure_ne_bot_of_not_isAcyclicBelow hD hs 1
  have htop := G.pressure_ne_top_of_isDrawnRows hD s 1
  have hneg := G.realPressure_one_neg_of_not_isAcyclicBelow hD hs
  set r := -G.realPressure Q s 1 with hr
  have hr0 : 0 < r := neg_pos.2 hneg
  have hrE : (r : EReal) = G.sizeDecayRate Q s := by
    rw [Skeleton.sizeDecayRate_eq, hr, EReal.coe_neg, Skeleton.realPressure_apply,
      EReal.coe_toReal htop hbot]
  obtain ⟨C, hC⟩ := G.exists_isLowestDominantComponent_of_isDrawnRows hG hD hs 1
  obtain ⟨R, hR⟩ := PoweredComponent.nonempty_of_mem_cycComponents C.2
  obtain ⟨n₀, hA, hconv⟩ := G.exists_hasBoundedGaps_strataConvergeAlong_of_isDrawnRows hG hD s 1
    zero_le_one hbot htop C hC R hR
  refine ⟨r, hr0, hrE, ae_tendsto_prefixMax_div_log _ _ hr0 (fun ε hε => ?_) hA fun δ hδ => ?_⟩
  · have hlt : ((1 / (1 / r + ε) : ℝ) : EReal) < G.sizeDecayRate Q s := by
      rw [← hrE, EReal.coe_lt_coe_iff, div_lt_iff₀ (by positivity)]
      field_simp; nlinarith
    obtain ⟨-, ⟨t, ⟨ht, hK⟩, rfl⟩, htlt, -⟩ :=
      (G.isLUB_sizeDecayRate_of_isDrawnRows hD hQ s).exists_between hlt
    rw [EReal.coe_lt_coe_iff, div_lt_iff₀ (by positivity)] at htlt
    exact ⟨t, ht, htlt, hK⟩
  · filter_upwards [CensusCountingRegular.eventually_le_toReal_strataSum hD hs hconv hδ]
      with n hn
    rw [measureReal_def, SizeEquipartition.derivationMeasure_nodeCount_eq hQ hsub]
    refine le_trans (le_of_eq ?_) hn
    congr 1; rw [hr]; ring

/-- **No cyclic component below the rule.** The rule has finitely many derivations
(`DerivationCount.finite_derivation_of_forall_reach_isAcyclicComponent`), and almost surely the
largest size over `ln N` tends to zero. Here `Q` is proper and subcritical. -/
theorem ae_tendsto_prefixMax_nodeCount_div_log_of_isAcyclicBelow (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} (hs : Condensation.IsAcyclicBelow G s) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQ s),
      Tendsto (fun N : ℕ =>
        (prefixMax (fun i => DerivationLaw.nodeCount (ω i)) N : ℝ) / Real.log N) atTop
        (𝓝 0) := by
  have := G.isProbabilityMeasure_derivationMeasure hQ hsub s
  have hfin : Finite (G.Derivation s) := DerivationCount.finite_derivation_of_acyclicBelow
    ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G s).1 hs)
  refine ae_tendsto_prefixMax_div_log_zero _ _ fun t => ?_
  obtain ⟨M, hM⟩ := Finite.exists_le fun τ : G.Derivation s =>
    Real.exp (t * (DerivationLaw.nodeCount τ : ℝ))
  refine ((lintegral_mono fun τ => ENNReal.ofReal_le_ofReal (hM τ)).trans_lt ?_).ne
  simp

/-- **At a proper subcritical law the largest size is `o(N²)`,** almost surely, from every rule. -/
theorem ae_tendsto_prefixMax_nodeCount_div_sq (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => G.derivationMeasure Q hQ s),
      Tendsto (fun N : ℕ =>
        (prefixMax (fun i => DerivationLaw.nodeCount (ω i)) N : ℝ) / (N : ℝ) ^ 2) atTop
        (𝓝 0) := by
  have := G.isProbabilityMeasure_derivationMeasure hQ hsub s
  obtain ⟨t, ht, hK⟩ := G.exists_pos_lintegral_exp_nodeCount_ne_top Q hQ hsub
  filter_upwards [ae_eventually_lt_mul_log _ _ ht (b := 2 / t)
    (by rw [mul_div_cancel₀ _ ht.ne']; norm_num) (hK s)] with ω hω
  simpa only [Real.rpow_two] using tendsto_prefixMax_div_rpow_zero
    (eventually_prefixMax_le_mul_log hω) two_pos

/-! ### At spectral radius one -/

section Critical

variable (hQ : G.IsProperLaw Q) (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
  (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
  (hnc : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
    C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
  {u v ut vt : Set V → V → ℝ}
  (huv : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
    IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
  (hut : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
    IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
  (hvt : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
    IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C))

include hfin hrad hnc huv hut hvt

/-- **The largest derivation at a critical law, at every rule.** With `κ^size_R` the constant of the
size tail, the probability that the largest of `N` independent derivations from `R` has size at most
`x N²` tends to `exp (-(κ^size_R / √x))`, for every `x > 0`. At a rule that reaches no critical
class `κ^size_R = 0` (`Skeleton.sizeAmplitude_offspringSystem_pos_iff`) and the limit is one. Here
`Q` is a proper finishing law of spectral radius one in which no critical class reaches another, and
`u C`, `v C`, `ut C`, `vt C` are the Perron pair and the left and right entrance vectors of each
critical class `C`. -/
theorem tendsto_measureReal_sampleMax_nodeCount_le (R : V) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤ x * (N : ℝ) ^ 2}) atTop
      (𝓝 (Real.exp (-(sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R / √Real.pi /
        √x)))) := by
  have h := tendsto_sqrt_mul_measureReal_lt_nodeCount hQ hfin hrad hnc huv hut hvt R
  simp only [Real.sqrt_eq_rpow (_ : ℝ)] at h ⊢
  have := tendsto_measureReal_sampleMax_le _ _ one_half_pos h hx
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv] at this
  simpa only [one_div_one_div, Real.rpow_two] using this

/-- The constant of the size tail is positive exactly at the rules that reach a critical class. Here
`Q` is a proper finishing law of spectral radius one in which no critical class reaches another, and
`u C`, `v C`, `ut C`, `vt C` are the Perron pair and the left and right entrance vectors of each
critical class `C`. -/
theorem sizeAmplitude_offspringSystem_pos_iff (R : V) :
    0 < sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R ↔
      ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧ ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c :=
  sizeAmplitude_pos_iff (reducibleCritical_offspringSystem hQ hfin hrad hnc) huv hut hvt R

/-- **Convergence in law.** At a rule that reaches a critical class, the largest size over `N²`
converges in law to the Fréchet law of shape `1/2` with the constant `κ^size_R > 0` of the size
tail, the law of `(κ^size_R / E)²` for `E` exponential of rate one; that `κ^size_R` is positive is a
theorem of its own (`Skeleton.sizeAmplitude_offspringSystem_pos_iff`). Here `Q` is a proper
finishing law of spectral radius one in which no critical class reaches another, and `u C`, `v C`,
`ut C`, `vt C` are the Perron pair and the left and right entrance vectors of each critical class
`C`. -/
theorem tendsto_cdf_sampleMax_nodeCount {R : V}
    (hR : ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) (x : ℝ) :
    Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure).map
          fun ω => (sampleMax DerivationLaw.nodeCount N ω : ℝ) / (N : ℝ) ^ 2) x) atTop
      (𝓝 (cdf (frechetMeasure (1 / 2)
        (sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R / √Real.pi)) x)) := by
  have hpos := (sizeAmplitude_offspringSystem_pos_iff hQ hfin hrad hnc huv hut hvt R).2 hR
  have h := tendsto_sqrt_mul_measureReal_lt_nodeCount hQ hfin hrad hnc huv hut hvt R
  have h' := tendsto_cdf_sampleMax _ _ one_half_pos (div_pos hpos (Real.sqrt_pos.2 Real.pi_pos))
    (by simpa only [Real.sqrt_eq_rpow (Nat.cast _)] using h) x
  simpa only [one_div_one_div, Real.rpow_two] using h'

/-- **No multiple of `ln N` bounds the largest size at a critical law.** At a rule that reaches a
critical class, for every `K` the probability that the largest of `N` derivations has size at most
`K ln N` tends to zero. Here `Q` is a proper finishing law of spectral radius one in which no
critical class reaches another, and `u C`, `v C`, `ut C`, `vt C` are the Perron pair and the left
and right entrance vectors of each critical class `C`. -/
theorem tendsto_measureReal_sampleMax_nodeCount_le_mul_log {R : V}
    (hR : ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧
      ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) (K : ℝ) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤ K * Real.log N}) atTop (𝓝 0) := by
  have hpos := (sizeAmplitude_offspringSystem_pos_iff hQ hfin hrad hnc huv hut hvt R).2 hR
  have h := tendsto_sqrt_mul_measureReal_lt_nodeCount hQ hfin hrad hnc huv hut hvt R
  refine tendsto_measureReal_sampleMax_le_zero _ _ one_half_pos
    (div_pos hpos (Real.sqrt_pos.2 Real.pi_pos))
    (by simpa only [Real.sqrt_eq_rpow (Nat.cast _)] using h) ?_
  have h1 : Tendsto (fun N : ℕ => Real.log N / (N : ℝ) ^ (2 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop two_pos).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  simpa only [one_div_one_div, mul_div_assoc, mul_zero] using h1.const_mul K

end Critical

/-- **The largest derivation with one critical class.** At a proper finishing law of spectral radius
one with the single critical class `C`, from a rule `R` that reaches `C`, the largest size of `N`
independent derivations over `N²` converges in law to the Fréchet law of shape `1/2` with the
constant `ṽ_R √(Σ_T ũ_T / (π B_C)) > 0`. The mean matrix may be reducible and the class
size-periodic. Here `(u, v)` is the Perron pair of `C`, `ũ` and `ṽ` are its left and right entrance
vectors and `B_C` is its class constant. -/
theorem tendsto_cdf_sampleMax_nodeCount_of_forall_eq (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C)
    (hone : ∀ C', IsCriticalClass (G.meanMatrix Q) C' → C' = C) {u v ut vt : V → ℝ}
    (huv : IsClassPerronPair (G.meanMatrix Q) C u v)
    (hut : IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut)
    (hvt : IsEntranceRight (G.offspringSystem Q hQ.1) C v vt) {R : V}
    (hR : ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) :
    0 < vt R * √((∑ T, ut T) / (Real.pi * classConstant (G.offspringSystem Q hQ.1) u v)) ∧
    ∀ x : ℝ, Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
        (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure).map
          fun ω => (sampleMax DerivationLaw.nodeCount N ω : ℝ) / (N : ℝ) ^ 2) x) atTop
      (𝓝 (cdf (frechetMeasure (1 / 2)
        (vt R * √((∑ T, ut T) /
          (Real.pi * classConstant (G.offspringSystem Q hQ.1) u v)))) x)) := by
  have hnc : ∀ C₁ C₂, IsCriticalClass (G.meanMatrix Q) C₁ → IsCriticalClass (G.meanMatrix Q) C₂ →
      C₁ ≠ C₂ → ∀ c ∈ C₁, ∀ c' ∈ C₂, ¬ Matrix.Reachable (G.meanMatrix Q) c c' :=
    fun C₁ C₂ h₁ h₂ hne => absurd ((hone _ h₁).trans (hone _ h₂).symm) hne
  have h1 : ∀ C', IsCriticalClass (G.meanMatrix Q) C' →
      IsClassPerronPair (G.meanMatrix Q) C' u v := fun C' h => by rw [hone C' h]; exact huv
  have h2 : ∀ C', IsCriticalClass (G.meanMatrix Q) C' →
      IsEntranceLeft (G.offspringSystem Q hQ.1) C' u ut := fun C' h => by
    rw [hone C' h]; exact hut
  have h3 : ∀ C', IsCriticalClass (G.meanMatrix Q) C' →
      IsEntranceRight (G.offspringSystem Q hQ.1) C' v vt := fun C' h => by
    rw [hone C' h]; exact hvt
  rw [← sizeAmplitude_div_sqrt_pi_of_forall_eq (F := G.offspringSystem Q hQ.1) hC hone]
  exact ⟨div_pos ((sizeAmplitude_offspringSystem_pos_iff hQ hfin hrad hnc h1 h2 h3 R).2
      ⟨C, hC, hR⟩) (Real.sqrt_pos.2 Real.pi_pos),
    fun x => tendsto_cdf_sampleMax_nodeCount hQ hfin hrad hnc h1 h2 h3 ⟨C, hC, hR⟩ x⟩

end PricedGrammars.Skeleton

end
