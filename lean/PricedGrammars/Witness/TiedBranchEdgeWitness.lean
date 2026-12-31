/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Sweep.ExactRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapCertificate
import PricedGrammars.Sweep.Ramp.SizeCapSizeFloor
import PricedGrammars.Sweep.Ramp.SizeCapSpreadSizeCost
import PricedGrammars.Witness.TiedBranchSizeWitness
import PricedGrammars.Witness.TiedBranchThresholdWitness

/-!
# At the exact tie the cost is logarithmic at the threshold itself

The grammar `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃` with start row
`(π_A, 1 − π_A)` and rows `(a, 1 − a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)` at `B`: at every size
`A`'s one derivation carries the share `π_A` of the size. At the exact measure the sweep's expected
size is linear in the count for every budget below `π_A`
(`PricedGrammars.TiedBranchSize.tie_sweep_linear`). Here it is at most logarithmic at every budget
from `π_A` on, `π_A` included. At `δ = π_A` the whole budget is spent on `A`'s derivations; what
pays for the repeats of `B`'s is about one draw per stage sent to a size the run has hardly met.

## Main results

* `PricedGrammars.TiedBranchSize.tie_sweep_log_of_le` — at every repeat measure whose gradient bound
  is at most one, at every budget `π_A ≤ δ < 1`: for every tolerance `η > 0`, on every slack clock
  and for all large `n`, expected size of a stage law between `c ln n` and `C ln n`, and `Θ(n ln n)`
  expected nodes.
* `PricedGrammars.TiedBranchSize.tie_sweep_exact_log_of_le` — the upper bound at the exact measure
  and the size cap, on every slack clock at every budget `δ ≥ π_A` and every tolerance `η > 0`.

## Modeling decisions

* The skeleton is `PricedGrammars.TiedBranchWitness.skeleton`; the base is named by its rows.

## Scope

One grammar and the bases of the form above. The bounds on the relative entropy and on the expected
size are stated; the least strength at `δ = π_A` is not bounded here.

## Tags

witness, exact tie, threshold, budget, expected size, logarithmic cost
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal NNReal

namespace PricedGrammars

namespace TiedBranchSize

open Skeleton TiedBranchWitness DerivationLaw StageClock

/-- **At the tie the sweep is logarithmic at every budget `π_A ≤ δ < 1`.** On the tied-branch
grammar with start row `(π_A, 1 − π_A)` and rows `(a, 1 − a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)`
at `B` (a proper, strictly positive, subcritical base), at every ratio cap, a repeat measure whose
gradient bound is at most one at every history and stage, a budget `π_A ≤ δ < 1` and a tolerance
`η > 0`, there are `c, C₀ > 0`, chosen before the clock, such that on every slack clock, for all
large `n`: the law of the draw of index `n` has expected size at least `c ln n`; every stage law
used by the draws below `n` has relative entropy from the base and expected size at most `C₀ ln n`;
and the first `n` draws have between `c·n ln n` and `C₀·n ln n` expected nodes. -/
theorem tie_sweep_log_of_le (C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0))
    (R : RepeatMeasure (skeleton.Derivation 0))
    (hΛ : ∀ {ι : Type} (F : Occupancy.DrawFamily (skeleton.Derivation 0) ι) (m : ℕ),
      R.bound F m ≤ 1)
    {πA a : ℝ} (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a) (ha1 : a < 1)
    {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    {δ : ℝ} (hδ : πA ≤ δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * Real.log n) ≤ ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
          ∂(CappedRamp.stageLaws C Pm nodeCount R δ η N (stageOf N n) :
            Measure (skeleton.Derivation 0)) ∧
        (∀ i < n,
          InformationTheory.discreteRelEntropy
              (CappedRamp.stageLaws C Pm nodeCount R δ η N (stageOf N i) :
                Measure (skeleton.Derivation 0))
              (Pm : Measure (skeleton.Derivation 0)) ≤ ENNReal.ofReal (C₀ * Real.log n) ∧
          ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
              ∂(CappedRamp.stageLaws C Pm nodeCount R δ η N (stageOf N i) :
                Measure (skeleton.Derivation 0)) ≤ ENNReal.ofReal (C₀ * Real.log n)) ∧
        ENNReal.ofReal (c * n * Real.log n) ≤
          ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n, (nodeCount (ω i) : ℝ))
            ∂sweepMeasure N (CappedRamp.stageLaws C Pm nodeCount R δ η N) ∧
        ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n, (nodeCount (ω i) : ℝ))
            ∂sweepMeasure N (CappedRamp.stageLaws C Pm nodeCount R δ η N) ≤
          ENNReal.ofReal (C₀ * n * Real.log n) := by
  have hδ0 : 0 < δ := hπ0.trans_le hδ
  obtain ⟨⟨C₁, hC₁, h₁⟩, c₂, C₂, hc₂, hC₂, h₂⟩ :=
    ratioCap_sweep_cost_of_heavyShare skeleton_productive hPp hPpos hPsub Pm hPm C R hΛ
      hδ0 hδ1 hπ0.le (by rwa [mul_one]) hη ⟨1 / Real.log 2, 3, fun X hX => by
        obtain ⟨n, h1, h2, h3, h4⟩ :=
          tie_heavySpread hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm X hX
        refine ⟨n, h1, (measure_mono (t := nodeCount ⁻¹' {n} ∩
          {τ | τ.visitCount 2 = 0}) fun τ hτ => ⟨hτ.1, ?_⟩).trans h2, h4⟩
        by_contra hv
        exact absurd (h3 τ hτ.1 hv) (not_le.2 hτ.2)⟩
  obtain ⟨c₃, hc₃, h₃⟩ := ratioCap_sweep_log_lower skeleton_productive hPp hPpos hPsub C Pm hPm R
    not_isAcyclicBelow_zero hδ0 hδ1 hη
  refine ⟨min c₂ c₃, max C₁ C₂, lt_min hc₂ hc₃, lt_max_of_lt_left hC₁, fun N σ hN => ?_⟩
  filter_upwards [h₁ N σ hN, (h₂ N σ hN).1, h₃ N σ hN, eventually_ge_atTop 1] with n g₁ g₂ g₃ hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hup : ∀ {x y z : ℝ}, x ≤ y → 0 ≤ z → ENNReal.ofReal (x * z) ≤ ENNReal.ofReal (y * z) :=
    fun hxy hz => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hxy hz)
  refine ⟨(hup (min_le_right _ _) hlog).trans g₃, fun i hi => ?_, le_trans ?_ g₂.1,
    g₂.2.trans ?_⟩
  · exact ⟨(g₁ i hi).1.trans (hup (le_max_left _ _) hlog),
      (g₁ i hi).2.trans (hup (le_max_left _ _) hlog)⟩
  · simp only [mul_assoc]
    exact hup (min_le_left _ _) (by positivity)
  · simp only [mul_assoc]
    exact hup (le_max_right _ _) (by positivity)

/-- **At the tie, at the exact measure, the expected size is at most logarithmic at every budget
from `π_A` on**, at the size cap: on the tied-branch grammar, for a proper, strictly positive,
subcritical base with start row `(π_A, 1 − π_A)` and rows `(a, 1 − a)` at `A` and
`(a/2, a/2, (1 − a)/3 ×3)` at `B`, at every `δ ≥ π_A` and every `η > 0` there is `C > 0` such that
on every slack clock, for all large `n`, every stage law used by the draws below `n` has expected
size at most `C ln n`. No upper bound on `δ` is assumed. -/
theorem tie_sweep_exact_log_of_le :
    ∀ πA a : ℝ, 0 < πA → πA < 1 → 0 < a → a < 1 →
      ∀ (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P),
        skeleton.IsPositiveLaw P → skeleton.IsSubcriticalLaw P →
        (∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA) →
        (∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3) →
      ∀ Pm : ProbabilityMeasure (skeleton.Derivation 0),
        (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0 →
      ∀ δ : ℝ, πA ≤ δ → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
        ∀ᶠ n : ℕ in atTop, ∀ i < n,
          ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
              ∂(CappedRamp.stageLaws CappedRamp.RatioCap.size Pm nodeCount Ramp.exactMeasure δ η N
                (stageOf N i) : Measure (skeleton.Derivation 0)) ≤
            ENNReal.ofReal (C * Real.log n) := by
  intro πA a hπ0 hπ1 ha0 ha1 P hPp hPpos hPsub hS hA hB Pm hPm δ hδ η hη
  rcases hδ.lt_or_eq with hlt | rfl
  · exact tie_sweep_exact_log_of_lt πA a hπ0 hπ1 ha0 ha1 P hPp hPpos hPsub hS hA hB Pm hPm δ hlt η
      hη
  · obtain ⟨_, C₀, _, hC₀, h⟩ := tie_sweep_log_of_le CappedRamp.RatioCap.size Ramp.exactMeasure
      (fun F m => (Ramp.bound_exactMeasure F m).le) hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm
      le_rfl hπ1 hη
    exact ⟨C₀, hC₀, fun N σ hN => (h N σ hN).mono fun n hn i hi => (hn.2.1 i hi).2⟩

end TiedBranchSize

end PricedGrammars

end
