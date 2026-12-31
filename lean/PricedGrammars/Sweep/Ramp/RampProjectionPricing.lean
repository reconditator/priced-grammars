/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.DerivationNodes
public import PricedGrammars.Sweep.Ramp.RampBudgetStages
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.PreimageNat
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RepeatProjectionPumping
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# Over a repeat measure, the untruncated ramp at positive strength is no pricing of the skeleton
  when the start reaches a cyclic component

Fix a repeat measure `ℛ` (`RepeatMeasure`). The ramp at strength `λ` over `ℛ` — the
minimiser of `KL(· ‖ P) + λ·r` over the size-invariant family of the base `P` — has size
factor `exp(−λ ς_n)/Z`, `ς_n` the staleness of the size class `n` (the base's within-class average
of the measure's per-derivation gradient). When the start reaches a cyclic component of the grammar,
a pricing of the grammar has a likelihood ratio against the base that moves geometrically when a
return through the component is pumped. The ramp's factor cannot do that: along the pumped sizes the
staleness tends to zero (the union ceiling bounds it by the expected number of the run's other draws
landing in the size class, which vanishes as the size grows), so the factor tends to `1/Z`, while at
a stage of at least two draws the staleness is positive and the factor stays strictly below `1/Z` at
the first pumped size. So at every positive strength the ramp onto the untruncated family is the law
of no pricing of the grammar, at every repeat measure.

The ramp onto the family truncated at a finite level `J` has a factor constant from `J` on. A
pricing whose law it is has, along a pumped return, a ratio that is eventually constant and also
geometric, hence constant; so any two derivations each carrying a node at a rule of a cyclic
component have the same ratio against the base.

## Main results

* `Ramp.tendsto_staleness_truncatedSize_top` — over a repeat measure, the staleness of the size
  class `n` tends to zero as `n` grows (a history of probability laws, a probability candidate).
* `Skeleton.derivationMeasure_ne_rampTruncatedProjection_top` — **at positive strength
  the ramp over any repeat measure onto the untruncated family is the law of no proper, strictly
  positive, subcritical rows**, on a productive grammar with a proper, strictly positive,
  subcritical base, when the start reaches a cyclic component, for a history of probability laws
  and a stage of at least two draws.
* `Skeleton.ratio_eq_of_derivationMeasure_eq_rampTruncatedProjection` — on a productive grammar with
  a proper, strictly positive, subcritical base: proper, strictly positive, subcritical rows whose
  law is the ramp onto the family truncated at a finite level give one likelihood ratio against the
  base to all derivations through a cyclic component.
* `Skeleton.derivationMeasure_chart_ne_truncatedProjection_top_of_stage` — through a cyclic
  component reachable from `s`, at every positive strength, the untruncated ramp at a stage of a
  slack clock is the pricing of no share vector at any positive charge (base `P` proper, strictly
  positive and subcritical; `G` productive).

## Modeling decisions

* **Every repeat measure.** The repeat measure is an arbitrary `RepeatMeasure`; the
  only facts used about it are the union ceiling (through
  `Ramp.staleness_le_sum_preimage`), positivity of its gradient at a stage of at least
  two draws (through `Ramp.staleness_pos`) and the gradient bound (finiteness of the
  staleness).
* **Pricings are read through their output rows.** A pricing of the grammar at a positive charge
  and a share vector has proper, strictly positive, subcritical output rows
  (`ChargedChartBijection.chart_mem`); the statements are proved for any such rows and read at
  the pricings.
* **The laws compared are named, not built.** The ramp is the chosen minimiser
  `Ramp.truncatedProjection`; its point masses come from the factor form
  `Ramp.IsMinimizer.exists_factor`. Nothing here forms a law or edits a probability.
* **The stage.** The history is the earlier stages of a slack clock, so its laws are probability
  laws, and the stage draws at least twice (`StageClock.IsSlackCheckpoints.two_le_stageDrawCount`),
  which is what makes the staleness positive.

## Scope

The untruncated statement is proved at every positive strength and every repeat measure, for a
history of probability laws and a stage of at least two draws. The truncated statement says only
that the ratio is constant through the cyclic components, not that the truncated ramp is a pricing
(on a given grammar that can hold or fail; this file proves neither case on any grammar). Nothing
here identifies the ramp's law on the counter skeleton.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat measure, ramp, projection, pricing, likelihood ratio, pumping, staleness
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-- **Over a repeat measure, the staleness of the size class `n` tends to zero as `n` grows**, for a
history of probability laws and a probability candidate, against any base: it is at most the
expected number of the run's other draws of size `n`. -/
theorem tendsto_staleness_truncatedSize_top (P : Measure T) (sz : T → ℕ) (R : RepeatMeasure T)
    {F : DrawFamily T κ} (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    Tendsto (fun n : ℕ => staleness P (truncatedSize sz ⊤) R F Q m (n : ℕ∞)) atTop (𝓝 0) := by
  have hpre : ∀ n : ℕ, truncatedSize sz ⊤ ⁻¹' {(n : ℕ∞)} = sz ⁻¹' {n} := fun n => by
    ext τ
    simp [truncatedSize_top]
  have h1 : Tendsto (fun n : ℕ => ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k (sz ⁻¹' {n}))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * 0 by simp]
    refine tendsto_finsetSum _ fun k hk => ?_
    have := hF k hk
    exact ENNReal.Tendsto.const_mul (MeasureTheory.tendsto_measure_preimage_nat _ sz)
      (Or.inr (ENNReal.natCast_ne_top _))
  have h2 := ENNReal.Tendsto.const_mul (MeasureTheory.tendsto_measure_preimage_nat Q sz)
    (Or.inr (ENNReal.natCast_ne_top (m - 1)))
  rw [mul_zero] at h2
  have hb := h1.add h2
  rw [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le)
    fun n => ?_
  have h := staleness_le_sum_preimage P (truncatedSize sz ⊤) R hF Q m (n : ℕ∞)
  rwa [hpre n] at h

end Ramp

namespace Skeleton

open BlockLift Condensation DerivationLaw ClassInvariantLaw Occupancy

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Rows whose law is the ramp onto a truncated family, over a repeat measure, give one ratio
through the cyclic components.** If proper, strictly positive, subcritical rows `Q` have as
derivation law the ramp of the base onto the family truncated at a finite level `J` (at any repeat
measure, history, stage and strength), then any two derivations each carrying a node at a rule of a
cyclic component have the same likelihood ratio against the base. Here `G` is productive and the
base `Pm` is the derivation law from `s` of proper, strictly positive and subcritical rows `P`. -/
theorem ratio_eq_of_derivationMeasure_eq_rampTruncatedProjection [DecidableEq V]
    (hG : G.Productive) {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) {κ : Type*}
    (F : DrawFamily (G.Derivation s) κ) (m J : ℕ) (lam : ℝ≥0) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q)
    (heq : G.derivationMeasure Q hQp s =
      (Ramp.truncatedProjection Pm nodeCount J R F m lam : Measure (G.Derivation s)))
    (τ τ' : G.Derivation s)
    (hτ : ∃ x : DerivationNodes.Node τ, ¬ Condensation.IsAcyclicComponent G x.rule)
    (hτ' : ∃ x : DerivationNodes.Node τ', ¬ Condensation.IsAcyclicComponent G x.rule) :
    τ.prob Q / τ.prob P = τ'.prob Q / τ'.prob P := by
  obtain ⟨f, -, hconst, -, hQJ⟩ := (isMember_truncatedSize_iff (Pm : Measure (G.Derivation s))
    nodeCount J _).1
    (Ramp.isMember_minimizer Pm (truncatedSize nodeCount (J : ℕ∞)) R F m lam)
  set g : ℕ → ℝ := fun n =>
    ((ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s)) nodeCount f)⁻¹ * (f n :
        ℝ≥0∞)).toReal
    with hgdef
  have hg : ∀ n, J ≤ n → g n = g J := fun n hn => by simp only [hgdef, hconst n hn]
  have hratio : ∀ σ : G.Derivation s, σ.prob Q / σ.prob P = g (nodeCount σ) := by
    intro σ
    have h1 := congrArg (fun μ : Measure (G.Derivation s) => (μ {σ}).toReal) (heq.trans hQJ)
    have hPσ : ((Pm : Measure (G.Derivation s)) {σ}).toReal = σ.prob P := by
      rw [hPm, RootConditioning.derivationMeasure_singleton G hPp hPsub,
        ENNReal.toReal_ofReal (RootConditioning.prob_pos hPpos σ).le]
    rw [RootConditioning.derivationMeasure_singleton G hQp hQsub,
      ENNReal.toReal_ofReal (RootConditioning.prob_pos hQpos σ).le,
          ClassInvariantLaw.factorLaw_singleton,
          ← mul_assoc,
      ENNReal.toReal_mul, hPσ] at h1
    rw [h1, mul_div_assoc, div_self (RootConditioning.prob_pos hPpos σ).ne', mul_one]
  rw [ratio_eq_of_eventually_const hG hPpos hQpos hg hratio τ hτ,
    ratio_eq_of_eventually_const hG hPpos hQpos hg hratio τ' hτ']

/-- **At positive strength the ramp over any repeat measure onto the untruncated family is the law
of no proper, strictly positive, subcritical rows**, when the start reaches a cyclic component, for
a history of probability laws and a stage of at least two draws. The ramp's ratio against the base
is `exp(−λ ς_n)/Z` at size `n`; pumping a return through a reached cyclic component moves the ratio
of rows geometrically, while the ramp's tends to `1/Z` from strictly below. Here `G` is productive,
and the base law is the derivation law from the start of rows `P` that are proper, strictly positive
and subcritical. -/
theorem derivationMeasure_ne_rampTruncatedProjection_top [DecidableEq V] (hG : G.Productive)
    {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) {κ : Type*}
    (F : DrawFamily (G.Derivation s) κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 2 ≤ m)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {lam : ℝ≥0} (hlam : 0 < lam) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) :
    G.derivationMeasure Q hQp s ≠
      (Ramp.truncatedProjection Pm nodeCount ⊤ R F m lam :
        Measure (G.Derivation s)) := by
  intro heq
  set Ql := Ramp.truncatedProjection Pm nodeCount ⊤ R F m lam with hQl
  have hm1 : 1 ≤ m := by omega
  obtain ⟨Z, hZl, -, hpt, -⟩ :=
    (Ramp.isMinimizer_truncatedProjection Pm R nodeCount ⊤ hF hm1 lam).exists_factor
      hF hm1
  have hZ : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZl
  set ς : ℕ → ℝ := fun n => (Ramp.staleness (Pm : Measure (G.Derivation s))
    (truncatedSize nodeCount ⊤) R F (Ql : Measure (G.Derivation s)) m (n : ℕ∞)).toReal
    with hςdef
  have hQlpt : ∀ τ : G.Derivation s, ((Ql : Measure (G.Derivation s)) {τ}).toReal =
      τ.prob Q := fun τ => by
    rw [← heq, RootConditioning.derivationMeasure_singleton G hQp hQsub,
      ENNReal.toReal_ofReal (RootConditioning.prob_pos hQpos τ).le]
  have hPmpt : ∀ τ : G.Derivation s, ((Pm : Measure (G.Derivation s)) {τ}).toReal =
      τ.prob P := fun τ => by
    rw [hPm, RootConditioning.derivationMeasure_singleton G hPp hPsub,
      ENNReal.toReal_ofReal (RootConditioning.prob_pos hPpos τ).le]
  have hratio : ∀ τ : G.Derivation s,
      τ.prob Q / τ.prob P = Real.exp (-(lam * ς (nodeCount τ))) / Z := by
    intro τ
    have h1 := hpt τ
    rw [hQlpt, hPmpt, truncatedSize_eq, min_top_right] at h1
    have hp := (RootConditioning.prob_pos hPpos τ).ne'
    rw [h1]
    field_simp
    rfl
  -- a cyclic rule the start reaches, and a pump there
  obtain ⟨S, hS, hSc⟩ : ∃ S ∈ Condensation.downClosure G s, ¬ IsAcyclicComponent G S := by
    simpa [IsAcyclicBelow] using hcyc
  have hreach : Relation.ReflTransGen (Refs G) s S := by
    rcases (mem_downClosure G s S).1 hS with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  obtain ⟨τ₀, x, hx⟩ := exists_node_rule_eq_of_reflTransGen
    (fun S => (G.nonempty_derivation_of_isProductive (hG S)).some) hreach
  have hxc : Condensation.ReachByStep G x.rule x.rule :=
    hx ▸ not_not.1 fun h => hSc ((isAcyclicComponent_iff_not_reach_self G _).2 h)
  obtain ⟨ρ, hρ, hk⟩ := exists_pump_at_node hG τ₀ x hxc
  choose τk hsize hprob using hk
  set c := ρ.toFragment.nodeProd Q / ρ.toFragment.nodeProd P with hc
  have hcpos : 0 < c := div_pos (Fragment.nodeProd_pos hQpos _) (Fragment.nodeProd_pos hPpos _)
  set r₀ := τ₀.prob Q / τ₀.prob P with hr₀
  have hr₀pos : 0 < r₀ := div_pos (RootConditioning.prob_pos hQpos τ₀) (RootConditioning.prob_pos
      hPpos τ₀)
  set n₀ := nodeCount τ₀ with hn₀
  have hrk : ∀ k, r₀ * c ^ k = Real.exp (-(lam * ς (n₀ + k * ρ.size))) / Z := by
    intro k
    rw [← hsize, ← hratio, hprob k Q, hprob k P, mul_div_mul_comm, div_pow]
  -- the factor tends to `1/Z` along the pump
  have hmono : Tendsto (fun k : ℕ => n₀ + k * ρ.size) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk =>
      le_add_left (le_trans hk (Nat.le_mul_of_pos_right k hρ))⟩
  have hς0 : Tendsto ς atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (Ramp.tendsto_staleness_truncatedSize_top (Pm : Measure (G.Derivation s))
        nodeCount R hF (Ql : Measure (G.Derivation s)) m)
    rw [ENNReal.toReal_zero] at this
    exact this
  have hlim : Tendsto (fun k : ℕ => r₀ * c ^ k) atTop (𝓝 (1 / Z)) := by
    have h := (((hς0.comp hmono).const_mul (lam : ℝ)).neg.rexp).div_const Z
    simp only [mul_zero, neg_zero, Real.exp_zero] at h
    refine h.congr fun k => ?_
    rw [hrk k]
    rfl
  -- strictly below `1/Z` at the first pumped size
  have hς₀pos : 0 < ς n₀ := by
    have hP0 : (Pm : Measure (G.Derivation s)) {τ₀} ≠ 0 := by
      rw [hPm]
      exact derivationMeasure_singleton_ne_zero G hPp hPpos hPsub τ₀
    have hQ0 : (Ql : Measure (G.Derivation s)) {τ₀} ≠ 0 := by
      rw [← heq]
      exact derivationMeasure_singleton_ne_zero G hQp hQpos hQsub τ₀
    have hpos := Ramp.staleness_pos (Pm : Measure (G.Derivation s))
      (truncatedSize nodeCount ⊤) R hF (Ql : Measure (G.Derivation s)) hm hP0 hQ0
    have hle := Ramp.staleness_le_bound (Pm : Measure (G.Derivation s))
      (truncatedSize nodeCount ⊤) R hF (Ql : Measure (G.Derivation s)) m
      (truncatedSize nodeCount ⊤ τ₀)
    rw [truncatedSize_eq, min_top_right] at hpos hle
    exact ENNReal.toReal_pos hpos.ne' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  have hlt : r₀ < 1 / Z := by
    have e := hrk 0
    rw [pow_zero, mul_one, zero_mul, add_zero] at e
    rw [e]
    refine div_lt_div_of_pos_right ?_ hZ
    exact Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos (by exact_mod_cast hlam) hς₀pos))
  have hle : ∀ k, r₀ * c ^ k ≤ 1 / Z := by
    intro k
    rw [hrk k]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (NNReal.coe_nonneg lam) ?_))
    exact ENNReal.toReal_nonneg
  rcases le_or_gt c 1 with hc1 | hc1
  · have hbound : ∀ k : ℕ, r₀ * c ^ k ≤ r₀ := fun k =>
      mul_le_of_le_one_right hr₀pos.le (pow_le_one₀ hcpos.le hc1)
    exact absurd (le_of_tendsto' hlim hbound) (not_le.2 hlt)
  · have htop : Tendsto (fun k : ℕ => r₀ * c ^ k) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hc1).const_mul_atTop hr₀pos
    obtain ⟨k, hk⟩ := (htop.eventually_gt_atTop (1 / Z)).exists
    exact absurd (hle k) (not_le.2 hk)

/-- **At a stage of a slack clock the ramp is no pricing through a cyclic component.** When a cyclic
component is reachable from `s`, at the stage `j` of a slack clock (history the earlier stages of
`law`, draw count the stage draw count) the untruncated ramp at every strength `λ > 0` is not the
derivation measure of the pricing `chart γ m` at any positive charge `γ` and share vector `m`. Here
`G` is productive, `P` is proper, strictly positive and subcritical and the base `Pm` is its
derivation law from `s`. -/
theorem derivationMeasure_chart_ne_truncatedProjection_top_of_stage {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {s : V}
    (hG : G.Productive) {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : MeasureTheory.ProbabilityMeasure (G.Derivation s))
    (hPm : (↑Pm : MeasureTheory.Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : PricedGrammars.RepeatMeasure (G.Derivation s)) {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    {law : ℕ → MeasureTheory.ProbabilityMeasure (G.Derivation s)} {j : ℕ}
    {hist : PricedGrammars.Occupancy.DrawFamily (G.Derivation s) (Fin j)}
    (hhist : hist = PricedGrammars.StageClock.earlierStages N law j) {nj : ℕ}
    (hnj : nj = PricedGrammars.StageClock.stageDrawCount N (N (j + (1 : ℕ))) j)
    (hcyc : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) (lam : NNReal) : (0 : NNReal)
    < lam → ∀ (γ m : G.ProdFun), G.IsPositiveCharge γ → G.IsShareVector m → ∀ (hm : G.IsProperLaw
    (G.chart γ m)), G.derivationMeasure (G.chart γ m) hm s ≠
    (↑(PricedGrammars.Ramp.truncatedProjection Pm
    PricedGrammars.DerivationLaw.nodeCount ⊤ R hist nj lam) : MeasureTheory.Measure
    (G.Derivation s)) := by
  subst hhist hnj
  exact fun hlam _ _ hγ hm hwp =>
    derivationMeasure_ne_rampTruncatedProjection_top hG hPp hPpos hPsub Pm hPm R _
      (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i)
      (hN.two_le_stageDrawCount j) hcyc hlam hwp (ChargedChartBijection.chart_mem hG hγ hm).2.1
      (ChargedChartBijection.chart_mem hG hγ hm).2.2

end Skeleton

end PricedGrammars
