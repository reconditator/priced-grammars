/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.ClassDensityCoordinates
public import PricedGrammars.Sweep.Ramp.RampBudgetStages
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.Sweep.ExactRepeatMeasure
import PricedGrammars.Sweep.Ramp.RampFlatBaseObjective
import PricedGrammars.Sweep.Ramp.RampRepeatConvexity
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The least-reading projection on a finite set of outcomes

The least-reading projection (`Ramp.IsLeastReadingProjection`): among the members of the closure
of the class-invariant family whose run has the least reading `ℛ(N; ·)` under a repeat measure
(`RepeatMeasure`), the one closest to the base in relative entropy; at the exact measure the
reading is the run's expected repeat fraction.

On a finite set of outcomes, against a base law charging every outcome, the laws of the closure of
the class-invariant family are the laws of the nonnegative class densities `g` normalised against
the base, a compact set (`RepeatPenalty.isCompact_densitySet`). At such a density the reading has
the closed form `(h + m·Σ_τ ∫_0^{g(cls τ)·P{τ}} φ_τ) / N`, `h` the history's total, `φ_τ` the
measure's gradient and `N` the run's draws; it is continuous in the density because the gradient
is continuous on `[0, 1]`. So the reading attains its least value on the closure, and the
relative entropy attains its least value where it does: a least-reading projection exists. It is
unique, because the even mixture of two distinct ones would be a member of the closure with no
larger reading (the reading is convex along mixtures, `RepeatMeasure.reading_mix_le`) and
strictly smaller relative entropy (strict convexity).

At a truncation level above every size the truncated family is the family, and the ramp at
strength `λ` minimises `KL(· ‖ P) + λ·r` over it, `r` the per-draw reading. The ramp's point
masses converge to those of the least-reading projection as the strength grows
(`tendsto_truncatedProjection_singleton`); the route compares the ramp with mixtures of the base
and the projection and uses uniqueness. The `O(1/λ)` reading gap and the cluster-point property
are steps of the proofs, not stated as theorems here.

On the derivations of a grammar none of whose reachable components is cyclic, the derivations from
the start are finitely many and these statements apply with the node count as the size; there the
expected repeat fraction of a stage is sandwiched as `1 − |Der(s)|/N ≤ rep(N; Q) ≤ ℛ(N; Q)`.

## Main definitions

* `Ramp.densityReading` — the reading of the run at a class density, in closed form.

## Main results

* `Ramp.continuous_densityReading`, `Ramp.reading_factorLaw_rangeFactor` — the
  closed form is continuous and is the reading of the law of the density (on the closure).
* `Ramp.IsLeastReadingProjection.eq`, `Ramp.exists_isLeastReadingProjection`,
  `Ramp.existsUnique_isLeastReadingProjection` — on a finite set, against a base charging
  every outcome, with a history of probability laws: the least-reading projection exists and is
  unique.
* `Ramp.tendsto_truncatedProjection_singleton` — under the same hypotheses, at a stage
  of at least one draw and a truncation level above every size, the point masses of the ramp tend
  to the least-reading projection's as the strength grows.
* `Ramp.tendsto_reading_truncatedProjection` — on a finite set, against a base charging every
  outcome, with a history of probability laws, at a truncation level above every size: the reading
  of the ramp tends to that of the least-reading projection.
* `Skeleton.acyclic_leastReadingProjection_of_derivations` — on a grammar with a proper,
  strictly positive, subcritical base and no reachable cyclic component, at a stage of a slack clock
  and for every repeat measure: finitely many derivations, the sandwich
  `1 − |Der(s)|/N (j + 1) ≤ rep ≤ ℛ`, existence and uniqueness of the least-reading projection
  onto the closure of the size family, and the limit of the ramp at every level above every
  size.

## Modeling decisions

* **Class densities as coordinates**, exactly as in `ClassDensityCoordinates` (whose
  `RepeatPenalty.densitySet`, `RepeatPenalty.classDensity` and `RepeatPenalty.rangeFactor` are
  used by name): a law of the closure is read through its class density and recovered as the law
  of the class factor.
* **The clip in the closed form.** `densityReading` clips the mass `g(cls τ)·P{τ}` to `[0, 1]`
  because a repeat measure's gradient is only known to be continuous on `[0, 1]`; on the class
  densities of the closure the mass lies in `[0, 1]` and the clip does nothing, so the closed form
  is the reading there (`reading_factorLaw_rangeFactor`).
* **The repeat measure is arbitrary**: only its interface fields are used (continuity of the
  gradient, convexity of the reading along mixtures, domination of the expected repeats).
* **Laws named, not built.** Every law here is a member of the closure named by its class factor
  or by an extremal property; nothing edits a probability. The least-reading projection is
  drawn, as `Ramp.leastReadingProjection` says, on the masked counter skeleton; no share vector is
  formed.

## Scope

Existence, uniqueness and the strength limit hold on a finite set of outcomes against a base
charging every outcome; the limit needs a truncation level above every size and a stage of at
least one draw. Nothing here treats an infinite set of outcomes, and no rate of convergence in the
strength is given. On the derivations the statements are made only when no cyclic component is
reachable from the start (the case in which the derivations are finitely many).
It holds over every repeat measure, so at `Ramp.exactMeasure` (the least expected repeat
fraction) too.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

least-reading projection, repeat measure, compactness, strict convexity, relative entropy,
penalty method, class-invariant family, acyclic grammar
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy RepeatPenalty

section Densities

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T] {ι κ : Type*}

/-- **The reading at a class density**, in closed form: the run with `m` draws of the law of the
class density `g` after the history `F` reads `(h + m·Σ_τ ∫_0^{q_τ} φ_τ) / N`, `h` the history's
total, `φ_τ` the measure's gradient, `N` the history's draws plus `m`, and
`q_τ = g(cls τ)·P{τ}` clipped to `[0, 1]` (which it never leaves on the class densities of the
closure). JUNK VALUE: `0` where `N = 0`. -/
noncomputable def densityReading (P : Measure T) (cls : T → ι) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (g : Set.range cls → ℝ) : ℝ :=
  (R.total F + m * ∑ τ, ∫ u in (0 : ℝ)..(Set.projIcc (0 : ℝ) 1 zero_le_one
      (g ⟨cls τ, Set.mem_range_self τ⟩ * (P {τ}).toReal) : ℝ), R.grad F m τ u) /
    (F.drawCount + m)

omit [MeasurableSingletonClass T] in
/-- The reading at a class density is continuous in the density. -/
lemma continuous_densityReading (P : Measure T) (cls : T → ι) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) : Continuous (densityReading P cls R F m) := by
  unfold densityReading
  refine Continuous.div_const (continuous_const.add (continuous_const.mul
    (continuous_finsetSum _ fun τ _ => ?_))) _
  have hΦ : ContinuousOn (fun b => ∫ u in (0 : ℝ)..b, R.grad F m τ u) (Set.uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval'
      (R.intervalIntegrable_gradient _ m zero_le_one le_rfl) Set.left_mem_uIcc
  have hc : Continuous fun x : ℝ => ∫ u in (0 : ℝ)..(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ),
      R.grad F m τ u :=
    hΦ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x => by
      rw [Set.uIcc_of_le zero_le_one]
      exact (Set.projIcc (0 : ℝ) 1 zero_le_one x).2
  exact hc.comp ((continuous_apply _).mul continuous_const)

/-- **The reading of the law of a class density** of the closure is its closed form. Here the base
and the laws of the history are probability laws. -/
lemma reading_factorLaw_rangeFactor {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι}
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) {g : Set.range cls → ℝ}
    (hg : g ∈ densitySet P cls) :
    R.reading F (ClassInvariantLaw.factorLaw P cls (rangeFactor cls g)) m = densityReading P cls R F
        m g := by
  have hprob := (isClosureMember_rangeFactor hg).isProbabilityMeasure
  rw [R.reading_eq hF, densityReading, RepeatMeasure.stagePart, stagePartOf, tsum_fintype]
  congr 3
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hmem : (ClassInvariantLaw.factorLaw P cls (rangeFactor cls g) {τ}).toReal ∈ Set.Icc (0 : ℝ) 1
      :=
    ⟨ENNReal.toReal_nonneg, RepeatMeasure.toReal_measure_singleton_le_one _ τ⟩
  rw [← toReal_factorLaw_rangeFactor_singleton hg, Set.projIcc_of_mem _ hmem]
  rfl

end Densities

/-! ### The least-reading projection exists and is unique -/

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Finite T] {ι κ : Type*}
  {P : Measure T} {cls : T → ι} {R : RepeatMeasure T}

/-- **Two least-reading projections are equal** on a finite set, against a base charging every
outcome: both have the least reading and the same relative entropy, and if they differed, their even
mixture would be a member of the closure of no larger reading (convexity) and strictly smaller
relative entropy (strict convexity). Here the base and the laws of the history are probability laws.
-/
theorem IsLeastReadingProjection.eq [IsProbabilityMeasure P] (hP : ∀ τ, P {τ} ≠ 0)
    {F : DrawFamily T κ} (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ}
    {Q₁ Q₂ : Measure T} (h₁ : IsLeastReadingProjection P cls R F m Q₁)
    (h₂ : IsLeastReadingProjection P cls R F m Q₂) : Q₁ = Q₂ := by
  by_contra hne
  have hp₁ := h₁.1.isProbabilityMeasure
  have hp₂ := h₂.1.isProbabilityMeasure
  have hK₁ := InformationTheory.discreteRelEntropy_ne_top_of_finite P hP Q₁
  have hK₂ := InformationTheory.discreteRelEntropy_ne_top_of_finite P hP Q₂
  have hr : R.reading F Q₁ m = R.reading F Q₂ m :=
    le_antisymm (h₁.2.1 Q₂ h₂.1) (h₂.2.1 Q₁ h₁.1)
  have hKL : InformationTheory.discreteRelEntropy Q₁ P = InformationTheory.discreteRelEntropy Q₂ P
      :=
    le_antisymm (h₁.2.2 Q₂ h₂.1 h₂.2.1) (h₂.2.2 Q₁ h₁.1 h₁.2.1)
  have ha : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hmix := h₁.1.mix h₂.1 ha
  have hrep := R.reading_mix_le hF Q₁ Q₂ ha m
  rw [← hr, ← add_mul, ← NNReal.coe_add, add_tsub_cancel_of_le ha, NNReal.coe_one,
    one_mul] at hrep
  have hge := h₁.2.2 _ hmix fun Q'' hQ'' => hrep.trans (h₁.2.1 Q'' hQ'')
  have hlt := discreteRelEntropy_mix_lt P hne hK₁ hK₂ (a := 1 / 2) (by norm_num) (by norm_num)
  rw [← hKL, ← add_mul, ← ENNReal.coe_add, add_tsub_cancel_of_le ha, ENNReal.coe_one,
    one_mul] at hlt
  exact absurd hge (not_le.2 hlt)

/-- **A least-reading projection exists** on a finite set, against a base charging every outcome:
the reading attains its least value on the compact set of class densities of the closure, and the
relative entropy attains its least value on the compact set where it does. Here the base and the
laws of the history are probability laws. -/
theorem exists_isLeastReadingProjection [IsProbabilityMeasure P] (hP : ∀ τ, P {τ} ≠ 0)
    (cls : T → ι) (R : RepeatMeasure T) (F : DrawFamily T κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) :
    ∃ Q, IsLeastReadingProjection P cls R F m Q := by
  have := Fintype.ofFinite T
  have hK := isCompact_densitySet P hP cls
  have hone : (fun _ => (1 : ℝ)) ∈ densitySet P cls := by
    refine ⟨fun _ => zero_le_one, ?_⟩
    simp only [one_mul]
    exact (hasSum_fintype _).unique (hasSum_toReal_measure_singleton P)
  have hΦ : ∀ g ∈ densitySet P cls,
      R.reading F (ClassInvariantLaw.factorLaw P cls (rangeFactor cls g)) m = densityReading P cls R
          F m g :=
    fun g hg => reading_factorLaw_rangeFactor R hF m hg
  have hΨ : ∀ g ∈ densitySet P cls,
      InformationTheory.discreteRelEntropy (ClassInvariantLaw.factorLaw P cls (rangeFactor cls g)) P
          = densityRelEntropy P cls g :=
    fun g hg => discreteRelEntropy_factorLaw_rangeFactor hg
  obtain ⟨g₀, hg₀K, hg₀⟩ :=
    hK.exists_isMinOn ⟨_, hone⟩ (continuous_densityReading P cls R F m).continuousOn
  have hM : IsCompact (densitySet P cls ∩
      {g | densityReading P cls R F m g ≤ densityReading P cls R F m g₀}) :=
    hK.inter_right (isClosed_le (continuous_densityReading P cls R F m) continuous_const)
  obtain ⟨g₁, ⟨hg₁K, hg₁le⟩, hg₁⟩ :=
    hM.exists_isMinOn ⟨g₀, hg₀K, show densityReading P cls R F m g₀ ≤
      densityReading P cls R F m g₀ from le_rfl⟩
      (continuous_densityRelEntropy P cls).continuousOn
  refine ⟨ClassInvariantLaw.factorLaw P cls (rangeFactor cls g₁), isClosureMember_rangeFactor hg₁K,
    fun Q' hQ' => ?_, fun Q' hQ' hleast => ?_⟩
  · obtain ⟨hg'K, hQ'eq⟩ := classDensity_mem_of_isClosureMember hP hQ'
    rw [hΦ _ hg₁K, hQ'eq, hΦ _ hg'K]
    exact hg₁le.trans (isMinOn_iff.1 hg₀ _ hg'K)
  · obtain ⟨hg'K, hQ'eq⟩ := classDensity_mem_of_isClosureMember hP hQ'
    have hg'M : classDensity P Q' cls ∈ densitySet P cls ∩
        {g | densityReading P cls R F m g ≤ densityReading P cls R F m g₀} := by
      refine ⟨hg'K, ?_⟩
      change densityReading P cls R F m (classDensity P Q' cls) ≤
        densityReading P cls R F m g₀
      rw [← hΦ _ hg'K, ← hQ'eq, ← hΦ _ hg₀K]
      exact hleast _ (isClosureMember_rangeFactor hg₀K)
    rw [hΨ _ hg₁K, hQ'eq, hΨ _ hg'K]
    exact isMinOn_iff.1 hg₁ _ hg'M

/-- **The least-reading projection exists and is unique** on a finite set, against a base charging
every outcome. Here the base and the laws of the history are probability laws. -/
theorem existsUnique_isLeastReadingProjection [IsProbabilityMeasure P] (hP : ∀ τ, P {τ} ≠ 0)
    (cls : T → ι) (R : RepeatMeasure T) (F : DrawFamily T κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) :
    ∃! Q, IsLeastReadingProjection P cls R F m Q := by
  obtain ⟨Q, hQ⟩ := exists_isLeastReadingProjection hP cls R F hF m
  exact ⟨Q, hQ, fun Q' hQ' => hQ'.eq hP hF hQ⟩

/-! ### The ramp tends to the least-reading projection -/

/-- Every law of the truncated ramp on a finite set is a member of the closure of the
class-invariant family of `sz`. -/
private theorem isClosureMember_truncatedProjection (P : ProbabilityMeasure T) (R : RepeatMeasure T)
    (sz : T → ℕ) (J : ℕ∞) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) :
    IsClosureMember (P : Measure T) sz (truncatedProjection P sz J R F m lam : Measure T) :=
  ClassInvariantLaw.IsMember.isClosureMember
    (ClassInvariantLaw.IsMember.of_truncatedSize (isMember_minimizer P _ R F m lam))

/-- On a finite set, against a base charging every outcome, over a history of probability laws, at a
truncation level above every size and a stage of at least one draw: relative entropy plus the
strength times the per-draw reading is at the ramp's law at most what it is at any member `Q` of the
closure. -/
private theorem toReal_lagrangian_truncatedProjection_le_of_isClosureMember
    (P : ProbabilityMeasure T) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ) {J : ℕ}
    (hJ : ∀ τ, sz τ < J) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m)
    {Q : Measure T} (hQ : IsClosureMember (P : Measure T) sz Q) (lam : ℝ≥0) :
    (InformationTheory.discreteRelEntropy (truncatedProjection P sz J R F m lam : Measure T)
        P).toReal +
        lam * (R.perDraw F (truncatedProjection P sz J R F m lam : Measure T) m).toReal ≤
      (InformationTheory.discreteRelEntropy Q P).toReal + lam * (R.perDraw F Q m).toReal := by
  have := hQ.isProbabilityMeasure
  have hKf : ∀ Q : Measure T, InformationTheory.discreteRelEntropy Q P ≠ ⊤ := fun Q =>
    InformationTheory.discreteRelEntropy_ne_top_of_finite (P : Measure T) hP Q
  have hrf : ∀ Q : Measure T, R.perDraw F Q m ≠ ⊤ := fun Q => R.perDraw_ne_top Q hm
  have hmin := isMinimizer_truncatedProjection P R sz J hF hm lam
  have hfull : IsMinimizer (P : Measure T) sz R F m lam
      (truncatedProjection P sz J R F m lam : Measure T) :=
    ⟨ClassInvariantLaw.IsMember.of_truncatedSize hmin.1, fun Q' hQ' =>
      hmin.2 Q' (isMember_truncatedSize_of_forall_lt hJ hQ')⟩
  have hreal := ENNReal.toReal_mono (lagrangian_ne_top_of (hKf _) (hrf _))
    (hfull.lagrangian_le_of_isClosureMember hF hm hQ)
  rwa [toReal_lagrangian (hKf _) (hrf _), toReal_lagrangian (hKf _) (hrf _)] at hreal

/-- **The reading of the ramp tends to the least reading** on a finite set, against a base charging
every outcome, over a history of probability laws and at a truncation level above every size: as
the strength grows, the reading of the truncated ramp tends to that of the least-reading
projection onto the closure. -/
theorem tendsto_reading_truncatedProjection (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ) {J : ℕ} (hJ : ∀ τ, sz τ < J)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) :
    Tendsto (fun lam : ℝ≥0 => R.reading F (truncatedProjection P sz J R F m lam : Measure T) m)
      atTop (𝓝 (R.reading F (leastReadingProjection P sz R F m : Measure T) m)) := by
  have := Fintype.ofFinite T
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ (Q : Measure T) [IsProbabilityMeasure Q],
        R.reading F Q 0 = R.total F / F.drawCount := fun Q _ => by
      rw [R.reading_eq hF, Nat.cast_zero, zero_mul, add_zero, add_zero]
    have := (leastReadingProjection_spec P sz R F 0
      (exists_isLeastReadingProjection hP sz R F hF 0)).1.isProbabilityMeasure
    simp only [h0]
    exact tendsto_const_nhds
  have hQs : IsLeastReadingProjection (P : Measure T) sz R F m
      (leastReadingProjection P sz R F m : Measure T) :=
    leastReadingProjection_spec P sz R F m (exists_isLeastReadingProjection hP sz R F hF m)
  set Qs : Measure T := (leastReadingProjection P sz R F m : Measure T) with hQsdef
  have hQsp : IsProbabilityMeasure Qs := hQs.1.isProbabilityMeasure
  set c : ℝ := m * (InformationTheory.discreteRelEntropy Qs P).toReal / ((F.drawCount : ℝ) + m)
  have hup : Tendsto (fun lam : ℝ≥0 => R.reading F Qs m + c / (lam : ℝ)) atTop
      (𝓝 (R.reading F Qs m)) := by
    have := tendsto_const_nhds (x := c).div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
    simpa using (tendsto_const_nhds (x := R.reading F Qs m)).add this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun lam =>
      hQs.2.1 _ (isClosureMember_truncatedProjection P R sz J F m lam)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with lam hlam
  have hlam0 : (0 : ℝ) < lam := lt_of_lt_of_le one_pos (by exact_mod_cast hlam)
  have h1 := toReal_lagrangian_truncatedProjection_le_of_isClosureMember P hP sz hJ R hF hm
    hQs.1 lam
  have hKnn : (0 : ℝ) ≤
      (InformationTheory.discreteRelEntropy (truncatedProjection P sz J R F m lam : Measure T)
          P).toReal :=
    ENNReal.toReal_nonneg
  rw [reading_eq_mul_toReal_perDraw R hF _ hm, reading_eq_mul_toReal_perDraw R hF _ hm]
  have h3 : (R.perDraw F (truncatedProjection P sz J R F m lam : Measure T) m).toReal ≤
      (R.perDraw F Qs m).toReal + (InformationTheory.discreteRelEntropy Qs P).toReal / lam := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hlam0]
    nlinarith
  calc (m : ℝ) * (R.perDraw F (truncatedProjection P sz J R F m lam : Measure T) m).toReal /
        ((F.drawCount : ℝ) + m)
      ≤ m * ((R.perDraw F Qs m).toReal + (InformationTheory.discreteRelEntropy Qs P).toReal / lam)
          /
        ((F.drawCount : ℝ) + m) := by
        gcongr
    _ = m * (R.perDraw F Qs m).toReal / ((F.drawCount : ℝ) + m) + c / lam := by
        simp only [c]
        field_simp

/-- **The ramp tends to the least-reading projection** on a finite set, against a base charging
every outcome, at a truncation level above every size (where the truncated family is the family) and
a stage of at least one draw: as the strength grows, every point mass of the truncated ramp tends to
that of the least-reading projection onto the closure. The ramp's objective is at most that of every
member of the closure (mixtures with the base approach it), so its relative entropy stays below the
least-reading projection's and its reading exceeds the least one by at most `O(1/λ)`; every cluster
point of its class densities is then a least-reading projection, which is unique. Here the base and
the laws of the history are probability laws. -/
theorem tendsto_truncatedProjection_singleton (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ) {J : ℕ} (hJ : ∀ τ, sz τ < J)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (τ : T) :
    Tendsto (fun lam : ℝ≥0 => (truncatedProjection P sz J R F m lam : Measure T) {τ}) atTop
      (𝓝 ((leastReadingProjection P sz R F m : Measure T) {τ})) := by
  have := Fintype.ofFinite T
  have hQs : IsLeastReadingProjection (P : Measure T) sz R F m
      (leastReadingProjection P sz R F m : Measure T) :=
    leastReadingProjection_spec P sz R F m (exists_isLeastReadingProjection hP sz R F hF m)
  set Qs : Measure T := (leastReadingProjection P sz R F m : Measure T) with hQsdef
  have hQsp : IsProbabilityMeasure Qs := hQs.1.isProbabilityMeasure
  have hcl : ∀ lam, IsClosureMember (P : Measure T) sz
      (truncatedProjection P sz J R F m lam : Measure T) :=
    isClosureMember_truncatedProjection P R sz J F m
  have hKf : ∀ Q : Measure T, InformationTheory.discreteRelEntropy Q P ≠ ⊤ := fun Q =>
    InformationTheory.discreteRelEntropy_ne_top_of_finite (P : Measure T) hP Q
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hNt0 : (0 : ℝ) < (F.drawCount : ℝ) + m := by positivity
  -- the objective of the ramp is at most that of the least-reading projection
  have hkey := toReal_lagrangian_truncatedProjection_le_of_isClosureMember P hP sz hJ R hF hm
    hQs.1
  -- the least per-draw reading is below the ramp's
  have hr : ∀ lam : ℝ≥0, (R.perDraw F Qs m).toReal ≤
      (R.perDraw F (truncatedProjection P sz J R F m lam : Measure T) m).toReal := fun lam => by
    have h := hQs.2.1 _ (hcl lam)
    rw [reading_eq_mul_toReal_perDraw R hF _ hm, reading_eq_mul_toReal_perDraw R hF _ hm,
      div_le_div_iff_of_pos_right hNt0] at h
    exact le_of_mul_le_mul_left h hm0
  -- the relative entropy of the ramp is below the least-reading projection's
  have hK : ∀ lam : ℝ≥0, InformationTheory.discreteRelEntropy (truncatedProjection P sz J R F m lam
      : Measure T) P ≤
      InformationTheory.discreteRelEntropy Qs P := fun lam => by
    rw [← ENNReal.toReal_le_toReal (hKf _) (hKf _)]
    have h1 := hkey lam
    have h2 := mul_le_mul_of_nonneg_left (hr lam) (NNReal.coe_nonneg lam)
    linarith
  -- the reading of the ramp tends to the least one
  have hrep := tendsto_reading_truncatedProjection P hP sz hJ R hF m
  -- the class densities of the ramp tend to the least-reading projection's
  have hv : ∀ lam : ℝ≥0,
      classDensity (P : Measure T) (truncatedProjection P sz J R F m lam : Measure T) sz ∈
        densitySet (P : Measure T) sz ∧
      (truncatedProjection P sz J R F m lam : Measure T) = ClassInvariantLaw.factorLaw (P : Measure
          T) sz
        (rangeFactor sz
          (classDensity (P : Measure T) (truncatedProjection P sz J R F m lam : Measure T) sz)) :=
    fun lam => classDensity_mem_of_isClosureMember hP (hcl lam)
  have hvs := classDensity_mem_of_isClosureMember hP hQs.1
  have hKc := isCompact_densitySet (P : Measure T) hP sz
  have htend : Tendsto (fun lam : ℝ≥0 =>
      classDensity (P : Measure T) (truncatedProjection P sz J R F m lam : Measure T) sz) atTop
      (𝓝 (classDensity (P : Measure T) Qs sz)) := by
    refine hKc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun lam => (hv lam).1)
      fun w hwK hw => ?_
    have h1 : densityReading (P : Measure T) sz R F m w ≤ R.reading F Qs m := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hC : IsClosed (densitySet (P : Measure T) sz ∩
          {g | densityReading (P : Measure T) sz R F m g ≤ R.reading F Qs m + ε}) :=
        hKc.isClosed.inter (isClosed_le (continuous_densityReading _ sz R F m)
          continuous_const)
      refine (hC.mem_of_mapClusterPt hw (((tendsto_order.1 hrep).2 _
        (lt_add_of_pos_right _ hε)).mono fun lam hlam => ⟨(hv lam).1, ?_⟩)).2
      change densityReading (P : Measure T) sz R F m _ ≤ _
      rw [← reading_factorLaw_rangeFactor R hF m (hv lam).1, ← (hv lam).2]
      exact hlam.le
    have h2 : densityRelEntropy (P : Measure T) sz w ≤ InformationTheory.discreteRelEntropy Qs P
        := by
      have hD : IsClosed (densitySet (P : Measure T) sz ∩
          {g | densityRelEntropy (P : Measure T) sz g ≤ InformationTheory.discreteRelEntropy Qs P})
              :=
        hKc.isClosed.inter (isClosed_le (continuous_densityRelEntropy _ sz) continuous_const)
      refine (hD.mem_of_mapClusterPt hw (Eventually.of_forall fun lam => ⟨(hv lam).1, ?_⟩)).2
      change densityRelEntropy (P : Measure T) sz _ ≤ _
      rw [← discreteRelEntropy_factorLaw_rangeFactor (hv lam).1, ← (hv lam).2]
      exact hK lam
    have hleast : IsLeastReadingProjection (P : Measure T) sz R F m
        (ClassInvariantLaw.factorLaw (P : Measure T) sz (rangeFactor sz w)) :=
      ⟨isClosureMember_rangeFactor hwK, fun Q'' hQ'' => by
        rw [reading_factorLaw_rangeFactor R hF m hwK]
        exact h1.trans (hQs.2.1 Q'' hQ''), fun Q' hQ' hl => by
        rw [discreteRelEntropy_factorLaw_rangeFactor hwK]
        exact h2.trans (hQs.2.2 Q' hQ' hl)⟩
    rw [← classDensity_factorLaw_rangeFactor hP hwK, hleast.eq hP hF hQs]
  -- the point masses follow
  have hpt : ∀ lam : ℝ≥0, (truncatedProjection P sz J R F m lam : Measure T) {τ} =
      ENNReal.ofReal (classDensity (P : Measure T)
        (truncatedProjection P sz J R F m lam : Measure T) sz ⟨sz τ, Set.mem_range_self τ⟩ *
          ((P : Measure T) {τ}).toReal) := fun lam => by
    have h := congrArg (fun μ : Measure T => μ {τ}) (hv lam).2
    rw [factorLaw_rangeFactor_singleton (hv lam).1] at h
    exact h
  have hpts : Qs {τ} = ENNReal.ofReal (classDensity (P : Measure T) Qs sz
      ⟨sz τ, Set.mem_range_self τ⟩ * ((P : Measure T) {τ}).toReal) := by
    have h := congrArg (fun μ : Measure T => μ {τ}) hvs.2
    rw [factorLaw_rangeFactor_singleton hvs.1] at h
    exact h
  have hcont : Continuous fun g : Set.range sz → ℝ =>
      ENNReal.ofReal (g ⟨sz τ, Set.mem_range_self τ⟩ * ((P : Measure T) {τ}).toReal) :=
    ENNReal.continuous_ofReal.comp ((continuous_apply _).mul continuous_const)
  rw [hpts]
  exact ((hcont.tendsto _).comp htend).congr fun lam => (hpt lam).symm

end Ramp

namespace Skeleton

open ClassInvariantLaw Ramp Occupancy StageClock

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The acyclic case on the derivations, over a repeat measure.** On a grammar with a proper,
strictly positive, subcritical base, at a stage of a slack clock and for every repeat measure: when
no cyclic component is reachable from the start, the derivations from the start are finitely many;
every law of the stage gives the run an expected repeat fraction at least `1 − |Der(s)| / N (j + 1)`
and at most the measure's reading; the least-reading projection onto the closure of the size family
exists and is unique; and at every truncation level above every size, the point masses of the ramp
tend to the least-reading projection's as the strength grows. -/
theorem acyclic_leastReadingProjection_of_derivations {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : DrawFamily (G.Derivation s) (Fin j)) (hhist : hist = earlierStages N law j)
    (nj : ℕ) (hnj : nj = stageDrawCount N (N (j + 1)) j) :
    Condensation.IsAcyclicBelow G s →
      Finite (G.Derivation s) ∧
      (∀ Q : ProbabilityMeasure (G.Derivation s),
        1 - (Nat.card (G.Derivation s) : ℝ) / N (j + 1) ≤
            (hist.extend (Q : Measure (G.Derivation s)) nj).repeatFraction ∧
          (hist.extend (Q : Measure (G.Derivation s)) nj).repeatFraction ≤
            R.reading hist (Q : Measure (G.Derivation s)) nj) ∧
      (∃! Q : Measure (G.Derivation s),
        IsLeastReadingProjection (Pm : Measure (G.Derivation s))
          DerivationLaw.nodeCount R hist nj Q) ∧
      ∀ J : ℕ, (∀ τ : G.Derivation s, DerivationLaw.nodeCount τ < J) →
        ∀ τ : G.Derivation s,
          Tendsto (fun lam : ℝ≥0 =>
              (truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
                Measure (G.Derivation s)) {τ}) atTop
            (𝓝 ((leastReadingProjection Pm DerivationLaw.nodeCount R hist nj :
              Measure (G.Derivation s)) {τ})) := by
  intro hacyc
  have hfin : Finite (G.Derivation s) := DerivationCount.finite_derivation_of_acyclicBelow
    ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G s).1 hacyc)
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]
    exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hF : ∀ k ∈ hist.stages, IsProbabilityMeasure (hist.law k) := by
    rw [hhist]
    exact fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ nj := by
    rw [hnj]
    exact hN.stageDrawCount_pos j
  refine ⟨hfin, fun Q => ⟨?_, ?_⟩,
    existsUnique_isLeastReadingProjection hP DerivationLaw.nodeCount R hist hF nj,
    fun J hJ τ => tendsto_truncatedProjection_singleton Pm hP DerivationLaw.nodeCount hJ R
      hF hm τ⟩
  · have := Fintype.ofFinite (G.Derivation s)
    have hdc : (hist.extend (Q : Measure (G.Derivation s)) nj).drawCount = N (j + 1) := by
      rw [DrawFamily.drawCount_extend, hhist, hnj, stageDrawCount_add_drawCount_earlierStages]
    have h := RepeatPenalty.one_sub_card_div_le_repeatFraction
      (hist.extend (Q : Measure (G.Derivation s)) nj)
    rw [hdc] at h
    rw [Nat.card_eq_fintype_card]
    exact h
  · rw [← reading_exactMeasure hist _ (by omega)]
    exact reading_exactMeasure_le R hF _ nj

end Skeleton

end PricedGrammars
