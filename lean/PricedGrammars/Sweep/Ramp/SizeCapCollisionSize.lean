/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.CollisionRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapContract
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.Sweep.Ramp.RampSweepBaseFacts
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.Ramp.SizeCapSpreadSizeCost
import PricedGrammars.Sweep.Ramp.SizeCapWindowBound
import PricedGrammars.Sweep.StageCheckpoints

/-!
# The cost of the sweep at every base, at the collision measure

The collision measure charges a run its expected coinciding pairs, so a stage law is charged its
collision mass `⟨Q, Q⟩ = Σ_τ Q{τ}²`. Let `sps^coll(X)` be the infimum of the expected size over the
laws that have a strictly positive size factor against the base, so that the base's shares within
every size are kept, and have collision mass at most `1/X`. The expected size of every stage law of
the sweep lies between `sps^coll` at a constant times the count and a constant times `1 + sps^coll`
at another. From below: the pairs inside the stage alone must stay within the budget. From above: a
law that attains `sps^coll` up to one meets the budget, the pairs with the earlier stages bounded by
`x y ≤ x²/(2s) + s y²/2`, since the pairs among the earlier stages are within the budget too.

## Main results

* `PricedGrammars.CappedRamp.collisionSize` — the number `sps^coll(X)`;
  `PricedGrammars.CappedRamp.collisionSize_mono` — it is nondecreasing in the count.
* `PricedGrammars.Ramp.stagePart_collisionMeasure_le` — the collision reading of a stage drawn from
  a probability law, against a history of probability laws, is bounded by the history's coinciding
  pairs, its draws and the stage's collision mass.
* `PricedGrammars.Skeleton.ratioCap_stageLaws_collision_size` — the two bounds at every stage of a
  slack clock, at every ratio cap, a budget `0 < δ ≤ 1` and a tolerance `η > 0`, on a productive
  grammar at proper, strictly positive, subcritical rows with a cyclic component reachable from the
  start.

## Modeling decisions

* **The number is read from the base alone**: an infimum over the size family
  `ClassInvariantLaw.IsMember`, in `[0, ∞]`.
* **The collision measure** is `PricedGrammars.Ramp.collisionMeasure`, the reading by expected
  coinciding pairs per draw.

## Scope

* The lower bound (`PricedGrammars.CappedRamp.IsBudgetedSweep.collisionSize_le_lintegral_size`)
  holds at every stage of a slack clock, where `N_{j+1} ≥ 3`; no stage is excepted and no margin at
  the budget is needed: the budget enters through the count only.
* No bound on the least strength or on the frontier is stated. The constants are crude.

## Tags

budgeted sweep, collision measure, collision mass, expected size, relative entropy, competitor,
ratio cap
-/

@[expose] public section

open Filter MeasureTheory

open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace Ramp

open Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **The collision reading of a stage.** For `u > 0`, a history of probability laws and a
probability law `Q`, the stage part of `m` draws from `Q` at the collision measure is at most the
history's expected coinciding pairs over `u`, plus its draws over `2u`, plus `(u + m − 1)/2` times
the collision mass of `Q`. -/
theorem stagePart_collisionMeasure_le {κ : Type*} {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (Q : Measure T)
    [IsProbabilityMeasure Q] {u : ℝ} (hu : 0 < u) :
    (collisionMeasure : RepeatMeasure T).stagePart F m Q ≤
      (collisionMeasure : RepeatMeasure T).total F / u + F.drawCount / (2 * u) +
        (u + ((m - 1 : ℕ) : ℝ)) / 2 * (crossCollisionMass Q Q).toReal := by
  have hp := isLawProfile_lawProfile hF
  have hhits : HasSum (fun τ => profileHits (massProfile F.lawProfile τ)) (F.drawCount : ℝ) := by
    simp_rw [profileHits_massProfile_lawProfile]
    rw [DrawFamily.drawCount, Nat.cast_sum]
    refine hasSum_sum fun k hk => ?_
    have := hF k hk
    simpa using (RepeatPenalty.hasSum_toReal_measure_singleton (F.law k)).mul_left (F.count k : ℝ)
  have hpair := summable_pairMass hp
  have hQQ := summable_toReal_mul Q Q
  have hbound := ((hpair.mul_left (1 / u)).add (hhits.summable.mul_left (1 / (2 * u)))).add
    (hQQ.mul_left ((u + ((m - 1 : ℕ) : ℝ)) / 2))
  change ∑' τ, ∫ x in (0 : ℝ)..(Q {τ}).toReal,
    collisionGradient (massProfile F.lawProfile τ) m x ≤ _
  refine ((summable_integral_collisionGradient hp m Q).tsum_le_tsum (fun τ => ?_) hbound).trans
    (le_of_eq ?_)
  · rw [integral_collisionGradient]
    set H := profileHits (massProfile F.lawProfile τ) with hH
    set q := (Q {τ}).toReal with hq
    -- the squares of the hits are the pairs and the diagonal
    have hsq : H ^ 2 ≤ 2 * pairMass (massProfile F.lawProfile τ) + H := by
      have hdiag : ((massProfile F.lawProfile τ).map fun x => (x.2 : ℝ) * x.1.toReal ^ 2).sum ≤
          H := by
        rw [hH, profileHits]
        refine Multiset.sum_map_le_sum_map _ _ fun x hx => ?_
        have h1 : x.1.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
          rw [ENNReal.ofReal_one]; exact hp.isMassProfile τ x hx)
        have h0 : 0 ≤ x.1.toReal := ENNReal.toReal_nonneg
        exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      rw [pairMass, ← hH]
      linarith
    have hyoung : H * q ≤ H ^ 2 / (2 * u) + u * q ^ 2 / 2 := by
      have h1 : H ^ 2 / (2 * u) + u * q ^ 2 / 2 - H * q = (H - u * q) ^ 2 / (2 * u) := by
        field_simp
        ring
      have h2 : 0 ≤ (H - u * q) ^ 2 / (2 * u) := by positivity
      linarith
    have h3 : H ^ 2 / (2 * u) ≤ (2 * pairMass (massProfile F.lawProfile τ) + H) / (2 * u) := by
      gcongr
    have h4 : (2 * pairMass (massProfile F.lawProfile τ) + H) / (2 * u) =
        1 / u * pairMass (massProfile F.lawProfile τ) + 1 / (2 * u) * H := by
      field_simp
    linarith
  · rw [((hpair.mul_left (1 / u)).add (hhits.summable.mul_left (1 / (2 * u)))).tsum_add
      (hQQ.mul_left _), (hpair.mul_left (1 / u)).tsum_add (hhits.summable.mul_left (1 / (2 * u))),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, hhits.tsum_eq, ← toReal_crossCollisionMass]
    change 1 / u * (collisionMeasure : RepeatMeasure T).total F + _ + _ = _
    ring

end Ramp

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

/-- **The least expected size at a collision mass**: the infimum, over the laws `Q` that have a
strictly positive size factor against the base (so its shares within every size are kept) and
`X·⟨Q, Q⟩ ≤ 1` (no constraint at `X ≤ 0`), `⟨Q, Q⟩ = Σ_τ Q{τ}²` the collision mass, of the expected
size under `Q`. It is `∞` where no such law exists. -/
noncomputable def collisionSize {T : Type*} [MeasurableSpace T] (P : Measure T) (sz : T → ℕ)
    (X : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure T) (_ : IsMember P sz Q) (_ : ENNReal.ofReal X * crossCollisionMass Q Q ≤ 1),
    ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q

/-- The least expected size at a collision mass (`collisionSize`) is at most the expected size of
every law `Q` that has a strictly positive size factor against the base and `X·⟨Q, Q⟩ ≤ 1`, `⟨Q, Q⟩`
its collision mass. -/
theorem collisionSize_le {T : Type*} [MeasurableSpace T] {P : Measure T} {sz : T → ℕ} {X : ℝ}
    {Q : Measure T} (hQ : IsMember P sz Q) (hX : ENNReal.ofReal X * crossCollisionMass Q Q ≤ 1) :
    collisionSize P sz X ≤ ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q :=
  iInf_le_of_le Q (iInf_le_of_le hQ (iInf_le_of_le hX le_rfl))

/-- The least expected size at collision mass at most `1/X` (`collisionSize`) is nondecreasing in
`X`. -/
theorem collisionSize_mono {T : Type*} [MeasurableSpace T] (P : Measure T) (sz : T → ℕ)
    {X X' : ℝ} (hX : X ≤ X') : collisionSize P sz X ≤ collisionSize P sz X' :=
  le_iInf fun _ => le_iInf fun hQ => le_iInf fun hq => collisionSize_le hQ
    ((mul_le_mul' (ENNReal.ofReal_le_ofReal hX) le_rfl).trans hq)

/-- Where the least expected size at a collision mass (`collisionSize`) is finite it is nearly
attained: some law `Q` with a strictly positive size factor against the base and `X·⟨Q, Q⟩ ≤ 1`,
`⟨Q, Q⟩` its collision mass, has expected size at most one more. -/
theorem exists_isMember_of_collisionSize_ne_top {T : Type*} [MeasurableSpace T] {P : Measure T}
    {sz : T → ℕ} {X : ℝ} (hK : collisionSize P sz X ≠ ⊤) :
    ∃ Q, IsMember P sz Q ∧ ENNReal.ofReal X * crossCollisionMass Q Q ≤ 1 ∧
      ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q ≤ collisionSize P sz X + 1 := by
  have hlt : collisionSize P sz X < collisionSize P sz X + 1 := ENNReal.lt_add_right hK one_ne_zero
  conv_lhs at hlt => rw [collisionSize]
  obtain ⟨Q, hQ⟩ := iInf_lt_iff.1 hlt
  obtain ⟨h1, hQ⟩ := iInf_lt_iff.1 hQ
  obtain ⟨h2, hQ⟩ := iInf_lt_iff.1 hQ
  exact ⟨Q, h1, h2, hQ.le⟩

namespace IsBudgetedSweep

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  {C : RatioCap.{0} T} {P : ProbabilityMeasure T} {sz : T → ℕ} {δ η : ℝ} {N : ℕ → ℕ}
  {law : ℕ → ProbabilityMeasure T}

/-- **The expected size of a stage law from below at the collision measure**: along a budgeted sweep
over the collision measure at a ratio cap, on checkpoints `N` with slack, at a budget `δ > 0`, at
every stage `j` it is at least `sps^coll(N_{j+1}/(16δ))`, `sps^coll(X)` the least expected size over
the base's size family at collision mass at most `1/X` (`collisionSize`). -/
theorem collisionSize_le_lintegral_size
    (hsw : IsBudgetedSweep C P sz Ramp.collisionMeasure δ η N law) {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (hδ : 0 < δ) (j : ℕ) :
    collisionSize (P : Measure T) sz (N (j + 1) / (16 * δ)) ≤
      ∫⁻ τ, (sz τ : ℝ≥0∞) ∂(law j : Measure T) := by
  set F := earlierStages N law j with hFd
  set m := stageDrawCount N (N (j + 1)) j with hmd
  set Q : Measure T := (law j : Measure T) with hQd
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hsum : m + F.drawCount = N (j + 1) := stageDrawCount_add_drawCount_earlierStages N law j
  have hhalf : 2 * F.drawCount ≤ N (j + 1) :=
    RepeatPenalty.two_mul_drawCount_earlierStages_le hN law j
  have hN3 : 3 ≤ N (j + 1) := by
    have h1 := hN.exp_mul_le j
    have h2 : (1 : ℝ) ≤ N j := by exact_mod_cast hN.one_le j
    have h3 : (2 : ℝ) < N (j + 1) := by nlinarith [Real.exp_one_gt_two]
    exact_mod_cast h3
  have hm : N (j + 1) ≤ 4 * (m - 1) := by omega
  set M : ℝ := (N (j + 1) : ℝ) with hMd
  have hM0 : 0 < M := by rw [hMd]; exact_mod_cast (by omega : 0 < N (j + 1))
  have hm' : M ≤ 4 * ((m - 1 : ℕ) : ℝ) := by rw [hMd]; exact_mod_cast hm
  have hmM : M ≤ 2 * m := by rw [hMd]; exact_mod_cast (by omega : N (j + 1) ≤ 2 * m)
  have hread := hsw.stageReading_le j
  rw [RepeatMeasure.reading_eq _ hF Q m,
    show (F.drawCount : ℝ) + m = M by rw [hMd, ← hsum]; push_cast; ring, div_le_iff₀ hM0] at hread
  have htot := RepeatMeasure.total_nonneg (Ramp.collisionMeasure : RepeatMeasure T) hF
  set y : ℝ := (crossCollisionMass Q Q).toReal with hy
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hst : ((m - 1 : ℕ) : ℝ) * y / 2 ≤
      (Ramp.collisionMeasure : RepeatMeasure T).stagePart F m Q := by
    rw [Ramp.stagePart_collisionMeasure hF m Q]
    have : 0 ≤ ∑ k ∈ F.stages, (F.count k : ℝ) * (crossCollisionMass (F.law k) Q).toReal :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith
  -- the stage part is at most twice the budget
  have hst2 : (Ramp.collisionMeasure : RepeatMeasure T).stagePart F m Q ≤ 2 * δ := by
    by_contra hlt
    rw [not_le] at hlt
    have hm0 : (0 : ℝ) < m := by linarith
    have h1 : (m : ℝ) * (2 * δ) <
        m * (Ramp.collisionMeasure : RepeatMeasure T).stagePart F m Q :=
      mul_lt_mul_of_pos_left hlt hm0
    have h2 := mul_le_mul_of_nonneg_right hmM hδ.le
    linarith
  have hMy : M * y ≤ 16 * δ := by
    have := mul_le_mul_of_nonneg_right hm' hy0
    linarith
  refine collisionSize_le (hsw.isMember j).of_truncatedSize ?_
  have hyt : crossCollisionMass Q Q ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (b := 1) ?_
    rw [crossCollisionMass_eq, ← ProbabilityTheory.Occupancy.tsum_measure_singleton Q]
    exact ENNReal.tsum_le_tsum fun τ => mul_le_of_le_one_left' prob_le_one
  rw [← ENNReal.ofReal_toReal hyt, ← hy, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  exact hMy

/-- **The relative entropy of a stage law at the collision measure**: along a budgeted sweep over
the collision measure at a ratio cap, on checkpoints `N` with slack, at a budget `0 < δ ≤ 1` and a
tolerance `η`, against a base charging every outcome, at every stage `j` it is at most
`c·(sps^coll(5 N_{j+1}/δ²) + 1) + η`, where `c > 0` and every outcome has surprise at most `c` times
its size, `sps^coll(X)` the least expected size over the base's size family at collision mass at
most `1/X` (`collisionSize`). -/
theorem discreteRelEntropy_le_collisionSize
    (hsw : IsBudgetedSweep C P sz Ramp.collisionMeasure δ η N law)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) {c : ℝ}
    (hc : 0 < c) (hfl : ∀ τ, -Real.log ((P : Measure T) {τ}).toReal ≤ c * sz τ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    InformationTheory.discreteRelEntropy (law j : Measure T) (P : Measure T) ≤
      ENNReal.ofReal c * (collisionSize (P : Measure T) sz (5 * N (j + 1) / δ ^ 2) + 1) +
        ENNReal.ofReal η := by
  set F := earlierStages N law j with hFd
  set m := stageDrawCount N (N (j + 1)) j with hmd
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hsum : m + F.drawCount = N (j + 1) := stageDrawCount_add_drawCount_earlierStages N law j
  set M : ℝ := (N (j + 1) : ℝ) with hMd
  have hM1 : (1 : ℝ) ≤ M := by rw [hMd]; exact_mod_cast hN.one_le (j + 1)
  have hM0 : 0 < M := by linarith
  have hDM : (F.drawCount : ℝ) ≤ M := by
    rw [hMd]; exact_mod_cast (by omega : F.drawCount ≤ N (j + 1))
  have hmM : ((m - 1 : ℕ) : ℝ) ≤ M := by
    rw [hMd]; exact_mod_cast (by omega : m - 1 ≤ N (j + 1))
  rcases eq_or_ne (collisionSize (P : Measure T) sz (5 * M / δ ^ 2)) ⊤ with htop | hK
  · rw [htop, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', top_add]; exact le_top
  obtain ⟨Q, hQ, hcoll, hsize⟩ := exists_isMember_of_collisionSize_ne_top hK
  have := hQ.isProbabilityMeasure
  set y : ℝ := (crossCollisionMass Q Q).toReal with hy
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hMy : 5 * M * y ≤ δ ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hcoll
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one, ← hy,
      div_mul_eq_mul_div, div_le_one (by positivity)] at h1
    exact h1
  have hst := Ramp.stagePart_collisionMeasure_le hF m Q (u := 6 * M / δ) (by positivity)
  have hread := hsw.reading_le_of_stagePart_le hN j (Q := Q) (by
    refine hst.trans ?_
    rw [← hy]
    have htot := hsw.total_le j
    have h1 : (Ramp.collisionMeasure : RepeatMeasure T).total F / (6 * M / δ) ≤ δ / 6 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ δ * F.drawCount := htot
        _ ≤ 1 * M := mul_le_mul hδ1 hDM (Nat.cast_nonneg _) zero_le_one
        _ = δ / 6 * (6 * M / δ) := by field_simp
    have h2 : (F.drawCount : ℝ) / (2 * (6 * M / δ)) ≤ δ / 12 := by
      rw [div_le_iff₀ (by positivity)]
      calc (F.drawCount : ℝ) ≤ M := hDM
        _ = δ / 12 * (2 * (6 * M / δ)) := by field_simp; norm_num
    have h3 : (6 * M / δ + ((m - 1 : ℕ) : ℝ)) / 2 * y ≤ 7 * δ / 10 := by
      have h4 : 6 * M / δ + ((m - 1 : ℕ) : ℝ) ≤ 7 * M / δ := by
        have h5 : M ≤ M / δ := by rw [le_div_iff₀ hδ]; nlinarith
        have h6 : 7 * M / δ = 6 * M / δ + M / δ := by ring
        linarith
      calc _ ≤ 7 * M / δ / 2 * y := by gcongr
        _ = 7 / (10 * δ) * (5 * M * y) := by field_simp; ring
        _ ≤ 7 / (10 * δ) * δ ^ 2 := by gcongr
        _ = _ := by field_simp
    linarith)
  refine (hsw.discreteRelEntropy_le_of_reading_le hP hN j hQ hread).trans ?_
  gcongr
  refine (InformationTheory.discreteRelEntropy_le_mul_lintegral_size (P : Measure T) Q sz hP hc.le
    hfl).trans ?_
  gcongr

end IsBudgetedSweep

end CappedRamp

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock CappedRamp Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The cost of the sweep at the collision measure, at every base.** On a productive grammar, at
proper, strictly positive, subcritical rows with a cyclic component reachable from `s`, for every
tolerance `η > 0` there is one constant `C₀` such that at every ratio cap, every budget `0 < δ ≤ 1`,
on every slack clock `N` and at every stage `j`, the law of stage `j` at the collision measure has
expected size at least `sps^coll(N_{j+1}/(16δ))` and at most `C₀·(1 + sps^coll(5 N_{j+1}/δ²))`, and
relative entropy from the base at most the latter, `sps^coll(X)` the least expected size over the
base's size family at collision mass at most `1/X` (`collisionSize`). -/
theorem ratioCap_stageLaws_collision_size (hG : G.Productive) {s : V} {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (C : CappedRamp.RatioCap.{0} (G.Derivation s)) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ j : ℕ,
        collisionSize (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount
            (N (j + 1) / (16 * δ)) ≤
          ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount Ramp.collisionMeasure δ η N j :
              Measure (G.Derivation s)) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount Ramp.collisionMeasure δ η N j :
              Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + collisionSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount (5 * N (j + 1) / δ ^ 2)) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount Ramp.collisionMeasure δ η N j :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + collisionSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount (5 * N (j + 1) / δ ^ 2)) := by
  obtain ⟨hP, -, ⟨c, hc, hfl⟩, t, M, ht, hM0, hM⟩ :=
    ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  have hfl' : ∀ τ, -Real.log ((Pm : Measure (G.Derivation s)) {τ}).toReal ≤
      (c + 1) * DerivationLaw.nodeCount τ := fun τ => by
    have := hfl τ
    have h0 : (0 : ℝ) ≤ DerivationLaw.nodeCount τ := Nat.cast_nonneg _
    linarith
  refine ⟨_, ?_, fun C δ hδ hδ1 N σ hN j => ⟨?_, InformationTheory.entropy_and_size_le
    (c := c + 1) (b := 1) ht hM0 (by positivity) zero_le_one hη.le ?_
    (InformationTheory.ofReal_mul_lintegral_size_le (Pm : Measure (G.Derivation s)) _
      DerivationLaw.nodeCount ht hM)⟩⟩
  · positivity
  · exact (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm
      Ramp.collisionMeasure hcyc hN hδ hη).collisionSize_le_lintegral_size hN hδ j
  · rw [ENNReal.ofReal_one]
    exact (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm
      Ramp.collisionMeasure hcyc hN hδ hη).discreteRelEntropy_le_collisionSize hP hN j
        (by positivity) hfl' hδ hδ1

end Skeleton

end PricedGrammars

end
