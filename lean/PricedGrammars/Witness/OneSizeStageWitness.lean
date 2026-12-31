/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Sweep.ExactRepeatMeasure
public import PricedGrammars.Witness.OneRuleTwoTerminalsWitness -- shake: keep (name)
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.StructureChange.ReplicatingDerivationCount
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# Witness: where every derivation has one size, a stage draws from the base

On `S → a | b` every derivation has one node, so the size-invariant family of a base holds the base
and nothing else. The stage law is then the base at every strength, and the law of least repeat
measure is least over that family only: at some bases another law on the two derivations repeats
less (`OneSizeStageWitness.reading_evenBase_lt_leastReadingProjection`).

## Main definitions

* `OneSizeStageWitness.evenLaw`, `OneSizeStageWitness.evenBase`: the row `(1/2, 1/2)` and its
  derivation law.

## Main results

* `OneSizeStageWitness.isClosureMember_iff`, `OneSizeStageWitness.truncatedProjection_eq`,
  `OneSizeStageWitness.leastReadingProjection_eq`: the closure of the family of a base is the base,
  and so are the stage law at every strength and the law of least repeat measure.
* `OneSizeStageWitness.reading_evenBase_lt_leastReadingProjection`: at the base `(9/10, 1/10)` and
  the exact repeat measure, at stage lengths of at least two draws the even base reads less at the
  first stage than the family's law of least repeat measure.
* `OneSizeStageWitness.exists_lagrangian_lt_of_history`: at the even base, checkpoints with slack
  and a first stage drawn on one of the two derivations, the stage law keeps equal masses and from
  some strength on another law has a smaller penalised objective.
* `OneSizeStageWitness.sizeTiltRows_unitCharge_eq_evenLaw`: the even law is the flat law at every
  positive parameter.
* `OneSizeStageWitness.isAcyclicBelow`, `OneSizeStageWitness.skewLaw_isPositiveLaw`: no cyclic
  component is reachable, and the law `(9/10, 1/10)` is strictly positive.

## Modeling decisions

* **The exact repeat measure.** The strict comparisons are made for `Ramp.exactMeasure`, the
  expected number of repeated draws; the statements on the family hold for every repeat measure.
* **The first history** is one stage whose draws all fall on the derivation `a`.

## Scope

One skeleton whose derivations share one size. The strict comparisons are read at the first stage
and at the second stage; no rate is given.

## Tags

ramp, repeat measure, size-invariant family, stage law, entropy, witness
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneSizeStageWitness

open Skeleton DerivationLaw Ramp RampBaseUniformWitness OneRuleTwoTerminalsWitness

/-- Every derivation of `S → a | b` has one node. -/
theorem nodeCount_eq_one (τ : twoWordSkeleton.Derivation ()) : nodeCount τ = 1 := by
  obtain ⟨p, rfl⟩ := derivationEquiv.surjective τ
  rfl

/-- There are two derivations. -/
instance finite_derivation : Finite (twoWordSkeleton.Derivation ()) :=
  Finite.of_equiv _ derivationEquiv

/-- A sum over the derivations of `S → a | b` has the two terms of the two one-node derivations. -/
theorem tsum_derivation (f : twoWordSkeleton.Derivation () → ℝ≥0∞) :
    ∑' τ, f τ = f (word true) + f (word false) := by
  rw [← derivationEquiv.tsum_eq, tsum_bool, add_comm]
  rfl

/-- **The closure of the size-invariant family of a base is the base alone**, on `S → a | b` at
every truncation size: all derivations have one size, so a factor of the size is a constant. -/
theorem isClosureMember_iff {ι : Type*} (P : ProbabilityMeasure (twoWordSkeleton.Derivation ()))
    {cls : twoWordSkeleton.Derivation () → ι} (hcls : ∀ τ τ', cls τ = cls τ')
    (Q : Measure (twoWordSkeleton.Derivation ())) :
    ClassInvariantLaw.IsClosureMember (P : Measure (twoWordSkeleton.Derivation ())) cls Q ↔
      Q = P := by
  have hN : ∀ f : ι → ℝ≥0, ClassInvariantLaw.classNormalizer
      (P : Measure (twoWordSkeleton.Derivation ())) cls f = f (cls (word true)) := by
    intro f
    have h1 : ∀ τ, (f (cls τ) : ℝ≥0∞) = f (cls (word true)) := fun τ => by
      rw [hcls τ (word true)]
    rw [ClassInvariantLaw.classNormalizer]
    simp_rw [h1]
    rw [ENNReal.tsum_mul_left]
    have h2 : ∑' τ, (P : Measure (twoWordSkeleton.Derivation ())) {τ} = 1 := by
      have := MeasureTheory.Measure.tsum_indicator_apply_singleton
        (P : Measure (twoWordSkeleton.Derivation ())) Set.univ MeasurableSet.univ
      simpa using this
    rw [h2, mul_one]
  have hL : ∀ f : ι → ℝ≥0, f (cls (word true)) ≠ 0 → ClassInvariantLaw.factorLaw
      (P : Measure (twoWordSkeleton.Derivation ())) cls f = P := by
    intro f hf
    have h1 : (fun τ => (f (cls τ) : ℝ≥0∞)) = fun _ => (f (cls (word true)) : ℝ≥0∞) := by
      funext τ
      rw [hcls τ (word true)]
    rw [ClassInvariantLaw.factorLaw, hN, h1, withDensity_const, smul_smul,
      ENNReal.inv_mul_cancel (by exact_mod_cast hf) ENNReal.coe_ne_top, one_smul]
  constructor
  · rintro ⟨f, h0, _, rfl⟩
    rw [hN] at h0
    exact hL f (by exact_mod_cast h0)
  · rintro rfl
    refine ⟨fun _ => 1, ?_, ?_, (hL _ one_ne_zero).symm⟩
    · rw [hN]; simp
    · rw [hN]; simp

variable {κ : Type*}

/-- **The stage law is the base at every strength** on `S → a | b`: at every truncation size,
history, stage length and repeat measure. -/
theorem truncatedProjection_eq (P : ProbabilityMeasure (twoWordSkeleton.Derivation ())) (J : ℕ∞)
    (R : RepeatMeasure (twoWordSkeleton.Derivation ()))
    (F : Occupancy.DrawFamily (twoWordSkeleton.Derivation ()) κ) (m : ℕ) (lam : ℝ≥0) :
    truncatedProjection P nodeCount J R F m lam = P := by
  by_cases h : ∃ Q : ProbabilityMeasure (twoWordSkeleton.Derivation ()),
      IsMinimizer (P : Measure (twoWordSkeleton.Derivation ()))
        (ClassInvariantLaw.truncatedSize nodeCount J) R F m lam Q
  · rw [truncatedProjection, minimizer, dif_pos h]
    refine Subtype.ext ((isClosureMember_iff P (fun τ τ' => ?_) _).1
      h.choose_spec.1.isClosureMember)
    rw [ClassInvariantLaw.truncatedSize, ClassInvariantLaw.truncatedSize, nodeCount_eq_one,
      nodeCount_eq_one]
  · rw [truncatedProjection, minimizer, dif_neg h]

/-- **The law of least repeat measure in the closure of the family is the base** on `S → a | b`. -/
theorem leastReadingProjection_eq (P : ProbabilityMeasure (twoWordSkeleton.Derivation ()))
    (R : RepeatMeasure (twoWordSkeleton.Derivation ()))
    (F : Occupancy.DrawFamily (twoWordSkeleton.Derivation ()) κ) (m : ℕ) :
    leastReadingProjection P nodeCount R F m = P := by
  by_cases h : ∃ Q : ProbabilityMeasure (twoWordSkeleton.Derivation ()),
      IsLeastReadingProjection (P : Measure (twoWordSkeleton.Derivation ())) nodeCount R F m Q
  · rw [leastReadingProjection, dif_pos h]
    refine Subtype.ext ((isClosureMember_iff P (fun τ τ' => ?_) _).1 h.choose_spec.1)
    rw [nodeCount_eq_one, nodeCount_eq_one]
  · rw [leastReadingProjection, dif_neg h]

/-! ### The even base -/

/-- **The even law** of `S → a | b`: the row `(1/2, 1/2)`. -/
noncomputable def evenLaw : twoWordSkeleton.ProdFun := fun _ _ => 1 / 2

/-- The even law of `S → a | b`, the row `(1/2, 1/2)`, is a proper law. -/
theorem evenLaw_isProperLaw : twoWordSkeleton.IsProperLaw evenLaw := by
  refine ⟨fun _ _ => by norm_num [evenLaw], fun _ => ?_⟩
  change ∑ _p : Bool, (1 / 2 : ℝ) = 1
  rw [Fintype.sum_bool]
  norm_num

/-- **The even base**: the derivation law of the even law, the row `(1/2, 1/2)`, on `S → a | b`. -/
noncomputable def evenBase : ProbabilityMeasure (twoWordSkeleton.Derivation ()) :=
  ⟨twoWordSkeleton.derivationMeasure evenLaw evenLaw_isProperLaw (),
    isProbabilityMeasure_derivationMeasure evenLaw_isProperLaw
      (isSubcriticalLaw_of_nonneg evenLaw_isProperLaw.1) ()⟩

/-- Each derivation of `S → a | b` has mass one half in the even base. -/
theorem evenBase_word (p : Bool) :
    (evenBase : Measure (twoWordSkeleton.Derivation ())) {word p} = ENNReal.ofReal (1 / 2) := by
  refine (RootConditioning.derivationMeasure_singleton _ evenLaw_isProperLaw
    (isSubcriticalLaw_of_nonneg evenLaw_isProperLaw.1) (word p)).trans ?_
  rw [prob_word]
  rfl

/-- For `0 ≤ x ≤ 1` the chance `1 − (1 − x)^n` that some of `n` draws of a derivation of mass `x`
hit it is the same computed in `[0, ∞]` as in the reals. -/
theorem one_sub_one_sub_pow {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    1 - (1 - ENNReal.ofReal x) ^ n = ENNReal.ofReal (1 - (1 - x) ^ n) := by
  rw [ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.2 h1) _), ENNReal.ofReal_pow (sub_nonneg.2 h1),
    ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]

/-- On `S → a | b` no cyclic component is reachable: nothing is referenced. -/
theorem isAcyclicBelow : Condensation.IsAcyclicBelow twoWordSkeleton () :=
  Skeleton.isAcyclicBelow_of_isAcyclic _ ⟨fun _ => 0, fun _ _ _ h => absurd rfl h⟩
    twoWordSkeleton_productive ()

/-- The row `(9/10, 1/10)` of `S → a | b` is strictly positive. -/
theorem skewLaw_isPositiveLaw : twoWordSkeleton.IsPositiveLaw skewLaw := fun _ p => by
  cases p
  · change (0 : ℝ) < 1 / 10
    norm_num
  · change (0 : ℝ) < 9 / 10
    norm_num

/-- **The even law is the flat law** of `S → a | b` at every parameter `x > 0`: every derivation has
one node, so tilting the unit rows by the size gives the two productions equal mass. -/
theorem sizeTiltRows_unitCharge_eq_evenLaw {x : ℝ} (hx : 0 < x) :
    twoWordSkeleton.sizeTiltRows twoWordSkeleton.unitCharge x = evenLaw := by
  have hZ : BranchingGap.sizeTransform twoWordSkeleton twoWordSkeleton.unitCharge x () =
      ENNReal.ofReal (2 * x) := by
    have h : ∀ p : Bool, ENNReal.ofReal x ^ nodeCount (word p) *
        ENNReal.ofReal ((word p).prob twoWordSkeleton.unitCharge) = ENNReal.ofReal x := by
      intro p
      rw [nodeCount_eq_one, prob_word, pow_one]
      change ENNReal.ofReal x * ENNReal.ofReal 1 = _
      rw [ENNReal.ofReal_one, mul_one]
    rw [BranchingGap.sizeTransform, tsum_derivation, h, h, two_mul, ENNReal.ofReal_add hx.le hx.le]
  funext R p
  have hm : ∀ S : Unit, twoWordSkeleton.mult R p S = 0 := fun _ => rfl
  rw [twoWordSkeleton.sizeTiltRows_apply]
  change 1 * x * (∏ S, _ ^ twoWordSkeleton.mult R p S) /
    (BranchingGap.sizeTransform twoWordSkeleton twoWordSkeleton.unitCharge x ()).toReal = 1 / 2
  simp only [hm, pow_zero, Finset.prod_const_one]
  rw [hZ, ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- **The law of least repeat measure is least over the family only.** On `S → a | b`, at the base
`(9/10, 1/10)`, at the first stage and any stage length of at least two draws, the closure of the
family holds the base alone, the base is its law of least repeat measure, and the even base, outside
the family, has a strictly smaller exact repeat measure. -/
theorem reading_evenBase_lt_leastReadingProjection (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure (twoWordSkeleton.Derivation ())) {m : ℕ} (hm : 2 ≤ m) :
    leastReadingProjection skewBase nodeCount exactMeasure (StageClock.earlierStages N law 0) m =
        skewBase ∧
      (exactMeasure (T := twoWordSkeleton.Derivation ())).reading
          (StageClock.earlierStages N law 0)
          (evenBase : Measure (twoWordSkeleton.Derivation ())) m <
        (exactMeasure (T := twoWordSkeleton.Derivation ())).reading
          (StageClock.earlierStages N law 0)
          (leastReadingProjection skewBase nodeCount exactMeasure
            (StageClock.earlierStages N law 0) m :
              Measure (twoWordSkeleton.Derivation ())) m := by
  have hred := leastReadingProjection_eq skewBase exactMeasure (StageClock.earlierStages N law 0) m
  refine ⟨hred, ?_⟩
  rw [hred]
  have hprof : ∀ Q : Measure (twoWordSkeleton.Derivation ()),
      (exactMeasure (T := twoWordSkeleton.Derivation ())).total
          ((StageClock.earlierStages N law 0).extend Q m) =
        m - (1 - (1 - Q {word true}) ^ m + (1 - (1 - Q {word false}) ^ m)).toReal := by
    intro Q
    change profileRepeats _ = _
    rw [Occupancy.DrawFamily.lawProfile_extend]
    have h0 : (StageClock.earlierStages N law 0).lawProfile = 0 := rfl
    rw [h0, profileRepeats, tsum_derivation]
    simp
  rw [RepeatMeasure.reading, RepeatMeasure.reading, RepeatMeasure.runReading,
    RepeatMeasure.runReading, hprof, hprof, Occupancy.DrawFamily.drawCount_extend,
    Occupancy.DrawFamily.drawCount_extend]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  rw [evenBase_word, evenBase_word, skewBase_word, skewBase_word, if_pos rfl,
    if_neg Bool.false_ne_true, one_sub_one_sub_pow (by norm_num) (by norm_num),
    one_sub_one_sub_pow (by norm_num) (by norm_num),
    one_sub_one_sub_pow (by norm_num) (by norm_num)]
  have hle : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ 1 - (1 - x) ^ m := fun x h0 h1 =>
    sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 h1) (by linarith))
  rw [← ENNReal.ofReal_add (hle _ (by norm_num) (by norm_num)) (hle _ (by norm_num) (by norm_num)),
    ← ENNReal.ofReal_add (hle _ (by norm_num) (by norm_num)) (hle _ (by norm_num) (by norm_num)),
    ENNReal.toReal_ofReal (add_nonneg (hle _ (by norm_num) (by norm_num))
      (hle _ (by norm_num) (by norm_num))),
    ENNReal.toReal_ofReal (add_nonneg (hle _ (by norm_num) (by norm_num))
      (hle _ (by norm_num) (by norm_num)))]
  have hconv : (2 : ℝ) * (1 / 2) ^ m < (1 / 10) ^ m + (9 / 10) ^ m := by
    have h1 : ((5 : ℝ) / 9) ^ m ≤ (5 / 9) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have h2 : ((1 : ℝ) / 2) ^ m = (5 / 9) ^ m * (9 / 10) ^ m := by
      rw [← mul_pow]; norm_num
    have h3 : (0 : ℝ) < (9 / 10) ^ m := by positivity
    have h4 : (0 : ℝ) < (1 / 10) ^ m := by positivity
    rw [h2]
    nlinarith
  norm_num at hconv ⊢
  linarith

/-- **A history that is not size-invariant.** At the even base, which gives the two derivations of
one size equal masses, let the first stage have drawn on the derivation `a` only. The second stage
law is the even base at every strength, and from some strength on another law on the two derivations
has a smaller penalised objective. So the objective is least over all laws only where the earlier
stage laws give derivations of one size equal masses. Here, on `S → a | b`, the checkpoints have
slack `σ` and the repeat measure is the exact one. -/
theorem exists_lagrangian_lt_of_history {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (twoWordSkeleton.Derivation ()))
    (hlaw : (law 0 : Measure (twoWordSkeleton.Derivation ())) = Measure.dirac (word true)) :
    (∀ lam : ℝ≥0, truncatedProjection evenBase nodeCount ⊤ exactMeasure
        (StageClock.earlierStages N law 1) (StageClock.stageDrawCount N (N 2) 1) lam = evenBase) ∧
      ∃ lam₀ : ℝ≥0, ∀ lam, lam₀ ≤ lam →
        ∃ Q : ProbabilityMeasure (twoWordSkeleton.Derivation ()),
          lagrangian (evenBase : Measure (twoWordSkeleton.Derivation ())) exactMeasure
              (StageClock.earlierStages N law 1) (StageClock.stageDrawCount N (N 2) 1) lam
              (Q : Measure (twoWordSkeleton.Derivation ())) <
            lagrangian (evenBase : Measure (twoWordSkeleton.Derivation ())) exactMeasure
              (StageClock.earlierStages N law 1) (StageClock.stageDrawCount N (N 2) 1) lam
              (truncatedProjection evenBase nodeCount ⊤ exactMeasure
                (StageClock.earlierStages N law 1) (StageClock.stageDrawCount N (N 2) 1) lam :
                  Measure (twoWordSkeleton.Derivation ())) := by
  refine ⟨fun lam => truncatedProjection_eq _ _ _ _ _ _, ?_⟩
  simp_rw [truncatedProjection_eq]
  set m := StageClock.stageDrawCount N (N 2) 1 with hmdef
  have hm : 0 < m := hN.stageDrawCount_pos 1
  set n := StageClock.stageDrawCount N (N 2) 0 with hndef
  have hn : 0 < n := by
    refine (hN.stageDrawCount_pos 0).trans_le (Finset.card_le_card ?_)
    refine Finset.filter_subset_filter _ (Finset.range_mono ?_)
    exact hN.monotone (by norm_num)
  have hne : word true ≠ word false := fun h =>
    Bool.false_ne_true (derivationEquiv.injective h).symm
  let D : ProbabilityMeasure (twoWordSkeleton.Derivation ()) :=
    ⟨Measure.dirac (word false), inferInstance⟩
  have hDt : (D : Measure (twoWordSkeleton.Derivation ())) {word true} = 0 := by
    change Measure.dirac (word false) {word true} = 0
    rw [Measure.dirac_apply]
    simp [hne.symm]
  have hDf : (D : Measure (twoWordSkeleton.Derivation ())) {word false} = 1 := by
    change Measure.dirac (word false) {word false} = 1
    simp
  have hLt : (law 0 : Measure (twoWordSkeleton.Derivation ())) {word true} = 1 := by
    rw [hlaw]; simp
  have hLf : (law 0 : Measure (twoWordSkeleton.Derivation ())) {word false} = 0 := by
    rw [hlaw, Measure.dirac_apply]
    simp [hne]
  have hprof : ∀ Q : Measure (twoWordSkeleton.Derivation ()),
      (exactMeasure (T := twoWordSkeleton.Derivation ())).total
          ((StageClock.earlierStages N law 1).extend Q m) =
        (m + n : ℝ) - (1 + (1 - (1 - Q {word false}) ^ m)).toReal := by
    intro Q
    change profileRepeats _ = _
    rw [Occupancy.DrawFamily.lawProfile_extend]
    have h0 : (StageClock.earlierStages N law 1).lawProfile =
        {((law 0 : Measure (twoWordSkeleton.Derivation ())), n)} := rfl
    rw [h0, profileRepeats, tsum_derivation]
    simp [hLt, hLf, hn.ne']
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hTD : (exactMeasure (T := twoWordSkeleton.Derivation ())).total
      ((StageClock.earlierStages N law 1).extend
        (D : Measure (twoWordSkeleton.Derivation ())) m) = m + n - 2 := by
    rw [hprof, hDf]
    simp [hm.ne']
    norm_num
  have hTE : (exactMeasure (T := twoWordSkeleton.Derivation ())).total
      ((StageClock.earlierStages N law 1).extend
        (evenBase : Measure (twoWordSkeleton.Derivation ())) m) =
        (m + n - 2) + (1 / 2) ^ m := by
    have h1 : (0 : ℝ) ≤ 1 - (1 - 1 / 2) ^ m :=
      sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
    rw [hprof, evenBase_word, one_sub_one_sub_pow (by norm_num) (by norm_num),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h1,
      ENNReal.toReal_ofReal (add_nonneg zero_le_one h1)]
    norm_num
    ring
  set A : ℝ≥0∞ := ENNReal.ofReal (m + n - 2) / m with hA
  set d : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ m) / m with hd
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have hd0 : d ≠ 0 := by
    rw [hd]
    exact (ENNReal.div_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (ENNReal.natCast_ne_top m)).ne'
  have hdt : d ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hm0
  have hAt : A ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hm0
  have hPD : (exactMeasure (T := twoWordSkeleton.Derivation ())).perDraw
      (StageClock.earlierStages N law 1) (D : Measure (twoWordSkeleton.Derivation ())) m = A := by
    rw [RepeatMeasure.perDraw, hTD]
  have hPE : (exactMeasure (T := twoWordSkeleton.Derivation ())).perDraw
      (StageClock.earlierStages N law 1)
        (evenBase : Measure (twoWordSkeleton.Derivation ())) m = A + d := by
    rw [RepeatMeasure.perDraw, hTE, ENNReal.ofReal_add (by linarith) (by positivity),
      ENNReal.add_div]
  set r := InformationTheory.discreteRelEntropy (D : Measure (twoWordSkeleton.Derivation ()))
    (evenBase : Measure (twoWordSkeleton.Derivation ())) with hr
  have hrt : r ≠ ⊤ := by
    refine InformationTheory.discreteRelEntropy_ne_top_of_finite _ (fun τ => ?_) _
    obtain ⟨p, rfl⟩ := derivationEquiv.surjective τ
    change (evenBase : Measure (twoWordSkeleton.Derivation ())) {word p} ≠ 0
    rw [evenBase_word]
    exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  refine ⟨(r / d).toNNReal + 1, fun lam hlam => ⟨D, ?_⟩⟩
  rw [lagrangian_eq, lagrangian_eq, hPD, hPE, InformationTheory.discreteRelEntropy_self, zero_add,
    mul_add, add_comm]
  refine ENNReal.add_lt_add_left (ENNReal.mul_ne_top ENNReal.coe_ne_top hAt) ?_
  refine (ENNReal.div_lt_iff (Or.inl hd0) (Or.inl hdt)).1 ?_
  rw [← ENNReal.coe_toNNReal (ENNReal.div_ne_top hrt hd0)]
  exact ENNReal.coe_lt_coe.2 ((lt_add_one _).trans_le hlam)

end OneSizeStageWitness

end PricedGrammars
