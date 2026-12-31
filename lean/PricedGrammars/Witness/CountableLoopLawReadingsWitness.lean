/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ExtinctionCriterion
public import PricedGrammars.Countable.BranchingProcess
public import PricedGrammars.Countable.ComponentSystem
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Witness.CountableLocalExtinctionCertificateWitness
import PricedGrammars.Witness.CountableLightBlockLoopWitness

/-!
# The one-rule loop against the finishing statements of productive skeletons

The loop `o → ⟨o⟩` (`CountableSkeleton.LocalExtinctionCertificateWitness.loop`) at its only law
`loopLaw` (the production `⟨o⟩` with probability one) is strictly positive, irreducible, on one
rule with one production of one reference, and every quantity read off its means is that of the
identity kernel: the mean matrix is `1`, the local rate is `1`, the vector `y = 1` is excessive, the
first entrance kernel at `{o}` is `1`, the row mass at `{o}` is `1`, the unfinished mass at `{o}` is
`0` and there is no open block at `{o}`. Yet nothing finishes: `q ≡ 0`, and `o` is visited at every
depth (`q(o, {o}) = 0`). The skeleton is not productive.

Each refutation below denies, on the loop, one statement proved on productive skeletons that reads
finishing or local extinction off the means, while every other hypothesis of that statement holds.

## Main results

* `loop_localRate_eq_one` — the local rate is `1` at every rule.
* `loop_certificate_localExtinctionProb_ne_one` — an excessive finite positive vector on the
  component without local extinction.
* `loop_not_extinctionVector_eq_one_iff_firstReturnMass` — "finishes at `o` iff the unfinished
  mass at `{o}` is `0` and the first return mass is at most one" fails.
* `loop_not_isFinishing_iff_rowMass_and_convergenceNorm` — "finishes iff row mass one and the first
  entrance kernel of convergence norm at most one" fails at `{o}`.
* `loop_not_extinctionVector_eq_one_iff_smul_le` — the excessive-vector criterion fails.
* `loop_not_isFinishing_iff_localRate_le_one`, `loop_not_isFinishing_iff_spectralRadius_le_one` —
  finishing is not read off the local rates or the spectral radius.
* `loop_localRate_not_lt_one` — a finite linear component need not have local rate below one.
* `loop_not_hasLocalSurvival_iff`, `loop_not_one_lt_localRate_iff`,
  `loop_not_localExtinctionProb_eq_one_iff` — local survival is not read off the local rate.
* `loop_not_localExtinctionProb_eq_one_iff_smul_le` — the local extinction certificate is not
  complete.
* `loop_not_extinctionVector_eq_one_iff_not_hasOpenBlock` — at local rate one the open-block bit
  does not decide finishing.
* `loop_isCoreRuleSet_unfinishedMass_eq_zero` — at a core rule set the unfinished mass vanishes
  while the law does not finish.
* `loop_not_rowMass_eq_one_iff_killedRegion` — at the empty core set the row mass is `0` while the
  killed region's local rates are at most one.
* `loop_isFinalSet_killedRegion` — at the empty core set the killed system has the final set `{o}`.
* `loop_componentSkeleton_localRate_le_one` — in the well-founded class, every component's
  skeleton has local rate at most one while the law does not finish.

## Modeling decisions

* The loop and its law are those of the module
  `PricedGrammars.Witness.CountableLocalExtinctionCertificateWitness`; its mean matrix, unfinished
  mass, first return mass, open-block bit and extinction vector are those of
  `CountableLightBlockLoopWitness`.
* A refutation states the failing equivalence or conclusion as a negation, beside the hypotheses
  that hold; the statement it bounds is named in its docstring as mathematics.

## Scope

A witness: one skeleton at one law. It bounds the statements named; it says nothing about a
productive skeleton.

## Tags

witness, countable skeleton, loop, productive, finishing, local rate, local extinction, open block
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LoopLawReadingsWitness

open LocalExtinctionCertificateWitness

/-! ### The loop's law facts -/

/-- **The loop's local rate is `1`.** Here the law is the loop's only law. -/
theorem loop_localRate_eq_one (R : Unit) : loop.localRate loopLaw.rows R = 1 := by
  rw [localRate, meanMatrix_loop_eq_one, NonnegKernel.convergenceNorm_one]

/-- The loop's mean matrix is irreducible. Here the law is the loop's only law. -/
theorem loop_isIrreducible : (loop.meanMatrix loopLaw.rows).IsIrreducible :=
  loop_unfinishedMass_eq_zero_extinctionVector_ne_one.2.1

/-- The loop's extinction vector is not `1` at its rule. Here the law is the loop's only law. -/
theorem loop_extinctionVector_ne_one : loop.extinctionVector loopLaw.rows () ≠ 1 := by
  rw [extinctionVector_loop]
  exact zero_ne_one

/-- The constant vector `1` is excessive on the loop's component. Here the law is the loop's only
law. -/
theorem loop_isExcessive_one :
    ((loop.meanMatrix loopLaw.rows).restrict (loop.component ())).IsExcessive fun _ => 1 :=
  restrict_smul_one_le_loop

/-! ### Local extinction and finishing at one rule -/

/-- **A certificate of local extinction needs a productive skeleton**: on the loop the law is
strictly positive, `y = 1` is finite, positive and excessive on the component of `o`, yet the local
extinction probability at `{o}` from `o` is `0`
(`CountableSkeleton.LocalExtinctionCertificateWitness.localExtinctionProb_loop`). -/
theorem loop_certificate_localExtinctionProb_ne_one :
    ¬ loop.Productive ∧ IsPositiveLaw loopLaw ∧
      ((loop.meanMatrix loopLaw.rows).restrict (loop.component ())).IsExcessive (fun _ => 1) ∧
      loop.Reach () () ∧ loop.localExtinctionProb loopLaw.rows {()} () ≠ 1 := by
  refine ⟨not_productive_loop, isPositiveLaw_loopLaw, loop_isExcessive_one,
    Relation.ReflTransGen.refl, ?_⟩
  rw [localExtinctionProb_loop]
  exact zero_ne_one

/-- **Finishing at one rule is not read off the unfinished mass and the first return mass**: on the
loop the unfinished mass at `{o}` is `0` and the first return mass is `1`, yet `q(o) ≠ 1`. Here the
law is the loop's only law. -/
theorem loop_not_extinctionVector_eq_one_iff_firstReturnMass :
    ¬ (loop.extinctionVector loopLaw.rows () = 1 ↔
      loop.unfinishedMass loopLaw.rows {()} () = 0 ∧ loop.firstReturnMass loopLaw.rows () ≤ 1) :=
  fun h => loop_extinctionVector_ne_one (h.2 ⟨unfinishedMass_loop, firstReturnMass_loop.le⟩)

/-- The first entrance kernel of the loop at `{o}` has convergence norm at most one. Here the law is
the loop's only law. -/
theorem loop_convergenceNorm_firstEntranceKernel_le_one (R : ({()} : Set Unit)) :
    ((loop.meanMatrix loopLaw.rows).firstEntranceKernel {()}).convergenceNorm R ≤ 1 := by
  have hF : (loop.meanMatrix loopLaw.rows).firstEntranceKernel {()} = 1 := by
    funext i j
    rw [NonnegKernel.firstEntranceKernel_apply, taboo_loop, NonnegKernel.one_apply,
      if_pos (Subsingleton.elim _ _), tsum_eq_single 0 fun n hn => by
        rw [zero_pow hn, zero_mul]; rfl]
    rw [pow_zero, one_mul, meanMatrix_loop]
  rw [hF, NonnegKernel.convergenceNorm_one]

/-- **Finishing is not read off the row mass and the first entrance kernel at a core rule set**: on
the loop at `{o}`, a finite nonempty set, the row mass is `1` and the first entrance kernel has
convergence norm at most one, yet the law does not finish; so neither the statement at one set nor
the statement at every set holds. Here the law is the loop's only law.

Kept, though the proof does not read it: that the rule lies in `{o}`, the only rule there is. The
witness lists what the clause it refutes assumes, in the words of that clause. -/
theorem loop_not_isFinishing_iff_rowMass_and_convergenceNorm :
    (∀ R ∈ ({()} : Set Unit), loop.rowMass loopLaw.rows {()} R = 1) ∧
      (∀ R : ({()} : Set Unit),
        ((loop.meanMatrix loopLaw.rows).firstEntranceKernel {()}).convergenceNorm R ≤ 1) ∧
      ¬ loop.IsFinishing loopLaw.rows := by
  refine ⟨fun R _ => congrFun rowMass_loop R, loop_convergenceNorm_firstEntranceKernel_le_one,
    fun h => loop_extinctionVector_ne_one (congrFun h ())⟩

/-- **The excessive-vector criterion of finishing needs a productive skeleton**: on the loop, with
`M_Q` irreducible (`loop_isIrreducible`), the unfinished mass at `{o}` is `0` and `y = 1` is finite,
positive and excessive for `M_Q`, yet `q(o) ≠ 1`. Here the law is the loop's only law. -/
theorem loop_not_extinctionVector_eq_one_iff_smul_le :
    ¬ (loop.extinctionVector loopLaw.rows () = 1 ↔ loop.unfinishedMass loopLaw.rows {()} () = 0 ∧
      ∃ y : Unit → ℝ≥0∞, (∀ S, 0 < y S) ∧ (∀ S, y S ≠ ⊤) ∧ loop.meanMatrix loopLaw.rows • y ≤ y) :=
  fun h => loop_extinctionVector_ne_one (h.2 ⟨unfinishedMass_loop, fun _ => 1, fun _ => one_pos,
    fun _ => ENNReal.one_ne_top, (meanMatrix_loop_pow_smul_one 1).le.trans_eq' (by rw [pow_one])⟩)

/-! ### Finishing and the means -/

/-- **Finishing is not read off the local rates**: on the loop, one rule, every local rate is `1`
and the law does not finish. Here the law is the loop's only law. -/
theorem loop_not_isFinishing_iff_localRate_le_one :
    ¬ (loop.IsFinishing loopLaw.rows ↔ ∀ R, loop.localRate loopLaw.rows R ≤ 1) :=
  fun h => loop_extinctionVector_ne_one
    (congrFun (h.2 fun R => (loop_localRate_eq_one R).le) ())

/-- **Finishing is not read off the spectral radius**: the loop's mean matrix is the real matrix
`1`, finite, of spectral radius `1`, and the law does not finish. Here the law is the loop's only
law. -/
theorem loop_not_isFinishing_iff_spectralRadius_le_one :
    (∀ R S, (0 : ℝ) ≤ (1 : Matrix Unit Unit ℝ) R S) ∧
      (∀ R S, loop.meanMatrix loopLaw.rows R S ≠ ⊤ ∧
        loop.meanMatrix loopLaw.rows R S = ENNReal.ofReal ((1 : Matrix Unit Unit ℝ) R S)) ∧
      ¬ (loop.IsFinishing loopLaw.rows ↔
        (∀ R S, loop.meanMatrix loopLaw.rows R S = ⊤ → S ∉ loop.component R) ∧
          spectralRadius ℂ ((1 : Matrix Unit Unit ℝ).map Complex.ofReal) ≤ 1) := by
  have hM : ∀ R S, loop.meanMatrix loopLaw.rows R S = 1 := fun R S => by
    rw [Subsingleton.elim R (), Subsingleton.elim S ()]; exact meanMatrix_loop
  refine ⟨fun R S => by simp, fun R S => ⟨by
    simp [hM], by simp [hM, Subsingleton.elim R S]⟩, fun h => ?_⟩
  refine loop_extinctionVector_ne_one (congrFun (h.2 ⟨fun R S hRS => by simp [hM] at hRS, ?_⟩) ())
  rw [Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one,
    spectrum.spectralRadius_one]

/-- **A finite linear component need not have local rate below one**: the loop's component `{o}` is
finite, its one production has one reference into it, and the local rate is `1`. Here the law is the
loop's only law.

Kept, though the proof does not read it: that the rule lies in the component of `o`, the only rule
there is. The witness lists what the clause it refutes assumes, in the words of that clause. -/
theorem loop_localRate_not_lt_one :
    (loop.component ()).Finite ∧
      (∀ R ∈ loop.component (), ∀ p : loop.Production R,
        ∑' S : loop.component (), ((loop.mult R p S : ℕ) : ℝ≥0∞) ≤ 1) ∧
      ¬ loop.localRate loopLaw.rows () < 1 := by
  refine ⟨Set.toFinite _, fun R _ p => ?_, by rw [loop_localRate_eq_one]; exact lt_irrefl 1⟩
  rw [tsum_eq_single ⟨(), self_mem_component ()⟩ fun S hS =>
    absurd (Subtype.ext (Subsingleton.elim _ _)) hS]
  simp

/-! ### Local survival -/

/-- **Local survival is not read off the local rate**: on the loop the local rate is `1` while `o`
is visited at every depth: local survival holds, so "local survival iff `ρ_loc > 1`" fails. Here the
law is the loop's only law. -/
theorem loop_not_hasLocalSurvival_iff :
    ¬ (loop.HasLocalSurvival loopLaw.rows () ↔ 1 < loop.localRate loopLaw.rows ()) := by
  rw [loop_localRate_eq_one]
  exact fun h => lt_irrefl 1 (h.1 ⟨(), by rw [localExtinctionProb_loop]; exact zero_lt_one⟩)

/-- **"`ρ_loc > 1` iff local extinction fails from every start" needs a productive skeleton**: on
the loop the local rate at `o` is `1` while local extinction at `o` fails from its one rule. Here
the law is the loop's only law. -/
theorem loop_not_one_lt_localRate_iff :
    ¬ (1 < loop.localRate loopLaw.rows () ↔
      ∀ R, loop.localExtinctionProb loopLaw.rows {()} R < 1) := by
  rw [loop_localRate_eq_one]
  exact fun h => lt_irrefl 1 (h.2 fun R => by
    rw [Subsingleton.elim R (), localExtinctionProb_loop]; exact zero_lt_one)

/-- **"Local extinction at `o` iff `ρ_loc ≤ 1`" needs a productive skeleton**: on the loop
`ρ_loc = 1` while local extinction at `o` fails. Here the law is the loop's only law. -/
theorem loop_not_localExtinctionProb_eq_one_iff :
    ¬ (loop.localExtinctionProb loopLaw.rows {()} () = 1 ↔ loop.localRate loopLaw.rows () ≤ 1) :=
  fun h => by
    have := h.2 (loop_localRate_eq_one ()).le
    rw [localExtinctionProb_loop] at this
    exact zero_ne_one this

/-- **The certificate of local extinction is not complete off a productive skeleton**: on the loop
`y = 1` is a finite positive vector with `M_Q|_{C(o)} y ≤ y`, yet `q(o, {o}) ≠ 1`. Here the law is
the loop's only law. -/
theorem loop_not_localExtinctionProb_eq_one_iff_smul_le :
    ¬ (loop.localExtinctionProb loopLaw.rows {()} () = 1 ↔
      ∃ y : loop.component () → ℝ≥0∞, (∀ S, 0 < y S) ∧ (∀ S, y S ≠ ⊤) ∧
        (loop.meanMatrix loopLaw.rows).restrict (loop.component ()) • y ≤ y) := fun h => by
  have := h.2 ⟨fun _ => 1, fun _ => one_pos, fun _ => ENNReal.one_ne_top, loop_isExcessive_one⟩
  rw [localExtinctionProb_loop] at this
  exact zero_ne_one this

/-! ### The open-block bit and the core rule sets -/

/-- **At local rate one the open-block bit does not decide finishing**: on the loop `ρ_loc ≤ 1`,
there is no open block at `{o}`, and `q(o) ≠ 1`. Here the law is the loop's only law. -/
theorem loop_not_extinctionVector_eq_one_iff_not_hasOpenBlock :
    loop.localRate loopLaw.rows () ≤ 1 ∧
      ¬ (loop.extinctionVector loopLaw.rows () = 1 ↔ ¬ loop.HasOpenBlock loopLaw.rows {()}) :=
  ⟨(loop_localRate_eq_one ()).le, fun h => loop_extinctionVector_ne_one (h.2 not_hasOpenBlock_loop)⟩

/-- **A law that does not finish need not leave unfinished mass at a core rule set**: on the loop
(irreducible by `loop_isIrreducible`), with `ρ_loc ≤ 1` and not finishing, `{o}` is a core rule set
at which the unfinished mass is `0`. Here the law is the loop's only law.

Kept, though the proof does not read it: that the rule lies in `{o}`, the only rule there is. The
witness denies the conclusion of the clause it refutes, and writes that conclusion out whole. -/
theorem loop_isCoreRuleSet_unfinishedMass_eq_zero :
    loop.localRate loopLaw.rows () ≤ 1 ∧ ¬ loop.IsFinishing loopLaw.rows ∧
      IsCoreRuleSet ({()} : Set Unit) ∧
      ¬ ∃ R ∈ ({()} : Set Unit), loop.unfinishedMass loopLaw.rows {()} R ≠ 0 := by
  refine ⟨(loop_localRate_eq_one ()).le, fun h => loop_extinctionVector_ne_one (congrFun h ()),
    ⟨Set.toFinite _, Set.singleton_nonempty _⟩, ?_⟩
  rintro ⟨R, -, hR⟩
  exact hR (by rw [Subsingleton.elim R ()]; exact unfinishedMass_loop)

/-- The killed region of the loop at the empty set has no productive rule. -/
theorem loop_killedRegion_empty_not_isProductive (R : Unit) :
    ¬ (loop.killedRegion ∅).IsProductive R := fun hR => by
  induction hR with
  | step p _ ih => exact ih () (by simp)

/-- **At finite size the means need a productive skeleton to decide whether the cut derivation
finishes**: on the loop at the empty core set, the killed region is the loop, its local rates are
`1 ≤ 1`, and the row mass is `0`; so "row mass one iff the killed region's local rates are at most
one" fails. Here the law is the loop's only law. -/
theorem loop_not_rowMass_eq_one_iff_killedRegion :
    (∀ R, (loop.killedRegion ∅).localRate loopLaw.rows R ≤ 1) ∧
      loop.rowMass loopLaw.rows ∅ () = 0 ∧
      ¬ (loop.rowMass loopLaw.rows ∅ = 1 ↔
        ∀ R, (loop.killedRegion ∅).localRate loopLaw.rows R ≤ 1) := by
  have h1 : ∀ R, (loop.killedRegion ∅).localRate loopLaw.rows R ≤ 1 := fun R => by
    have hM : (loop.killedRegion ∅).meanMatrix loopLaw.rows = 1 := by
      funext i j
      rw [meanMatrix_apply, NonnegKernel.one_apply, if_pos (Subsingleton.elim _ _),
        tsum_eq_single () fun p hp => absurd (Subsingleton.elim p ()) hp, loopLaw_rows]
      simp
    rw [localRate, hM, NonnegKernel.convergenceNorm_one]
  have h0 : loop.rowMass loopLaw.rows ∅ () = 0 := by
    have : IsEmpty (loop.Block ∅ ()) := not_nonempty_iff.1 fun h =>
      loop_killedRegion_empty_not_isProductive () ((nonempty_derivation_iff _ ()).1 h)
    simp [rowMass]
  refine ⟨h1, h0, fun h => ?_⟩
  have := congrFun (h.2 h1) ()
  rw [h0] at this
  exact zero_ne_one this

/-- **The killed system can have a final component off a productive skeleton**: on the loop at the
empty core set, the offspring law of the killed region at `o` is one child `o` almost surely, so
`{o}` is a final set. Here the law is the loop's only law. -/
theorem loop_isFinalSet_killedRegion :
    MultitypeGaltonWatson.IsFinalSet (loopLaw.toKilledRegion ∅).offspringMeasure {()} := by
  refine ⟨Finset.singleton_nonempty _, fun R _ => ?_⟩
  have hμ : (loopLaw.toKilledRegion ∅).offspringMeasure R =
      MeasureTheory.Measure.dirac ⇑((loop.killedRegion ∅).mult R ()) := by
    rw [ProperLaw.offspringMeasure]
    change (PMF.map _ (PMF.pure ())).toMeasure = _
    rw [PMF.pure_map, PMF.toMeasure_pure]
  rw [hμ, MeasureTheory.ae_dirac_iff (Set.to_countable _).measurableSet]
  simp

/-- **The finishing of a component is not read component by component off a productive skeleton**:
the loop is in the well-founded class, its one component's skeleton has local rate at most one, and
the law does not finish. Here the law is the loop's only law. -/
theorem loop_componentSkeleton_localRate_le_one :
    loop.IsClassWF ∧
      (∀ (C : loop.Component) (R : C.rules),
        (loop.componentSkeleton C.rules).localRate (fun R p => loopLaw.rows R p) R ≤ 1) ∧
      ¬ loop.IsFinishing loopLaw.rows := by
  refine ⟨isClassWF_of_finite loop, fun C R => ?_,
    fun h => loop_extinctionVector_ne_one (congrFun h ())⟩
  refine NonnegKernel.convergenceNorm_le_one fun n => ?_
  have hM : (loop.componentSkeleton C.rules).meanMatrix (fun R p => loopLaw.rows R p) = 1 := by
    funext i j
    rw [meanMatrix_apply, NonnegKernel.one_apply, if_pos (Subtype.ext (Subsingleton.elim _ _)),
      tsum_eq_single () fun p hp => absurd (Subsingleton.elim p ()) hp, loopLaw_rows]
    simp
  rw [hM, one_pow, NonnegKernel.one_apply, if_pos rfl]

end LoopLawReadingsWitness

end CountableSkeleton

end PricedGrammars
