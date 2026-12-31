/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Witness.CountableLocalExtinctionCertificateWitness
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.NonnegKernel.FirstReturnRadius
import PricedGrammars.Witness.CountableLightBlockInfiniteMeanWitness
import PricedGrammars.Witness.CountableLightBlockLoopWitness

/-!
# The one-rule loop: four more readings that need every rule to finish

The one-rule loop `o → ⟨o⟩` at its only law
(`CountableSkeleton.LocalExtinctionCertificateWitness.loop`) has one rule, a strictly positive law
and the mean matrix `1`, and never finishes (`q(o) = 0`). Four readings stated where every rule can
finish fail on it, every other hypothesis holding.

* **`IC` as spectral radius one.** One rule, finite means, the unit charge (a floor and a
  ceiling), a rule reaching every rule, `ρ(M_Q) = 1`; yet the rule survives (`SV`) and is not `IC`.
* **The finite certificate of local survival.** Local survival at `o` from `o` holds
  (`q(o, {o}) = 0`), yet no finite set of rules carries a restricted local rate above one.
* **Finishing as the open-block bit.** Irreducible, `ρ_loc ≤ 1`: the law does not finish, yet it
  has no open block and no unfinished mass at `{o}`.
* **Finishing through a finite quotient.** The law is lumpable with one class; the class mean
  matrix is `1`, of spectral radius `1 ≤ 1`, yet the law does not finish.

## Main results

All in `PricedGrammars.CountableSkeleton.LocalExtinctionCertificateWitness`.
* `loop_realRadius_eq_one_not_isInfiniteChargeFinishing`
* `loop_localSurvival_not_exists_finset`
* `loop_not_isFinishing_iff_hasOpenBlock`
* `isLumpable_loop`, `lumpedMeanMatrix_loop`, `loop_lumped_realRadius_eq_one_not_isFinishing`

## Modeling decisions

* The class map of the quotient is `id : Unit → Unit` (one class).
* The certificate of local survival is read in both forms of the library: a restriction of the
  mean matrix to a finite set containing `o`, and a truncation to a finite set.

## Scope

* A witness at one law; each refutation is the conjunction of the hypotheses that hold and the
  conclusion that fails.

## Tags

witness, countable skeleton, loop, charge classes, local survival, certificate, open block,
lumpable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LocalExtinctionCertificateWitness

/-- **The loop's mean matrix has spectral radius `1`.** Here the law is the loop's only law. -/
theorem realRadius_meanMatrix_loop :
    (loop.meanMatrix loopLaw.rows).toMatrix.realRadius = 1 := by
  have h := NonnegKernel.iSup_convergenceNorm_eq_ofReal_realRadius
    (K := loop.meanMatrix loopLaw.rows) fun i j => by
      rw [Subsingleton.elim i (), Subsingleton.elim j (), meanMatrix_loop]; exact ENNReal.one_ne_top
  simp only [NonnegKernel.convergenceNorm_eq_apply_of_subsingleton, meanMatrix_loop_eq_one,
    NonnegKernel.one_apply_self, ciSup_const] at h
  rw [meanMatrix_loop_eq_one]
  exact ENNReal.ofReal_eq_one.1 h.symm

/-- **`IC` as spectral radius one needs every rule to finish**: the loop has one rule, a strictly
positive law, finite means, the unit charge (a floor and a ceiling) and a rule reaching every rule,
with `ρ(M_Q) = 1`; yet its rule survives and is not `IC`. -/
theorem loop_realRadius_eq_one_not_isInfiniteChargeFinishing :
    IsPositiveLaw loopLaw ∧ (∀ R S, loop.meanMatrix loopLaw.rows R S ≠ ⊤) ∧
      loop.HasChargeFloor loop.unitCharge ∧ loop.IsBoundedCharge loop.unitCharge ∧
      (∀ R, loop.Reach () R) ∧ (loop.meanMatrix loopLaw.rows).toMatrix.realRadius = 1 ∧
      loop.IsSurviving loopLaw.rows () ∧
      ¬ loop.IsInfiniteChargeFinishing loop.unitCharge loopLaw.rows () := by
  have hsv : loop.IsSurviving loopLaw.rows () := by
    rw [IsSurviving, extinctionVector_loop]; exact zero_lt_one
  refine ⟨isPositiveLaw_loopLaw, fun R S => ?_, hasChargeFloor_unitCharge, ⟨1, fun _ _ => le_rfl⟩,
    fun R => Subsingleton.elim () R ▸ Relation.ReflTransGen.refl, realRadius_meanMatrix_loop, hsv,
    fun h => hsv.ne h.1⟩
  rw [Subsingleton.elim R (), Subsingleton.elim S (), meanMatrix_loop]
  exact ENNReal.one_ne_top

/-- **The finite certificate of local survival needs every rule to finish**: the loop has a strictly
positive law and local survival at `o` from `o`, yet no finite set `F ∋ o` has `ρ_loc(o) > 1` for
the restriction of the mean matrix to `F`, and no finite truncation of the mean matrix has
convergence norm above one at `o`. -/
theorem loop_localSurvival_not_exists_finset :
    IsPositiveLaw loopLaw ∧ loop.localExtinctionProb loopLaw.rows {()} () < 1 ∧
      (¬ ∃ (F : Finset Unit) (ho : () ∈ F),
        1 < ((loop.meanMatrix loopLaw.rows).restrict (F : Set Unit)).convergenceNorm ⟨(), ho⟩) ∧
      ¬ ∃ F : Finset Unit,
        1 < ((loop.meanMatrix loopLaw.rows).truncation F).convergenceNorm () := by
  refine ⟨isPositiveLaw_loopLaw, by rw [localExtinctionProb_loop]; exact zero_lt_one, ?_, ?_⟩
  · rintro ⟨F, ho, h⟩
    rw [NonnegKernel.convergenceNorm_eq_apply_of_subsingleton, NonnegKernel.restrict_apply,
      meanMatrix_loop] at h
    exact lt_irrefl _ h
  · rintro ⟨F, h⟩
    have hle := le_iSup (fun F : Finset Unit =>
      ((loop.meanMatrix loopLaw.rows).truncation F).convergenceNorm ()) F
    rw [← NonnegKernel.convergenceNorm_eq_iSup_truncation, ← localRate_eq,
      loop_isLightBlock_not_isFinishing.2.2.2.2.1] at hle
    exact absurd (h.trans_le hle) (lt_irrefl _)

/-- **Finishing as the open-block bit needs every rule to finish**: the loop has a strictly
positive law, an irreducible mean matrix and `ρ_loc ≤ 1`, yet "not finishing iff an open block at
`{o}`" and "not finishing iff unfinished mass at `{o}`" both fail. -/
theorem loop_not_isFinishing_iff_hasOpenBlock :
    IsPositiveLaw loopLaw ∧ (loop.meanMatrix loopLaw.rows).IsIrreducible ∧
      loop.localRate loopLaw.rows () ≤ 1 ∧
      ¬ (¬ loop.IsFinishing loopLaw.rows ↔ loop.HasOpenBlock loopLaw.rows {()}) ∧
      ¬ (¬ loop.IsFinishing loopLaw.rows ↔ loop.unfinishedMass loopLaw.rows {()} () ≠ 0) := by
  obtain ⟨hpos, hirr, hloc, hob, hfin, -⟩ := loop_not_hasOpenBlock_not_isFinishing
  exact ⟨hpos, hirr, hloc, fun h => hob (h.1 hfin),
    fun h => h.1 hfin unfinishedMass_loop⟩

/-- **The loop is lumpable with one class.** Here the law is the loop's only law. -/
theorem isLumpable_loop : loop.IsLumpable loopLaw.rows (id : Unit → Unit) := by
  intro R R' _ c
  rw [Subsingleton.elim R R']

/-- **The class mean matrix of the loop is `1`.** Here the law is the loop's only law. -/
theorem lumpedMeanMatrix_loop (a b : Unit) : loop.lumpedMeanMatrix loopLaw.rows id a b = 1 := by
  have h : ∃ R : Unit, id R = a := ⟨a, rfl⟩
  rw [lumpedMeanMatrix, dif_pos h, classCountMean,
    tsum_eq_single () fun p hp => absurd (Subsingleton.elim p ()) hp, loopLaw_rows, one_mul,
    Finsupp.mapDomain_id, Subsingleton.elim b ()]
  simp

/-- **Finishing through the quotient needs every rule to finish**: the loop is lumpable with one
class and a strictly positive law, its class mean matrix has spectral radius `1 ≤ 1`, yet it does
not finish. -/
theorem loop_lumped_realRadius_eq_one_not_isFinishing :
    IsPositiveLaw loopLaw ∧ loop.IsLumpable loopLaw.rows (id : Unit → Unit) ∧
      (loop.lumpedMeanMatrix loopLaw.rows id).toMatrix.realRadius = 1 ∧
      ¬ loop.IsFinishing loopLaw.rows := by
  refine ⟨isPositiveLaw_loopLaw, isLumpable_loop, ?_, loop_isLightBlock_not_isFinishing.2.2.2.2.2.2⟩
  have h := NonnegKernel.iSup_convergenceNorm_eq_ofReal_realRadius
    (K := loop.lumpedMeanMatrix loopLaw.rows id) fun i j => by
      rw [lumpedMeanMatrix_loop]; exact ENNReal.one_ne_top
  simp only [NonnegKernel.convergenceNorm_eq_apply_of_subsingleton, lumpedMeanMatrix_loop,
    ciSup_const] at h
  exact ENNReal.ofReal_eq_one.1 h.symm

end LocalExtinctionCertificateWitness

end CountableSkeleton

end PricedGrammars
