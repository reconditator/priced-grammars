/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.ComponentFinishing
import PricedGrammars.Countable.ChargeTiltClassRates
import PricedGrammars.Countable.ConditionedLawChart
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.PhaseCertificates
import PricedGrammars.Countable.SecantWalkPreconditionAgreement

/-!
# The classes of the charge-tilted reading at a rule, from the mean matrix of what it reaches

The classes `FC`, `IC`, `SV` of a rule `s` (`CountableSkeleton.IsFiniteChargeFinishing`,
`CountableSkeleton.IsInfiniteChargeFinishing`, `CountableSkeleton.IsSurviving`) depend only on the
rules `s` reaches. Those rules are closed under references, so a law read on them alone has the
same finishing probabilities and the same expected sizes, and there `s` reaches every rule. Hence,
where `s` reaches finitely many rules, all productive, at a strictly positive law with finite means
among them and charges with a floor and a ceiling, the class of `s` is read off the spectral
radius `ρ_s` of the mean matrix restricted to the rules `s` reaches: `FC` below one, `IC` at one,
`SV` above one.

## Main results

* `PricedGrammars.CountableSkeleton.chargeTiltClass_iff_realRadius_reachSet` — the three classes at
  `s` against `ρ_s < 1`, `ρ_s = 1`, `ρ_s > 1`, under the hypotheses above; the skeleton may have
  infinitely many rules, and a rule infinitely many productions.
* `PricedGrammars.CountableSkeleton.expectedSize_restrictTo_of_closed` — for any law, on a set of
  rules closed under references the expected sizes of the law read on the set are the law's.
* `PricedGrammars.CountableSkeleton.reach_componentSkeleton_reachSet` — a rule reaches, within the
  system of the rules it reaches, each of them.

## Modeling decisions

* The rules `s` reaches are `CountableSkeleton.reachSet`, `s` among them; the mean matrix on them is
  `NonnegKernel.restrict` of the mean matrix, and `ρ_s` is `Matrix.realRadius` of its real matrix,
  a faithful reading because the entries are assumed finite.
* The law read on a set of rules is `CountableSkeleton.ProperLaw.restrictTo`, a law of
  `CountableSkeleton.componentSkeleton`; at a set closed under references no reference is cut.
* Productive and finite means are asked of the reached rules only; strict positivity, the floor and
  the ceiling are asked of the whole law and charge.

## Scope

* A rule that reaches infinitely many rules, and an infinite mean at reached rules, are not
  treated here.
* The spectral radius of the whole mean matrix can give another class at a rule reaching only part
  of a finite skeleton: `PricedGrammars.ChargeTiltClassReachWitness.whole_realRadius_not_class`.

## Tags

charge tilt, finishing, critical, spectral radius, reach, expected size
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Reaching is read on the reach**: a rule `s` reaches, within the system of the rules it
reaches, each of them. -/
theorem reach_componentSkeleton_reachSet (s : V) (R : G.reachSet s) :
    (G.componentSkeleton (G.reachSet s)).Reach ⟨s, G.self_mem_reachSet s⟩ R := by
  obtain ⟨R, hR⟩ := R
  induction hR with
  | refl => exact Relation.ReflTransGen.refl
  | tail hT hTR ih =>
    obtain ⟨p, hp⟩ := hTR
    exact ih.tail ⟨p, by rwa [componentSkeleton_mult_apply]⟩

/-- **On a set closed under references the expected sizes of a law read on the set are the law's.**
-/
theorem expectedSize_restrictTo_of_closed (Q : G.ProperLaw) {A : Set V}
    (hA : ∀ R ∈ A, ∀ S, G.Refs R S → S ∈ A) (R : A) :
    (G.componentSkeleton A).expectedSize (Q.restrictTo A).rows R = G.expectedSize Q.rows R.1 := by
  have hC : ∀ a b, a ∈ A → b ∉ A → G.meanMatrix Q.rows a b = 0 := fun a b ha hb => by
    rw [meanMatrix_apply, ENNReal.tsum_eq_zero]
    intro p
    have hm : G.mult a p b = 0 := by
      by_contra hm
      exact hb (hA a ha b ⟨p, hm⟩)
    rw [hm, Nat.cast_zero, mul_zero]
  rw [expectedSize_apply, expectedSize_apply]
  refine tsum_congr fun n => ?_
  rw [show (G.componentSkeleton A).meanMatrix (Q.restrictTo A).rows =
      (G.meanMatrix Q.rows).restrict A from meanMatrix_componentSkeleton Q.rows A,
    NonnegKernel.pow_smul_apply_eq_restrict_of_noExit hC]
  rfl

/-- **The three classes at a rule are the spectral radius of what it reaches against one.** Let the
rule `s` reach finitely many rules, each of them productive, with `M_Q(R, S)` finite at all rules
`R` and `S` that `s` reaches; the skeleton may have any number of rules. For a strictly positive law
and charges with a floor and a ceiling, with `ρ_s` the spectral radius of the mean matrix on the
rules `s` reaches, `s` is `FC` iff `ρ_s < 1`, `IC` iff `ρ_s = 1` and `SV` iff `ρ_s > 1`. -/
theorem chargeTiltClass_iff_realRadius_reachSet {s : V} [Fintype (G.reachSet s)]
    [DecidableEq (G.reachSet s)] (hG : ∀ R, G.Reach s R → G.IsProductive R) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q)
    (hfin : ∀ R S, G.Reach s R → G.Reach s S → G.meanMatrix Q.rows R S ≠ ⊤)
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ) :
    (G.IsFiniteChargeFinishing γ Q.rows s ↔
        ((G.meanMatrix Q.rows).restrict (G.reachSet s)).toMatrix.realRadius < 1) ∧
      (G.IsInfiniteChargeFinishing γ Q.rows s ↔
        ((G.meanMatrix Q.rows).restrict (G.reachSet s)).toMatrix.realRadius = 1) ∧
      (G.IsSurviving Q.rows s ↔
        1 < ((G.meanMatrix Q.rows).restrict (G.reachSet s)).toMatrix.realRadius) := by
  have hq := extinctionVector_restrictTo_of_closed Q (reachSet_closed (G := G) s)
    ⟨s, G.self_mem_reachSet s⟩
  have hsz := expectedSize_restrictTo_of_closed Q (reachSet_closed (G := G) s)
    ⟨s, G.self_mem_reachSet s⟩
  have hM : (G.componentSkeleton (G.reachSet s)).meanMatrix (Q.restrictTo (G.reachSet s)).rows =
      (G.meanMatrix Q.rows).restrict (G.reachSet s) :=
    meanMatrix_componentSkeleton Q.rows (G.reachSet s)
  have hGA : (G.componentSkeleton (G.reachSet s)).Productive := fun R =>
    isProductive_of_extinctionVector_ne_zero (Q := (Q.restrictTo (G.reachSet s)).rows) (by
      rw [extinctionVector_restrictTo_of_closed Q (reachSet_closed (G := G) s)]
      exact (extinctionVector_pos (fun R p => (hpos R p).ne') (hG R.1 R.2)).ne')
  have hposA := ProperLaw.isPositiveLaw_restrictTo hpos (G.reachSet s)
  have hfinA : ∀ R S, (G.componentSkeleton (G.reachSet s)).meanMatrix
      (Q.restrictTo (G.reachSet s)).rows R S ≠ ⊤ := fun R S => by
    rw [hM, NonnegKernel.restrict_apply]
    exact hfin R.1 S.1 R.2 S.2
  have hreach := reach_componentSkeleton_reachSet (G := G) s
  have hIC := isInfiniteChargeFinishing_iff_realRadius_eq_one hGA hposA hfinA
    (hasChargeFloor_unitCharge (G := G.componentSkeleton (G.reachSet s)))
    isBoundedCharge_unitCharge hreach
  have hS := expectedSize_ne_top_iff_realRadius_lt_one hposA hfinA hreach
  rw [isInfiniteChargeFinishing_iff_expectedSize_eq_top _ hasChargeFloor_unitCharge
    isBoundedCharge_unitCharge, hq, hsz, hM] at hIC
  rw [hsz, hM] at hS
  have hI := (isInfiniteChargeFinishing_iff_expectedSize_eq_top Q hfl hb s).trans hIC
  have hF : G.IsFiniteChargeFinishing γ Q.rows s ↔
      ((G.meanMatrix Q.rows).restrict (G.reachSet s)).toMatrix.realRadius < 1 := by
    rw [isFiniteChargeFinishing_iff_expectedSize_ne_top Q hfl hb, hS]
    exact and_iff_right_of_imp fun h => extinctionVector_eq_one_of_expectedSize_ne_top Q (hS.2 h)
  refine ⟨hF, hI, ?_⟩
  have hlt : G.IsSurviving Q.rows s ↔
      ¬ (G.IsFiniteChargeFinishing γ Q.rows s ∨ G.IsInfiniteChargeFinishing γ Q.rows s) := by
    unfold IsSurviving IsFiniteChargeFinishing IsInfiniteChargeFinishing
    rw [← and_or_left, and_iff_left (ne_or_eq _ _)]
    exact lt_iff_le_and_ne.trans (and_iff_right (extinctionVector_le_one Q s))
  rw [hlt, hF, hI, ← le_iff_lt_or_eq, not_le]

end CountableSkeleton

end PricedGrammars

end
