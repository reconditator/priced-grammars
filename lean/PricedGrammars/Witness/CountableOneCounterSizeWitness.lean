/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableOneCounterFinishingWitness
import PricedGrammars.Countable.Finishing

/-!
# Witnesses for the expected-size criterion of linear one-counter laws

The two laws of `PricedGrammars.OneCounterPattern.OneCounterFinishingWitness` that show
productivity and strict
positivity cannot be dropped from the finishing criterion show the same for the expected-size
criterion `OneCounterPattern.hasFiniteExpectedSize_oneCounter_iff_of_linear`: both patterns are
linear, both laws are law-homogeneous with an irreducible mean matrix, the interior
`R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` at `(3/10, 7/10)` has no terminal production and drift `−2/5 < 0`,
and yet the expected size is infinite at some rule.

* **Productivity cannot be dropped.** `R_0 → ⟨R_1⟩`: a strictly positive law on a skeleton that is
  not productive.
* **Strict positivity cannot be dropped.** The killed-walk pattern `R_0 → ⟨R_1⟩ | a` at the boundary
  row `(1, 0)`: a productive skeleton, a law that is not strictly positive.

## Main results

* `OneCounterPattern.OneCounterSizeWitness.productive_needed_size_witness`
* `OneCounterPattern.OneCounterSizeWitness.positive_needed_size_witness`

## Modeling decisions

* The grammars and laws are those of
  `PricedGrammars.OneCounterPattern.OneCounterFinishingWitness`; nothing is
  built a second time. A law whose finishing probability vanishes somewhere has infinite expected
  size there (`CountableSkeleton.extinctionVector_eq_one_of_expectedSize_ne_top`).

## Scope

* Witnesses only. No witness is given for the irreducibility hypothesis of the criterion.

## Tags

one-counter pattern, linear, expected size, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

namespace OneCounterSizeWitness

open CountableSkeleton OneCounterFinishingWitness OneCounterWalkWitness

/-- With one rule per level, a degenerate interior has no terminal production. -/
theorem not_exists_mult_eq_zero_of_degenerate {O : OneCounterPattern Unit}
    (hdeg : O.IsDegenerateInterior) : ¬ ∃ p : O.InteriorProduction (), O.interiorMult () p = 0 :=
  fun ⟨p, hp⟩ => by
    have := hdeg () p
    rw [hp] at this
    simp at this

/-- **Productivity cannot be dropped from the expected-size criterion**: on `R_0 → ⟨R_1⟩`,
`R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` at `(3/10, 7/10)` the pattern is linear, the law is strictly
positive and law-homogeneous with an irreducible mean matrix, the interior has no terminal
production and drift `−2/5`; the skeleton is not productive and the expected size is not finite. -/
theorem productive_needed_size_witness :
    ¬ (oneCounter upPattern).Productive ∧ (oneCounter upPattern).RefsBoundedBy 1 ∧
      IsPositiveLaw upLaw ∧ upPattern.IsLawHomogeneous upLaw ∧
      ((oneCounter upPattern).meanMatrix upLaw.rows).IsIrreducible ∧
      (¬ ∃ p : upPattern.InteriorProduction (), upPattern.interiorMult () p = 0) ∧
      upPattern.interiorDrift upLaw.rows () = -2 / 5 ∧
      ¬ (oneCounter upPattern).HasFiniteExpectedSize upLaw.rows := by
  obtain ⟨hG, hpos, hQ, hirr, hdeg, -, hdr, hq⟩ := productive_needed_witness
  refine ⟨hG, refsBoundedBy_one_pm fun _ _ => by simp, hpos, hQ, hirr,
    not_exists_mult_eq_zero_of_degenerate hdeg, hdr, fun hfin => ?_⟩
  have := extinctionVector_eq_one_of_expectedSize_ne_top upLaw (hfin ((0 : ℕ), ()))
  rw [hq] at this
  exact zero_ne_one this

/-- **Strict positivity cannot be dropped from the expected-size criterion**: on the killed-walk
pattern `R_0 → ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩`, the law `(1, 0)` at `R_0` and
`(3/10, 7/10)` in the interior: a productive linear skeleton, a law-homogeneous law with an
irreducible mean matrix, no interior terminal production and drift `−2/5`; the law is not strictly
positive and the expected size is not finite. -/
theorem positive_needed_size_witness :
    (oneCounter killedWalkPattern).Productive ∧ (oneCounter killedWalkPattern).RefsBoundedBy 1 ∧
      ¬ IsPositiveLaw (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one) ∧
      killedWalkPattern.IsLawHomogeneous (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one) ∧
      ((oneCounter killedWalkPattern).meanMatrix
        (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one).rows).IsIrreducible ∧
      (¬ ∃ p : killedWalkPattern.InteriorProduction (), killedWalkPattern.interiorMult () p = 0) ∧
      killedWalkPattern.interiorDrift (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one).rows () =
        -2 / 5 ∧
      ¬ (oneCounter killedWalkPattern).HasFiniteExpectedSize
        (walkLaw (PMF.pure 0) (3 / 10) three_tenths_le_one).rows := by
  obtain ⟨hG, hpos, hQ, hirr, hdeg, -, hdr, hq⟩ := positive_needed_witness
  refine ⟨hG, refsBoundedBy_one_killedWalkPattern, hpos, hQ, hirr,
    not_exists_mult_eq_zero_of_degenerate hdeg, hdr, fun hfin => ?_⟩
  have := extinctionVector_eq_one_of_expectedSize_ne_top _ (hfin ((0 : ℕ), ()))
  rw [hq] at this
  exact zero_ne_one this

end OneCounterSizeWitness

end OneCounterPattern

end PricedGrammars

end
