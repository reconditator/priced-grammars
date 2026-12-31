/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.CriticalClassWallDecidable

/-!
# The wall of a law code at a cyclic component, and rational size-biased shares

A law code sits on the wall (`LawCode.IsOnWall`: its law finishes and sits on the wall at some set
of rules) exactly when its law finishes and some cyclic component of its skeleton has a block of the
mean matrix of spectral radius one. At a strictly positive law with rational values, every entry, at
a rule of a cyclic component whose block has radius one, of the share vector of the size-biased
production law at that component is a rational number.

## Main results

* `LawCode.isOnWall_iff_exists_cycComponent` — on a law code, `IsOnWall` holds exactly when the
  law finishes and some cyclic component `C` of the code's skeleton (formed under the row check
  `LawCode.NoEmptyRow`) has `ρ(M_Q|_C) = 1`.
* `Skeleton.exists_rat_sizeBiasedShares` — at a strictly positive law with rational values,
  proper or not, on a cyclic component `C` with `ρ(M_Q|_C) = 1`, every entry
  `m^sb_C(Q)(R, p)` at a rule `R ∈ C` is the image of a rational.

## Modeling decisions

* A "cyclic component" is a member of `Condensation.cycComponents`; its block radius is
  `Matrix.componentRadius` of the mean matrix.
* "Finishes" is `LawCode.IsFinishingLaw`, which carries the row check (`LawCode.NoEmptyRow`, under
  which the code's skeleton is formed) and that its law is proper and strictly
  positive; the productivity and the radius bound needed to place the law on the wall at a cyclic
  component are read from it. The skeleton is read as `∃ h : LawCode.NoEmptyRow c, …`.
* "Rational" is `∃ q : ℚ, x = q` in `ℝ`.

## Scope

* The rational lemma is stated on rules of `C` only; nothing is stated here off `C`.
* No computable map from a code to the rational values is given here.

## Tags

wall, law code, cyclic component, size-biased production law, rational
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **At a critical component of a rational law the size-biased shares are rational.** At a
strictly positive law with rational values, on a cyclic component `C` whose block of the mean
matrix has radius one, every entry of the share vector of the size-biased production law at a
rule of `C` is rational. -/
theorem exists_rat_sizeBiasedShares {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hQrat : ∀ R p, ∃ q : ℚ, Q R p = q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hrad : (G.meanMatrix Q).componentRadius C = 1) :
    ∀ R ∈ C, ∀ p : G.Production R, ∃ q : ℚ, G.sizeBiasedShares Q C R p = q := by
  obtain ⟨u, -, -, hu⟩ := exists_rat_sizeBiasedShares_eq hQ hQrat hC hrad
  intro R hR p
  obtain ⟨q, hq⟩ := hQrat R p
  refine ⟨G.n R * q * (∑ S ∈ C, (G.mult R p S : ℚ) * u S) / u R, ?_⟩
  rw [hu R hR p, hq]
  push_cast
  rfl

end Skeleton

namespace LawCode

/-- **A code's law sits on the wall exactly when it finishes and some cyclic component has
block radius one.** -/
theorem isOnWall_iff_exists_cycComponent (c : LawCode) :
    c.IsOnWall ↔ c.IsFinishingLaw ∧ ∃ h : NoEmptyRow c,
      ∃ C ∈ Condensation.cycComponents (c.skeleton h),
        ((c.skeleton h).meanMatrix (c.law h)).componentRadius C = 1 := by
  refine and_congr_right fun hf ↦ exists_congr fun h ↦
    ⟨fun ⟨C, hC⟩ ↦ ⟨C, hC.1.1, hC.1.2⟩, fun ⟨C, hC, hrad⟩ ↦ ?_⟩
  obtain ⟨_, hQ, hQpos, he⟩ := hf
  obtain ⟨hG, hρ⟩ :=
    (Skeleton.forall_extinctionVector_eq_one_iff_productive hQ hQpos).1 he
  exact ⟨C, Skeleton.sitsOnWallAt_of_mem_cycComponents hG hQ hQpos hρ hC hrad⟩

end LawCode

end PricedGrammars
