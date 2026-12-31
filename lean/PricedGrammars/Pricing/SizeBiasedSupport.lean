/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareSlice
public import PricedGrammars.Pricing.SizeBiasedShares
public import PricedGrammars.Skeleton.Masks

/-!
# The support of the size-biased production law

Let `Q` be a strictly positive law and `C` a cyclic component. The size-biased production law
`Q^sb_C` (`Skeleton.sizeBiasedLaw`) weighs each production of a rule of `C` by the right Perron
vector of the block of `M_Q` on `C` summed over the production's references into `C`. This
module identifies its zeros and reads off the shape of its support.

## Main results

* `Skeleton.sizeBiasedLaw_eq_zero_iff_isExit` — at a strictly positive law, on a cyclic
  component `C`, the size-biased law vanishes at a production of a rule of `C` exactly when the
  production is an exit of `C`.
* `Skeleton.sizeBiasedShares_nonneg` — the size-biased share vector is nonnegative on `C`.
* `Skeleton.not_isProductive_maskSub_supportMask_sizeBiasedShares` — at a strictly positive law,
  no rule of a cyclic component `C` is productive through the productions where the size-biased
  share vector `m^sb_C(Q)` is positive (`Skeleton.IsMaskProductive`): every kept production
  at a rule of `C` references `C` again, so no derivation inside the support finishes.

## Modeling decisions

* **Exits are read on the component of the rule** (`Condensation.IsExit`); on a cyclic
  component `C` that component is `C` itself (`CensusShape.component_eq_of_mem_cycComponents`).
* **The support is the positive part** `Skeleton.supportMask` of the share vector, read as a
  plain family with the masked productivity test `Skeleton.IsMaskProductive`; no masked grammar
  is formed, since the support may keep nothing at a rule outside `C` (it is not a kept set).
  Off `C` the share vector is not a law and its values are arbitrary;
  the non-productivity result holds whatever they are, because a derivation from a rule of `C`
  that uses only kept productions never leaves `C`.

## Scope

* Strict positivity of `Q` is assumed throughout (it gives the Perron vectors of the block).
* Nothing is claimed about the rules outside `C`.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The size-biased law vanishes exactly at the exits**: at a strictly positive law, on a
cyclic component `C`, a production of a rule of `C` has size-biased probability zero exactly
when it references no rule of `C`. -/
theorem sizeBiasedLaw_eq_zero_iff_isExit {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) {R : V} (hR : R ∈ C)
    (p : G.Production R) :
    G.sizeBiasedLaw Q C R p = 0 ↔ Condensation.IsExit G R p := by
  have hv := isRightPerronVectorOn_rightPerronVector hQ hC
  have hden := (mul_pos (componentRadius_meanMatrix_pos hQ hC) (hv.1 R hR)).ne'
  rw [Condensation.isExit_iff_stayMult_eq_zero, Condensation.stayMult,
    CensusShape.component_eq_of_mem_cycComponents hC hR, sizeBiasedLaw, div_eq_zero_iff,
    or_iff_left hden, mul_eq_zero, or_iff_right (hQ R p).ne', Finset.sum_eq_zero_iff_of_nonneg
      (fun S hS => mul_nonneg (Nat.cast_nonneg _) (hv.1 S hS).le), Finset.sum_eq_zero_iff]
  refine forall₂_congr fun S hS => ?_
  rw [mul_eq_zero, or_iff_left (hv.1 S hS).ne', Nat.cast_eq_zero]

/-- The size-biased share vector is nonnegative at a rule of a cyclic component, at a strictly
positive law. -/
theorem sizeBiasedShares_nonneg {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V} (hR : R ∈ C) (p : G.Production R) :
    0 ≤ G.sizeBiasedShares Q C R p :=
  mul_nonneg (Nat.cast_nonneg _) (sizeBiasedLaw_nonneg hQ hC hR p)

/-- **The support of the size-biased share vector is not productive** on its component: at a
strictly positive law, no rule of a cyclic component `C` is productive through the productions
where `m^sb_C(Q)` is positive (the masked productivity test `Skeleton.IsMaskProductive` along
the support, which may keep nothing at a rule outside `C`). -/
theorem not_isProductive_maskSub_supportMask_sizeBiasedShares {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G) {R : V}
    (hR : R ∈ C) : ¬ G.IsMaskProductive (G.supportMask (G.sizeBiasedShares Q C)) R := by
  intro h
  induction h with
  | @step R p hp _ ih =>
    have hpos : 0 < G.sizeBiasedShares Q C R p := (G.mem_supportMask _ p).1 hp
    have hne : G.sizeBiasedLaw Q C R p ≠ 0 := fun h0 => by
      simp [sizeBiasedShares, h0] at hpos
    have hstay := (not_congr (sizeBiasedLaw_eq_zero_iff_isExit hQ hC hR p)).1 hne
    obtain ⟨S, hS, hm⟩ : ∃ S ∈ Condensation.component G R, G.mult R p S ≠ 0 := by
      by_contra hno
      exact hstay fun h' => hno h'
    rw [CensusShape.component_eq_of_mem_cycComponents hC hR] at hS
    exact ih S hm hS

end Skeleton

end PricedGrammars
