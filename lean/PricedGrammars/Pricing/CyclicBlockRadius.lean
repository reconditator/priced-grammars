/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.Pricing.ComponentSystems
import PricedGrammars.Pricing.PoleOrder

/-!
# Cyclic block radii: which component attains the radius, and criticality by linear feasibility

Let `Q` be a law on a skeleton and `M_Q` its mean matrix. The radius `ρ(M_Q)` is the largest block
radius `ρ(M_Q|_C)` over the components `C` of the condensation. This module says which component
attains it, and decides each cyclic block's position against `1`, at a strictly positive law, by two
linear systems read on the coordinates of `C`:

* the subinvariant system `{y ≥ 𝟙 on C, Σ_{S∈C} M_Q(R,S)·y(S) ≤ y(R) on C}`, feasible exactly
  when `ρ(M_Q|_C) ≤ 1`;
* the gap system `{y ≥ 0 on C, y(R) − Σ_{S∈C} M_Q(R,S)·y(S) ≥ 1 on C}`, feasible exactly when
  `ρ(M_Q|_C) < 1`.

So a cyclic component is critical (`ρ(M_Q|_C) = 1`) exactly when the first system is feasible and
the second is not, and `ρ(M_Q) ≤ 1` (resp. `< 1`) exactly when every cyclic component's first
(resp. second) system is feasible.

## Main results

* `Matrix.componentRadius_lt_of_sum_comp_lt` — the strict Collatz–Wielandt bound on a block: for
  a nonnegative matrix, a nonempty `C` and `u > 0` on `C` with
  `Σ_{S∈C} M(R,S)·u(S) < θ·u(R)` at every `R ∈ C`, `ρ(M|_C) < θ`.
* `Skeleton.exists_componentRadius_eq_realRadius` — at a nonnegative law on a nonempty rule
  type, some rule's component attains `ρ(M_Q)`.
* `Skeleton.exists_mem_cycComponents_componentRadius_eq_realRadius` — at a strictly positive
  law, when a cyclic component exists, a cyclic component attains `ρ(M_Q)`.
* `Skeleton.realRadius_meanMatrix_eq_zero_of_cycComponents_eq_empty` — at a nonnegative law,
  with no cyclic component, `ρ(M_Q) = 0`.
* `Skeleton.componentRadius_le_one_iff_exists_subinvariant`,
  `Skeleton.componentRadius_lt_one_iff_exists_gap`,
  `Skeleton.componentRadius_eq_one_iff_subinvariant_not_gap` — the per-block criteria, at a
  strictly positive law and a cyclic component.
* `Skeleton.realRadius_meanMatrix_le_one_iff_forall_subinvariant`,
  `Skeleton.realRadius_meanMatrix_lt_one_iff_forall_gap` — the whole radius against `1`, one
  linear system per cyclic component, at a strictly positive law.

## Modeling decisions

* A vector on `C` is a vector `y : V → ℝ` read on the coordinates of `C`; its values off `C` are
  not constrained and the block sums `Σ_{S∈C}` never read them.
* The block radius is `Matrix.componentRadius`, the real spectral radius of the principal block
  `Matrix.blockOn` on `C`; the whole radius is `Matrix.realRadius`.
* The law `Q` is arbitrary rows on the productions (neither properness nor productivity is
  read). Strict positivity of `Q` enters only where a right Perron vector of the block is needed
  (the feasibility direction of the per-block criteria) and to make the attaining component
  cyclic; the converse directions and the zero radius need only `Q ≥ 0`.

## Scope

* The per-block criteria are stated at cyclic components and strictly positive laws, where the
  block carries a strictly positive right Perron vector; at an acyclic component the block is
  zero and the systems are not discussed.
* The two linear systems are feasibility statements; no algorithm solving them is given here.
* Nothing is said about finishing probabilities or derivation laws.

## Tags

spectral radius, condensation, cyclic component, Collatz–Wielandt, Perron vector, linear
feasibility, criticality
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The strict Collatz–Wielandt bound on a block.** For a nonnegative matrix `M`, a nonempty
set `C` and a vector `u` strictly positive on `C` with `Σ_{S∈C} M(R,S)·u(S) < θ·u(R)` at every
`R ∈ C`, the block radius `ρ(M|_C)` is strictly below `θ`: the largest ratio of the two sides is
a weak bound strictly below `θ`. -/
theorem componentRadius_lt_of_sum_comp_lt {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {C : Finset V} (hC : C.Nonempty) {u : V → ℝ} {θ : ℝ} (hu : ∀ T ∈ C, 0 < u T)
    (h : ∀ R ∈ C, ∑ S ∈ C, M R S * u S < θ * u R) : M.componentRadius C < θ := by
  set r : V → ℝ := fun R => (∑ S ∈ C, M R S * u S) / u R with hr
  have hlt : C.sup' hC r < θ := (Finset.sup'_lt_iff hC).2 fun R hR => by
    simp only [hr]
    rw [div_lt_iff₀ (hu R hR)]
    exact h R hR
  have hnn : 0 ≤ C.sup' hC r := by
    obtain ⟨R, hR⟩ := hC
    refine le_trans ?_ (Finset.le_sup' r hR)
    exact div_nonneg (Finset.sum_nonneg fun S hS => mul_nonneg (hM R S) (hu S hS).le)
      (hu R hR).le
  refine lt_of_le_of_lt (componentRadius_le_of_sum_comp_le hM hC hu hnn fun R hR => ?_) hlt
  rw [← div_le_iff₀ (hu R hR)]
  exact Finset.le_sup' r hR

end Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Some component attains the radius.** At a nonnegative law on a nonempty rule type, the
component of some rule has block radius equal to `ρ(M_Q)`. -/
theorem exists_componentRadius_eq_realRadius [Nonempty V] {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) :
    ∃ R, (G.meanMatrix Q).componentRadius (Condensation.component G R) =
      (G.meanMatrix Q).realRadius := by
  rw [G.realRadius_meanMatrix_eq_iSup_componentRadius hQ]
  exact exists_eq_ciSup_of_finite

/-- **A cyclic component attains the radius.** At a strictly positive law on a skeleton with a
cyclic component, some cyclic component has block radius equal to `ρ(M_Q)`. -/
theorem exists_mem_cycComponents_componentRadius_eq_realRadius {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (hne : (Condensation.cycComponents G).Nonempty) :
    ∃ C ∈ Condensation.cycComponents G,
      (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q).realRadius := by
  have hQ0 : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  obtain ⟨C, hC⟩ := hne
  have hpos : 0 < (G.meanMatrix Q).realRadius :=
    (componentRadius_meanMatrix_pos hQ hC).trans_le
      (componentRadius_le_realRadius (G.meanMatrix_nonneg hQ0) C)
  obtain ⟨T, -⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC
  have : Nonempty V := ⟨T⟩
  obtain ⟨R, hR⟩ := exists_componentRadius_eq_realRadius hQ0
  exact ⟨_, mem_cycComponents_of_radiusBracket_eq_one hQ0 hpos
    ((radiusBracket_eq_one_iff Q _).2 hR), hR⟩

/-- **No cyclic component, radius zero.** At a nonnegative law on a skeleton whose condensation
has no cyclic component, `ρ(M_Q) = 0`. -/
theorem realRadius_meanMatrix_eq_zero_of_cycComponents_eq_empty {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) (h : Condensation.cycComponents G = ∅) :
    (G.meanMatrix Q).realRadius = 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact realRadius_eq_zero_of_isEmpty _
  obtain ⟨R, hR⟩ := exists_componentRadius_eq_realRadius hQ
  by_contra hne
  have hpos := lt_of_le_of_ne (realRadius_nonneg _) (Ne.symm hne)
  have hmem := mem_cycComponents_of_radiusBracket_eq_one hQ hpos
    ((radiusBracket_eq_one_iff Q _).2 hR)
  simp [h] at hmem

/-- **A cyclic block of radius at most one, by a subinvariant vector.** At a strictly positive
law and a cyclic component `C`: `ρ(M_Q|_C) ≤ 1` exactly when some `y ≥ 𝟙` on `C` has
`Σ_{S∈C} M_Q(R,S)·y(S) ≤ y(R)` at every `R ∈ C`. -/
theorem componentRadius_le_one_iff_exists_subinvariant {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    (G.meanMatrix Q).componentRadius C ≤ 1 ↔
      ∃ y : V → ℝ, (∀ R ∈ C, 1 ≤ y R) ∧ ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * y S ≤ y R := by
  have hM := G.meanMatrix_nonneg fun R p => (hQ R p).le
  have hne : C.Nonempty :=
    Finset.coe_nonempty.1 (PoweredComponent.nonempty_of_mem_cycComponents hC)
  constructor
  · intro h
    obtain ⟨v, hv, hMv⟩ := exists_isRightPerronVectorOn hQ hC
    have hm : 0 < C.inf' hne v := (Finset.lt_inf'_iff hne).2 hv
    refine ⟨fun R => v R / C.inf' hne v, fun R hR => (one_le_div hm).2 (Finset.inf'_le v hR),
      fun R hR => ?_⟩
    calc ∑ S ∈ C, G.meanMatrix Q R S * (v S / C.inf' hne v)
        = (∑ S ∈ C, G.meanMatrix Q R S * v S) / C.inf' hne v := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun S _ => (mul_div_assoc _ _ _).symm
      _ = (G.meanMatrix Q).componentRadius C * (v R / C.inf' hne v) := by
          rw [hMv R hR, mul_div_assoc]
      _ ≤ v R / C.inf' hne v := mul_le_of_le_one_left (div_nonneg (hv R hR).le hm.le) h
  · rintro ⟨y, hy, hMy⟩
    exact componentRadius_le_of_sum_comp_le hM hne (fun T hT => one_pos.trans_le (hy T hT))
      zero_le_one fun R hR => by rw [one_mul]; exact hMy R hR

/-- **A cyclic block of radius below one, by the gap system.** At a strictly positive law and a
cyclic component `C`: `ρ(M_Q|_C) < 1` exactly when some `y ≥ 0` on `C` has
`y(R) − Σ_{S∈C} M_Q(R,S)·y(S) ≥ 1` at every `R ∈ C`. -/
theorem componentRadius_lt_one_iff_exists_gap {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    (G.meanMatrix Q).componentRadius C < 1 ↔
      ∃ y : V → ℝ, (∀ R ∈ C, 0 ≤ y R) ∧
        ∀ R ∈ C, 1 ≤ y R - ∑ S ∈ C, G.meanMatrix Q R S * y S := by
  have hM := G.meanMatrix_nonneg fun R p => (hQ R p).le
  have hne : C.Nonempty :=
    Finset.coe_nonempty.1 (PoweredComponent.nonempty_of_mem_cycComponents hC)
  constructor
  · intro h
    obtain ⟨v, hv, hMv⟩ := exists_isRightPerronVectorOn hQ hC
    have hm : 0 < C.inf' hne v := (Finset.lt_inf'_iff hne).2 hv
    have hg : 0 < 1 - (G.meanMatrix Q).componentRadius C := sub_pos.2 h
    have hd : 0 < (1 - (G.meanMatrix Q).componentRadius C) * C.inf' hne v := mul_pos hg hm
    refine ⟨fun R => v R / ((1 - (G.meanMatrix Q).componentRadius C) * C.inf' hne v),
      fun R hR => div_nonneg (hv R hR).le hd.le, fun R hR => ?_⟩
    have hsum : ∑ S ∈ C, G.meanMatrix Q R S *
          (v S / ((1 - (G.meanMatrix Q).componentRadius C) * C.inf' hne v)) =
        (G.meanMatrix Q).componentRadius C *
          (v R / ((1 - (G.meanMatrix Q).componentRadius C) * C.inf' hne v)) := by
      rw [← mul_div_assoc, ← hMv R hR, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => (mul_div_assoc _ _ _).symm
    simp only
    rw [hsum]
    have hle : 1 ≤ v R / C.inf' hne v := (one_le_div hm).2 (Finset.inf'_le v hR)
    calc (1 : ℝ) ≤ v R / C.inf' hne v := hle
      _ = v R / ((1 - (G.meanMatrix Q).componentRadius C) * C.inf' hne v) -
          (G.meanMatrix Q).componentRadius C *
            (v R / ((1 - (G.meanMatrix Q).componentRadius C) * C.inf' hne v)) := by
          field_simp
  · rintro ⟨y, hy0, hy⟩
    have hsum0 : ∀ R ∈ C, 0 ≤ ∑ S ∈ C, G.meanMatrix Q R S * y S := fun R _ =>
      Finset.sum_nonneg fun S hS => mul_nonneg (hM R S) (hy0 S hS)
    have hypos : ∀ R ∈ C, 0 < y R := fun R hR => by linarith [hy R hR, hsum0 R hR]
    exact Matrix.componentRadius_lt_of_sum_comp_lt hM hne hypos fun R hR => by
      linarith [hy R hR]

/-- **A critical cyclic block.** At a strictly positive law and a cyclic component `C`:
`ρ(M_Q|_C) = 1` exactly when the subinvariant system is feasible and the gap system is not. -/
theorem componentRadius_eq_one_iff_subinvariant_not_gap {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    (G.meanMatrix Q).componentRadius C = 1 ↔
      (∃ y : V → ℝ, (∀ R ∈ C, 1 ≤ y R) ∧
          ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * y S ≤ y R) ∧
        ¬ ∃ y : V → ℝ, (∀ R ∈ C, 0 ≤ y R) ∧
          ∀ R ∈ C, 1 ≤ y R - ∑ S ∈ C, G.meanMatrix Q R S * y S := by
  rw [← componentRadius_le_one_iff_exists_subinvariant hQ hC,
    ← componentRadius_lt_one_iff_exists_gap hQ hC, not_lt]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

/-- **The radius against one, by subinvariant vectors.** At a strictly positive law,
`ρ(M_Q) ≤ 1` exactly when every cyclic component carries a feasible subinvariant system. -/
theorem realRadius_meanMatrix_le_one_iff_forall_subinvariant {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) :
    (G.meanMatrix Q).realRadius ≤ 1 ↔
      ∀ C ∈ Condensation.cycComponents G, ∃ y : V → ℝ, (∀ R ∈ C, 1 ≤ y R) ∧
        ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * y S ≤ y R := by
  have hQ0 : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  constructor
  · intro h C hC
    exact (componentRadius_le_one_iff_exists_subinvariant hQ hC).1
      ((componentRadius_le_realRadius (G.meanMatrix_nonneg hQ0) C).trans h)
  · intro h
    rcases (Condensation.cycComponents G).eq_empty_or_nonempty with he | hne
    · rw [realRadius_meanMatrix_eq_zero_of_cycComponents_eq_empty hQ0 he]
      exact zero_le_one
    · obtain ⟨C, hC, hEq⟩ := exists_mem_cycComponents_componentRadius_eq_realRadius hQ hne
      rw [← hEq]
      exact (componentRadius_le_one_iff_exists_subinvariant hQ hC).2 (h C hC)

/-- **The radius below one, by gap systems.** At a strictly positive law, `ρ(M_Q) < 1` exactly
when every cyclic component carries a feasible gap system. -/
theorem realRadius_meanMatrix_lt_one_iff_forall_gap {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) :
    (G.meanMatrix Q).realRadius < 1 ↔
      ∀ C ∈ Condensation.cycComponents G, ∃ y : V → ℝ, (∀ R ∈ C, 0 ≤ y R) ∧
        ∀ R ∈ C, 1 ≤ y R - ∑ S ∈ C, G.meanMatrix Q R S * y S := by
  have hQ0 : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  constructor
  · intro h C hC
    exact (componentRadius_lt_one_iff_exists_gap hQ hC).1
      ((componentRadius_le_realRadius (G.meanMatrix_nonneg hQ0) C).trans_lt h)
  · intro h
    rcases (Condensation.cycComponents G).eq_empty_or_nonempty with he | hne
    · rw [realRadius_meanMatrix_eq_zero_of_cycComponents_eq_empty hQ0 he]
      exact zero_lt_one
    · obtain ⟨C, hC, hEq⟩ := exists_mem_cycComponents_componentRadius_eq_realRadius hQ hne
      rw [← hEq]
      exact (componentRadius_lt_one_iff_exists_gap hQ hC).2 (h C hC)

end Skeleton

end PricedGrammars
