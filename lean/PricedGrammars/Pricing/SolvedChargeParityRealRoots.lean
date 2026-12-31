/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.FieldTheory.Separable
public import PricedGrammars.ChargedOperator.ChargedSolve
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Pricing.SolvedChargeAlgebraic

/-!
# Parity of the number of real roots, and the solved charge

The number of real roots of a separable rational polynomial has the parity of its degree, so a real
algebraic number whose minimal polynomial over `ℚ` has even degree has a second real conjugate. On a
productive skeleton, at a positive rational charge and positive rational shares, the solved charge
at every rule is algebraic (`PricedGrammars.Skeleton.isAlgebraic_chargedLfp_of_rat`).

## Main results

* `Polynomial.card_rootSet_real_modEq_natDegree` — a separable `f : ℚ[X]` has as many real roots
  as its degree, modulo `2`.
* `exists_ne_real_root_minpoly_of_even_natDegree` — if `α : ℝ` is algebraic over `ℚ` and
  `minpoly ℚ α` has even degree, then `minpoly ℚ α` has a real root other than `α`.
* `PricedGrammars.Skeleton.exists_ne_real_root_minpoly_chargedLfp_of_rat` — at a positive rational
  charge and positive rational unnormalised shares on a productive skeleton, if the minimal
  polynomial of the solved charge at a rule has even degree, it has a second real root.

## Modeling decisions

* "Real roots" are `f.rootSet ℝ`, `Fintype.card`; a root other than `α` is a real `z ≠ α`
  with `aeval z (minpoly ℚ α) = 0`.
* Data are rational as `∀ R p, ∃ q : ℚ, γ R p = q`, as in the library's algebraicity theorem.

## Scope

* Only parity is proved here; that an odd degree leaves a second real conjugate is not treated
  here.

## Tags

parity, real roots, conjugates, solved charge
-/

@[expose] public section

open Polynomial

namespace Polynomial

/-- **Parity of real roots.** A separable rational polynomial has as many real roots as its degree,
modulo `2`: the non-real complex roots are exchanged in pairs by complex conjugation. -/
theorem card_rootSet_real_modEq_natDegree {f : ℚ[X]} (hf : f.Separable) :
    Fintype.card (f.rootSet ℝ) ≡ f.natDegree [MOD 2] := by
  classical
  have hf0 : f ≠ 0 := hf.ne_zero
  have hC : Fintype.card (f.rootSet ℂ) = f.natDegree :=
    card_rootSet_eq_natDegree hf (IsAlgClosed.splits _)
  set T : Finset ℂ := (f.rootSet ℂ).toFinset with hT
  have hTc : T.card = f.natDegree := by
    rw [← hC, hT, Set.toFinset_card]
  have hmem : ∀ z : ℂ, z ∈ T ↔ aeval z f = 0 := fun z ↦ by
    rw [hT, Set.mem_toFinset, mem_rootSet_of_ne hf0]
  have hfin : (f.rootSet ℝ).toFinset.card = Fintype.card (f.rootSet ℝ) := by
    rw [Set.toFinset_card]
  have hR : (T.filter fun z ↦ z.im = 0) = (f.rootSet ℝ).toFinset.image (fun r : ℝ ↦ (r : ℂ)) := by
    ext z
    simp only [Finset.mem_filter, hmem, Finset.mem_image, Set.mem_toFinset,
      mem_rootSet_of_ne hf0]
    constructor
    · rintro ⟨hz, him⟩
      refine ⟨z.re, ?_, Complex.ext (by simp) (by simp [him])⟩
      have hz' : aeval (z.re : ℂ) f = 0 := by
        have : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
        rwa [this]
      rw [show (z.re : ℂ) = algebraMap ℝ ℂ z.re from rfl, aeval_algebraMap_apply,
        map_eq_zero_iff _ (algebraMap ℝ ℂ).injective] at hz'
      exact hz'
    · rintro ⟨r, hr, rfl⟩
      refine ⟨?_, by simp⟩
      rw [show (r : ℂ) = algebraMap ℝ ℂ r from rfl, aeval_algebraMap_apply, hr, map_zero]
  have hRc : (T.filter fun z ↦ z.im = 0).card = Fintype.card (f.rootSet ℝ) := by
    rw [hR, Finset.card_image_of_injective _ Complex.ofReal_injective, hfin]
  have hN : (T.filter fun z ↦ ¬ z.im = 0).card % 2 = 0 := by
    have h := Finset.sum_involution (s := T.filter fun z ↦ ¬ z.im = 0)
      (f := fun _ ↦ (1 : ZMod 2)) (fun z _ ↦ starRingEnd ℂ z)
      (fun z _ ↦ by decide)
      (fun z hz hne ↦ by
        simp only [Finset.mem_filter] at hz
        intro h
        exact hz.2 (Complex.conj_eq_iff_im.1 h))
      (fun z hz ↦ by
        simp only [Finset.mem_filter, hmem] at hz ⊢
        refine ⟨?_, by simpa using hz.2⟩
        have h1 := aeval_algHom_apply (Complex.conjAe.restrictScalars ℚ) z f
        simpa [hz.1] using h1)
      (fun z _ ↦ by simp)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun z : ℂ ↦ z.im = 0)
  unfold Nat.ModEq
  omega

/-- **A real algebraic number of even degree has a second real conjugate**: if `α : ℝ` is algebraic
over `ℚ` and `minpoly ℚ α` has even degree, some real `z ≠ α` is a root of `minpoly ℚ α`. -/
theorem exists_ne_real_root_minpoly_of_even_natDegree {α : ℝ} (hα : IsAlgebraic ℚ α)
    (hd : Even (minpoly ℚ α).natDegree) :
    ∃ z : ℝ, z ≠ α ∧ aeval z (minpoly ℚ α) = 0 := by
  classical
  have hint : IsIntegral ℚ α := hα.isIntegral
  have hsep : (minpoly ℚ α).Separable := (minpoly.irreducible hint).separable
  have hmod := Polynomial.card_rootSet_real_modEq_natDegree hsep
  have hev : Fintype.card ((minpoly ℚ α).rootSet ℝ) % 2 = 0 := by
    have := hd.two_dvd
    unfold Nat.ModEq at hmod
    omega
  by_contra hno
  have hall : ∀ a : (minpoly ℚ α).rootSet ℝ, a.1 = α := fun a ↦ by
    by_contra hne
    exact hno ⟨a.1, hne, (mem_rootSet_of_ne (minpoly.ne_zero hint)).1 a.2⟩
  have hmem : α ∈ (minpoly ℚ α).rootSet ℝ :=
    (mem_rootSet_of_ne (minpoly.ne_zero hint)).2 (minpoly.aeval ℚ α)
  have hone : Fintype.card ((minpoly ℚ α).rootSet ℝ) ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro a b
    exact Subtype.ext ((hall a).trans (hall b).symm)
  have hpos : 0 < Fintype.card ((minpoly ℚ α).rootSet ℝ) := Fintype.card_pos_iff.2 ⟨⟨α, hmem⟩⟩
  omega

end Polynomial

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **At rational data an even-degree solved charge has a second real conjugate.** On a productive
skeleton, at a positive rational charge and positive rational unnormalised shares, if the minimal
polynomial over `ℚ` of the solved charge at a rule has even degree, it has a real root other than
the solved charge. -/
theorem exists_ne_real_root_minpoly_chargedLfp_of_rat (hG : G.Productive) {γ m : G.ProdFun}
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (R : V)
    (hd : Even (minpoly ℚ (G.chargedLfp γ m R)).natDegree) :
    ∃ z : ℝ, z ≠ G.chargedLfp γ m R ∧ aeval z (minpoly ℚ (G.chargedLfp γ m R)) = 0 :=
  Polynomial.exists_ne_real_root_minpoly_of_even_natDegree
    (isAlgebraic_chargedLfp_of_rat hG hγq hmq hγ hm R)
    hd

end Skeleton

end PricedGrammars
