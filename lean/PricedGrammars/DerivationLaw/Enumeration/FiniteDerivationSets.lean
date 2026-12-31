/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt

/-!
# Finitely many derivations: the radius of convergence at infinity

When a rule has only finitely many complete derivations, the size transform
`Σ_τ x^{|τ|} Q(τ)` is a finite sum at every `x`, so the radius of convergence of the
size transform of any rows is `∞`.

## Main results

* `Skeleton.sizeWall_eq_top_of_finite` — finitely many derivations from `s` put the radius
  of convergence (`Skeleton.sizeWall`) of any rows at infinity (the converse direction, at the unit
  charge, is `Skeleton.finite_derivation_of_sizeWall_eq_top`).

## Modeling decisions

* **Rows are arbitrary.** The radius-of-convergence statement takes any `Q : G.ProdFun`; no
  positivity or properness is needed, because every summand of a finite sum is finite.

## Scope

The statement is a finiteness statement only. No finite largest density ratio
`sup_τ μ{τ}/P{τ}` is stated here, nothing says which rules have finitely many derivations, and
nothing is claimed for rules with infinitely many derivations.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

/-- **Finitely many derivations put the radius of convergence at infinity.** If a rule `s` has
finitely many complete derivations, the size transform of any rows `Q` from `s` is a finite sum,
finite at every `x`, so the radius of convergence of the size transform of `Q` from `s` is `∞`. -/
theorem sizeWall_eq_top_of_finite {V : Type*} [Fintype V] {G : Skeleton V}
    {Q : G.ProdFun} {s : V} (hfin : Finite (G.Derivation s)) : G.sizeWall Q s = ⊤ := by
  have : Fintype (G.Derivation s) := Fintype.ofFinite _
  have hZ : ∀ x : ℝ, sizeTransform G Q x s ≠ ⊤ := fun x => by
    change (∑' τ : G.Derivation s,
      ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)) ≠ ⊤
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun τ _ =>
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  refine eq_top_iff.2 (ENNReal.le_of_forall_pos_nnreal_lt fun r _ _ => ?_)
  have h := ofReal_le_sizeWall (G := G) (Q := Q) (s := s) (x := (r : ℝ) + 1)
    (by positivity) (hZ _)
  refine le_trans ?_ h
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_coe_nnreal]
  exact le_self_add

end Skeleton

end PricedGrammars
