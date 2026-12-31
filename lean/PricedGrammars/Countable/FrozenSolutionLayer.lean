/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Solver.ResolveChange
import PricedGrammars.Countable.FiniteSkeletonSolver
import PricedGrammars.Countable.FrozenWindowScheme

/-!
# Frozen solutions are the fixed points of the layer operator

A frozen solution on a set of rules at a held value `g` is a vector equal to `g` off the set that
solves the pricing equation on it. This module shows that these vectors are exactly the fixed points
of the layer operator that holds the complement at `g`, at every charge and all shares; and that on
a skeleton with finitely many rules and productions, read as a countable one, the fixed points of
the layer operator at nonnegative real vectors are those of the real layer operator.

## Main results

* `CountableSkeleton.layerPhiAtShares_eq_self_iff` — the characterisation, at every charge and all
  shares with values in `[0, ∞]`, on every set of rules.
* `Skeleton.layerPhiAtShares_toCountableSkeleton_eq_self_iff` — the agreement with the layer of a
  skeleton, at a positive charge, unnormalised shares and nonnegative real vectors.

## Modeling decisions

* The layer operator `CountableSkeleton.layerPhiAtShares γ m Z g` holds the rules of `Z` at `g` and
  prices the others; `Z` is the complement of the set on which the equation is solved.
* The real layer operator `Skeleton.layerPhiAtShares` acts on vectors on the rules outside the held
  set; a vector on all rules is read there by `Skeleton.layerRestrict`.

## Scope

* The existence and the uniqueness of a frozen solution are not treated here.

## Tags

countable skeleton, layer operator, frozen solution, pricing equation
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **Frozen solutions are the fixed points of the layer operator**: at every charge, all shares,
every set `W` of rules and every held value `g`, a vector `y` is fixed by the layer operator that
holds the rules outside `W` at `g` exactly when `y = g` outside `W` and `y = Φ(y)` on `W`. -/
theorem layerPhiAtShares_eq_self_iff {V : Type*} (G : CountableSkeleton V)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (W : Set V)
    (g y : V → ℝ≥0∞) :
    G.layerPhiAtShares γ m Wᶜ g y = y ↔
      (∀ R ∉ W, y R = g R) ∧ ∀ R ∈ W, y R = G.chargedPhiAtShares γ m y R := by
  classical
  refine ⟨fun h => ⟨fun R hR => layerPhiAtShares_eq_self_apply_of_mem h hR, fun R hR =>
    (layerPhiAtShares_eq_self_apply_of_notMem h (not_not.mpr hR)).symm⟩, fun h => ?_⟩
  have hpw : Wᶜ.piecewise g y = y := by
    funext R
    by_cases hR : R ∈ W
    · simp [Set.piecewise, hR]
    · simp [Set.piecewise, hR, h.1 R hR]
  funext R
  rw [layerPhiAtShares_apply]
  by_cases hR : R ∈ W
  · have h2 := h.2 R hR
    rw [← hpw] at h2
    simp only [Set.piecewise, Set.mem_compl_iff, hR, not_true_eq_false, if_false] at h2 ⊢
    convert h2.symm
  · simp [Set.piecewise, hR, h.1 R hR]

end CountableSkeleton

namespace Skeleton

/-- **The layer of a skeleton**: on finitely many rules, at a positive charge, unnormalised shares,
held values `u ≥ 0` and a vector `x ≥ 0`, the vector `x` read in `[0, ∞]` is fixed by the countable
layer operator that holds the rules of `Vsol` at `u` exactly when `x = u` on `Vsol` and the
restriction of `x` to the other rules is fixed by the skeleton's own layer operator at `u`. -/
theorem layerPhiAtShares_toCountableSkeleton_eq_self_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (Vsol : Finset V) {u x : V → ℝ} (hu : ∀ S, 0 ≤ u S) (hx : ∀ S, 0 ≤ x S) :
    (G.toCountableSkeleton).layerPhiAtShares (G.toCountableCharge γ) (G.toCountableShares m)
        ↑Vsol (fun S => ENNReal.ofReal (u S)) (fun S => ENNReal.ofReal (x S)) =
      (fun S => ENNReal.ofReal (x S)) ↔
      (∀ S ∈ Vsol, x S = u S) ∧
        G.layerPhiAtShares Vsol γ m u (layerRestrict Vsol x) = layerRestrict Vsol x := by
  have hnn : ∀ R : {R : V // R ∉ Vsol},
      0 ≤ G.layerPhiAtShares Vsol γ m u (layerRestrict Vsol x) R := fun R => by
    rw [layerPhiAtShares_apply]
    refine chargedPhiAtShares_nonneg (fun R p => (hm R p).le) (fun R p => (hγ R p).le) ?_ R.1
    intro S
    by_cases hS : S ∈ Vsol
    · rw [layerExtend_of_mem _ _ hS]; exact hu S
    · rw [layerExtend_of_not_mem _ _ hS]; exact hx S
  constructor
  · intro h
    refine ⟨fun S hS => ?_, funext fun R => ?_⟩
    · have := CountableSkeleton.layerPhiAtShares_eq_self_apply_of_mem h (Finset.mem_coe.mpr hS)
      exact (ENNReal.ofReal_eq_ofReal_iff (hx S) (hu S)).mp this
    · have := congrFun h R.1
      rw [layerPhiAtShares_toCountableSkeleton hγ hm Vsol hu hx R.2] at this
      exact (ENNReal.ofReal_eq_ofReal_iff (hnn R) (hx R.1)).mp this
  · rintro ⟨h1, h2⟩
    funext R
    by_cases hR : R ∈ Vsol
    · rw [CountableSkeleton.layerPhiAtShares_apply]
      simp [Set.piecewise, hR, h1 R hR]
    · rw [layerPhiAtShares_toCountableSkeleton hγ hm Vsol hu hx hR, h2]
      rfl

end Skeleton

end PricedGrammars
