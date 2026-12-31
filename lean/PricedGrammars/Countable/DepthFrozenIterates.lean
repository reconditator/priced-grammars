/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.SolverObjects

/-!
# Freezing the depth-unrolled skeleton at a depth gives the iterates of the charged operator

On the depth-unrolled skeleton `G^{[∞]}` of a countable skeleton (no mask; the copy of `p` at
depth `k` references `(S, k + 1)` and carries `γ(p)`), freeze every copy at depth at least `n` at a
value `u(R)` held there that reads only the rule. The least fixed point of the layer operator then
reads, at the copy `(R, k)` with `k ≤ n`, the `(n − k)`-th iterate of the charged operator of `G`
from `u`: at the root copies it is `Φ_m^n(u)`. At `u = 0` this is the iterate from zero, at
`u = bnd` the iterate from the structural bound, term by term in `n`.

## Main results

* `CountableSkeleton.chargedPhiAtShares_depthUnrolled_apply` — the charged operator of `G^{[∞]}` at
  the copy `(R, k)` is that of `G` at the vector read one level down; any charge, any shares.
* `CountableSkeleton.lfp_layerPhiAtShares_depthUnrolled_apply` — freezing the depths `≥ n` at
  `u`, the least fixed point at `(R, k)`, `k ≤ n`, is `Φ_m^{n−k}(u)(R)`; any charge, shares and
  held value.
* `CountableSkeleton.depthUnrolled_frozen_iterates` — at `u = 0` and at `u = bnd_m` the root copies
  read the iterates `Φ_m^n(0)` and `Φ_m^n(bnd_m)`.

## Modeling decisions

* **The plain charge on every copy.** The copies carry `depthUnrolledCharge γ 1`, the charge of
  `p` at every depth (the dial `1`); the shares are read at every depth (`depthUnrolledRows`).
* **Freezing by the layer operator.** The frozen copies are the set `{(R, k) | n ≤ k}`, held at
  `u(R)` by `CountableSkeleton.layerPhiAtShares`; the least fixed point is used.

## Scope

Only the identification with the iterates; the limits of the iterates in `n` are the library's
statements on the charged operator's iterates.

## Tags

countable skeleton, depth-unrolled skeleton, held value, iterate, structural bound
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The charged operator of the depth-unrolled skeleton reads one level down**: at the plain
charge and the shares read at every depth, its value at `(R, k)` on a vector `y` is the charged
operator of `G` at `R` on `y(·, k + 1)`. -/
theorem chargedPhiAtShares_depthUnrolled_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (y : V × ℕ → ℝ≥0∞) (R : V) (k : ℕ) :
    G.depthUnrolled.chargedPhiAtShares (G.depthUnrolledCharge γ 1) (G.depthUnrolledRows m) y
        (R, k) = G.chargedPhiAtShares γ m (fun S => y (S, k + 1)) R := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine congrArg _ (tsum_congr fun p => congrArg _ ?_)
  change ((γ R p * (1 : ℝ≥0)⁻¹ ^ (k + 1) : ℝ≥0) : ℝ≥0∞) +
      ∑ x ∈ ((G.mult R p).embDomain (depthEmbedding (k + 1))).support,
        ((((G.mult R p).embDomain (depthEmbedding (k + 1))) x : ℕ) : ℝ≥0∞) * y x = _
  rw [Finsupp.support_embDomain, Finset.sum_map, inv_one, one_pow, mul_one]
  simp only [Finsupp.embDomain_apply_self]
  rfl

/-- **Freezing the depths `≥ n` at a held value gives the iterates**: on the depth-unrolled skeleton
at the plain charge and the shares read at every depth, with every copy of depth at least `n` held
at `u(R)`, the least fixed point of the layer operator at `(R, k)`, `k ≤ n`, is the
`(n − k)`-th iterate of the charged operator of `G` from `u`, at `R`. -/
theorem lfp_layerPhiAtShares_depthUnrolled_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (u : V → ℝ≥0∞) (n : ℕ) :
    ∀ k ≤ n, ∀ R : V,
      OrderHom.lfp (G.depthUnrolled.layerPhiAtShares (G.depthUnrolledCharge γ 1)
        (G.depthUnrolledRows m) {x | n ≤ x.2} fun x => u x.1) (R, k) =
        (⇑(G.chargedPhiAtShares γ m))^[n - k] u R := by
  classical
  set F : Set (V × ℕ) := {x | n ≤ x.2}
  set L := OrderHom.lfp (G.depthUnrolled.layerPhiAtShares (G.depthUnrolledCharge γ 1)
    (G.depthUnrolledRows m) F fun x => u x.1)
  have hfix : G.depthUnrolled.layerPhiAtShares (G.depthUnrolledCharge γ 1)
      (G.depthUnrolledRows m) F (fun x => u x.1) L = L := OrderHom.map_lfp _
  have hF : ∀ x ∈ F, L x = u x.1 := fun x hx => by
    rw [← hfix, layerPhiAtShares_apply]
    simp only [Set.piecewise]
    rw [if_pos hx]
  have hstep : ∀ x ∉ F, L x = G.depthUnrolled.chargedPhiAtShares (G.depthUnrolledCharge γ 1)
      (G.depthUnrolledRows m) L x := fun x hx => by
    conv_lhs => rw [← hfix]
    rw [layerPhiAtShares_apply]
    simp only [Set.piecewise]
    rw [if_neg hx]
    refine congrFun (congrArg _ (funext fun y => ?_)) x
    simp only [Set.piecewise]
    by_cases hy : y ∈ F
    · rw [if_pos hy, hF y hy]
    · rw [if_neg hy]
  intro k hk
  induction h : n - k generalizing k with
  | zero =>
    intro R
    have hkn : k = n := by omega
    subst hkn
    exact hF (R, k) (show k ≤ k from le_rfl)
  | succ j ih =>
    intro R
    have hk' : ¬ n ≤ k := by omega
    rw [hstep (R, k) hk', chargedPhiAtShares_depthUnrolled_apply, Function.iterate_succ_apply']
    exact congrFun (congrArg (⇑(G.chargedPhiAtShares γ m))
      (funext fun S => ih (k + 1) (by omega) (by omega) S)) R

/-- **The frozen depth-unrolled skeleton reads the iterates from zero and from the structural bound,
term by term**: at the plain charge and the shares read at every depth, at the root copies, freezing
the depths `≥ n` at `0` gives `Φ_m^n(0)`, and at the structural bound `bnd_m` gives `Φ_m^n(bnd_m)`.
-/
theorem depthUnrolled_frozen_iterates (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (R : V) :
    OrderHom.lfp (G.depthUnrolled.layerPhiAtShares (G.depthUnrolledCharge γ 1)
        (G.depthUnrolledRows m) {x | n ≤ x.2} fun _ => 0) (R, 0) =
        (⇑(G.chargedPhiAtShares γ m))^[n] 0 R ∧
      OrderHom.lfp (G.depthUnrolled.layerPhiAtShares (G.depthUnrolledCharge γ 1)
        (G.depthUnrolledRows m) {x | n ≤ x.2} fun x => G.structuralBound γ m x.1) (R, 0) =
        (⇑(G.chargedPhiAtShares γ m))^[n] (G.structuralBound γ m) R :=
  ⟨lfp_layerPhiAtShares_depthUnrolled_apply γ m 0 n 0 (Nat.zero_le n) R,
    lfp_layerPhiAtShares_depthUnrolled_apply γ m (G.structuralBound γ m) n 0 (Nat.zero_le n) R⟩

end CountableSkeleton

end PricedGrammars

end
