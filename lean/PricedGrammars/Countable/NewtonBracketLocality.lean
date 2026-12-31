/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ReferenceBall
public import PricedGrammars.Countable.TangentCalculus

/-!
# The cut-open Newton bracket reads the productions within `N` references

At a vector `x`, the `N`-th iterate of the tangent map `T_x` of the charged operator from `x` is the
cut-open bracket `Σ_{k<N} D_x^k Φ^lin_x(0) + D_x^N x` of the Newton step. Its value at a rule `R` is
read off the productions of the rules within `N` references of `R`, with their charges and shares,
and off the values of `x` within `N + 1`: two skeletons that agree there have the same value at `R`.
Where every rule has finitely many productions these are the productions of finitely many rules.

## Main results

* `CountableSkeleton.tangentAffine_congr_of_productionsAgreeOn` — one step of the tangent map at a
  rule where the productions agree; any charge, shares and vectors.
* `CountableSkeleton.tangentAffine_iterate_congr_refBall` — the iterates from any starting vector.
* `CountableSkeleton.tangentAffine_iterate_local` — where every rule has finitely many productions,
  the ball is finite and it decides the bracket.

## Modeling decisions

* The ball `CountableSkeleton.refBall n R` holds the rules reached from `R` along fewer than `n`
  references, and `CountableSkeleton.ProductionsAgreeOn` matches the productions of two skeletons at
  the rules of a set, as for the iterates of the charged operator.

## Scope

* Locality is stated for the finite brackets only; nothing is claimed here for the Newton step.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G G' : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {γ' : ∀ R, G'.Production R → ℝ≥0}
  {m' : ∀ R, G'.Production R → ℝ≥0∞} {A : Set V}

/-- Matched productions, at a rule where the productions of the two skeletons agree, have the same
production charge at vectors that agree on the rules it references. -/
theorem ProductionsAgreeOn.prodCharge_equiv (hA : G.ProductionsAgreeOn G' γ m γ' m' A)
    {y y' : V → ℝ≥0∞} {R : V} (hR : R ∈ A) (hy : ∀ S, G.Refs R S → y' S = y S)
    (p : G.Production R) : G'.prodCharge γ' y' (hA.equiv R hR p) = G.prodCharge γ y p := by
  simp only [prodCharge, hA.mult_equiv R hR p, hA.charge_equiv R hR p]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [hy S ⟨p, Finsupp.mem_support_iff.mp hS⟩]

/-- **One step of the tangent map is local**: at a rule of a set on which the productions of the two
skeletons agree, at base points and arguments that agree on the rules it references. -/
theorem tangentAffine_congr_of_productionsAgreeOn (hA : G.ProductionsAgreeOn G' γ m γ' m' A)
    {x x' z z' : V → ℝ≥0∞} {R : V} (hR : R ∈ A) (hx : ∀ S, G.Refs R S → x' S = x S)
    (hz : ∀ S, G.Refs R S → z' S = z S) :
    G'.tangentAffine γ' m' x' z' R = G.tangentAffine γ m x z R := by
  have hΦ : G'.chargedPhiAtShares γ' m' x' R = G.chargedPhiAtShares γ m x R := by
    rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply, ← (hA.equiv R hR).tsum_eq]
    congr 1
    refine tsum_congr fun p => ?_
    rw [hA.shares_equiv R hR p, hA.prodCharge_equiv hR hx p]
  rw [tangentAffine_apply_eq_tsum, tangentAffine_apply_eq_tsum, ← (hA.equiv R hR).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [hΦ, hA.shares_equiv R hR p, hA.prodCharge_equiv hR hx p, hA.prodCharge_equiv hR hz p]

/-- **Locality of the iterates of the tangent map**: if the productions of `G` and `G'` agree on a
set holding the reference ball of radius `n` at `R`, and the base points and the starting vectors
agree on the ball of radius `n + 1`, the `n`-th iterates of the two tangent maps agree at `R`. -/
theorem tangentAffine_iterate_congr_refBall (hA : G.ProductionsAgreeOn G' γ m γ' m' A)
    {x x' z z' : V → ℝ≥0∞} (n : ℕ) {R : V} (hball : G.refBall n R ⊆ A)
    (hx : ∀ S ∈ G.refBall (n + 1) R, x' S = x S) (hz : ∀ S ∈ G.refBall (n + 1) R, z' S = z S) :
    (⇑(G'.tangentAffine γ' m' x'))^[n] z' R = (⇑(G.tangentAffine γ m x))^[n] z R := by
  induction n generalizing R with
  | zero => exact hz R (self_mem_refBall_succ 0 R)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine tangentAffine_congr_of_productionsAgreeOn hA (hball (self_mem_refBall_succ n R))
      (fun S hS => hx S (refBall_subset_of_refs hS (self_mem_refBall_succ n S))) fun S hS => ?_
    exact ih ((refBall_subset_of_refs hS).trans hball)
      (fun T hT => hx T (refBall_subset_of_refs hS hT))
      fun T hT => hz T (refBall_subset_of_refs hS hT)

/-- **Where every rule has finitely many productions the cut-open bracket reads the productions of
finitely many rules**: the ball of radius `n` at `R` is finite, and every skeleton on the same rules
whose productions, charges and shares agree with those of `G` on it has the same `n`-th bracket at
`R`, at every base point. -/
theorem tangentAffine_iterate_local (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (R : V) :
    (G.refBall n R).Finite ∧
      ∀ (G' : CountableSkeleton V) (γ' : ∀ R, G'.Production R → ℝ≥0)
        (m' : ∀ R, G'.Production R → ℝ≥0∞), G.ProductionsAgreeOn G' γ m γ' m' (G.refBall n R) →
        ∀ x : V → ℝ≥0∞, (⇑(G'.tangentAffine γ' m' x))^[n] x R =
          (⇑(G.tangentAffine γ m x))^[n] x R :=
  ⟨finite_refBall hrow n R, fun _ _ _ hA _ =>
    tangentAffine_iterate_congr_refBall hA n subset_rfl (fun _ _ => rfl) fun _ _ => rfl⟩

end CountableSkeleton

end PricedGrammars
