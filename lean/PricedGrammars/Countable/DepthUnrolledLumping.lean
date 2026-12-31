/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.PricingLumping
import PricedGrammars.Countable.FixedPointExactFiniteRules

/-!
# The uncapped depth-unrolled skeleton lumps onto its skeleton

The uncapped depth-unrolled skeleton `G^{[∞]}` (`CountableSkeleton.depthUnrolled`) has a copy
`(R, k)` of every rule at every depth `k`, the copy of `p` at depth `k` referencing depth `k + 1`.
At a *depth-independent* profile — the shares `m` of `G` read at every depth — and the charge of
`G` read at every depth, forgetting the depth is a pricing lumping of `G^{[∞]}` onto `G`: the
copy's charged operator, solved charge and harmonic part are `G`'s composed with forgetting. Hence
the copy is exact at a depth-independent profile exactly when `G` is exact at the profile, though
`G^{[∞]}` has infinitely many rules.

## Main results

* `CountableSkeleton.depthUnrolled_mult_mapDomain_fst` — forgetting the depth sends the reference
  multiset of a copy to the references of its production.
* `CountableSkeleton.isPricingLumpingOf_depthUnrolled` — at the depth-independent profile and the
  charge read at every depth, forgetting the depth is a pricing lumping onto `G`; every countable
  skeleton, charge and share vector.
* `CountableSkeleton.depthUnrolledCharge_one` — the dial charge at `𝔰 = 1` is the charge read at
  every depth.
* `CountableSkeleton.isExactProfile_depthUnrolled_iff` — the copy is exact at the
  depth-independent profile iff `G` is exact at the profile.
* `CountableSkeleton.isExactProfile_depthUnrolled_of_isPositiveCharge` — with finitely many rules
  the copy is exact at every depth-independent profile, at a positive charge; no rule floor and no
  productive skeleton.

## Modeling decisions

* **The charge of the copy** is `CountableSkeleton.depthUnrolledCharge` at the dial `1`, which is
  the charge of `G` at every depth; the dial charge at other values is not treated here.
* **The lumping map** is `Prod.fst`, onto all of `G`'s rules (surjective), so exactness transfers
  both ways (`CountableSkeleton.IsPricingLumpingOf.isExactProfile_iff`).

## Scope

* Only depth-independent profiles are treated; at a depth-dependent profile the copy can be
  inexact (`PricedGrammars/Witness/CountableLoopUnrollingWitness.lean`).
* Exactness of the copy is proved with finitely many rules only; at countably many rules it is
  exactly that of `G`.

## Tags

depth-unrolled skeleton, pricing lumping, exact profile, depth-independent profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Forgetting the depth sends the reference multiset of a copy to the references of its
production.** -/
theorem depthUnrolled_mult_mapDomain_fst (x : V × ℕ) (p : G.depthUnrolled.Production x) :
    (G.depthUnrolled.mult x p).mapDomain Prod.fst = G.mult x.1 p := by
  change ((G.mult x.1 p).embDomain (depthEmbedding (x.2 + 1))).mapDomain Prod.fst = _
  rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_id

/-- **The uncapped depth-unrolled skeleton lumps onto its skeleton**: at the shares `m` read at
every depth and the charge `γ` read at every depth, forgetting the depth is a pricing lumping of
`G^{[∞]}` onto `G` at `(γ, m)`. -/
theorem isPricingLumpingOf_depthUnrolled (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.depthUnrolled.IsPricingLumpingOf G Prod.fst (fun x p => γ x.1 p) (G.depthUnrolledRows m)
      γ m := by
  intro x y
  refine tsum_congr fun p => ?_
  rw [depthUnrolled_mult_mapDomain_fst]
  rfl

/-- **The dial charge at `𝔰 = 1`** is the charge read at every depth. -/
theorem depthUnrolledCharge_one (γ : ∀ R, G.Production R → ℝ≥0) :
    G.depthUnrolledCharge γ 1 = fun x p => γ x.1 p := by
  funext x p
  change γ x.1 p * (1 : ℝ≥0)⁻¹ ^ (x.2 + 1) = γ x.1 p
  rw [inv_one, one_pow, mul_one]

/-- **Exactness of the unrolled skeleton at a depth-independent profile is `G`'s**: the copy at
the charge read at every depth and the shares read at every depth is exact iff `G` is exact at
`(γ, m)`. -/
theorem isExactProfile_depthUnrolled_iff (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.depthUnrolled.IsExactProfile (G.depthUnrolledCharge γ 1) (G.depthUnrolledRows m) ↔
      G.IsExactProfile γ m := by
  rw [depthUnrolledCharge_one]
  exact (isPricingLumpingOf_depthUnrolled γ m).isExactProfile_iff
    fun R => ⟨(R, 0), rfl⟩

/-- **On finitely many rules the depth unrolling is exact**, with no rule floor and no productive
skeleton: at a positive charge and a share profile, the unrolling at the depth-independent profile
is exact. -/
theorem isExactProfile_depthUnrolled_of_isPositiveCharge [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) :
    G.depthUnrolled.IsExactProfile (G.depthUnrolledCharge γ 1) (G.depthUnrolledRows m) :=
  (isExactProfile_depthUnrolled_iff γ m).2
    (isExactProfile_of_finite_of_isPositiveCharge hγ hm.1 fun R => (hm.2 R).le)

end CountableSkeleton

end PricedGrammars

end
