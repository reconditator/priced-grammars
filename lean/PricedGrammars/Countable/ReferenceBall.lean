/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem

/-!
# Locality of the pricing iterates: the `n`-th iterate reads the rows within `n` references

The charged operator at a rule `R` reads the vector only at the rules the productions of `R`
reference. Iterating, the `n`-th iterate `Φ_m^n(x)(R)` reads the productions (their references,
charges, shares) only at the rules within fewer than `n` references of `R`, and the starting vector
`x` only within `n` references. Where every rule has finitely many productions, these are finitely
many rules, so the iterate from zero at a rule is a function of the productions at finitely many
rules; with the iterates from zero increasing to the least fixed point, this is the one-sided (from
below) reading of the expected charge at a rule as a limit of values each read off the productions
at finitely many rules.

## Main definitions

* `CountableSkeleton.refBall` — the reference ball: the rules reached from `R` along a path of
  references with fewer than `n` steps.
* `CountableSkeleton.ProductionsAgreeOn` — two skeletons on one rule type whose productions agree on
  a set of rules: an equivalence of the productions at every rule of the set preserving references,
  charges and shares.

## Main results

* `CountableSkeleton.finite_refBall` — where every rule has finitely many productions every
  reference ball is finite.
* `CountableSkeleton.chargedPhiAtShares_iterate_congr_refBall` — locality: if the productions of two
  skeletons agree on a set containing the ball of radius `n` at `R`, and two starting vectors
  agree on the ball of radius `n + 1`, the `n`-th pricing iterates agree at `R`; any charges, any
  shares, any rules, any number of productions at each rule.
* `CountableSkeleton.chargedPhiAtShares_iterate_zero_local` — where every rule has finitely many
  productions, the ball of radius `n` is finite and the `n`-th iterate from zero at `R` is the same
  for every skeleton whose productions agree with the given ones on it.

## Modeling decisions

* **Two skeletons on one rule type.** The productions of the two skeletons are matched rule by
  rule by equivalences (`ProductionsAgreeOn.equiv`), as the finite theory compares two skeletons by
  equivalences of productions; references, charges and shares are compared through them. Nothing is
  assumed off the set.
* **Radius.** `refBall 0 R = ∅`; `refBall (n + 1) R` is `R` together with the balls of radius `n`
  at the rules `R` references. The rows read by the `n`-th iterate lie in the ball of radius `n`;
  the starting vector is read on the ball of radius `n + 1`.

## Scope

Only the iterates of the charged operator are localised. The structural bound, and so the iterate
from it (the bracket from above), is not shown to be local; no computable presentation of a
skeleton, no computable charge and no computable real is defined here, so the statement that the
expected charge is a computable real is not made: what is proved is that each lower bracket reads
the productions at finitely many rules where every rule has finitely many productions.

## Tags

countable skeleton, charged operator, iterate, locality, finitely many productions, reference ball
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The reference ball** of radius `n` at `R`: the rules reached from `R` along a path of
references with fewer than `n` steps (`R` itself when `n ≥ 1`). -/
def refBall : ℕ → V → Set V
  | 0, _ => ∅
  | n + 1, R => insert R {T | ∃ S, G.Refs R S ∧ T ∈ refBall n S}

variable {G}

@[simp]
theorem refBall_zero (R : V) : G.refBall 0 R = ∅ := rfl

theorem mem_refBall_succ {n : ℕ} {R T : V} :
    T ∈ G.refBall (n + 1) R ↔ T = R ∨ ∃ S, G.Refs R S ∧ T ∈ G.refBall n S := Iff.rfl

theorem self_mem_refBall_succ (n : ℕ) (R : V) : R ∈ G.refBall (n + 1) R :=
  Set.mem_insert R _

/-- The ball at a referenced rule lies in the ball one larger at the referencing rule. -/
theorem refBall_subset_of_refs {n : ℕ} {R S : V} (h : G.Refs R S) :
    G.refBall n S ⊆ G.refBall (n + 1) R :=
  fun _ hT => Or.inr ⟨S, h, hT⟩

/-- **Where every rule has finitely many productions, every reference ball is finite.** -/
theorem finite_refBall (hrow : G.HasFiniteProductions) (n : ℕ) (R : V) : (G.refBall n R).Finite
    := by
  induction n generalizing R with
  | zero => exact Set.finite_empty
  | succ n ih =>
    have hrefs : {S | G.Refs R S}.Finite := by
      have := hrow R
      refine (Set.finite_iUnion fun p : G.Production R =>
        (G.mult R p).support.finite_toSet).subset ?_
      rintro S ⟨p, hp⟩
      exact Set.mem_iUnion.mpr ⟨p, Finsupp.mem_support_iff.mpr hp⟩
    refine (Set.Finite.insert R ((hrefs.biUnion fun S _ => ih S))).subset ?_
    rintro T (rfl | ⟨S, hS, hT⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_biUnion hS hT)

variable (G) in
/-- **The productions of two skeletons agree on a set `A` of rules**: at every rule of `A` an
equivalence of the productions carries references, charges and shares of `G` to those of `G'`. -/
structure ProductionsAgreeOn (G' : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (γ' : ∀ R, G'.Production R → ℝ≥0)
    (m' : ∀ R, G'.Production R → ℝ≥0∞) (A : Set V) where
  /-- The matching of the productions at a rule of `A`. -/
  equiv : ∀ S ∈ A, G.Production S ≃ G'.Production S
  /-- Matched productions have the same references. -/
  mult_equiv : ∀ S (hS : S ∈ A) p, G'.mult S (equiv S hS p) = G.mult S p
  /-- Matched productions have the same charge. -/
  charge_equiv : ∀ S (hS : S ∈ A) p, γ' S (equiv S hS p) = γ S p
  /-- Matched productions have the same share. -/
  shares_equiv : ∀ S (hS : S ∈ A) p, m' S (equiv S hS p) = m S p

/-- **Locality of the pricing iterates**: if the productions of `G` and `G'`, with their charges and
shares, agree on a set containing the reference ball of radius `n` at `R`, and the starting vectors
agree on the ball of radius `n + 1`, then the `n`-th iterates of the two charged operators agree at
`R`. -/
theorem chargedPhiAtShares_iterate_congr_refBall {G' : CountableSkeleton V}
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    {γ' : ∀ R, G'.Production R → ℝ≥0} {m' : ∀ R, G'.Production R → ℝ≥0∞} {A : Set V}
    (hA : G.ProductionsAgreeOn G' γ m γ' m' A) {x x' : V → ℝ≥0∞} (n : ℕ) {R : V}
    (hball : G.refBall n R ⊆ A) (hx : ∀ S ∈ G.refBall (n + 1) R, x' S = x S) :
    (G'.chargedPhiAtShares γ' m')^[n] x' R = (G.chargedPhiAtShares γ m)^[n] x R := by
  induction n generalizing R with
  | zero => exact hx R (self_mem_refBall_succ 0 R)
  | succ n ih =>
    have hR : R ∈ A := hball (self_mem_refBall_succ n R)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', chargedPhiAtShares_apply,
      chargedPhiAtShares_apply, ← (hA.equiv R hR).tsum_eq]
    congr 1
    refine tsum_congr fun p => ?_
    rw [hA.shares_equiv R hR p]
    congr 1
    simp only [prodCharge, hA.mult_equiv R hR p, hA.charge_equiv R hR p]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have hrefs : G.Refs R S := ⟨p, Finsupp.mem_support_iff.mp hS⟩
    rw [ih ((refBall_subset_of_refs hrefs).trans hball)
      fun T hT => hx T (refBall_subset_of_refs hrefs hT)]

/-- **Where every rule has finitely many productions, the iterate from zero reads the productions at
finitely many rules**: the reference ball of radius `n` at `R` is finite, and every skeleton whose
productions agree with those of `G` on it has the same `n`-th pricing iterate from zero at `R`. -/
theorem chargedPhiAtShares_iterate_zero_local (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (R : V) :
    (G.refBall n R).Finite ∧
      ∀ (G' : CountableSkeleton V) (γ' : ∀ R, G'.Production R → ℝ≥0)
        (m' : ∀ R, G'.Production R → ℝ≥0∞), G.ProductionsAgreeOn G' γ m γ' m' (G.refBall n R) →
        (G'.chargedPhiAtShares γ' m')^[n] 0 R = (G.chargedPhiAtShares γ m)^[n] 0 R :=
  ⟨finite_refBall hrow n R, fun _ _ _ hA =>
    chargedPhiAtShares_iterate_congr_refBall hA n subset_rfl fun _ _ => rfl⟩

end CountableSkeleton

end PricedGrammars

end
