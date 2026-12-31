/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
import PricedGrammars.Countable.CountVectorLaw

/-!
# The open-block bit is read by the tree system, hence by factorial moments

For a row function `Q` on a countable skeleton and a set `V₀` of rules, the killed region's tree
system at the table `Q(p|T)·s^{c_p(V₀)}` (a factor `s` per reference into `V₀`) is the tree system
of `Q` at the vector equal to `s` on `V₀` and to the argument elsewhere. So the row mass, the
finite-leaf mass and the open-block bit at `V₀` are functions of the tree system `T_Q` alone: two
row functions, on two skeletons over the same rules, with one tree system have the same masses and
the same open-block bit at every `V₀`. With at most `bd` references per production, the mixed
factorial moments of order at most `bd` of rows of finite mass fix the tree system
(`CountableSkeleton.generatingMap_eq_of_mixedFactorialMoment_eq`), hence the open-block bit.

## Main results

* `CountableSkeleton.killedRegion_generatingMap_apply`,
  `CountableSkeleton.killedRegion_generatingMap_apply_one` — the killed region's tree system at a
  factor `s` per reference into `V₀` is `T_Q` at `V₀.piecewise s x` (at `s = 1`, at the row
  function itself); any row function.
* `CountableSkeleton.rowMass_eq_of_generatingMap_eq`,
  `CountableSkeleton.finiteLeafMass_eq_of_generatingMap_eq`,
  `CountableSkeleton.hasOpenBlock_iff_of_generatingMap_eq` — equal tree systems give equal row
  masses, equal finite-leaf masses and the same open-block bit at every `V₀`; any row functions,
  two skeletons over the same rules.
* `CountableSkeleton.hasOpenBlock_iff_of_mixedFactorialMoment_eq` — with at most `bd` references per
  production on both skeletons and rows of finite mass (first row function), equal mixed factorial
  moments of order at most `bd` at every rule give the same open-block bit at every `V₀`.

## Modeling decisions

* The two row functions may live on different skeletons over the same rules: only the reference
  multisets and their masses enter, as in `CountableSkeleton.generatingMap_eq_of_countVectorLaw_eq`.
* No hypothesis of properness, positivity, irreducibility or finitely many productions at every rule
  is used; the open-block bit is `CountableSkeleton.HasOpenBlock`.

## Scope

* Nothing here reads the bit from the mean matrix and the charge per node: they do not fix it
  (`CountableSkeleton.TwoFatesCoreClimbWitness.oneMeanMatrix_oneChargePerNode_openBlock`).
* Boundedly many references per production are needed for the moment form only; the tree-system form
  needs nothing.

## Tags

countable skeleton, core rule set, open block, killed region, tree system, factorial moment
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open Classical in
/-- **The killed region's tree system is the tree system at a piecewise vector**: at the table
`Q(p|T)·s^{c_p(V₀)}` the killed region's tree system at `x` is `T_Q` at the vector equal to `s` on
`V₀` and to `x` elsewhere. -/
theorem killedRegion_generatingMap_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V)
    (s : ℝ≥0∞) (x : V → ℝ≥0∞) (R : V) :
    (G.killedRegion V₀).generatingMap
        (fun T p => Q T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree) x R =
      G.generatingMap Q (V₀.piecewise (fun _ => s) x) R := by
  rw [generatingMap_apply, generatingMap_apply]
  refine tsum_congr fun p => ?_
  rw [mul_assoc]
  congr 1
  rw [← Finsupp.prod_filter_mul_prod_filter_not (fun S => S ∈ V₀) (G.mult R p)]
  congr 1
  · rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun S hS => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hS
    rw [Set.piecewise_eq_of_mem _ _ _ hS.2]
  · change ((G.mult R p).filter (· ∉ V₀)).prod (fun S k => x S ^ k) = _
    refine Finset.prod_congr rfl fun S hS => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hS
    dsimp only
    rw [Set.piecewise_eq_of_notMem _ _ _ hS.2]

open Classical in
/-- **The killed region's tree system at the row function itself** is `T_Q` at the vector equal
to `1` on `V₀` and to the argument elsewhere. -/
theorem killedRegion_generatingMap_apply_one (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V)
    (x : V → ℝ≥0∞) (R : V) :
    (G.killedRegion V₀).generatingMap Q x R = G.generatingMap Q (V₀.piecewise 1 x) R := by
  classical
  have h := killedRegion_generatingMap_apply Q V₀ 1 x R
  simp only [one_pow, mul_one] at h
  exact h

variable {G' : CountableSkeleton V} {Q : ∀ R, G.Production R → ℝ≥0∞}
  {Q' : ∀ R, G'.Production R → ℝ≥0∞}

open Classical in
/-- Equal tree systems give equal killed-region tree systems at every factor `s`. -/
theorem killedRegion_generatingMap_eq_of_generatingMap_eq
    (h : G.generatingMap Q = G'.generatingMap Q') (V₀ : Set V) (s : ℝ≥0∞) :
    (G.killedRegion V₀).generatingMap
        (fun T p => Q T p * s ^ ((G.mult T p).filter (· ∈ V₀)).degree) =
      (G'.killedRegion V₀).generatingMap
        (fun T p => Q' T p * s ^ ((G'.mult T p).filter (· ∈ V₀)).degree) := by
  ext x R
  rw [killedRegion_generatingMap_apply, killedRegion_generatingMap_apply, h]

open Classical in
/-- **Equal tree systems give equal row masses** at every set `V₀`. -/
theorem rowMass_eq_of_generatingMap_eq (h : G.generatingMap Q = G'.generatingMap Q')
    (V₀ : Set V) : G.rowMass Q V₀ = G'.rowMass Q' V₀ := by
  have e := killedRegion_generatingMap_eq_of_generatingMap_eq h V₀ 1
  simp only [one_pow, mul_one] at e
  rw [rowMass_eq_extinctionVector, rowMass_eq_extinctionVector, extinctionVector,
    extinctionVector, e]

/-- **Equal tree systems give equal finite-leaf masses** at every set `V₀`. -/
theorem finiteLeafMass_eq_of_generatingMap_eq (h : G.generatingMap Q = G'.generatingMap Q')
    (V₀ : Set V) : G.finiteLeafMass Q V₀ = G'.finiteLeafMass Q' V₀ := by
  funext R
  simp only [finiteLeafMass]
  simp_rw [killedRegion_generatingMap_eq_of_generatingMap_eq h V₀]

/-- **Equal tree systems give the same open-block bit** at every set `V₀`: any row functions,
two skeletons over the same rules. -/
theorem hasOpenBlock_iff_of_generatingMap_eq (h : G.generatingMap Q = G'.generatingMap Q')
    (V₀ : Set V) : G.HasOpenBlock Q V₀ ↔ G'.HasOpenBlock Q' V₀ := by
  simp only [HasOpenBlock, finiteLeafUnfinishedMass, finiteLeafMass_eq_of_generatingMap_eq h V₀,
    rowMass_eq_of_generatingMap_eq h V₀]

/-- **Mixed factorial moments of bounded order fix the open-block bit**: with at most `bd`
references per production on both skeletons and rows of finite mass, two row functions whose rows
share their mixed factorial moments of every order of total at most `bd` have the same open-block
bit at every set `V₀`. -/
theorem hasOpenBlock_iff_of_mixedFactorialMoment_eq {bd : ℕ}
    (hG : G.RefsBoundedBy bd) (hG' : G'.RefsBoundedBy bd)
    (hfin : ∀ R, ∑' p, Q R p ≠ ⊤)
    (h : ∀ R, ∀ α : V →₀ ℕ, α.degree ≤ bd →
      ∑' p, Q R p * ((α.prod fun S k => (G.mult R p S).descFactorial k : ℕ) : ℝ≥0∞) =
        ∑' p, Q' R p * ((α.prod fun S k => (G'.mult R p S).descFactorial k : ℕ) : ℝ≥0∞))
    (V₀ : Set V) : G.HasOpenBlock Q V₀ ↔ G'.HasOpenBlock Q' V₀ :=
  hasOpenBlock_iff_of_generatingMap_eq
    (generatingMap_eq_of_mixedFactorialMoment_eq hG hG' hfin h) V₀

end CountableSkeleton

end PricedGrammars
