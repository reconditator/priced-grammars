/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.FirstEntranceClass
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.InliningShareScale

/-!
# Finishing at a finite core rule set in terms of local rates

On a productive skeleton, at a strictly positive law, the finishing criterion at a finite set `V₀`
of rules asks that the blocks at `V₀` be proper and that the first-entrance mean matrix have rate at
most one. The threshold one passes from the first-entrance matrix to the mean matrix state by state,
so the second condition is `ρ_loc ≤ 1` at the rules of `V₀`, with no irreducibility. When the blocks
are proper from every rule, finishing at `V₀` spreads to every rule.

## Main results

* `CountableSkeleton.generatingMap_killedRegion_eq` — the tree system of the killed region at `V₀`
  is the tree system read with the value one on `V₀`.
* `CountableSkeleton.extinctionVector_eq_one_on_iff_localRate` — finishing at a finite `V₀` iff the
  row mass at `V₀` is one on `V₀` and `ρ_loc ≤ 1` on `V₀`.
* `CountableSkeleton.localRate_le_one_of_extinctionVector_eq_one` — a rule that finishes with
  probability one has `ρ_loc ≤ 1`.
* `CountableSkeleton.isFinishing_iff_rowMass_and_localRate` — the law finishes iff the row mass at a
  finite `V₀` is one at every rule and `ρ_loc ≤ 1` on `V₀`.

## Modeling decisions

* `V₀` is a finite set of rules; the skeleton is countable or not, with no condition on reach.
* Productivity and strict positivity are the hypotheses of
  `CountableSkeleton.extinctionVector_eq_one_on_iff`, on which the criteria stand.

## Scope

* The row mass at `V₀` is not computed here.

## Tags

core rule set, finishing, local rate, row mass, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open scoped Classical in
/-- **The tree system of the killed region** at `V₀` is the tree system read with the value one on
`V₀`. -/
theorem generatingMap_killedRegion_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (V₀ : Set V)
    (s : V → ℝ≥0∞) (R : V) :
    (G.killedRegion V₀).generatingMap Q s R =
      G.generatingMap Q (fun T => if T ∈ V₀ then 1 else s T) R := by
  rw [generatingMap_apply, generatingMap_apply]
  refine tsum_congr fun t => ?_
  congr 1
  have hsub : ((G.killedRegion V₀).mult R t).support ⊆ (G.mult R t).support := fun T hT => by
    rw [Finsupp.mem_support_iff, killedRegion_mult_apply] at hT
    exact Finsupp.mem_support_iff.2 fun h => hT (by rw [h, ite_self])
  rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_subset hsub fun T hT hT' => ?_]
  · refine Finset.prod_congr rfl fun T hT => ?_
    have hT' : T ∉ V₀ := fun h => by
      rw [Finsupp.mem_support_iff, killedRegion_mult_apply, if_pos h] at hT
      exact hT rfl
    rw [killedRegion_mult_apply, if_neg hT', if_neg hT']
  · have hB : T ∈ V₀ := by
      by_contra hB
      apply hT'
      rw [Finsupp.mem_support_iff, killedRegion_mult_apply, if_neg hB]
      exact Finsupp.mem_support_iff.1 hT
    rw [if_pos hB, one_pow]

/-- The tree system of a law is one where every reference has the value one. -/
theorem generatingMap_eq_one_of_forall (Q : G.ProperLaw) {s : V → ℝ≥0∞} {R : V}
    (h : ∀ p T, G.mult R p T ≠ 0 → s T = 1) : G.generatingMap Q.rows s R = 1 := by
  rw [generatingMap_apply, ← Q.tsum_rows R]
  refine tsum_congr fun p => ?_
  rw [Finsupp.prod, Finset.prod_eq_one fun T hT => by
    rw [h p T (Finsupp.mem_support_iff.1 hT), one_pow], mul_one]

/-- **The row mass at `V₀` is one at a rule** whose references outside `V₀` have row mass one. Here
the rows are those of a proper law. -/
theorem rowMass_eq_one_of_forall (Q : G.ProperLaw) (V₀ : Set V) {R : V}
    (h : ∀ p T, G.mult R p T ≠ 0 → T ∉ V₀ → G.rowMass Q.rows V₀ T = 1) :
    G.rowMass Q.rows V₀ R = 1 := by
  classical
  rw [rowMass_eq_extinctionVector] at h ⊢
  rw [← generatingMap_extinctionVector, generatingMap_killedRegion_eq]
  refine generatingMap_eq_one_of_forall Q fun p T hT => ?_
  split_ifs with hTV
  · rfl
  · exact h p T hT hTV

/-- **Finishing spreads from `V₀`**: if every rule of `V₀` finishes and the row mass at `V₀` is one
at every rule, the law finishes. -/
theorem isFinishing_of_rowMass_eq_one (Q : G.ProperLaw) {V₀ : Set V}
    (h0 : ∀ R ∈ V₀, G.extinctionVector Q.rows R = 1) (h : ∀ R, G.rowMass Q.rows V₀ R = 1) :
    G.IsFinishing Q.rows := by
  classical
  have h1 : (G.killedRegion V₀).extinctionVector Q.rows ≤ G.extinctionVector Q.rows := by
    refine extinctionVector_le_of_generatingMap_le fun R => ?_
    rw [generatingMap_killedRegion_eq]
    refine le_trans (le_of_eq ?_) (generatingMap_extinctionVector (G := G) Q.rows).le R
    congr 1
    funext T
    split_ifs with hT
    · exact (h0 T hT).symm
    · rfl
  funext R
  refine le_antisymm (extinctionVector_le_one Q R) ?_
  rw [Pi.one_apply, ← h R, rowMass_eq_extinctionVector]
  exact h1 R

/-- **Finishing on a finite core rule set, by local rates**: productive skeleton, strictly positive
law, `V₀` finite: every rule of `V₀` finishes iff the row mass at `V₀` is one on `V₀` and
`ρ_loc ≤ 1` on `V₀`. -/
theorem extinctionVector_eq_one_on_iff_localRate (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (V₀ : Set V) [Finite V₀] :
    (∀ R ∈ V₀, G.extinctionVector Q.rows R = 1) ↔
      (∀ R ∈ V₀, G.rowMass Q.rows V₀ R = 1) ∧ ∀ R ∈ V₀, G.localRate Q.rows R ≤ 1 := by
  rw [extinctionVector_eq_one_on_iff hG hQ V₀]
  refine and_congr_right fun _ => ?_
  rw [Subtype.forall]
  exact forall₂_congr fun R hR => by
    rw [localRate_eq]
    exact NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff _ V₀ ⟨R, hR⟩

/-- **A rule that finishes with probability one has local rate at most one**, on a productive
skeleton at a strictly positive law. -/
theorem localRate_le_one_of_extinctionVector_eq_one (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) {R : V} (h : G.extinctionVector Q.rows R = 1) :
    G.localRate Q.rows R ≤ 1 :=
  ((extinctionVector_eq_one_on_iff_localRate hG hQ {R}).1 (by simpa using h)).2 R rfl

/-- **The finishing criterion at a finite core rule set**: productive skeleton, strictly positive
law, `V₀` finite: the law finishes iff the row mass at `V₀` is one at every rule and `ρ_loc ≤ 1` on
`V₀`. -/
theorem isFinishing_iff_rowMass_and_localRate (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (V₀ : Set V) [Finite V₀] :
    G.IsFinishing Q.rows ↔
      (∀ R, G.rowMass Q.rows V₀ R = 1) ∧ ∀ R ∈ V₀, G.localRate Q.rows R ≤ 1 := by
  constructor
  · intro h
    have h1 : ∀ R, G.extinctionVector Q.rows R = 1 := fun R => congrFun h R
    exact ⟨fun R => le_antisymm (rowMass_le_one Q V₀ R)
      ((h1 R).ge.trans (extinctionVector_apply_le_rowMass V₀ Q R)),
      fun R _ => localRate_le_one_of_extinctionVector_eq_one hG hQ (h1 R)⟩
  · rintro ⟨h1, h2⟩
    exact isFinishing_of_rowMass_eq_one Q
      ((extinctionVector_eq_one_on_iff_localRate hG hQ V₀).2 ⟨fun R _ => h1 R, h2⟩) h1

end CountableSkeleton

end PricedGrammars
