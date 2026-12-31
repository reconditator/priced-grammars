/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComponentSystem
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Countable.EveryRuleCanFinish
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.LocalSurvivalIrreducible

/-!
# A local rate above one at an irreducible mean matrix forces survival, productive or not

For a proper strictly positive law `Q` with irreducible mean matrix `M_Q` and local rate
`ρ_loc(o) > 1` at a rule `o`, the finishing probability `q(R)` is below one at every rule, and some
finite set of rules, read with its own rows, already fails to finish from one of its rules. No
productive skeleton is asked; the first statement on a productive one is in
`PricedGrammars.Countable.LocalSurvivalIrreducible`. Off a
productive skeleton some rule has `q = 0`
(`CountableSkeleton.IsPositiveLaw.productive_iff_forall_extinctionVector_pos`), and a finishing
probability one at any rule would spread to it along the references by irreducibility; and where
the finite sub-skeleton has a rule with finishing probability `0` the finite witness is immediate.

## Main results

* `CountableSkeleton.exists_finset_extinctionVector_componentSkeleton_lt_one_of_one_lt_localRate`
  — any proper law (no strict positivity, no productive skeleton), `ρ_loc(o) > 1`: some finite
  set `F` of rules, read with its own rows, has finishing probability below one at a rule of `F`.
* `CountableSkeleton.extinctionVector_lt_one_of_one_lt_localRate_of_isPositiveLaw` — a strictly
  positive law with `M_Q` irreducible and `ρ_loc(o) > 1`: `q(R) < 1` at every rule.

## Modeling decisions

* The finite sub-skeleton is `CountableSkeleton.componentSkeleton F` at the restricted rows.
* Neither theorem asks a productive skeleton.

## Scope

* The local extinction probability at `{o}` (the other reading of local survival) is not treated
  here.
* No moment condition is asked; nothing is said at `ρ_loc(o) ≤ 1`.

## Tags

countable skeleton, local rate, local survival, finishing probability, irreducible, finite
sub-skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Local survival is witnessed by finitely many rules**, on every countable skeleton at every
proper law: if `ρ_loc(o) > 1`, some finite set `F` of rules, read with its own rows (references
leaving `F` dropped), has finishing probability below one at a rule of `F`. -/
theorem exists_finset_extinctionVector_componentSkeleton_lt_one_of_one_lt_localRate
    {Q : G.ProperLaw} {o : V} (hloc : 1 < G.localRate Q.rows o) :
    ∃ F : Finset V, ∃ R : (F : Set V),
      (G.componentSkeleton F).extinctionVector (fun R p => Q.rows R.1 p) R < 1 := by
  rw [localRate_eq, NonnegKernel.convergenceNorm_eq_iSup_truncation, lt_iSup_iff] at hloc
  obtain ⟨F, hF⟩ := hloc
  have ho : o ∈ F := by
    by_contra ho
    refine absurd hF (not_lt.2 (NonnegKernel.convergenceNorm_le_one fun n => ?_))
    cases n with
    | zero => rw [pow_zero, NonnegKernel.one_apply_self]
    | succ n =>
      rw [pow_succ', NonnegKernel.mul_apply]
      refine le_of_eq_of_le ?_ zero_le_one
      refine ENNReal.tsum_eq_zero.2 fun j => ?_
      simp [NonnegKernel.truncation, ho]
  let QA : (G.componentSkeleton F).ProperLaw := ⟨fun R => Q.productionLaw R.1⟩
  have hQA : QA.rows = fun R p => Q.rows R.1 p := rfl
  by_cases hpos : ∀ R, 0 < (G.componentSkeleton F).extinctionVector QA.rows R
  · have hrate : 1 < (G.componentSkeleton F).localRate QA.rows ⟨o, ho⟩ := by
      rw [localRate_eq, hQA, meanMatrix_componentSkeleton,
        NonnegKernel.convergenceNorm_restrict_eq_truncation]
      exact hF
    have hnfin : ¬ (G.componentSkeleton F).IsFinishing QA.rows := fun hfin =>
      absurd ((isFinishing_iff_forall_localRate_le_one_of_pos QA hpos).1 hfin ⟨o, ho⟩)
        (not_le.2 hrate)
    rw [IsFinishing, funext_iff, not_forall] at hnfin
    obtain ⟨R, hR⟩ := hnfin
    exact ⟨F, R, lt_of_le_of_ne (extinctionVector_le_one QA R) hR⟩
  · push Not at hpos
    obtain ⟨R, hR⟩ := hpos
    exact ⟨F, R, (nonpos_iff_eq_zero.1 hR).trans_lt zero_lt_one⟩

/-- **Local survival forces survival from every rule**, on every countable skeleton: for a strictly
positive law with `M_Q` irreducible and `ρ_loc(o) > 1`, `q(R) < 1` at every rule. Off a productive
skeleton some rule has `q = 0`, and `q(R) = 1` would spread to it by irreducibility. The productive
form is `CountableSkeleton.extinctionVector_lt_one_of_one_lt_localRate`. -/
theorem extinctionVector_lt_one_of_one_lt_localRate_of_isPositiveLaw {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (ho : 1 < G.localRate Q.rows o) (R : V) : G.extinctionVector Q.rows R < 1 := by
  by_cases hG : G.Productive
  · exact extinctionVector_lt_one_of_one_lt_localRate hG hQ hirr ho R
  · rw [hQ.productive_iff_forall_extinctionVector_pos] at hG
    push Not at hG
    obtain ⟨R₀, hR₀⟩ := hG
    refine lt_of_le_of_ne (extinctionVector_le_one Q R) fun h1 => ?_
    have hreach : G.Reach R R₀ := ((isIrreducible_meanMatrix_iff hQ).1 hirr R R₀).to_reflTransGen
    have := eq_one_of_reach_of_generatingMap_eq hQ (extinctionVector_le_one Q)
      (generatingMap_extinctionVector Q.rows) hreach h1
    rw [nonpos_iff_eq_zero.1 hR₀] at this
    exact zero_ne_one this

end CountableSkeleton

end PricedGrammars

end
