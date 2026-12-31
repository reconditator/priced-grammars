/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.TabooGapSurvivalRate

/-!
# The two-sided bound on the depth tail at a light-block law

At a law light-block at a rule `o` with boundedly many references per production and an irreducible
mean matrix, with `ρ_loc(o) < 1`, the probability `x_n(R) = 1 − T_Q^n(0)(R)` of a node at depth `n`
is of the exact order `ρ_loc(o)^n` at every rule `R`. The constants depend on the rule: on
`CountableSkeleton.HubClimbWitness.hubLaw`, a light-block law outside class D, no `c > 0` gives the
lower bound at every rule (`CountableSkeleton.HubClimbWitness.not_exists_uniform_lower_bound`).

## Main results

* `CountableSkeleton.IsLightBlock.exists_mul_pow_le_one_sub_iterate_generatingMap_zero` — the
  two-sided bound at every rule.

## Modeling decisions

* The generating map and the mean matrix are those of the marked branching mechanism,
  definitionally (`CountableSkeleton.generatingMap_eq_markGenFun`), so the statement is the
  classical one read on the skeleton.

## Scope

* A rule may have infinitely many productions; the law need not be strictly positive, and the
  leaf count of a block may have an infinite second moment. The convergence of
  `x_n(R)/ρ_loc(o)^n` is not stated.

## Tags

countable skeleton, light-block, depth tail, subcritical, survival probability
-/

public section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {Q : G.ProperLaw} {o : V}

/-- **The two-sided bound at every rule of a light-block law**: with at most `bd` references per
production, an irreducible mean matrix and `ρ_loc(o) < 1`, at every rule `R` some `c₁ > 0` and
`c₂ < ∞` have `c₁ ρ_loc(o)^n ≤ 1 − T_Q^n(0)(R) ≤ c₂ ρ_loc(o)^n` at every `n`. -/
theorem IsLightBlock.exists_mul_pow_le_one_sub_iterate_generatingMap_zero {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (h : G.IsLightBlock Q.rows o)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (h1 : G.localRate Q.rows o < 1) (R : V) :
    ∃ c₁ c₂ : ℝ≥0∞, 0 < c₁ ∧ c₂ ≠ ⊤ ∧ ∀ n,
      c₁ * G.localRate Q.rows o ^ n ≤ 1 - (G.generatingMap Q.rows)^[n] 0 R ∧
        1 - (G.generatingMap Q.rows)^[n] 0 R ≤ c₂ * G.localRate Q.rows o ^ n := by
  obtain ⟨d, hd⟩ := hK.exists_pow_apply_ne_zero R o
  obtain ⟨e, he⟩ := hK.exists_pow_apply_ne_zero o R
  obtain ⟨c₁, hc₁, hlow⟩ :=
    MultitypeGaltonWatson.exists_mul_pow_le_one_sub_iterate_markGenFun_zero_of_hasTabooGap
      (c := G.mult) Q.tsum_rows (bd := bd) (fun R p => hbd R p) h h1 hd
  obtain ⟨c₂, hc₂, hup⟩ :=
    MultitypeGaltonWatson.exists_one_sub_iterate_markGenFun_zero_le_mul_pow_of_hasTabooGap
      (c := G.mult) Q.tsum_rows (bd := bd) (fun R p => hbd R p) h he
  exact ⟨c₁, c₂, pos_iff_ne_zero.2 hc₁, hc₂, fun n => ⟨hlow n, hup n⟩⟩

end CountableSkeleton

end PricedGrammars
