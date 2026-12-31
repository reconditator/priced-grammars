/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvivalRate

/-!
# Subcritical survival in class D

For a law `Q` on a countable skeleton, write `x_n(R) := 1 − T_Q^n(0)(R)`: one minus the mass of
the derivations from `R` of height at most `n` (`CountableSkeleton.heightMass_eq_iterate`), read
as the probability that a derivation from `R` has a node at depth `n`. This module reads the
countable-type subcritical survival law
(`MultitypeGaltonWatson.subcritical_survival_of_isDoeblin`) on the grammar: below Perron root one,
the projection `⟨u^pf, x_n⟩` behaves like `κ ρ_pf^n` with `κ > 0`, `x_n(R)` lies between two
multiples of `ρ_pf^n` uniformly in the rule, and `x_n / ρ_pf^n → κ v^pf` uniformly.

## Main results

* `PricedGrammars.CountableSkeleton.subcritical_survival_of_isDoeblin` — for a law on a skeleton
  with boundedly many references per production whose mean matrix has a bounded Perron vector `v^pf`
  with `ρ_pf < 1` and a Doeblin condition, and for a left eigenvector `u^pf M_Q = ρ_pf u^pf` with
  `⟨u^pf, v^pf⟩ = 1`: there is `κ ∈ (0, ∞)` with `⟨u^pf, x_n⟩ / ρ_pf^n → κ` (and `⟨u^pf, x_n⟩ ~ κ
  ρ_pf^n` in `ℝ`), constants `0 < c₁`, `c₂ < ∞` with `c₁ ρ_pf^n ≤ x_n(R) ≤ c₂ ρ_pf^n` at every rule
  and every `n`, and `x_n / ρ_pf^n → κ v^pf` uniformly over the rules, in `ℝ`.
* `PricedGrammars.CountableSkeleton.IsClassD.subcritical_survival` — the same for a law of class D
  with a bounded Perron vector of eigenvalue below one.

## Modeling decisions

* The law enters through its rows `Q.rows`; the generating map and the mean matrix of the
  skeleton are the marked generating map and mean matrix of the classical layer with the rows as
  masses and the reference multisets as count vectors (definitionally).
* `u^pf` is a hypothesis: a left eigenvector of the mean matrix at `ρ_pf`, normalised by
  `⟨u^pf, v^pf⟩ = 1`. Under the Doeblin condition it exists and is unique
  (`NonnegKernel.BoundedPerronVector.exists_transpose_smul_eq`,
  `NonnegKernel.BoundedPerronVector.eq_of_transpose_smul_eq`).
* The limit `κ` is existential; it is the infimum of `⟨u^pf, x_n⟩ / ρ_pf^n` and is determined by the
  first convergence.

## Scope

* Of class D only boundedly many references per production and the Doeblin condition are used,
  beside the bounded Perron vector: irreducibility and the finishing floor are not needed, so the
  first theorem is stated without them. The uniform two-sided bound and the projected limit do not
  use the Doeblin condition either
  (`MultitypeGaltonWatson.exists_mul_pow_le_one_sub_iterate_markGenFun_zero`,
  `MultitypeGaltonWatson.tendsto_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow`).
* Nothing is claimed at `ρ_pf ≥ 1`, and `κ` is not given in closed form.
* `x_n` is the tree-system quantity; its reading as the probability of a node at depth `n` under
  a law on infinite derivations is not a declaration here.

## Tags

countable skeleton, class D, subcritical, survival probability, Perron vector, Doeblin
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Subcritical survival on a countable skeleton**: for a law on a skeleton with boundedly many
references per production whose mean matrix has a bounded Perron vector `P` with `ρ_pf < 1` and
satisfies a Doeblin condition, and a left eigenvector `u M_Q = ρ_pf u` with `⟨u, v^pf⟩ = 1`, writing
`x_n = 1 − T_Q^n(0)`, there is `κ ∈ (0, ∞)` with `⟨u, x_n⟩ / ρ_pf^n → κ` and
`⟨u, x_n⟩ ~ κ ρ_pf^n`; constants `0 < c₁`, `c₂ < ∞` with `c₁ ρ_pf^n ≤ x_n(R) ≤ c₂ ρ_pf^n` at
every rule; and `x_n / ρ_pf^n → κ v^pf` uniformly over the rules. -/
theorem subcritical_survival_of_isDoeblin (Q : G.ProperLaw) (hb : G.HasBoundedRefs)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius < 1) {n : ℕ} {c : ℝ≥0∞}
    {𝔡 : PMF V} (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = P.radius • u)
    (hu1 : ∑' R, u R * P.vec R = 1) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ ≠ ⊤ ∧
      Filter.Tendsto
        (fun n => (∑' R, u R * (1 - (G.generatingMap Q.rows)^[n] 0 R)) / P.radius ^ n)
        Filter.atTop (nhds κ) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n => (∑' R, u R * (1 - (G.generatingMap Q.rows)^[n] 0 R)).toReal)
        (fun n => κ.toReal * P.radius.toReal ^ n) ∧
      (∃ c₁ c₂ : ℝ≥0∞, 0 < c₁ ∧ c₂ ≠ ⊤ ∧ ∀ n R,
        c₁ * P.radius ^ n ≤ 1 - (G.generatingMap Q.rows)^[n] 0 R ∧
          1 - (G.generatingMap Q.rows)^[n] 0 R ≤ c₂ * P.radius ^ n) ∧
      TendstoUniformly
        (fun N R => (1 - (G.generatingMap Q.rows)^[N] 0 R).toReal / P.radius.toReal ^ N)
        (fun R => κ.toReal * (P.vec R).toReal) Filter.atTop := by
  obtain ⟨bd, hbd⟩ := hb
  exact MultitypeGaltonWatson.subcritical_survival_of_isDoeblin (c := G.mult) Q.tsum_rows
    (bd := bd) (fun R p => hbd R p) P hρ hD hu hu1

/-- **Subcritical survival in class D**: for a law of class D, a bounded Perron vector `P` of its
mean matrix with `ρ_pf < 1` and a left eigenvector `u M_Q = ρ_pf u` with `⟨u, v^pf⟩ = 1`, the
conclusions of `PricedGrammars.CountableSkeleton.subcritical_survival_of_isDoeblin`. -/
theorem IsClassD.subcritical_survival {Q : G.ProperLaw} (hQ : G.IsClassD Q.rows)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius < 1) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = P.radius • u)
    (hu1 : ∑' R, u R * P.vec R = 1) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ ≠ ⊤ ∧
      Filter.Tendsto
        (fun n => (∑' R, u R * (1 - (G.generatingMap Q.rows)^[n] 0 R)) / P.radius ^ n)
        Filter.atTop (nhds κ) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n => (∑' R, u R * (1 - (G.generatingMap Q.rows)^[n] 0 R)).toReal)
        (fun n => κ.toReal * P.radius.toReal ^ n) ∧
      (∃ c₁ c₂ : ℝ≥0∞, 0 < c₁ ∧ c₂ ≠ ⊤ ∧ ∀ n R,
        c₁ * P.radius ^ n ≤ 1 - (G.generatingMap Q.rows)^[n] 0 R ∧
          1 - (G.generatingMap Q.rows)^[n] 0 R ≤ c₂ * P.radius ^ n) ∧
      TendstoUniformly
        (fun N R => (1 - (G.generatingMap Q.rows)^[N] 0 R).toReal / P.radius.toReal ^ N)
        (fun R => κ.toReal * (P.vec R).toReal) Filter.atTop := by
  obtain ⟨-, -, hb, -, n, c, 𝔡, hD⟩ := hQ
  exact subcritical_survival_of_isDoeblin Q hb P hρ hD hu hu1

end CountableSkeleton

end PricedGrammars
