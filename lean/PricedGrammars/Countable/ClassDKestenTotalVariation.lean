/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenSummable
import PricedGrammars.Countable.ClassDLimitsFromPerronData

/-!
# Kesten's limit in total variation on a countable skeleton, with the series summable

On a countable skeleton with a proper law `Q`, the derivation tree from a rule `R` is the marked
branching process of `ProperLaw.productionArrayLaw`. For a bounded Perron vector `v` of the mean
matrix `M_Q` with a finite eigenvalue, the series over the count vectors `j`

    `Σ_j |Q_R(Z_k = j | a node at depth n) − ⟨j, v⟩ Q_R(Z_k = j) / v_R|`

is summable at every rule, depth `k` and depth `n`; so Kesten's limit in total variation
(`PricedGrammars.CountableSkeleton.kesten_limit_of_isDoeblin`) is a statement about a convergent
series, not about the value `0` a real `tsum` takes on a divergent family.

## Main results

* `PricedGrammars.CountableSkeleton.summable_abs_cond_generationVector_sub_of_boundedPerronVector`
  — a bounded Perron vector of `M_Q` with a finite eigenvalue: the family above is summable at
  every `R`, `k`, `n`; no condition on the number of references, no finishing floor, no Doeblin
  condition.
* `PricedGrammars.CountableSkeleton.kesten_limit_summable_of_isDoeblin` — under the hypotheses of
  `PricedGrammars.CountableSkeleton.kesten_limit_of_isDoeblin` (boundedly many references per
  production, a finishing floor, a Doeblin condition, a bounded Perron vector `M_Q v = v`,
  `uM_Q = u`, `⟨u, v⟩ = 1`): its three limits, with the total-variation series summable at every
  `n`.

## Modeling decisions

* The notation is that of `PricedGrammars.CountableSkeleton.kesten_limit_of_isDoeblin`: "a node at
  depth `n`" is `generation G.mult n R ω ≠ ∅`, conditioning is `ProbabilityTheory.cond` read
  through `Measure.real`, `Z_k` is `generationVector G.mult k R`, a count vector `V →₀ ℕ`.
* The tree law is the marked branching process with children counts `G.mult` and mark laws
  `Q.productionMeasure`, whose mean kernel is `G.meanMatrix Q.rows`
  (`PricedGrammars.CountableSkeleton.meanMatrix_offspringLaw_mult`).

## Scope

* The summability is stated for the generation vectors only; the root's production is a law on
  the productions of one rule and its limit is pointwise.
* The vector is a bounded Perron vector (finite and bounded below); other weightings are not
  treated here.

## Tags

countable skeleton, Kesten's tree, total variation, size-biased law, summability
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology MarkedGaltonWatson
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- **The total-variation series of Kesten's limit is summable**: for a bounded Perron vector `v`
of the mean matrix with a finite eigenvalue, at every rule `R` and depths `k`, `n`, the family
`j ↦ |Q_R(Z_k = j | a node at depth n) − ⟨j, v⟩ Q_R(Z_k = j) / v_R|` over the count vectors is
summable. -/
theorem summable_abs_cond_generationVector_sub_of_boundedPerronVector [Countable V]
    (Q : G.ProperLaw) (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius ≠ ⊤)
    (R : V) (k n : ℕ) :
    Summable fun j : V →₀ ℕ =>
      |(Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | generationVector G.mult k R ω = j} -
        (j.sum fun S i => (i : ℝ) * (P.vec S).toReal) *
          Q.productionArrayLaw.real {ω | generationVector G.mult k R ω = j} /
            (P.vec R).toReal| := by
  have hK := meanMatrix_offspringLaw_mult Q
  exact summable_abs_cond_generationVector_sub_perron measurableChildren_mult
    ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ _ R k

/-- **Kesten's limit with a summable total-variation series**: for a law on a skeleton with
boundedly many references per production, a finishing floor, a Doeblin condition for its mean matrix
`M_Q`, a bounded Perron vector `M_Q v = v` and `u M_Q = u` with `⟨u, v⟩ = 1`: given a node at depth
`n`, (1) `Q_R(Z_k = j | a node at depth n) → ⟨j, v⟩ Q_R(Z_k = j) / v_R` pointwise in `j`; (2) the
family `j ↦ |Q_R(Z_k = j | a node at depth n) − ⟨j, v⟩ Q_R(Z_k = j) / v_R|` is summable at every `n`
and its sum tends to `0`; (3) the root's production tends to the size-biased production law
`p ↦ Q(p|R) Σ_S c_p(S) v_S / v_R`. -/
theorem kesten_limit_summable_of_isDoeblin [Countable V] (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (hF : G.HasFinishingFloor Q.rows) {nD : ℕ} {cD : ℝ≥0∞}
    {𝔡 : PMF V} (hDn : (G.meanMatrix Q.rows).IsDoeblin nD cD 𝔡)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = u) (huv : ∑' R, u R * P.vec R = 1) :
    (∀ (R : V) (k : ℕ) (j : V →₀ ℕ),
      Tendsto (fun n => (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | generationVector G.mult k R ω = j}) atTop
        (𝓝 ((j.sum fun S i => (i : ℝ) * (P.vec S).toReal) *
          Q.productionArrayLaw.real {ω | generationVector G.mult k R ω = j} /
            (P.vec R).toReal))) ∧
    (∀ (R : V) (k : ℕ),
      (∀ n : ℕ, Summable fun j : V →₀ ℕ =>
        |(Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | generationVector G.mult k R ω = j} -
          (j.sum fun S i => (i : ℝ) * (P.vec S).toReal) *
            Q.productionArrayLaw.real {ω | generationVector G.mult k R ω = j} /
              (P.vec R).toReal|) ∧
      Tendsto (fun n => ∑' j : V →₀ ℕ,
        |(Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | generationVector G.mult k R ω = j} -
          (j.sum fun S i => (i : ℝ) * (P.vec S).toReal) *
            Q.productionArrayLaw.real {ω | generationVector G.mult k R ω = j} /
              (P.vec R).toReal|) atTop (𝓝 0)) ∧
    ∀ (R : V) (p : G.Production R),
      Tendsto (fun n => (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | ω [] R = p}) atTop
        (𝓝 ((Q.rows R p).toReal *
          ((G.mult R p).sum fun S i => (i : ℝ) * (P.vec S).toReal) / (P.vec R).toReal)) := by
  have h := kesten_limit_of_isDoeblin Q hb hF hDn P hρ hu huv
  have hρ' : P.radius ≠ ⊤ := by rw [hρ]; exact ENNReal.one_ne_top
  exact ⟨h.1, fun R k => ⟨fun n =>
    summable_abs_cond_generationVector_sub_of_boundedPerronVector Q P hρ' R k n, h.2.1 R k⟩,
    h.2.2⟩

end CountableSkeleton

end PricedGrammars
