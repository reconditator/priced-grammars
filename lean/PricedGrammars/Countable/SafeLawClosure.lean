/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.ConvergenceNormSemicontinuity

/-!
# Limits of safe laws row by row have local rate at most one

Laws converge in the product topology when every row converges production by production:
`Q_t(p|R) → Q(p|R)`. The mean matrix `M_Q(R, S) = Σ_p Q(p|R)·c_p(S)` is then at most the lower
limit of the mean matrices of `Q_t` (Fatou), and so is every power of it. A safe law has finite
expected size, hence local rate at most one at every rule; the local rate at most one passes to
lower limits of the kernel. So every law in the closure of the safe laws, in the product
topology, has local rate at most one at every rule: the closure of the safe laws lies inside
`{ρ_loc ≤ 1}`.

## Main results

* `CountableSkeleton.meanMatrix_le_liminf_of_tendsto` — row-by-row convergence gives
  `M_Q ≤ liminf M_{Q_t}` entrywise; any row functions.
* `CountableSkeleton.localRate_le_one_of_expectedSize_ne_top` — finite expected size at `o` gives
  `ρ_loc(o) ≤ 1`; any row function.
* `CountableSkeleton.localRate_le_one_of_tendsto_rows` — row-by-row convergence and eventually
  `ρ_loc(Q_t, o) ≤ 1` give `ρ_loc(Q, o) ≤ 1`.
* `CountableSkeleton.localRate_le_one_of_tendsto_rows_of_isSafeLaw` — a row-by-row limit of safe
  laws has local rate at most one at every rule.

## Modeling decisions

* The product topology is read through filters: a family `Q_t` along a filter `l` with
  `Q_t(p|R) → Q(p|R)` for every rule and production; sequences are the case `l = atTop` on `ℕ`.
  Since rules and productions are countable, the product topology on rows is metrizable and its
  closure is the sequential closure, so this is the closure.

## Scope

* Only the inclusion of the closure of the safe laws in `{ρ_loc ≤ 1}` is proved, on every
  countable skeleton, with no irreducibility, positivity or finiteness hypothesis. The reverse
  inclusion (every irreducible strictly positive law with `ρ_loc ≤ 1` is a row-by-row limit of
  safe laws) is not proved here.

## Tags

countable skeleton, product topology, safe law, local rate, closure, lower semicontinuity
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {β : Type*} {l : Filter β}

/-- **Row-by-row convergence bounds the mean matrix by the lower limit**: if
`Q_t(p|R) → Q(p|R)` for every rule and production, then `M_Q(R, S) ≤ liminf_t M_{Q_t}(R, S)`. -/
theorem meanMatrix_le_liminf_of_tendsto [l.NeBot] {Qt : β → ∀ R, G.Production R → ℝ≥0∞}
    {Q : ∀ R, G.Production R → ℝ≥0∞} (h : ∀ R p, Tendsto (fun t => Qt t R p) l (𝓝 (Q R p)))
    (R S : V) : G.meanMatrix Q R S ≤ liminf (fun t => G.meanMatrix (Qt t) R S) l := by
  simp_rw [meanMatrix_apply]
  calc ∑' p, Q R p * ((G.mult R p) S : ℝ≥0∞)
      = ∑' p, liminf (fun t => Qt t R p * ((G.mult R p) S : ℝ≥0∞)) l :=
        tsum_congr fun p => ((ENNReal.Tendsto.mul_const (h R p)
          (Or.inr (ENNReal.natCast_ne_top _))).liminf_eq).symm
    _ ≤ _ := ENNReal.tsum_liminf_le_liminf_tsum _

/-- **Finite expected size bounds the local rate by one**: `expectedSize(o) < ∞` gives
`ρ_loc(o) ≤ 1`; any row function. -/
theorem localRate_le_one_of_expectedSize_ne_top {Q : ∀ R, G.Production R → ℝ≥0∞} {o : V}
    (h : G.expectedSize Q o ≠ ⊤) : G.localRate Q o ≤ 1 := by
  rw [localRate_eq]
  exact NonnegKernel.convergenceNorm_le_one_of_potential_ne_top h

/-- **A local rate at most one survives row-by-row limits**: if `Q_t(p|R) → Q(p|R)` for every
rule and production and eventually `ρ_loc(Q_t, o) ≤ 1`, then `ρ_loc(Q, o) ≤ 1`. -/
theorem localRate_le_one_of_tendsto_rows [l.NeBot] {Qt : β → ∀ R, G.Production R → ℝ≥0∞}
    {Q : ∀ R, G.Production R → ℝ≥0∞} (h : ∀ R p, Tendsto (fun t => Qt t R p) l (𝓝 (Q R p)))
    {o : V} (hρ : ∀ᶠ t in l, G.localRate (Qt t) o ≤ 1) : G.localRate Q o ≤ 1 := by
  rw [localRate_eq]
  refine NonnegKernel.convergenceNorm_le_one_of_le_liminf (meanMatrix_le_liminf_of_tendsto h) ?_
  filter_upwards [hρ] with t ht
  rwa [← localRate_eq]

/-- **The closure of the safe laws lies in `{ρ_loc ≤ 1}`**: a row-by-row limit of safe laws has
local rate at most one at every rule. -/
theorem localRate_le_one_of_tendsto_rows_of_isSafeLaw [l.NeBot] {Qt : β → G.ProperLaw}
    {Q : G.ProperLaw} (h : ∀ R p, Tendsto (fun t => (Qt t).rows R p) l (𝓝 (Q.rows R p)))
    (hs : ∀ᶠ t in l, G.IsSafeLaw (Qt t)) (o : V) : G.localRate Q.rows o ≤ 1 :=
  localRate_le_one_of_tendsto_rows h
    (hs.mono fun _ ht => localRate_le_one_of_expectedSize_ne_top (ht.2 o))

end CountableSkeleton

end PricedGrammars
