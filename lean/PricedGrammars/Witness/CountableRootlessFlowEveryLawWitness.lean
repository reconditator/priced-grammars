/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableRootlessFlowWitness
import PricedGrammars.Countable.FinishedUsesFlow

/-!
# Witness: the rootless flow is the finished uses of no law at all

On the rootless-flow skeleton, the invariant function `ϰ_c` (`0` at the start, `c·2^n` at the `n`-th
rule) lies in the cone of finite invariant measures of the given law for every finite `c`, and is
nonzero for `c ≠ 0`. So, for `0 < c < ∞`, the flow `(Gr_Q(s, ·) + ϰ_c)·Q`, which conserves flow with
root mass `𝟙_s`, is the finished-derivation expected uses of no law on this skeleton, finishing or
not.

## Main results

* `PricedGrammars.CountableSkeleton.RootlessFlowWitness.invariantFn_mem_invariantMeasureCone` —
  `ϰ_c ∈ 𝒩_∞(Q)` for finite `c`.
* `PricedGrammars.CountableSkeleton.RootlessFlowWitness.invariantFn_ne_zero` — `ϰ_c ≠ 0` for
  `c ≠ 0`.
* `PricedGrammars.CountableSkeleton.RootlessFlowWitness.not_forall_tsum_useCount_eq_flow_all_laws`
  — for `0 < c < ∞` and every law `Q′`, the finished uses of `Q′` are not the flow.

## Modeling decisions

* The finished uses of a law are `Σ_τ Q′(τ)·N_p(τ)` over the finished derivations from the start;
  the law is read, nothing is formed from it.

## Scope

* Witness facts on this one skeleton and its given law only; the general statement is
  `CountableSkeleton.not_exists_tsum_derivMass_mul_useCount_eq_treeLawVisitation_add_mul`.

## Tags

witness, rootless flow, invariant measure, finished uses
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RootlessFlowWitness

/-- **The invariant function `ϰ_c` is a finite invariant measure** of the given law `rootlessLaw` on
the rootless-flow skeleton, for finite `c`. -/
theorem invariantFn_mem_invariantMeasureCone {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    invariantFn c ∈ rootlessSkeleton.invariantMeasureCone rootlessLaw.rows :=
  (mem_invariantMeasureCone_iff _).2 ⟨c, hc, rfl⟩

/-- The invariant function is nonzero for `c ≠ 0`. -/
theorem invariantFn_ne_zero {c : ℝ≥0∞} (hc0 : c ≠ 0) : invariantFn c ≠ 0 :=
  fun h => hc0 (by simpa [invariantFn] using congrFun h (some 0))

/-- **The flow is the finished uses of no law**: for `0 < c < ∞` and every law `Q′` on the skeleton,
finishing or not, the finished-derivation expected uses of `Q′` are not the flow
`(Gr_Q(s, ·) + ϰ_c)·Q`. Here `Q` is the given law `rootlessLaw`, `s` the start and `ϰ_c` the
invariant measure. -/
theorem not_forall_tsum_useCount_eq_flow_all_laws {c : ℝ≥0∞} (hc : c ≠ ⊤) (hc0 : c ≠ 0)
    (Q' : rootlessSkeleton.ProperLaw) :
    ¬ ∀ R (p : rootlessSkeleton.Production R), ∑' τ : rootlessSkeleton.Derivation none,
        rootlessSkeleton.derivMass Q'.rows τ * τ.useCount p = flow c R p := fun h =>
  not_exists_tsum_derivMass_mul_useCount_eq_treeLawVisitation_add_mul
    (invariantFn_mem_invariantMeasureCone hc) (invariantFn_ne_zero hc0)
        RootlessFlowWitness.treeLawVisitation_ne_top
    ⟨Q', h⟩

end RootlessFlowWitness

end CountableSkeleton

end PricedGrammars
