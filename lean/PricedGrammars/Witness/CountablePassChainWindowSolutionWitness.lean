/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComparisonAtInfinity
public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import PricedGrammars.Countable.ChainFrozenWindow
import PricedGrammars.Witness.CountableGrowGreatestFixedPointWitness
import PricedGrammars.Witness.CountableGrowWitnessWindowReading

/-!
# Witness: window solutions at `1` reach the greatest fixed point without agreement at infinity

On the pass chain `R_n → a | ⟨R_{n+1}⟩^{bs}` at the equal shares `1/2` and the charge `passCharge c`
(pass production `c^{−n}`, stop `1`), with `bs ≥ 2` and `c > 0`: every family of window solutions
held at the constant `1` on the tails `{R_n : n ≥ N}` converges at `R_0` to the greatest fixed point
as `N → ∞`, while the constant `1` does not agree with the greatest fixed point at infinity.
Agreement at infinity is therefore not necessary for the window solutions to read the greatest fixed
point.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_windowSolution_gfp_not_agreeAtInfinity`
  — at `0 < c` and `2 ≤ bs`: every family `y N` of fixed points of the layer operator held at `1`
  on `Set.Ici N` has `y N 0 → x^⊤(R_0)`, and `¬ AgreeAtInfinity 1 x^⊤`.

## Modeling decisions

* The window solutions are any fixed points `y N` of `layerPhiAtShares` held at `1` on
  `Set.Ici N`; no finiteness or positivity of `y N` is asked. On a chain each one equals, at
  `R_0`, the `N`-th iterate of the pricing map from `1`
  (`chain_layerPhiAtShares_eq_self_apply_zero`), which converges to the greatest fixed point
  (`tendsto_iterate_one_gfp`).
* The greatest fixed point is `OrderHom.gfp` of the charged operator at the shares.

## Scope

* One witness family (the pass chain with `bs ≥ 2`, the equal shares, `passCharge c`); no general
  statement is made here.

## Tags

witness, countable skeleton, pass/stop chain, window, greatest fixed point
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

/-- **Window solutions at `1` reach the greatest fixed point, which does not agree with `1` at
infinity**: on the pass chain with `bs ≥ 2` references at the equal shares and the charge
`passCharge c`, `c > 0`, every family of fixed points of the layer operator held at `1` on
`{R_n : n ≥ N}` converges at `R_0` to the greatest fixed point, and the constant `1` does not
agree with the greatest fixed point at infinity. -/
theorem tendsto_windowSolution_gfp_not_agreeAtInfinity {c : ℝ≥0} {bs : ℕ} (hc : 0 < c)
    (hbs : 2 ≤ bs) :
    (∀ y : ℕ → ℕ → ℝ≥0∞,
      (∀ N, (passChain bs).layerPhiAtShares (passCharge c) halfShares (Set.Ici N) 1 (y N) = y N) →
      Tendsto (fun N => y N 0) atTop
        (𝓝 (OrderHom.gfp ((passChain bs).chargedPhiAtShares (passCharge c) halfShares) 0))) ∧
    ¬ AgreeAtInfinity 1
      (OrderHom.gfp ((passChain bs).chargedPhiAtShares (passCharge c) halfShares)) :=
  ⟨fun _ hy => (tendsto_iterate_one_gfp hc.ne' (by omega) 0).congr
      fun N => (chain_layerPhiAtShares_eq_self_apply_zero _ _ (hy N)).symm,
    not_agreeAtInfinity_one_gfp_of_two_le hc.ne' hbs⟩

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
