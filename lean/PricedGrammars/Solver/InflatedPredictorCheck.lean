/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Solver.ResolveChange
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedRate
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.SolveSensitivity

/-!
# Every inflation of the first-order predictor passes the one-epoch check for small share steps

Fix a productive skeleton, a positive charge `γ` and a share vector `m`,
and let `Γ̄ = Γ̄_{γ,m}` be the from-zero solve. After a step of the shares `m → m'` the
first-order predictor `x_pred(m') = Γ̄ + dΓ̄` (`Skeleton.shareStepPredictor`) is offered to
the one-epoch check `Φ_{γ,m'}(x) ≤ x`. This module proves that every strictly inflated predictor
`(1 + a)·x_pred(m')`, `a > 0`, passes that check for every `m'` close enough to `m`.

## Main results

* `InflatedPredictor.eventually_isSupersolution_inflated_shareStepPredictor` — for every `a > 0`,
  on a neighbourhood of `m` (in the topology of production functions) the inflated predictor
  `(1 + a)·x_pred(m')` is a supersolution of `Φ_{γ,m'}`: nonnegative, and `Φ_{γ,m'}` of it is at
  most it. Hypotheses: productive, positive charge, `m` a share vector.

## Modeling decisions

* "A neighbourhood of `m`" is the filter `𝓝 m` on all production functions; the new shares `m'`
  are not assumed normalised or positive, so the share-vector reading is the restriction of the
  statement to share vectors `m'`.
* "Passes the one-epoch check" is `Skeleton.IsSupersolution γ m'`, which also asks for a
  nonnegative state.
* The charge `γ` is held fixed; only the shares move.
* The continuity of the predictor in the new shares at `m`, where it equals `Γ̄_{γ,m}`, is another
  module's lemma (`InflatedPredictor.continuousAt_shareStepPredictor` of `SolveSensitivity`),
  used here.

## Scope

* The neighbourhood is not made explicit: no radius in terms of `a`, the charge or the skeleton
  is stated.
* The inflation `a > 0` is needed for the argument: at `a = 0` the margin at `m' = m` is zero and
  nothing is claimed.
* The charge is fixed; a joint step of charge and shares is not treated here.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace PricedGrammars

namespace InflatedPredictor

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Every inflation of the predictor passes the one-epoch check for small share steps.** For every
`a > 0`, every production function `m'` near the share vector `m` makes the inflated first-order
predictor `(1 + a)·x_pred(m')` a supersolution of `Φ_{γ,m'}`. Here `G` is productive and `γ` a
positive charge. -/
theorem eventually_isSupersolution_inflated_shareStepPredictor (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {a : ℝ}
    (ha : 0 < a) :
    ∀ᶠ m' in 𝓝 m,
      G.IsSupersolution γ m' (fun R => (1 + a) * G.shareStepPredictor γ m m' R) := by
  set Γ := G.chargedLfp γ m with hΓdef
  have hfix : G.IsNonnegFixedPoint γ m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hfix
  obtain ⟨hcont, hpm⟩ := continuousAt_shareStepPredictor hG hγ hm.1
  -- the inflated predictor, as a map of the new shares
  set P : G.ProdFun → V → ℝ := fun m' R => (1 + a) * G.shareStepPredictor γ m m' R with hP
  have hPcont : ContinuousAt P m :=
    continuousAt_pi.2 fun R => continuousAt_const.mul ((continuous_apply R).continuousAt.comp hcont)
  have hPm : P m = fun R => (1 + a) * Γ R := by
    funext R; simp only [hP, hpm]; rfl
  -- the margin at `m' = m`
  have hmargin : ∀ R, G.chargedPhiAtShares γ m (fun R => (1 + a) * Γ R) R < (1 + a) * Γ R := by
    intro R
    have h1 := ChargedRate.chargedPhiAtShares_smul_fixedPoint_le_sub hγ hm.1 hfix
      (s := 1 + a) (by linarith) R
    have h2 : 0 < G.chargedPhiAtShares γ m 0 R :=
      chargedPhiAtShares_zero_pos hγ hm.1
    have : (1 + a - 1) * G.chargedPhiAtShares γ m 0 R > 0 := by
      simpa using mul_pos ha h2
    linarith
  -- joint continuity of the operator along the path `m' ↦ ((γ, m'), P m')`
  have hPhi : ∀ R, ContinuousAt (fun m' => G.chargedPhiAtShares γ m' (P m') R) m := by
    intro R
    have hq : ContinuousAt (fun m' : G.ProdFun => ((γ, m'), P m')) m :=
      (continuousAt_const.prodMk continuousAt_id).prodMk hPcont
    have hcm : ∀ (S : V) (p : G.Production S), 0 < G.prodCharge γ (P m) p := by
      intro S p
      refine ChargedSolveDynamics.prodCharge_pos hγ (fun T => ?_) p
      rw [hPm]; exact (mul_pos (by linarith) (hΓpos T)).le
    have han := ChargedSolveAnalytic.analyticAt_chargedPhiAtShares_apply
      (q₀ := ((γ, m), P m)) hcm hm.1 R
    have hg : ContinuousAt
        (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => G.chargedPhiAtShares q.1.1 q.1.2 q.2 R)
        ((fun m' : G.ProdFun => ((γ, m'), P m')) m) := han.continuousAt
    exact ContinuousAt.comp (f := fun m' : G.ProdFun => ((γ, m'), P m')) hg hq
  have hlt : ∀ R, ∀ᶠ m' in 𝓝 m, G.chargedPhiAtShares γ m' (P m') R < P m' R := by
    intro R
    have h1 := (hPhi R).tendsto
    have h2 := ((continuous_apply R).continuousAt.comp hPcont).tendsto
    refine h1.eventually_lt h2 ?_
    simp only [Function.comp_apply, hPm]
    exact hmargin R
  have hnn : ∀ R, ∀ᶠ m' in 𝓝 m, 0 < P m' R := by
    intro R
    have h2 := ((continuous_apply R).continuousAt.comp hPcont).tendsto
    refine h2.eventually (lt_mem_nhds ?_)
    simp only [Function.comp_apply, hPm]
    exact mul_pos (by linarith) (hΓpos R)
  filter_upwards [eventually_all.2 hlt, eventually_all.2 hnn] with m' h1 h2
  exact ⟨fun R => (h2 R).le, fun R => (h1 R).le⟩

end InflatedPredictor

end PricedGrammars
