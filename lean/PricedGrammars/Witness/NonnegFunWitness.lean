/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Pricing.MeanShapeForcing
public import PricedGrammars.Witness.FreeExitWitness
public import PricedGrammars.Witness.UnnormalizedSharePricingWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.DerivationLaw.Visitation.AdditiveInstances

/-!
# Witnesses: where the fixed point at a nonnegative function in place of the charge stops

The statement bounded here is the one of
`Skeleton.existsUnique_pos_isNonnegFixedPoint_of_nonneg` and
`Skeleton.existsUnique_isNonnegFixedPoint_pricingOutput_of_nonneg`: for `γ ≥ 0` on a
productive skeleton, positive at every production that references no rule, at a
share vector, the operator at shares has exactly one strictly positive fixed point, and the
pricing output there is proper, strictly positive and subcritical. Each witness below keeps all
but one hypothesis of that statement, or of a statement proved under a positive charge, and
shows a conclusion failing.

* **The size bound.** On `A → a⟨A⟩ | b` (`DiversityDivergence.stayExitGraph`) with `0` on the
  stay and `1` on the exit (`FreeExitWitness.stayFreeFun`), every hypothesis of the headline
  holds at every share vector `(2 − u, u)` (`stayFree_hypotheses`); the fixed point is `1`
  (`FreeExitWitness.isNonnegFixedPoint_stayFree_iff`) and the expected number of visits
  to `A`, which is the expected number of nodes, is `2/u` (`toReal_visits_stayFree`,
  `toReal_lintegral_nodeCount_stayFree`). Under a positive charge the expected number of nodes
  from a rule is at most its solved charge divided by the least charge
  (`Skeleton.PricedGrammar.toReal_lintegral_nodeCount_le_solvedCharge_div_leastCharge`); here
  no constant times the fixed point of the charged operator bounds it at every share vector
  (`not_exists_visits_le_stayFree`, `not_exists_lintegral_nodeCount_le_stayFree`).
* **The iteration from zero.** On the same skeleton and function, at every share vector, the
  first update from `0` is `2/u > 1` (`one_lt_chargedIter_stayFree`): the iteration from zero is
  not below the fixed point, which is a supersolution, so the conclusion of
  `ChargedSolveDynamics.chargedIter_le_of_isSupersolution` (stated at a positive charge) fails;
  and the supremum of the iterates from zero is not the fixed point
  (`chargedLfp_stayFree_ne`): every iterate lies in `[0, 2/u]`
  (`chargedPhiAtShares_stayFree_le` bounds one update), so the supremum is `2/u`
  (`chargedLfp_stayFree_eq`).
* **Productivity.** On the self-call `R → ⟨R⟩` (`UnnormalizedSharePricingWitness.selfLoop`, not
  productive) with `γ = 0` at the share vector `1`: the condition on productions that reference no
  rule holds vacuously. Every `a > 0` is a fixed point (`selfLoop_isNonnegFixedPoint_zero_of_pos`);
  this fact meets no vanishing term of the harmonic sum. Under the library's reading of a vanishing
  term (`0⁻¹ = 0`, `1/0 = 0`) the state `0` is a fixed point too
  (`selfLoop_isNonnegFixedPoint_zero_zero`), and the stopping rule run from `0` halts at every
  positive tolerance under every fair schedule (`selfLoop_halts_zero`). So uniqueness fails without
  productivity, and the existence-only-if-productive and halting-iff-productive conclusions of
  `ChargedSolveDynamics.exists_isNonnegFixedPoint_iff_and_unique` and
  `ChargedSolveDynamics.halts_iff_productive`, proved at a positive charge, fail at `γ = 0`.
* **Subnormalised shares.** On `A → a⟨A⟩ | b` with the stay-free function at the positive shares
  `(2, v)`, `v > 0`, which are not subnormalised, there is no fixed point
  (`not_exists_fixedPoint_stayFree_of_stay_two`, `not_isShareSubnormalized_stay_two`): without
  `Σ_p m_p ≤ n_R` existence fails here.
* **The boundary of the converse.** On `S → a | b` (`Skeleton.twoTerminalGraph`) with `0` on `a`
  and `1` on `b`, the production `a` references no rule and has value zero, and `2/m_b` is a
  strictly positive fixed point at all shares with `m_b > 0`
  (`twoTerminal_isNonnegFixedPoint_exitFree`,
  `twoTerminal_pos_isNonnegFixedPoint_exitFree`), while the pricing output gives `a`
  probability zero (`twoTerminal_pricingOutput_exitFree_zero`,
  `twoTerminal_not_isPositiveLaw_exitFree`): a strictly positive fixed point
  does not force the condition on productions that reference no rule, so the converse is stated
  with positive production charges at the fixed point.
* **The sign.** On `A → a⟨A⟩ | b` with `−1/2` on the stay and `1` on the exit, at equal shares,
  every hypothesis of the headline but `γ ≥ 0` holds (`stayNeg_hypotheses`, `isShareVector_one`,
  and the skeleton is that of `stayFree_hypotheses`) and there is no fixed point
  (`not_exists_fixedPoint_stayNeg`).

## Main results

* `NonnegFunWitness.stayFree_hypotheses`, `NonnegFunWitness.stayNeg_hypotheses` — the
  hypotheses of the headline that hold on `A → a⟨A⟩ | b` at the two functions.
* `NonnegFunWitness.toReal_visits_stayFree`, `NonnegFunWitness.not_exists_visits_le_stayFree`
  — the size from `A` is `2/u` at the fixed point `1`, unbounded over share vectors.
* `NonnegFunWitness.toReal_lintegral_nodeCount_stayFree`,
  `NonnegFunWitness.not_exists_lintegral_nodeCount_le_stayFree` — the same in the expected
  number of nodes.
* `NonnegFunWitness.one_lt_chargedIter_stayFree`,
  `NonnegFunWitness.chargedLfp_stayFree_ne` — the first update from `0` exceeds the
  fixed point; the supremum of the iterates from `0` is not the fixed point.
* `NonnegFunWitness.chargedPhiAtShares_stayFree_le`,
  `NonnegFunWitness.chargedLfp_stayFree_eq` — at a share vector one update of a state
  nonnegative at `A` lies in `[0, 2/u]`; the supremum of the iterates from `0` is `2/u`, greater
  than `1`.
* `NonnegFunWitness.selfLoop_isNonnegFixedPoint_zero_of_pos`,
  `NonnegFunWitness.selfLoop_isNonnegFixedPoint_zero_zero`,
  `NonnegFunWitness.selfLoop_halts_zero` — the non-productive self-call at `γ = 0`.
* `NonnegFunWitness.not_exists_fixedPoint_stayFree_of_stay_two` — no fixed point of the stay-free
  function at the shares `(2, v)`, `v > 0`, which are not subnormalised.
* `NonnegFunWitness.twoTerminal_isNonnegFixedPoint_exitFree`,
  `NonnegFunWitness.twoTerminal_not_isPositiveLaw_exitFree` — a strictly positive fixed point
  at which a production that references no rule has value zero.
* `NonnegFunWitness.twoTerminal_pos_isNonnegFixedPoint_exitFree`,
  `NonnegFunWitness.twoTerminal_pricingOutput_exitFree_zero` — for `m_b > 0` the constant
  `2/m_b` is positive and a fixed point; at all shares the pricing output there gives `a`
  probability zero.
* `NonnegFunWitness.not_exists_fixedPoint_stayNeg` — no fixed point with a negative value.

## Modeling decisions

* These witnesses locate a statement about the operator beyond the contract of the pricing,
  which requires a positive charge on every active production; they widen nothing that is
  priced. The function `γ` sits where the charge sits and takes the value zero (or, in one
  witness, a negative value) at named productions.
* Every law here is a pricing output at a fixed point; the shares enter as themselves.
* The size counted is the expected number of nodes of a derivation from `A`
  (`DerivationLaw.nodeCount`), the size of
  `Skeleton.PricedGrammar.toReal_lintegral_nodeCount_le_solvedCharge_div_leastCharge`; on this
  one-rule skeleton it equals the expected number of visits to `A` (`LawVisitation.visits`,
  read through the mean matrix of the output): both are `2/u` (`toReal_visits_stayFree`,
  `toReal_lintegral_nodeCount_stayFree`).
* The supremum of the iterates is `Skeleton.chargedLfp`, the supremum over `k` of the
  `k`-th iterate of the operator at shares from `0`. The output on `S → a | b` is stated at all
  shares; that `2/m_b` is a fixed point reads `m_b > 0`.

## Scope

Each witness is on one skeleton; no general converse (that a hypothesis is needed on every
skeleton) is claimed. The statements bounded, what holds and what fails:

* `Skeleton.existsUnique_pos_isNonnegFixedPoint_of_nonneg`. Without productivity: on
  `UnnormalizedSharePricingWitness.selfLoop` at `γ = 0` and the share vector `1` the other
  hypotheses hold
  (`selfLoop_noFreeDerivation_zero`, `selfLoop_isShareVector_one`;
  `UnnormalizedSharePricingWitness.selfLoop_not_productive`) and uniqueness fails
  (`selfLoop_isNonnegFixedPoint_zero_of_pos`). Without `0 ≤ γ`: on `A → a⟨A⟩ | b` with
  `−1/2` on the stay the others hold (`stayNeg_hypotheses`, `isShareVector_one`,
  `stayFree_hypotheses`) and existence fails (`not_exists_fixedPoint_stayNeg`).
* `Skeleton.existsUnique_isNonnegFixedPoint_of_noFreeDerivation`, without
  subnormalisation: at the positive shares `(2, v)` (`isUnnormalizedShares_stay_two`,
  `not_isShareSubnormalized_stay_two`; the rest by `stayFree_hypotheses`) existence fails
  (`not_exists_fixedPoint_stayFree_of_stay_two`).
* `Skeleton.isPositiveLaw_pricingOutput_of_noFreeDerivation` and the converse
  `Skeleton.exists_isNonnegFixedPoint_prodCharge_pos_iff`: on `S → a | b` with `0` on `a` and `1` on
  `b`, at shares with `m_b > 0`, a strictly positive fixed point exists
  (`twoTerminal_isNonnegFixedPoint_exitFree`) without the condition on productions that reference no
  rule, and the output there is not strictly positive (`twoTerminal_not_isPositiveLaw_exitFree`).
* At a positive charge, with `0` on the stay of `A → a⟨A⟩ | b` (positivity of the charge fails;
  the skeleton, the share vector and the fixed point `1` are as above):
  `Skeleton.PricedGrammar.toReal_lintegral_nodeCount_le_solvedCharge_div_leastCharge`, whose
  constant `1 / γ_min` does not depend on the share vector, fails in that form
  (`not_exists_lintegral_nodeCount_le_stayFree`);
  `ChargedSolveDynamics.chargedIter_le_of_isSupersolution` fails
  (`one_lt_chargedIter_stayFree`);
  `ChargedLfp.isNonnegFixedPoint_chargedLfp` fails
  (`chargedLfp_stayFree_ne`, `chargedLfp_stayFree_eq`, with
  `FreeExitWitness.isNonnegFixedPoint_stayFree_iff`).
* At a positive charge, on the self-call at `γ = 0` (the share vector `1`; positivity of
  the charge fails, and so does the tolerance bound `ε < γ_min` of the halting statement): the
  existence-iff-productive and uniqueness conclusions of
  `ChargedSolveDynamics.exists_isNonnegFixedPoint_iff_and_unique` fail
  (`selfLoop_isNonnegFixedPoint_zero_of_pos`), and the halting-iff-productive conclusion
  of `ChargedSolveDynamics.halts_iff_productive` fails (`selfLoop_halts_zero`).
* The facts on the self-call at the state `0` and the halting from `0` rest on the library's
  reading of a vanishing term; the fact at every `a > 0` does not.

## Tags

witness, charge, fixed point, share vector, size, iteration
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars
namespace NonnegFunWitness

open Skeleton DiversityDivergence FreeExitWitness UnnormalizedSharePricingWitness

/-! ### The stay-free function on `A → a⟨A⟩ | b` -/

/-- **The hypotheses hold.** On `A → a⟨A⟩ | b` the stay-free function is nonnegative,
the skeleton is productive, and the function is positive on the exit, the one production
that references no rule. -/
theorem stayFree_hypotheses :
    (∀ R p, 0 ≤ stayFreeFun R p) ∧ stayExitGraph.Productive ∧
      ∀ R p, (∀ S, stayExitGraph.mult R p S = 0) → 0 < stayFreeFun R p := by
  refine ⟨fun _ p => by fin_cases p <;> simp [stayFreeFun], stayExitGraph_productive,
    fun R p hp => ?_⟩
  fin_cases p
  · simpa using hp R
  · simp [stayFreeFun]

/-- On `A → a⟨A⟩ | b` at the stay-free function, the mean of the pricing output at the fixed point
`1` is half the share of the stay. -/
theorem meanMatrix_stayFree (m : stayExitGraph.ProdFun) :
    stayExitGraph.meanMatrix (stayExitGraph.pricingOutput stayFreeFun m fun _ => 1) 0 0
      = m 0 0 / 2 := by
  rw [pricingOutput_stayFree]
  simp [Skeleton.meanMatrix, stayExitGraph]

/-- **The size at the fixed point.** On `A → a⟨A⟩ | b` at the stay-free function, at every share
vector `(2 − u, u)` the expected number of visits to `A` from `A` under the pricing output at the
fixed point `1` is `2/u`. -/
theorem toReal_visits_stayFree {m : stayExitGraph.ProdFun} (hm : stayExitGraph.IsShareVector m) :
    (LawVisitation.visits (stayExitGraph.pricingOutput stayFreeFun m fun _ => 1) 0 0).toReal
      = 2 / m 0 1 := by
  obtain ⟨h0, h1, hsum⟩ := (isShareVector_iff m).mp hm
  rw [LawVisitation.toReal_visits (isProperLaw_pricingOutput_stayFree hm)
    (isSubcriticalLaw_pricingOutput_stayFree hm)]
  have hpow : ∀ k : ℕ, (stayExitGraph.meanMatrix
      (stayExitGraph.pricingOutput stayFreeFun m fun _ => 1) ^ k) 0 0 = (m 0 0 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, meanMatrix_stayFree, pow_succ]
  simp_rw [hpow]
  rw [tsum_geometric_of_lt_one (by positivity) (by linarith),
    show (1 : ℝ) - m 0 0 / 2 = m 0 1 / 2 by linarith, inv_div]

/-- **No size bound by the fixed point of the charged operator.** On `A → a⟨A⟩ | b` at the stay-free
function, no constant `C` has the expected number of visits to `A` from `A` at most `C` times the
fixed point `1` at every share vector. -/
theorem not_exists_visits_le_stayFree :
    ¬ ∃ C : ℝ, ∀ m : stayExitGraph.ProdFun, stayExitGraph.IsShareVector m →
      (LawVisitation.visits (stayExitGraph.pricingOutput stayFreeFun m fun _ => 1) 0 0).toReal
        ≤ C * 1 := by
  rintro ⟨C, hC⟩
  set u : ℝ := 1 / (|C| + 1) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by positivity)]; linarith [abs_nonneg C]
  let m : stayExitGraph.ProdFun := fun _ p => if p = 0 then 2 - u else u
  have hm : stayExitGraph.IsShareVector m :=
    (isShareVector_iff m).mpr ⟨by simp only [m, if_pos]; linarith, by simpa [m] using hu0,
      by simp [m]⟩
  have := hC m hm
  rw [toReal_visits_stayFree hm] at this
  simp only [m, show (1 : Fin 2) ≠ 0 from by decide, if_false, mul_one] at this
  rw [hu, div_div_eq_mul_div, div_one] at this
  linarith [le_abs_self C, abs_nonneg C]

/-- **The expected number of nodes at the fixed point.** On `A → a⟨A⟩ | b` at the stay-free
function, at every share vector `(2 − u, u)` the expected number of nodes of a derivation from `A`
under the pricing output at the fixed point `1` is `2/u`. -/
theorem toReal_lintegral_nodeCount_stayFree {m : stayExitGraph.ProdFun}
    (hm : stayExitGraph.IsShareVector m) :
    (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂stayExitGraph.derivationMeasure
      (stayExitGraph.pricingOutput stayFreeFun m fun _ => 1)
      (isProperLaw_pricingOutput_stayFree hm) 0).toReal = 2 / m 0 1 := by
  rw [← expectedCharge_unitCharge_eq_toReal_lintegral_nodeCount _ _
    (isSubcriticalLaw_pricingOutput_stayFree hm),
    LawVisitation.expectedCharge_eq_sum_visits_pricedAvg (isProperLaw_pricingOutput_stayFree hm)
      (isSubcriticalLaw_pricingOutput_stayFree hm),
    Fin.sum_univ_one, (LawVisitation.tsum_prob_mul_nodeCount_eq_sum_visits
    (isProperLaw_pricingOutput_stayFree hm) 0).1 0, mul_one, toReal_visits_stayFree hm]

/-- **No node-count bound by the fixed point of the charged operator.** On `A → a⟨A⟩ | b` at the
stay-free function, no constant `C` has the expected number of nodes from `A` at most `C` times the
fixed point `1` at every share vector. -/
theorem not_exists_lintegral_nodeCount_le_stayFree :
    ¬ ∃ C : ℝ, ∀ (m : stayExitGraph.ProdFun) (hm : stayExitGraph.IsShareVector m),
      (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂stayExitGraph.derivationMeasure
        (stayExitGraph.pricingOutput stayFreeFun m fun _ => 1)
        (isProperLaw_pricingOutput_stayFree hm) 0).toReal ≤ C * 1 := by
  rintro ⟨C, hC⟩
  refine not_exists_visits_le_stayFree ⟨C, fun m hm => ?_⟩
  rw [toReal_visits_stayFree hm, ← toReal_lintegral_nodeCount_stayFree hm]
  exact hC m hm

/-- On `A → a⟨A⟩ | b` at the stay-free function, the operator at shares at the state `0` is `2/m_b`,
`m_b` the share of the exit. -/
theorem chargedPhiAtShares_stayFree_zero (m : stayExitGraph.ProdFun) :
    stayExitGraph.chargedPhiAtShares stayFreeFun m 0 0 = 2 / m 0 1 := by
  simp [chargedPhiAtShares, prodCharge, Fin.sum_univ_two, Skeleton.n, stayFreeFun]

/-- **The first update overshoots.** On `A → a⟨A⟩ | b` at the stay-free function, at every share
vector the first Jacobi update from `0` exceeds the fixed point `1`. -/
theorem one_lt_chargedIter_stayFree {m : stayExitGraph.ProdFun}
    (hm : stayExitGraph.IsShareVector m) :
    1 < stayExitGraph.chargedIter stayFreeFun m (fun _ => Finset.univ) 0 1 0 := by
  obtain ⟨h0, h1, hsum⟩ := (isShareVector_iff m).mp hm
  rw [chargedIter_succ, if_pos (Finset.mem_univ _), chargedIter_zero,
    chargedPhiAtShares_stayFree_zero, lt_div_iff₀ h1]
  linarith

/-- **The supremum of the iterates from zero is not the fixed point.** On `A → a⟨A⟩ | b` at the
stay-free function, at every share vector the from-zero solve `Skeleton.chargedLfp` differs from the
fixed point `1`. -/
theorem chargedLfp_stayFree_ne {m : stayExitGraph.ProdFun}
    (hm : stayExitGraph.IsShareVector m) :
    stayExitGraph.chargedLfp stayFreeFun m ≠ fun _ => 1 := by
  intro h
  have h1 := congrFun h 0
  rw [chargedLfp_apply] at h1
  by_cases hb : BddAbove (Set.range fun k : ℕ =>
      ((stayExitGraph.chargedPhiAtShares stayFreeFun m)^[k] 0) 0)
  · have hle := le_ciSup hb 1
    rw [h1, Function.iterate_one] at hle
    have hlt := one_lt_chargedIter_stayFree hm
    rw [chargedIter_succ, if_pos (Finset.mem_univ _), chargedIter_zero] at hlt
    linarith
  · rw [Real.iSup_of_not_bddAbove hb] at h1
    exact zero_ne_one h1

/-- On `A → a⟨A⟩ | b` at the positive shares `(2, v)` the stay-free function has no fixed point. -/
theorem not_exists_fixedPoint_stayFree_of_stay_two {v : ℝ} (hv : 0 < v) :
    ¬ ∃ Γ, stayExitGraph.IsNonnegFixedPoint stayFreeFun
      (fun _ p => if p = 0 then 2 else v) Γ := by
  rintro ⟨Γ, h0, hfix⟩
  have h := hfix 0
  simp only [chargedPhiAtShares, prodCharge] at h
  simp only [Skeleton.n, stayExitGraph, Fin.isValue, Fintype.card_fin, Nat.cast_ofNat,
    stayFreeFun, Finset.univ_unique, Fin.default_eq_zero, Nat.cast_ite, Nat.cast_one,
    CharP.cast_eq_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_singleton,
    Finset.sum_const_zero, Fin.sum_univ_two, ↓reduceIte, zero_add, one_ne_zero, add_zero, inv_one,
    mul_one] at h
  rcases (h0 0).lt_or_eq with hpos | hz
  · field_simp at h
    nlinarith
  · rw [← hz] at h
    simp at h
    linarith

/-- The shares `(2, v)`, `v > 0`, of `A → a⟨A⟩ | b` are positive. -/
theorem isUnnormalizedShares_stay_two {v : ℝ} (hv : 0 < v) :
    stayExitGraph.IsUnnormalizedShares (fun _ p => if p = 0 then 2 else v) := fun _ p => by
  change 0 < if p = 0 then (2 : ℝ) else v
  split_ifs <;> positivity

/-- The shares `(2, v)`, `v > 0`, of `A → a⟨A⟩ | b` are not subnormalised. -/
theorem not_isShareSubnormalized_stay_two {v : ℝ} (hv : 0 < v) :
    ¬ stayExitGraph.IsShareSubnormalized (fun _ p => if p = 0 then 2 else v) := fun h => by
  have := h 0
  simp [Fin.sum_univ_two, Skeleton.n] at this
  linarith

/-! ### The non-productive self-call at `γ = 0` -/

/-- On the self-call with `γ = 0` the condition on productions that reference no rule holds
vacuously. -/
theorem selfLoop_noFreeDerivation_zero : selfLoop.NoFreeDerivation (fun _ _ => 0) :=
  (noFreeDerivation_iff _).mpr fun _ _ h => by simpa using h ()

/-- The constant `1` is a share vector of the self-call. -/
theorem selfLoop_isShareVector_one : selfLoop.IsShareVector (fun _ _ => 1) :=
  ⟨fun _ _ => one_pos, fun _ => by simp [Skeleton.n]⟩

/-- **Every strictly positive constant is a fixed point.** On the non-productive self-call at
`γ = 0` and the share vector `1`, every `a > 0` is a fixed point; no vanishing term of the
harmonic sum is met. -/
theorem selfLoop_isNonnegFixedPoint_zero_of_pos {a : ℝ} (ha : 0 < a) :
    selfLoop.IsNonnegFixedPoint (fun _ _ => 0) (fun _ _ => 1) (fun _ => a) := by
  refine ⟨fun _ => ha.le, fun R => ?_⟩
  simp [chargedPhiAtShares, prodCharge, Skeleton.n]

/-- **The state `0` is a fixed point under the library's reading.** On the self-call at `γ = 0`
and the share vector `1`, the harmonic sum at `0` is `1·0⁻¹`, read as `0`, and `1/0` is read as
`0`; so `0` is a fixed point. -/
theorem selfLoop_isNonnegFixedPoint_zero_zero :
    selfLoop.IsNonnegFixedPoint (fun _ _ => 0) (fun _ _ => 1) 0 := by
  refine ⟨fun _ => le_rfl, fun R => ?_⟩
  simp [chargedPhiAtShares, prodCharge, Skeleton.n]

/-- **The stopping rule halts from `0`.** On the self-call at `γ = 0` and the share vector `1`,
under the library's reading of a vanishing term, the stopping rule run from `0` under every fair
schedule halts at every positive tolerance. -/
theorem selfLoop_halts_zero (U : ℕ → Finset Unit) (hU : IsFair U) {ε : ℝ} (hε : 0 < ε) :
    selfLoop.Halts (fun _ _ => 0) (fun _ _ => 1) U 0 ε := by
  have hconst : selfLoop.chargedIter (fun _ _ => 0) (fun _ _ => 1) U 0 = fun _ => 0 := by
    funext t
    exact chargedIter_of_isNonnegFixedPoint selfLoop_isNonnegFixedPoint_zero_zero
      U t
  refine ChargedSolveDynamics.halts_of_tendsto hU (x := 0) ?_ hε
  rw [hconst]
  exact tendsto_const_nhds

/-! ### A production that references no rule, with value zero, on `S → a | b` -/

/-- **A strictly positive fixed point without the condition.** On `S → a | b` with `0` on `a` and
`1` on `b`, at shares with `m_b > 0`, the constant `2/m_b` is a fixed point. -/
theorem twoTerminal_isNonnegFixedPoint_exitFree {m : twoTerminalGraph.ProdFun}
    (h1 : 0 < m 0 1) :
    twoTerminalGraph.IsNonnegFixedPoint (fun _ p => if p = 0 then 0 else 1) m
      (fun _ => 2 / m 0 1) := by
  refine ⟨fun _ => by positivity, fun R => ?_⟩
  fin_cases R
  simp [chargedPhiAtShares, prodCharge, Fin.sum_univ_two, Skeleton.n]

/-- **The output is not strictly positive.** On `S → a | b` with `0` on `a` and `1` on `b`, at all
shares `m`, the pricing output at the constant `2/m_b` gives the production `a` probability zero
(`NonnegFunWitness.twoTerminal_pricingOutput_exitFree_zero`). -/
theorem twoTerminal_not_isPositiveLaw_exitFree (m : twoTerminalGraph.ProdFun) :
    ¬ twoTerminalGraph.IsPositiveLaw
      (twoTerminalGraph.pricingOutput (fun _ p => if p = 0 then 0 else 1) m (fun _ => 2 / m 0 1)) :=
  fun h => by
    have := h 0 0
    simp [pricingOutput_apply, prodCharge] at this

/-! ### A negative value on the stay -/

/-- On `A → a⟨A⟩ | b` with `−1/2` on the stay and `1` on the exit, the function is positive on the
exit, the one production that references no rule, and negative on the stay. -/
theorem stayNeg_hypotheses :
    (∀ R p, (∀ S, stayExitGraph.mult R p S = 0) →
      0 < (fun _ p => if p = 0 then (-1 / 2 : ℝ) else 1 : stayExitGraph.ProdFun) R p) ∧
      (fun _ p => if p = 0 then (-1 / 2 : ℝ) else 1 : stayExitGraph.ProdFun) 0 0 < 0 := by
  refine ⟨fun R p hp => ?_, by norm_num⟩
  fin_cases p
  · simpa using hp R
  · simp

/-- **No fixed point with a negative value.** On `A → a⟨A⟩ | b` with `−1/2` on the stay and `1`
on the exit, at the equal shares, the operator at shares has no fixed point. -/
theorem not_exists_fixedPoint_stayNeg :
    ¬ ∃ Γ, stayExitGraph.IsNonnegFixedPoint (fun _ p => if p = 0 then -1 / 2 else 1)
      (fun _ _ => 1) Γ := by
  rintro ⟨Γ, h0, hfix⟩
  have h := hfix 0
  simp only [chargedPhiAtShares, prodCharge] at h
  simp only [Skeleton.n, stayExitGraph, Fin.isValue, Fintype.card_fin, Nat.cast_ofNat,
    Finset.univ_unique, Fin.default_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_singleton, Finset.sum_const_zero,
    Fin.sum_univ_two, ↓reduceIte, one_ne_zero, add_zero, inv_one] at h
  set y : ℝ := -1 / 2 + Γ 0 with hy
  have hΓ : Γ 0 = y + 1 / 2 := by rw [hy]; ring
  rw [hΓ] at h
  by_cases hy0 : y = 0
  · rw [hy0, inv_zero, zero_add, div_one] at h
    norm_num at h
  have hd : y⁻¹ + 1 = (1 + y) / y := by field_simp
  rw [hd, div_div_eq_mul_div] at h
  by_cases hy1 : 1 + y = 0
  · have hy' : y = -1 := by linarith
    rw [hy'] at h
    norm_num at h
  · rw [div_eq_iff hy1] at h
    nlinarith [sq_nonneg (y - 1 / 4)]

/-- The equal shares are a share vector of `A → a⟨A⟩ | b`. -/
theorem isShareVector_one : stayExitGraph.IsShareVector (fun _ _ => 1) :=
  (isShareVector_iff _).mpr ⟨one_pos, one_pos, by norm_num⟩

/-- **The output gives `a` probability zero.** On `S → a | b` with `0` on `a` and `1` on `b`, at
all shares `m`, the pricing output at the constant `2/m_b` gives the production `a` probability
zero. -/
theorem twoTerminal_pricingOutput_exitFree_zero (m : twoTerminalGraph.ProdFun) :
    twoTerminalGraph.pricingOutput (fun _ p => if p = 0 then 0 else 1) m (fun _ => 2 / m 0 1) 0 0
      = 0 := by
  simp [pricingOutput_apply, prodCharge]

/-- **A strictly positive fixed point.** On `S → a | b` with `0` on `a` and `1` on `b`, for
`m_b > 0` the constant `2/m_b` is positive and a fixed point of the operator at shares. -/
theorem twoTerminal_pos_isNonnegFixedPoint_exitFree {m : twoTerminalGraph.ProdFun}
    (h1 : 0 < m 0 1) :
    0 < 2 / m 0 1 ∧
      twoTerminalGraph.IsNonnegFixedPoint (fun _ p => if p = 0 then 0 else 1) m
        (fun _ => 2 / m 0 1) :=
  ⟨div_pos two_pos h1, twoTerminal_isNonnegFixedPoint_exitFree h1⟩

/-- **One update stays in `[0, 2/u]`.** On `A → a⟨A⟩ | b` at the stay-free function, at a share
vector `(2 − u, u)`, one update of a state nonnegative at `A` lies between `0` and `2/u`. -/
theorem chargedPhiAtShares_stayFree_le {m : stayExitGraph.ProdFun}
    (hm : stayExitGraph.IsShareVector m) (x : Fin 1 → ℝ) (hx : 0 ≤ x 0) :
    0 ≤ stayExitGraph.chargedPhiAtShares stayFreeFun m x 0 ∧
      stayExitGraph.chargedPhiAtShares stayFreeFun m x 0 ≤ 2 / m 0 1 := by
  obtain ⟨h0, h1, hsum⟩ := (isShareVector_iff m).mp hm
  have key : stayExitGraph.chargedPhiAtShares stayFreeFun m x 0
      = 2 / (m 0 0 * (x 0)⁻¹ + m 0 1) := by
    simp [chargedPhiAtShares, prodCharge, Fin.sum_univ_two, Skeleton.n, stayFreeFun,
      stayExitGraph]
  rw [key]
  have ha : 0 ≤ m 0 0 * (x 0)⁻¹ := mul_nonneg h0.le (inv_nonneg.mpr hx)
  exact ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)⟩

/-- **The supremum of the iterates from zero.** On `A → a⟨A⟩ | b` at the stay-free function, at
every share vector `(2 − u, u)`, the supremum of the iterates of the operator from `0` is `2/u`, and
it is greater than `1`, the fixed point. -/
theorem chargedLfp_stayFree_eq {m : stayExitGraph.ProdFun}
    (hm : stayExitGraph.IsShareVector m) :
    stayExitGraph.chargedLfp stayFreeFun m 0 = 2 / m 0 1 ∧
      1 < stayExitGraph.chargedLfp stayFreeFun m 0 := by
  obtain ⟨h0, h1, hsum⟩ := (isShareVector_iff m).mp hm
  have hit : ∀ k : ℕ, 0 ≤ ((stayExitGraph.chargedPhiAtShares stayFreeFun m)^[k] 0) 0 ∧
      ((stayExitGraph.chargedPhiAtShares stayFreeFun m)^[k] 0) 0 ≤ 2 / m 0 1 := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, by simp only [Function.iterate_zero, id, Pi.zero_apply]; positivity⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact chargedPhiAtShares_stayFree_le hm _ ih.1
  have hb : BddAbove (Set.range fun k : ℕ =>
      ((stayExitGraph.chargedPhiAtShares stayFreeFun m)^[k] 0) 0) :=
    ⟨2 / m 0 1, by rintro _ ⟨k, rfl⟩; exact (hit k).2⟩
  have heq : stayExitGraph.chargedLfp stayFreeFun m 0 = 2 / m 0 1 := by
    rw [chargedLfp_apply]
    refine le_antisymm (ciSup_le fun k => (hit k).2) ?_
    have := le_ciSup hb 1
    rwa [Function.iterate_one, chargedPhiAtShares_stayFree_zero] at this
  refine ⟨heq, ?_⟩
  rw [heq, lt_div_iff₀ h1]
  linarith

end NonnegFunWitness
end PricedGrammars
