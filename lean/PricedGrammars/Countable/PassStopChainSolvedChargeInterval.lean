/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSolvedChargeInterval
public import PricedGrammars.Countable.PassStopChainTwoSolvedCharges

/-!
# The solved charges of a pass/stop chain, as an interval of values at its first rule

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{k_n}` (`k_n ≥ 1`) at positive finite shares `m` (not
normalised: the share scale may exceed one) and a positive charge `γ`, a solved charge is read
off at `R_0`, and that reading describes the whole set of solved charges: it is an order
isomorphism from the solved charges onto the closed interval from the least fixed point's value
`Γ̄(R_0)` to the greatest fixed point's value `x^⊤(R_0)`. The interval is one point exactly when
the sum of the pass resistances or the sum of the stop conductances diverges.

## Main definitions

* `CountableSkeleton.passStopSolvedChargeOrderIso` — the reading at `R_0`, as an order
  isomorphism from the solved charges onto `[Γ̄(R_0), x^⊤(R_0)]`.

## Main results

* `CountableSkeleton.IsSolvedCharge.le_of_apply_zero_le_passStop` — two solved charges are ordered
  as their values at `R_0`: `x(R_0) ≤ y(R_0)` gives `x ≤ y` at every rule.
* `CountableSkeleton.IsSolvedCharge.le_iff_apply_zero_le_passStop` — the same as an iff.
* `CountableSkeleton.passStopSolvedChargeOrderIso_apply` — the isomorphism is the value at `R_0`.
* `CountableSkeleton.passStop_chargedLfp_apply_zero_eq_gfp_apply_zero_iff` — the interval is one
  point iff the sum of the pass resistances or the sum of the stop conductances diverges.

All under the pass/stop chain's standing hypotheses only: `k_n(a) = 0`, `k_n(p) ≥ 1`, shares
positive and finite at both productions, a positive charge.

## Modeling decisions

* **The chain and its units** are those of `PricedGrammars.Countable.PassStopChain` and
  `PricedGrammars.Countable.PassStopChainUniqueness`; the least and the greatest fixed points are
  `chargedLfp` and `OrderHom.gfp` of `chargedPhiAtShares`, both solved charges on every pass/stop
  chain (`isSolvedCharge_chargedLfp_passStop`, `isSolvedCharge_gfp_passStop`).
* **The set of solved charges** is the subtype `{x // IsSolvedCharge γ m x}` with the pointwise
  order; the interval is `Set.Icc` in `[0, ∞]`, whose two ends are finite and positive.
* **The case of a general chain.** The pass/stop chain is the chain `chain (fun _ => Bool) k`
  with a production referring to the next rule at every level, so the isomorphism is the case
  `P = fun _ => Bool` of `chainSolvedChargeOrderIso` (module
  `PricedGrammars.Countable.ChainSolvedChargeInterval`), with the two ends solved charges by
  `isSolvedCharge_chargedLfp_passStop` and `isSolvedCharge_gfp_passStop`. The order of
  `IsSolvedCharge.le_of_apply_zero_le_passStop` comes from the real inverse of the pricing step,
  which is increasing (`passStopUnstep_le_passStopUnstep`), applied level by level from `R_0`.

## Scope

* Only pass/stop chains: two productions per level, one terminal, one passing `k_n` times to the
  next level. Chains with several pass or stop productions per level are not covered.
* The description is by the value at `R_0`; the reading by a value at infinity (the limit of
  `x(R_n)` over the share product) is not stated here.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section PassStop

variable {k : ℕ → Bool → ℕ} {γ : ℕ → Bool → ℝ≥0} {m : ℕ → Bool → ℝ≥0∞}

/-- **The value at the start orders the solved charges**: on a pass/stop chain, if two solved
charges satisfy `x(R_0) ≤ y(R_0)`, then `x ≤ y` at every rule. By the increasing inverse of the
pricing step, level by level. Here the shares are positive and finite and the charge is positive. -/
theorem IsSolvedCharge.le_of_apply_zero_le_passStop (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x y : ℕ → ℝ≥0∞} (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hy : (chain (fun _ => Bool) k).IsSolvedCharge γ m y) (h0 : x 0 ≤ y 0) : x ≤ y := by
  have hA : ∀ n, 0 < (m n false).toReal / γ n false := fun n => by
    have := hγ n false
    have := ENNReal.toReal_pos (hm n false).1.ne' (hm n false).2
    positivity
  have hB : ∀ n, 0 < (m n true).toReal := fun n =>
    ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2
  have hD : ∀ n (z : ℕ → ℝ≥0∞), 0 < (γ n true : ℝ) + k n true * (z (n + 1)).toReal :=
    fun n z => by
      have := hγ n true
      positivity
  have hK : ∀ n, (0 : ℝ) < k n true := fun n => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hk1 n))
  have hreal : ∀ n, (x n).toReal ≤ (y n).toReal := by
    intro n
    induction n with
    | zero => exact ENNReal.toReal_mono (hy.ne_top 0) h0
    | succ n ih =>
      have hx' := toReal_passStop_eq hk hγ hm hx n
      have hy' := toReal_passStop_eq hk hγ hm hy n
      rw [← passStopUnstep_passStopStep (hA n) (hB n) (hK n).ne' (hD n x),
        ← passStopUnstep_passStopStep (hA n) (hB n) (hK n).ne' (hD n y), ← hx', ← hy']
      refine passStopUnstep_le_passStopUnstep (hA n) (hB n) (hK n) ?_ ih ?_
      · exact ENNReal.toReal_pos (hx.pos n).ne' (hx.ne_top n)
      · rw [hy']
        exact passStopStep_lt (hA n) (hB n) (hD n y)
  intro n
  exact (ENNReal.toReal_le_toReal (hx.ne_top n) (hy.ne_top n)).1 (hreal n)

/-- **Solved charges are ordered exactly as their values at the start**: on a pass/stop chain,
`x ≤ y` iff `x(R_0) ≤ y(R_0)`. Here the shares are positive and finite and the charge is positive.
-/
theorem IsSolvedCharge.le_iff_apply_zero_le_passStop (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x y : ℕ → ℝ≥0∞} (hx : (chain (fun _ => Bool) k).IsSolvedCharge γ m x)
    (hy : (chain (fun _ => Bool) k).IsSolvedCharge γ m y) : x ≤ y ↔ x 0 ≤ y 0 :=
  ⟨fun h => h 0, hx.le_of_apply_zero_le_passStop hk hk1 hγ hm hy⟩

/-- **The solved charges of a pass/stop chain as an interval**: reading a solved charge at `R_0`
is an order isomorphism from the solved charges onto the closed interval
`[Γ̄(R_0), x^⊤(R_0)]` between the least and the greatest fixed point's values. -/
def passStopSolvedChargeOrderIso (hk : ∀ n, k n false = 0) (hk1 : ∀ n, k n true ≠ 0)
    (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) :
    {x // (chain (fun _ => Bool) k).IsSolvedCharge γ m x} ≃o
      Set.Icc ((chain (fun _ => Bool) k).chargedLfp γ m 0)
        (((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp 0) :=
  chainSolvedChargeOrderIso hγ hm (fun n => ⟨true, hk1 n⟩)
    (isSolvedCharge_chargedLfp_passStop hk hγ hm) (isSolvedCharge_gfp_passStop hk hγ hm)

/-- The isomorphism `passStopSolvedChargeOrderIso` is the value at `R_0`. Here, on a pass/stop
chain, the shares are positive and finite and the charge is positive. -/
theorem passStopSolvedChargeOrderIso_apply (hk : ∀ n, k n false = 0) (hk1 : ∀ n, k n true ≠ 0)
    (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    (x : {x // (chain (fun _ => Bool) k).IsSolvedCharge γ m x}) :
    (passStopSolvedChargeOrderIso hk hk1 hγ hm x : ℝ≥0∞) = x.1 0 := rfl

/-- **The interval of a pass/stop chain is one point exactly when one sum diverges**: the least and
the greatest fixed point agree at `R_0` iff the sum of the pass resistances or the sum of the stop
conductances diverges. Here the shares are positive and finite and the charge is positive. -/
theorem passStop_chargedLfp_apply_zero_eq_gfp_apply_zero_iff (hk : ∀ n, k n false = 0)
    (hk1 : ∀ n, k n true ≠ 0) (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤) :
    (chain (fun _ => Bool) k).chargedLfp γ m 0 =
        ((chain (fun _ => Bool) k).chargedPhiAtShares γ m).gfp 0 ↔
      ¬ Summable (passStopPassResistance k γ m) ∨ ¬ Summable (passStopStopConductance k γ m) := by
  refine ⟨fun h => ?_, fun h => congrFun ((passStop_chargedLfp_eq_gfp_iff hk hk1 hγ hm).2 h) 0⟩
  by_contra hs
  rw [not_or, not_not, not_not] at hs
  exact (passStop_chargedLfp_lt_gfp hk hk1 hγ hm hs.1 hs.2).ne h

end PassStop

end CountableSkeleton

end PricedGrammars
