/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableShareScaleAboveOneHaltingWitness
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint

/-!
# Witness: the least fixed point at a halting code is a solved charge, bracketed by the halt

The family `ShareScaleAboveOneHaltingWitness.haltCharge` runs the floor form of the continuum at
`c = 4` on the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` (shares
`SolvedChargeContinuumWitness.floorShares 4`, share scale `2` at every rule) until the code `e`
halts on input `0`, and charges both productions `4^{n+1}` from the first level at which it has. At
every code the least fixed point is a solved charge: finite and positive at every rule. At a code
that halts first at step `T`, write `Φ` for the charged operator of the floor form at `c = 4` and
`U` for the greatest fixed point at `R_0` of the pass/stop chain at `c = 4` and equal shares; then
`U ≤ (Φ^[T+1] ⊤)(R_0) ≤ Γ̄(R_0) ≤ (Φ^[T] ⊤)(R_0)`, so the value at `R_0` lies between two
consecutive iterates of the floor form from infinity, and it is at most `2` when `T ≥ 1`. The
infimum of the iterates from infinity at `R_0` is `U`, so the bracket closes on `U` as the halting
step grows.

## Main results

All in the witness namespace `PricedGrammars.CountableSkeleton.ShareScaleAboveOneHaltingWitness`.

* `isSolvedCharge_chargedLfp_haltCharge` — at every code the least fixed point is a solved
  charge.
* `gfp_zero_le_iterate_top_floor` — `U` is at most every iterate of the floor form from infinity at
  `R_0`.
* `iInf_iterate_top_floor_zero` — the infimum of those iterates at `R_0` is `U`.
* `iterate_top_succ_le_chargedLfp_haltCharge`, `chargedLfp_haltCharge_le_iterate_top` — at a
  code that halts first at step `T`, the two iterates from infinity of orders `T + 1` and `T`
  bracket the least fixed point at `R_0`.
* `chargedLfp_haltCharge_zero_mem` — the three inequalities together, at a halting code.
* `chargedLfp_haltCharge_zero_le_two` — at a code that has not halted within `0` steps the least
  fixed point at `R_0` is at most `2`.

## Modeling decisions

* **The first halting step** `T` is given by two hypotheses: `halted e 0 T = true` and
  `halted e 0 n = false` for every `n < T`; at a code that halts on `0` it exists
  (`HaltingChainWitness.exists_halted_iff`) and is unique.
* **The bracketing iterates** are those of the floor form's charged operator, a map that does not
  depend on the code; below level `T` the code's charge is the floor form's, so the least fixed
  point there follows the floor form's backward recurrence from its value at `R_T`, which lies
  between `(Φ ⊤)(R_T)` (at most `2κ_T`, the stop production's bound) and `∞`.

## Scope

This module is a witness: one hand-built chain grammar at one family of charges and one share
vector of share scale `2`; nothing here is a result about every admissible grammar. The value at
`R_0` at a halting code is bracketed, not computed in closed form. Uniqueness of the solved charge
at a halting code is not treated. The charges after the halt grow like `4^{n+1}`: a family with
bounded charges is not treated here.

## Tags

witness, countable skeleton, share scale, charge floor, solved charge, least fixed point,
halting problem
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ShareScaleAboveOneHaltingWitness

open SolvedChargeContinuumWitness HaltingChainWitness

/-- The charge read from a code is positive at every production. -/
theorem haltCharge_pos (e : Code) (n : ℕ) (b : Bool) : 0 < haltCharge e n b := by
  cases h : halted e 0 n
  · simpa [haltCharge, h] using floorCharge_pos (c := 4) (by norm_num) n b
  · simp [haltCharge, h]

/-- **At every code the least fixed point is a solved charge**: finite and positive at every rule, a
fixed point of the charged operator. Here, on the pass/stop chain, the charge is the one read from
`e` and the shares are the floor form's at `c = 4`. -/
theorem isSolvedCharge_chargedLfp_haltCharge (e : Code) :
    (passChain 1).IsSolvedCharge (haltCharge e) (floorShares 4)
      ((passChain 1).chargedLfp (haltCharge e) (floorShares 4)) :=
  isSolvedCharge_chargedLfp productive_passChain
    (fun n b ↦ floorShares_pos_ne_top (c := 4) (by norm_num) n b)
    (hasPositiveRuleFloor_of_hasFiniteProductions (G := passChain 1)
      (fun _ ↦ (inferInstance : Finite Bool)) (fun n b ↦ haltCharge_pos e n b)
      fun n b ↦ (floorShares_pos_ne_top (c := 4) (by norm_num) n b).2)

/-- While the code `e` has not halted on `0` within `n` steps, the charged operator at `R_n` is the
floor form's at `c = 4`. Here, on the pass/stop chain, the charge is the one read from `e` and the
shares are the floor form's at `c = 4`. -/
theorem chargedPhiAtShares_haltCharge_apply_of_halted_eq_false {e : Code} {n : ℕ}
    (h : halted e 0 n = false) (x : ℕ → ℝ≥0∞) :
    (passChain 1).chargedPhiAtShares (haltCharge e) (floorShares 4) x n =
      (passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4) x n := by
  have hrow : haltCharge e n = floorCharge 4 n := by
    funext b
    simp [haltCharge, h]
  rw [chain_chargedPhiAtShares_apply, chain_chargedPhiAtShares_apply]
  simp only [chainPricingStep, hrow]

/-- One backward step of the floor form at `R_n`: `(Φ x)(R_n)` is the floor form's step applied to
`x(R_{n+1})`. Here `Φ` is the charged operator of the floor form at `c = 4` on the pass/stop chain,
and `x` is any vector. -/
theorem floor_chargedPhiAtShares_apply (x : ℕ → ℝ≥0∞) (n : ℕ) :
    (passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4) x n =
      chainPricingStep (fun _ b ↦ 1 * b.toNat) (floorCharge 4) (floorShares 4) n (x (n + 1)) :=
  chain_chargedPhiAtShares_apply _ _ x n

/-- **Below the first halting step the iterates of the floor form from a vector below the least
fixed point at `R_T` stay below it**, level by level down to `R_0`. Here, on the pass/stop chain,
the charge is the one read from `e` and the shares are the floor form's at `c = 4`. -/
theorem iterate_le_chargedLfp_haltCharge {e : Code} {T : ℕ}
    (hb : ∀ n < T, halted e 0 n = false) {w : ℕ → ℝ≥0∞}
    (hw : w T ≤ (passChain 1).chargedLfp (haltCharge e) (floorShares 4) T) :
    ∀ d ≤ T, (⇑((passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4)))^[d] w
      (T - d) ≤ (passChain 1).chargedLfp (haltCharge e) (floorShares 4) (T - d) := by
  set z := (passChain 1).chargedLfp (haltCharge e) (floorShares 4)
  have hz : (passChain 1).chargedPhiAtShares (haltCharge e) (floorShares 4) z = z :=
    OrderHom.map_lfp _
  intro d
  induction d with
  | zero => intro _; simpa using hw
  | succ d ih =>
    intro hd
    have hn : T - (d + 1) + 1 = T - d := by omega
    rw [Function.iterate_succ_apply', floor_chargedPhiAtShares_apply, hn, ← congrFun hz,
      chargedPhiAtShares_haltCharge_apply_of_halted_eq_false (hb _ (by omega)),
      floor_chargedPhiAtShares_apply, hn]
    exact chainPricingStep_mono _ _ _ (ih (by omega))

/-- **Below the first halting step the iterates of the floor form from a vector above the least
fixed point at `R_T` stay above it**, level by level down to `R_0`. Here, on the pass/stop chain,
the charge is the one read from `e` and the shares are the floor form's at `c = 4`. -/
theorem chargedLfp_haltCharge_le_iterate {e : Code} {T : ℕ}
    (hb : ∀ n < T, halted e 0 n = false) {w : ℕ → ℝ≥0∞}
    (hw : (passChain 1).chargedLfp (haltCharge e) (floorShares 4) T ≤ w T) :
    ∀ d ≤ T, (passChain 1).chargedLfp (haltCharge e) (floorShares 4) (T - d) ≤
      (⇑((passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4)))^[d] w (T - d) := by
  set z := (passChain 1).chargedLfp (haltCharge e) (floorShares 4)
  have hz : (passChain 1).chargedPhiAtShares (haltCharge e) (floorShares 4) z = z :=
    OrderHom.map_lfp _
  intro d
  induction d with
  | zero => intro _; simpa using hw
  | succ d ih =>
    intro hd
    have hn : T - (d + 1) + 1 = T - d := by omega
    rw [Function.iterate_succ_apply', floor_chargedPhiAtShares_apply, hn, ← congrFun hz,
      chargedPhiAtShares_haltCharge_apply_of_halted_eq_false (hb _ (by omega)),
      floor_chargedPhiAtShares_apply, hn]
    exact chainPricingStep_mono _ _ _ (ih (by omega))

/-- **At a code that halts first at step `T`, the least fixed point at `R_0` is at least the iterate
of order `T + 1` of the floor form from infinity**: at `R_T` it is at least `2κ_T`, the floor form's
value there one step from infinity. Here, on the pass/stop chain, the charge is the one read from
`e` and the shares are the floor form's at `c = 4`. -/
theorem iterate_top_succ_le_chargedLfp_haltCharge {e : Code} {T : ℕ}
    (hT : halted e 0 T = true) (hb : ∀ n < T, halted e 0 n = false) :
    (⇑((passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4)))^[T + 1] ⊤ 0 ≤
      (passChain 1).chargedLfp (haltCharge e) (floorShares 4) 0 := by
  have hz : (passChain 1).chargedPhiAtShares (haltCharge e) (floorShares 4)
      ((passChain 1).chargedLfp (haltCharge e) (floorShares 4)) =
      (passChain 1).chargedLfp (haltCharge e) (floorShares 4) := OrderHom.map_lfp _
  have hw : (passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4) ⊤ T ≤
      (passChain 1).chargedLfp (haltCharge e) (floorShares 4) T := by
    rw [← congrFun hz T]
    exact (chargedPhiAtShares_floorCharge_four_le ⊤ T).trans
      (le_chargedPhiAtShares_haltCharge hT _)
  simpa [Function.iterate_succ_apply] using iterate_le_chargedLfp_haltCharge hb hw T le_rfl

/-- **At a code that halts first at step `T`, the least fixed point at `R_0` is at most the iterate
of order `T` of the floor form from infinity.** Here, on the pass/stop chain, the charge is the one
read from `e` and the shares are the floor form's at `c = 4`. -/
theorem chargedLfp_haltCharge_le_iterate_top {e : Code} {T : ℕ}
    (hb : ∀ n < T, halted e 0 n = false) :
    (passChain 1).chargedLfp (haltCharge e) (floorShares 4) 0 ≤
      (⇑((passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4)))^[T] ⊤ 0 := by
  simpa using chargedLfp_haltCharge_le_iterate hb (w := ⊤) le_top T le_rfl

/-- **The greatest fixed point `U` at `R_0` of the pass/stop chain at `c = 4` and equal shares is at
most every iterate of the floor form from infinity at `R_0`**: a solved charge of the floor form
takes the value `U` there and is at most every such iterate. -/
theorem gfp_zero_le_iterate_top_floor (k : ℕ) :
    ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0 ≤
      (⇑((passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4)))^[k] ⊤ 0 := by
  have hlt := chargedLfp_zero_lt_gfp_zero (bs := 1) (c := 4) (by norm_num) one_ne_zero
  obtain ⟨y, hy, hy0⟩ : _ ∈ {v | ∃ y, (passChain 1).IsSolvedCharge (floorCharge 4)
      (floorShares 4) y ∧ y 0 = v} :=
    (setOf_apply_zero_floor_eq_Icc (c := 4) (by norm_num)) ▸ Set.right_mem_Icc.mpr hlt.le
  rw [← hy0]
  exact (Function.iterate_fixed hy.fixed k).symm.trans_le
    ((OrderHom.monotone _).iterate k le_top) 0

/-- **The infimum of the iterates of the floor form from infinity is `U` at `R_0`**, the greatest
fixed point at `R_0` of the pass/stop chain at `c = 4` and equal shares. -/
theorem iInf_iterate_top_floor_zero :
    ⨅ k, (⇑((passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4)))^[k] ⊤ 0 =
      ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0 := by
  refine le_antisymm ?_ (le_iInf gfp_zero_le_iterate_top_floor)
  have hc : (2 : ℝ≥0) < 4 := by norm_num
  have hRF : (passChain 1).HasPositiveRuleFloor (floorCharge 4) (floorShares 4) :=
    hasPositiveRuleFloor_of_hasFiniteProductions (G := passChain 1)
      (fun _ ↦ (inferInstance : Finite Bool)) (fun n b ↦ floorCharge_pos hc n b)
      fun n b ↦ (floorShares_pos_ne_top hc n b).2
  have hg := isSolvedCharge_gfp productive_passChain
    (fun n b ↦ floorShares_pos_ne_top hc n b) hRF
  have hmem : ((passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4)).gfp 0 ∈
      Set.Icc ((passChain 1).chargedLfp (passCharge 4) halfShares 0)
        (((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0) :=
    setOf_apply_zero_floor_eq_Icc hc ▸ ⟨_, hg, rfl⟩
  rw [← iInf_apply, ← gfp_eq_iInf_iterate_top]
  exact hmem.2

/-- **At a code that halts first at step `T`, the least fixed point at `R_0` is bracketed by two
consecutive iterates of the floor form from infinity**, the lower one at least `U`. Here, on the
pass/stop chain, the charge is the one read from `e` and the shares are the floor form's at `c = 4`.
-/
theorem chargedLfp_haltCharge_zero_mem {e : Code} {T : ℕ}
    (hT : halted e 0 T = true) (hb : ∀ n < T, halted e 0 n = false) :
    ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0 ≤
        (⇑((passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4)))^[T + 1] ⊤ 0 ∧
      (⇑((passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4)))^[T + 1] ⊤ 0 ≤
        (passChain 1).chargedLfp (haltCharge e) (floorShares 4) 0 ∧
      (passChain 1).chargedLfp (haltCharge e) (floorShares 4) 0 ≤
        (⇑((passChain 1).chargedPhiAtShares (floorCharge 4) (floorShares 4)))^[T] ⊤ 0 :=
  ⟨gfp_zero_le_iterate_top_floor _, iterate_top_succ_le_chargedLfp_haltCharge hT hb,
    chargedLfp_haltCharge_le_iterate_top hb⟩

/-- **At a code that has not halted within `0` steps, the least fixed point at `R_0` is at most
`2`**: at `R_0` the stop production alone, of share `1/2` and charge `1`, bounds it. Here, on the
pass/stop chain, the charge is the one read from `e` and the shares are the floor form's at `c = 4`.
-/
theorem chargedLfp_haltCharge_zero_le_two {e : Code} (h : halted e 0 0 = false) :
    (passChain 1).chargedLfp (haltCharge e) (floorShares 4) 0 ≤ 2 := by
  have hz : (passChain 1).chargedPhiAtShares (haltCharge e) (floorShares 4)
      ((passChain 1).chargedLfp (haltCharge e) (floorShares 4)) =
      (passChain 1).chargedLfp (haltCharge e) (floorShares 4) := OrderHom.map_lfp _
  rw [← congrFun hz 0, chargedPhiAtShares_haltCharge_apply_of_halted_eq_false h]
  refine (chargedPhiAtShares_floorCharge_four_le _ 0).trans_eq ?_
  rw [kappa_four]
  norm_num

end ShareScaleAboveOneHaltingWitness

end CountableSkeleton

end PricedGrammars
