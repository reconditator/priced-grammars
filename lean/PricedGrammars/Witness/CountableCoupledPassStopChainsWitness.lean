/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChainUniqueness
public import PricedGrammars.Countable.RuleCut
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.PassStopChainTwoSolvedCharges

/-!
# Witness: two pass/stop chains coupled by cross productions

The skeleton on `ℕ × Bool` holds two pass/stop chains, side `false` (`A_n = (n, false)`) and side
`true` (`B_n = (n, true)`), coupled at every level by a cross production to the other side:

* `A_n → a | ⟨A_{n+1}⟩ | ⟨B_{n+1}⟩`, charges `1`, `4^{-n}`, `1`, shares `1/2`, `1/2`, `e_n`;
* `B_n → a | ⟨B_{n+1}⟩⟨B_{n+1}⟩ | ⟨A_{n+1}⟩`, charges `1`, `9^{-n}`, `1`, shares `1/2`, `1/2`,
  `e_n`;

with `e_n = 4^{-n}/100`. The charge is positive and the shares are positive and finite; the share
scale is `1 + e_n`, above one (the shares are unnormalised). Every rule has a terminal production,
so every rule is productive.

Cutting the cross productions (keeping the terminal and the pass production at every rule) leaves
the two chains side by side: on the cut grammar the charged operator at `(n, b)` is the pricing
step of the pass/stop chain of side `b` at the value of `(n + 1, b)`, and the solved charges of the
cut grammar are exactly the pairs of solved charges of the two chains, as an order isomorphism.
On each chain both the sum of the pass resistances and the sum of the stop conductances are
finite, so each chain has two different solved charges: its interval of solved charges, read at
`R_0`, is not one point.

## Main definitions

* `CoupledPassStopChainsWitness.coupledChains` — the skeleton.
* `CoupledPassStopChainsWitness.coupledCharge`, `CoupledPassStopChainsWitness.coupledShares` —
  its charge and its shares, with `CoupledPassStopChainsWitness.passCharge` and
  `CoupledPassStopChainsWitness.crossShare`.
* `CoupledPassStopChainsWitness.crossCut` — the kept set: every production but the cross one.
* `CoupledPassStopChainsWitness.sideRefs`, `CoupledPassStopChainsWitness.sideCharge`,
  `CoupledPassStopChainsWitness.halfShares` — the pass/stop chain of each side.
* `CoupledPassStopChainsWitness.cutSolvedChargeOrderIso` — the solved charges of the cut grammar
  as the pairs of solved charges of the two chains.

## Main results

* `CoupledPassStopChainsWitness.isPositiveCharge_coupledCharge`,
  `CoupledPassStopChainsWitness.isUnnormalizedShares_coupledShares`,
  `CoupledPassStopChainsWitness.productive_coupledChains` — the grammar's hypotheses.
* `CoupledPassStopChainsWitness.chargedPhiAtShares_keptShares_crossCut` — on the cut grammar the
  charged operator at `(n, b)` is side `b`'s pricing step.
* `CoupledPassStopChainsWitness.isSolvedCharge_keptShares_crossCut_iff` — a vector is a solved
  charge of the cut grammar iff each side's restriction is a solved charge of that side's chain.
* `CoupledPassStopChainsWitness.summable_passStopPassResistance_side`,
  `CoupledPassStopChainsWitness.summable_passStopStopConductance_side` — both sums finite on
  each side, with the explicit terms `passStopPassResistance_side`,
  `passStopStopConductance_side`.
* `CoupledPassStopChainsWitness.chargedLfp_lt_gfp_side` — on each side the least fixed point is
  strictly below the greatest at `R_0`.
* `CoupledPassStopChainsWitness.exists_not_le_isSolvedCharge_keptShares_crossCut` — the cut
  grammar has two solved charges neither of which lies below the other.

## Modeling decisions

* **Productions** are `Fin 3` at every rule: `0` terminal, `1` the pass production, `2` the cross
  production; the side `b` is the second coordinate, and the cross production of `(n, b)` refers
  once to `(n + 1, !b)`.
* **The cut** is `CountableSkeleton.keptShares` with the kept set `crossCut`: the cut grammar keeps
  the charge and the shares of the terminal and the pass production and gives the cross production
  the share zero.
* **The two chains** are the library's `chain (fun _ => Bool)` with the pass production `true` and
  the terminal production `false`, shares `1/2` at both, the terminal charge `1` and the pass
  charges `4^{-n}` (one reference) and `9^{-n}` (two references).

## Scope

* This is a witness skeleton: one grammar with explicit data. Nothing here compares the solved
  charges of the coupled grammar with those of the cut grammar.
* The shares are not normalised; the share scale is `1 + 4^{-n}/100 > 1` at level `n`.

## Tags

witness, countable skeleton, pass/stop chain, cross productions
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CoupledPassStopChainsWitness

/-- **The coupled skeleton**: at `(n, b)` a terminal production `0`, a pass production `1`
referring to `(n + 1, b)` once on side `false` and twice on side `true`, and a cross production
`2` referring once to `(n + 1, !b)`. -/
abbrev coupledChains : CountableSkeleton (ℕ × Bool) where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := ⟨0⟩
  mult R := ![0, Finsupp.single (R.1 + 1, R.2) (if R.2 then 2 else 1),
    Finsupp.single (R.1 + 1, !R.2) 1]

/-- **The pass charge** of side `b` at level `n`: `4^{-n}` on side `false`, `9^{-n}` on side
`true`. -/
def passCharge (b : Bool) (n : ℕ) : ℝ≥0 := if b then (9 : ℝ≥0)⁻¹ ^ n else (4 : ℝ≥0)⁻¹ ^ n

/-- **The charge of the coupled skeleton**: `1` at the terminal and the cross production, the pass
charge at the pass production. -/
def coupledCharge (R : ℕ × Bool) : coupledChains.Production R → ℝ≥0 :=
  ![1, passCharge R.2 R.1, 1]

/-- **The cross share** `e_n = 4^{-n}/100` at level `n`. -/
def crossShare (n : ℕ) : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹ ^ n / 100

/-- **The shares of the coupled skeleton**: `1/2` at the terminal and the pass production, the
cross share at the cross production. -/
def coupledShares (R : ℕ × Bool) : coupledChains.Production R → ℝ≥0∞ :=
  ![2⁻¹, 2⁻¹, crossShare R.1]

/-- **The kept set of the cut**: every production but the cross production. -/
def crossCut (R : ℕ × Bool) : Set (coupledChains.Production R) := {p | p ≠ 2}

/-- **The reference counts of side `b`'s chain**: none at the terminal production, one (side
`false`) or two (side `true`) at the pass production. -/
def sideRefs (b : Bool) : ℕ → Bool → ℕ := fun _ p => if p then (if b then 2 else 1) else 0

/-- **The charge of side `b`'s chain**: `1` at the terminal production, the pass charge at the pass
production. -/
def sideCharge (b : Bool) : ℕ → Bool → ℝ≥0 := fun n p => if p then passCharge b n else 1

/-- **The shares of each side's chain**: `1/2` at both productions. -/
def halfShares : ℕ → Bool → ℝ≥0∞ := fun _ _ => 2⁻¹

/-! ### The hypotheses -/

/-- The pass charge is positive. -/
theorem passCharge_pos (b : Bool) (n : ℕ) : 0 < passCharge b n := by
  unfold passCharge
  split_ifs <;> positivity

/-- The charge of the coupled skeleton is positive. -/
theorem isPositiveCharge_coupledCharge : coupledChains.IsPositiveCharge coupledCharge := by
  intro R p
  fin_cases p
  exacts [one_pos, passCharge_pos _ _, one_pos]

/-- The shares of the coupled skeleton are positive and finite. -/
theorem isUnnormalizedShares_coupledShares : coupledChains.IsUnnormalizedShares coupledShares := by
  intro R p
  fin_cases p <;> simp [coupledShares, crossShare, ENNReal.div_eq_top]

/-- Every rule of the coupled skeleton is productive: its terminal production finishes. -/
theorem productive_coupledChains : coupledChains.Productive := by
  intro R
  exact .step 0 fun S hS => by simp at hS

/-! ### The cut grammar is the two chains side by side -/

/-- **The cut leaves the two chains side by side**: on the coupled skeleton at its charge and its
shares with the cross productions cut, the charged operator at `(n, b)` is the pricing step of side
`b`'s chain at the value of `(n + 1, b)`. Here side `b`'s chain is read at its charge and at the
shares `1/2`. -/
theorem chargedPhiAtShares_keptShares_crossCut (y : ℕ × Bool → ℝ≥0∞) (n : ℕ) (b : Bool) :
    coupledChains.chargedPhiAtShares coupledCharge (coupledChains.keptShares coupledShares crossCut)
        y (n, b) =
      chainPricingStep (sideRefs b) (sideCharge b) halfShares n (y (n + 1, b)) := by
  rw [chargedPhiAtShares_apply, chainPricingStep]
  congr 1
  rw [tsum_fintype (L := .unconditional _), Fin.sum_univ_three,
    tsum_fintype (L := .unconditional _), Fintype.sum_bool]
  cases b <;> simp [keptShares, crossCut, coupledShares, coupledCharge, prodCharge, sideRefs,
    sideCharge, halfShares, Set.indicator, add_comm]

/-- **The solved charges of the cut grammar are the pairs of solved charges of the two chains**: a
vector on `ℕ × Bool` is a solved charge of the cut grammar iff, on each side `b`, its values
`n ↦ y(n, b)` are a solved charge of side `b`'s chain. Here the cut grammar is the coupled skeleton
at its charge and its shares with the cross productions cut, and side `b`'s chain is read at its
charge and at the shares `1/2`. -/
theorem isSolvedCharge_keptShares_crossCut_iff (y : ℕ × Bool → ℝ≥0∞) :
    coupledChains.IsSolvedCharge coupledCharge (coupledChains.keptShares coupledShares crossCut) y ↔
      ∀ b, (chain (fun _ => Bool) (sideRefs b)).IsSolvedCharge (sideCharge b) halfShares
        (fun n => y (n, b)) := by
  simp only [chain_isSolvedCharge_iff]
  constructor
  · intro h b
    refine ⟨fun n => h.pos _, fun n => h.ne_top _, fun n => ?_⟩
    rw [← chargedPhiAtShares_keptShares_crossCut]
    exact congrFun h.fixed (n, b)
  · intro h
    refine ⟨fun R => (h R.2).1 R.1, fun R => (h R.2).2.1 R.1, funext fun R => ?_⟩
    rw [chargedPhiAtShares_keptShares_crossCut]
    exact (h R.2).2.2 R.1

/-- **The solved charges of the cut grammar as pairs, in order**: restricting a solved charge of
the cut grammar to each side is an order isomorphism onto the families, indexed by the side, of
solved charges of the two chains (ordered pointwise). -/
def cutSolvedChargeOrderIso :
    {y // coupledChains.IsSolvedCharge coupledCharge
        (coupledChains.keptShares coupledShares crossCut) y} ≃o
      ((b : Bool) → {z // (chain (fun _ => Bool) (sideRefs b)).IsSolvedCharge (sideCharge b)
        halfShares z}) where
  toFun y b := ⟨fun n => y.1 (n, b), (isSolvedCharge_keptShares_crossCut_iff y.1).1 y.2 b⟩
  invFun z :=
    ⟨fun R => (z R.2).1 R.1, (isSolvedCharge_keptShares_crossCut_iff _).2 fun b => (z b).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro y y'
    simp only [Equiv.coe_fn_mk, Pi.le_def, Subtype.mk_le_mk]
    exact ⟨fun h R => h R.2 R.1, fun h b n => h (n, b)⟩

/-- The isomorphism `cutSolvedChargeOrderIso` reads a solved charge of the cut grammar on side `b`.
Here the cut grammar is the coupled skeleton at its charge and its shares with the cross productions
cut. -/
theorem cutSolvedChargeOrderIso_apply (y : {y // coupledChains.IsSolvedCharge coupledCharge
      (coupledChains.keptShares coupledShares crossCut) y}) (b : Bool) (n : ℕ) :
    (cutSolvedChargeOrderIso y b).1 n = y.1 (n, b) := rfl

/-! ### Each chain has two solved charges -/

/-- Each side's chain satisfies the pass/stop chain's standing hypotheses: no reference at the
terminal production, at least one at the pass production, a positive charge, and shares positive
and finite. -/
theorem side_hypotheses (b : Bool) :
    (∀ n, sideRefs b n false = 0) ∧ (∀ n, sideRefs b n true ≠ 0) ∧
      (∀ n p, 0 < sideCharge b n p) ∧ ∀ n p, 0 < halfShares n p ∧ halfShares n p ≠ ⊤ := by
  refine ⟨fun n => rfl, fun n => by cases b <;> simp [sideRefs], fun n p => ?_,
    fun n p => by simp [halfShares]⟩
  cases p
  · exact one_pos
  · exact passCharge_pos b n

/-- **The share product of side `b`'s chain**: `β_n = 2^{-n}` on side `false` and `4^{-n}` on side
`true`. Here the shares of side `b`'s chain are `1/2`. -/
theorem passStopShareProduct_side (b : Bool) (n : ℕ) :
    passStopShareProduct (sideRefs b) halfShares n = (if b then (4 : ℝ)⁻¹ else 2⁻¹) ^ n := by
  have h : ∀ i, (halfShares i true).toReal / (sideRefs b i true : ℝ) =
      if b then (4 : ℝ)⁻¹ else 2⁻¹ := fun i => by
    cases b <;> norm_num [sideRefs, halfShares]
  unfold passStopShareProduct
  simp only [h, Finset.prod_const, Finset.card_range]

/-- **The pass resistances of side `b`'s chain**: `ρ_n = 2·2^{-n}` on side `false` and
`ρ_n = 2·(4/9)^n` on side `true`. Here side `b`'s chain is read at its charge and at the shares
`1/2`. -/
theorem passStopPassResistance_side (b : Bool) (n : ℕ) :
    passStopPassResistance (sideRefs b) (sideCharge b) halfShares n =
      2 * (if b then (4 : ℝ) / 9 else 2⁻¹) ^ n := by
  unfold passStopPassResistance
  rw [passStopShareProduct_side]
  cases b <;> simp [sideCharge, passCharge, halfShares] <;> field_simp
  · rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  · rw [← mul_pow]
    norm_num

/-- **The stop conductances of side `b`'s chain**: `g_n = 2^{-n}/2` on side `false` and
`g_n = 4^{-n}/2` on side `true`. Here side `b`'s chain is read at its charge and at the shares
`1/2`. -/
theorem passStopStopConductance_side (b : Bool) (n : ℕ) :
    passStopStopConductance (sideRefs b) (sideCharge b) halfShares n =
      2⁻¹ * (if b then (4 : ℝ)⁻¹ else 2⁻¹) ^ n := by
  unfold passStopStopConductance
  rw [passStopShareProduct_side]
  cases b <;> simp [sideCharge, halfShares, mul_comm]

/-- On each side the sum of the pass resistances is finite. Here each side's chain is read at its
charge and at the shares `1/2`. -/
theorem summable_passStopPassResistance_side (b : Bool) :
    Summable (passStopPassResistance (sideRefs b) (sideCharge b) halfShares) := by
  rw [funext (passStopPassResistance_side b)]
  refine (summable_geometric_of_lt_one ?_ ?_).mul_left 2 <;> cases b <;> norm_num

/-- On each side the sum of the stop conductances is finite. Here each side's chain is read at its
charge and at the shares `1/2`. -/
theorem summable_passStopStopConductance_side (b : Bool) :
    Summable (passStopStopConductance (sideRefs b) (sideCharge b) halfShares) := by
  rw [funext (passStopStopConductance_side b)]
  refine (summable_geometric_of_lt_one ?_ ?_).mul_left 2⁻¹ <;> cases b <;> norm_num

/-- **Each chain has two solved charges**: on each side the least fixed point of the chain is
strictly below its greatest fixed point at `R_0`, so the interval of the chain's solved charges read
at `R_0` is not one point. Here each side's chain is read at its charge and at the shares `1/2`. -/
theorem chargedLfp_lt_gfp_side (b : Bool) :
    (chain (fun _ => Bool) (sideRefs b)).chargedLfp (sideCharge b) halfShares 0 <
      ((chain (fun _ => Bool) (sideRefs b)).chargedPhiAtShares (sideCharge b) halfShares).gfp 0 :=
  have h := side_hypotheses b
  passStop_chargedLfp_lt_gfp h.1 h.2.1 h.2.2.1 h.2.2.2 (summable_passStopPassResistance_side b)
    (summable_passStopStopConductance_side b)

/-- **The cut grammar has two solved charges that are not comparable**: the least fixed point on
side `false` beside the greatest on side `true`, and the greatest on side `false` beside the least
on side `true`, are solved charges of the cut grammar, neither below the other. Here the cut grammar
is the coupled skeleton at its charge and its shares with the cross productions cut. -/
theorem exists_not_le_isSolvedCharge_keptShares_crossCut :
    ∃ y y', coupledChains.IsSolvedCharge coupledCharge
        (coupledChains.keptShares coupledShares crossCut) y ∧
      coupledChains.IsSolvedCharge coupledCharge
        (coupledChains.keptShares coupledShares crossCut) y' ∧ ¬ y ≤ y' ∧ ¬ y' ≤ y := by
  let L := fun b => (chain (fun _ => Bool) (sideRefs b)).chargedLfp (sideCharge b) halfShares
  let U := fun b =>
    ((chain (fun _ => Bool) (sideRefs b)).chargedPhiAtShares (sideCharge b) halfShares).gfp
  have hL : ∀ b, (chain (fun _ => Bool) (sideRefs b)).IsSolvedCharge (sideCharge b) halfShares
      (L b) := fun b =>
    have h := side_hypotheses b
    isSolvedCharge_chargedLfp_passStop h.1 h.2.2.1 h.2.2.2
  have hU : ∀ b, (chain (fun _ => Bool) (sideRefs b)).IsSolvedCharge (sideCharge b) halfShares
      (U b) := fun b =>
    have h := side_hypotheses b
    isSolvedCharge_gfp_passStop h.1 h.2.2.1 h.2.2.2
  refine ⟨fun R => if R.2 then U R.2 R.1 else L R.2 R.1,
    fun R => if R.2 then L R.2 R.1 else U R.2 R.1, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · exact (isSolvedCharge_keptShares_crossCut_iff _).2 fun b => by cases b <;> simp [hL, hU]
  · exact (isSolvedCharge_keptShares_crossCut_iff _).2 fun b => by cases b <;> simp [hL, hU]
  · exact (chargedLfp_lt_gfp_side true).not_ge (by simpa using h (0, true))
  · exact (chargedLfp_lt_gfp_side false).not_ge (by simpa using h (0, false))

end CoupledPassStopChainsWitness

end CountableSkeleton

end PricedGrammars
