/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SigmaStart
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.DisjointUnionSolvedCharge

/-!
# Witness: the solved charges of a grammar need not be a chain

Two copies of the pass/stop chain `R_n → a | ⟨R_{n+1}⟩^{bs}` (charge `1` on the stop production,
`c^{−n}` on the pass production of `R_n`, shares `1/2`; `SolvedChargeContinuumWitness.passChain`)
are put side by side under a fresh start `s → ⟨R_0⟩ | ⟨R'_0⟩`, charge `1` and share `1/2` on each
start production. On every copy, at `2·bs < c` and `bs ≠ 0`, the least fixed point and the greatest
fixed point of the charged operator are two different solved charges. The solved charges of the
started grammar are read copy by copy (`CountableSkeleton.addStart_isSolvedCharge_iff`,
`CountableSkeleton.sigma_isSolvedCharge_iff`), so the vector that is the greatest on the first copy
and the least on the second, and the vector that is the least on the first and the greatest on the
second, are both solved charges, and neither lies below the other.

The grammar meets every clause of admissibility: it is productive, every rule is reachable from the
start, the charge is positive on every production, and the shares are a share profile. What fails is
the conclusion that the solved charges are totally ordered: they form a complete lattice between the
least and the greatest
(`CountableSkeleton.setOf_isSolvedCharge_eq_fixedPoints_of_hasPositiveRuleFloor`), but not a chain.

## Main definitions

* `SolvedChargeNotChainWitness.twoChains` — the two pass/stop chains under a fresh start.
* `SolvedChargeNotChainWitness.twoCharge`, `SolvedChargeNotChainWitness.twoShares` — the charge
  and the share profile.
* `SolvedChargeNotChainWitness.pairCharge` — the solved charge that is the greatest on the copy
  `b₀` and the least on the other copy.

## Main results

* `SolvedChargeNotChainWitness.isPositiveCharge_twoCharge` (at `c ≠ 0`),
  `SolvedChargeNotChainWitness.isShareProfile_twoShares`,
  `SolvedChargeNotChainWitness.productive_twoChains`,
  `SolvedChargeNotChainWitness.isPreconditioned_twoChains` (at `bs ≠ 0`) — the hypotheses hold.
* `SolvedChargeNotChainWitness.isSolvedCharge_pairCharge` (at `c ≠ 0`) — both vectors are solved
  charges.
* `SolvedChargeNotChainWitness.not_pairCharge_le` (at `2·bs < c`, `bs ≠ 0`) — neither of the two
  lies below the other.
* `SolvedChargeNotChainWitness.not_isChain_isSolvedCharge` (at `2·bs < c`, `bs ≠ 0`) — the set of
  solved charges is not a chain.

## Modeling decisions

* The copies are indexed by `Bool` and both are the same chain on `ℕ`; the start's production
  `b` references `R_0` of the copy `b` once.
* The value at the start is the one the charged operator fixes there,
  `(Σ_b (1/2)/(1 + x(R_0 of copy b)))⁻¹`, written out in `pairCharge`.

## Scope

A witness: one grammar, at the stated `c` and `bs`. It shows (`not_isChain_isSolvedCharge`)
that the solved charges of an admissible grammar need not be totally ordered; it says nothing
about how many solved charges the grammar has beyond the two exhibited and the least and
greatest.

## Tags

witness, countable skeleton, solved charge, not a chain, disjoint union, fresh start,
pass/stop chain
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeNotChainWitness

open SolvedChargeContinuumWitness

/-- **The two pass/stop chains under a fresh start**: the copies `b : Bool` of `passChain bs` side
by side, with a start rule whose production `b` references `R_0` of the copy `b`. -/
abbrev twoChains (bs : ℕ) : CountableSkeleton (Option (Σ _ : Bool, ℕ)) :=
  sigmaStart (fun _ : Bool => passChain bs) fun _ => 0

/-- **The charge** of the two pass/stop chains under a fresh start: `passCharge c` on every copy,
`1` on each start production. -/
def twoCharge (c : ℝ≥0) (bs : ℕ) : ∀ R, (twoChains bs).Production R → ℝ≥0 :=
  sigmaStartRows (fun _ : Bool => passChain bs) (fun _ => 0) (fun _ => passCharge c) fun _ => 1

/-- **The shares** of the two pass/stop chains under a fresh start: `1/2` on every production, the
start's included. -/
def twoShares (bs : ℕ) : ∀ R, (twoChains bs).Production R → ℝ≥0∞ :=
  sigmaStartRows (fun _ : Bool => passChain bs) (fun _ => 0) (fun _ => halfShares) fun _ => 2⁻¹

/-- The value on the copies of the vector that is the greatest fixed point on the copy `b₀` and the
least fixed point on the other copy. Here the chain is the pass/stop chain at the charge
`passCharge c` and equal shares. -/
def copyCharge (c : ℝ≥0) (bs : ℕ) (b₀ : Bool) (R : Σ _ : Bool, ℕ) : ℝ≥0∞ :=
  if R.1 = b₀ then OrderHom.gfp ((passChain bs).chargedPhiAtShares (passCharge c) halfShares) R.2
  else (passChain bs).chargedLfp (passCharge c) halfShares R.2

/-- **The solved charge that is the greatest on the copy `b₀` and the least on the other copy**,
with the value at the start that the charged operator fixes there; it is a solved charge of the two
pass/stop chains under a fresh start when `c ≠ 0`
(`CountableSkeleton.SolvedChargeNotChainWitness.isSolvedCharge_pairCharge`). -/
def pairCharge (c : ℝ≥0) (bs : ℕ) (b₀ : Bool) : Option (Σ _ : Bool, ℕ) → ℝ≥0∞
  | none => (∑' i : Bool, (2⁻¹ : ℝ≥0∞) / (((1 : ℝ≥0) : ℝ≥0∞) + copyCharge c bs b₀ ⟨i, 0⟩))⁻¹
  | some R => copyCharge c bs b₀ R

variable {c : ℝ≥0} {bs : ℕ}

/-- The charge of the two pass/stop chains under a fresh start is positive on every production when
`c ≠ 0`. -/
theorem isPositiveCharge_twoCharge (hc : c ≠ 0) :
    (twoChains bs).IsPositiveCharge (twoCharge c bs) := by
  intro R p
  cases R with
  | none => exact one_pos
  | some R => exact passCharge_pos hc R.2 p

/-- The shares `1/2` of the two pass/stop chains under a fresh start are a share profile. -/
theorem isShareProfile_twoShares : (twoChains bs).IsShareProfile (twoShares bs) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · cases R with
    | none =>
      change 0 < (2⁻¹ : ℝ≥0∞) ∧ (2⁻¹ : ℝ≥0∞) ≠ ⊤
      exact ⟨by norm_num, by norm_num⟩
    | some R => exact halfShares_pos_ne_top R.2 p
  · cases R with
    | none =>
      change ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) = 1
      rw [tsum_fintype, Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
    | some R => exact (isShareProfile_halfShares (bs := bs)).2 R.2

/-- The grammar of the two pass/stop chains under a fresh start is productive. -/
theorem productive_twoChains : (twoChains bs).Productive :=
  sigmaStart_productive fun _ => productive_passChain

/-- Every rule of the pass/stop chain is reachable from `R_0` when the pass production references
the next rule. -/
theorem passChain_reach_zero (hbs : bs ≠ 0) (n : ℕ) : (passChain bs).Reach 0 n := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail (chain_refs_iff.mpr ⟨rfl, true, by simpa using hbs⟩)

/-- Every rule of the two pass/stop chains under a fresh start is reachable from the start when
`bs ≠ 0`. -/
theorem isPreconditioned_twoChains (hbs : bs ≠ 0) : (twoChains bs).IsPreconditioned none :=
  sigmaStart_isPreconditioned fun _ n => passChain_reach_zero hbs n

/-- On each copy the vector that is the greatest fixed point on the copy `b₀` and the least on the
other is a solved charge of the pass/stop chain, at the charge `passCharge c` with `c ≠ 0` and equal
shares. -/
theorem isSolvedCharge_copyCharge (hc : c ≠ 0) (b₀ j : Bool) :
    (passChain bs).IsSolvedCharge (passCharge c) halfShares
      fun n => copyCharge c bs b₀ ⟨j, n⟩ := by
  by_cases hj : j = b₀
  · simpa [copyCharge, hj] using isSolvedCharge_greatest (bs := bs) hc
  · simpa [copyCharge, hj] using isSolvedCharge_least (bs := bs) hc

/-- **The vector that is the greatest on the copy `b₀` and the least on the other is a solved
charge** of the two pass/stop chains under a fresh start, at their charge and shares, when `c ≠ 0`.
-/
theorem isSolvedCharge_pairCharge (hc : c ≠ 0) (b₀ : Bool) :
    (twoChains bs).IsSolvedCharge (twoCharge c bs) (twoShares bs) (pairCharge c bs b₀) := by
  have hfin : ∀ i, copyCharge c bs b₀ ⟨i, 0⟩ ≠ ⊤ := fun i =>
    (isSolvedCharge_copyCharge hc b₀ i).ne_top 0
  rw [addStart_isSolvedCharge_iff]
  refine ⟨(sigma_isSolvedCharge_iff _ _ _).mpr fun j => isSolvedCharge_copyCharge hc b₀ j,
    ENNReal.inv_pos.mpr ?_, ENNReal.inv_ne_top.mpr ?_, rfl⟩
  · rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.div_ne_top (by norm_num) (by simp)
  · rw [Ne, ENNReal.tsum_eq_zero, not_forall]
    exact ⟨true, by simp [ENNReal.div_eq_zero_iff, hfin true]⟩

/-- **Neither of the two solved charges lies below the other**: the vector that is the greatest on
the copy `b₀` and the least on the other does not lie below the one with the copies exchanged, on
the two pass/stop chains under a fresh start at `2·bs < c` and `bs ≠ 0`. -/
theorem not_pairCharge_le (hc : 2 * (bs : ℝ≥0) < c) (hbs : bs ≠ 0) (b₀ : Bool) :
    ¬ pairCharge c bs b₀ ≤ pairCharge c bs (!b₀) := by
  intro h
  have h' := h (some ⟨b₀, 0⟩)
  simp only [pairCharge, copyCharge, ↓reduceIte, Bool.eq_not_self] at h'
  exact (chargedLfp_zero_lt_gfp_zero hc hbs).not_ge h'

/-- **The solved charges are not a chain**: the two pass/stop chains under a fresh start, at their
charge and shares, an admissible grammar at `2·bs < c` and `bs ≠ 0`, have two solved charges neither
of which lies below the other. -/
theorem not_isChain_isSolvedCharge (hc : 2 * (bs : ℝ≥0) < c) (hbs : bs ≠ 0) :
    ¬ IsChain (· ≤ ·) {x | (twoChains bs).IsSolvedCharge (twoCharge c bs) (twoShares bs) x} := by
  have hc0 : c ≠ 0 := (pos_of_gt hc).ne'
  intro h
  have hne : pairCharge c bs true ≠ pairCharge c bs false := fun he =>
    not_pairCharge_le hc hbs true he.le
  rcases h (isSolvedCharge_pairCharge hc0 true) (isSolvedCharge_pairCharge hc0 false) hne with
    h1 | h1
  · exact not_pairCharge_le hc hbs true h1
  · exact not_pairCharge_le hc hbs false h1

end SolvedChargeNotChainWitness

end CountableSkeleton

end PricedGrammars
