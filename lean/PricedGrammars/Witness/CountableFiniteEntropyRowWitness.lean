/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RowEntropy
public import PricedGrammars.Witness.CountableHeavyTerminalProductionsWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.BertrandSeriesCriterion
import PricedGrammars.Witness.CountableFiniteRuleWitness

/-!
# A row of finite entropy and row exponent one

Infinite entropy forces row exponent one
(`CountableSkeleton.rowExponent_eq_one_of_rowEntropy_eq_top`); the converse fails. On the one-rule
terminal skeleton `R → a_1 | a_2 | …` the law `Q(a_k) ∝ 1/((k+1) ln³(k+1))` (the Bertrand law
`HeavyTerminalProductionsWitness.bertrandLaw 1 3`) is safe; every power sum of order below one
diverges, so its row exponent is one; and its entropy is finite, since
`−Q ln Q ≤ (4/Z)/((k+1) ln²(k+1)) + |ln Z|·Q` with `Z` the normaliser, a convergent Bertrand series.

## Main definitions

* `CountableSkeleton.FiniteEntropyRowWitness.cubeLogLaw` — the law.

## Main results

* `CountableSkeleton.FiniteEntropyRowWitness.finiteEntropy_rowExponent_one` — the law is safe, has
  finite row entropy and row exponent one.
* `CountableSkeleton.rowEntropy_rowExponent` — the clause whole: the bound by a power sum on every
  countable skeleton, infinite entropy forcing row exponent one, and this witness of the converse
  failing.

## Modeling decisions

* The production `a_k` is the production `k − 1 : ℕ` of
  `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton`, so the masses read `(j + 2)` at `j`;
  the index `k ≥ 1` keeps `ln(k + 1) > 0`.

## Scope

A witness: one rule, one law. The value of the entropy is not computed.

## Tags

witness, countable skeleton, infinitely many productions, entropy, row exponent, Bertrand series
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FiniteEntropyRowWitness

open LeastFixedPointWitness HeavyTerminalProductionsWitness

/-- **The law** `Q(a_k) ∝ 1/((k+1) ln³(k+1))` on the terminal skeleton `R → a_1 | a_2 | …`. -/
def cubeLogLaw : terminalSkeleton.ProperLaw := bertrandLaw 1 3 (Or.inr ⟨rfl, by norm_num⟩)

theorem bertrandWeight_one_pos (b : ℝ) (j : ℕ) : 0 < bertrandWeight 1 b j := by
  have hx : (0 : ℝ) < (j : ℝ) + 2 := by have := j.cast_nonneg (α := ℝ); linarith
  exact one_div_pos.2 (mul_pos (Real.rpow_pos_of_pos hx _)
    (Real.rpow_pos_of_pos (FiniteRuleWitness.log_add_two_pos j) _))

/-- Bertrand's criterion read at the weights `1/((j+2) ln^b (j+2))`: they are summable for `b > 1`.
-/
theorem summable_bertrandWeight_one {b : ℝ} (hb : 1 < b) : Summable (bertrandWeight 1 b) := by
  have h := (summable_nat_add_iff 2).2 (Real.summable_one_div_mul_log_rpow_iff.2 hb)
  refine h.congr fun j => ?_
  simp [bertrandWeight, Real.rpow_one]

theorem tsum_bertrandWeight_one_three_pos : 0 < ∑' i, bertrandWeight 1 3 i :=
  (summable_bertrandWeight_one (by norm_num)).tsum_pos (fun i => (bertrandWeight_one_pos 3 i).le) 0
    (bertrandWeight_one_pos 3 0)

theorem hasSum_bertrandMass_one_three : HasSum (bertrandMass 1 3) 1 := by
  have hs := (summable_bertrandWeight_one (b := 3) (by norm_num)).hasSum.div_const
    (∑' i, bertrandWeight 1 3 i)
  rwa [div_self tsum_bertrandWeight_one_three_pos.ne'] at hs

/-- Every order below one has an infinite power sum of the row. Here the law is
`Q(a_k) ∝ 1/((k+1) ln³(k+1))` on `R → a_1 | a_2 | …`. -/
theorem tsum_rpow_cubeLogLaw_eq_top {β : ℝ} (hβ : β < 1) :
    ∑' p, cubeLogLaw.rows () p ^ β = ⊤ := by
  have hpos : ∀ γ : ℝ, 0 < γ → γ < 1 → ∑' p, cubeLogLaw.rows () p ^ γ = ⊤ := by
    intro γ hγ hγ1
    by_contra hne
    rw [← poweredSum_of_isTerminal (G := terminalSkeleton) (fun _ => rfl)] at hne
    rcases (poweredSum_bertrandLaw_ne_top_iff _ hγ).1 hne with h | h
    · linarith
    · linarith [h.1]
  rcases lt_or_ge 0 β with hb | hb
  · exact hpos β hb hβ
  · refine top_unique ((hpos (1 / 2) (by norm_num) (by norm_num)).symm.le.trans ?_)
    exact ENNReal.tsum_le_tsum fun p => ENNReal.rpow_le_rpow_of_exponent_ge
      (by simpa using cubeLogLaw.productionLaw () |>.coe_le_one p) (by linarith)

/-- **The row exponent is one.** Here the law is `Q(a_k) ∝ 1/((k+1) ln³(k+1))` on
`R → a_1 | a_2 | …`. -/
theorem rowExponent_cubeLogLaw : terminalSkeleton.rowExponent cubeLogLaw.rows () = 1 :=
  le_antisymm (rowExponent_le_one cubeLogLaw ())
    (le_rowExponent cubeLogLaw fun _ _ hγ => tsum_rpow_cubeLogLaw_eq_top hγ)

/-- The entropy series of the masses converges: `−m ln m ≤ (4/Z)/(n ln² n) + |ln Z|·m`, with
`n = k + 1`, `m = Q(a_k)` and `Z` the sum of the weights `1/((k+1) ln³(k+1))`. Here the law is
`Q(a_k) ∝ 1/((k+1) ln³(k+1))` on `R → a_1 | a_2 | …`. -/
theorem summable_negMulLog_bertrandMass_one_three :
    Summable fun j : ℕ => Real.negMulLog (bertrandMass 1 3 j) := by
  set Z := ∑' i, bertrandWeight 1 3 i with hZdef
  have hZ : 0 < Z := tsum_bertrandWeight_one_three_pos
  have hm : HasSum (bertrandMass 1 3) 1 := hasSum_bertrandMass_one_three
  have h2 : Summable (bertrandWeight 1 2) := summable_bertrandWeight_one (by norm_num)
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    ((h2.mul_left (4 / Z)).add (hm.summable.mul_left |Real.log Z|))
  · have hmj : 0 ≤ bertrandMass 1 3 j :=
      div_nonneg (bertrandWeight_one_pos 3 j).le hZ.le
    have hmj1 : bertrandMass 1 3 j ≤ 1 := by
      have := hm.summable.le_tsum j (fun i _ => div_nonneg (bertrandWeight_one_pos 3 i).le hZ.le)
      rwa [hm.tsum_eq] at this
    exact Real.negMulLog_nonneg hmj hmj1
  · have hx2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by have := j.cast_nonneg (α := ℝ); linarith
    have hL := FiniteRuleWitness.log_add_two_pos j
    set x : ℝ := (j : ℝ) + 2
    set L := Real.log x
    have hLx : L ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL).trans (by linarith)
    have hlogL' : Real.log L ≤ Real.log x := Real.log_le_log hL hLx
    have hw : bertrandWeight 1 3 j = 1 / (x * L ^ 3) := by
      simp [bertrandWeight, x, L]
    have hw2 : bertrandWeight 1 2 j = 1 / (x * L ^ 2) := by
      simp [bertrandWeight, x, L]
    have hmass : bertrandMass 1 3 j = 1 / (x * L ^ 3) / Z := by rw [bertrandMass, hw]
    have hmpos : 0 < 1 / (x * L ^ 3) / Z := by positivity
    rw [hmass, hw2, Real.negMulLog, Real.log_div (by positivity) hZ.ne', Real.log_div one_ne_zero
      (by positivity), Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have habs : -Real.log Z ≤ |Real.log Z| := neg_le_abs _
    have key : -(1 / (x * L ^ 3) / Z) * (0 - (Real.log x + 3 * Real.log L) - Real.log Z) ≤
        1 / (x * L ^ 3) / Z * (4 * L + |Real.log Z|) := by
      have : 0 - (Real.log x + 3 * Real.log L) - Real.log Z ≥ -(4 * L + |Real.log Z|) := by
        have : Real.log x = L := rfl
        linarith [le_abs_self (Real.log Z)]
      nlinarith
    calc _ ≤ 1 / (x * L ^ 3) / Z * (4 * L + |Real.log Z|) := key
      _ = 4 / Z * (1 / (x * L ^ 2)) + |Real.log Z| * (1 / (x * L ^ 3) / Z) := by
        field_simp

/-- **The row entropy is finite.** Here the law is `Q(a_k) ∝ 1/((k+1) ln³(k+1))` on
`R → a_1 | a_2 | …`. -/
theorem rowEntropy_cubeLogLaw_ne_top : terminalSkeleton.rowEntropy cubeLogLaw.rows () ≠ ⊤ := by
  change ∑' j : ℕ,
    ENNReal.ofReal (Real.negMulLog (ENNReal.ofReal (bertrandMass 1 3 j)).toReal) ≠ ⊤
  have hnn : ∀ j, 0 ≤ bertrandMass 1 3 j := fun j =>
    div_nonneg (bertrandWeight_one_pos 3 j).le tsum_bertrandWeight_one_three_pos.le
  have hle : ∀ j, bertrandMass 1 3 j ≤ 1 := fun j => by
    have := hasSum_bertrandMass_one_three.summable.le_tsum j (fun i _ => hnn i)
    rwa [hasSum_bertrandMass_one_three.tsum_eq] at this
  simp_rw [ENNReal.toReal_ofReal (hnn _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => Real.negMulLog_nonneg (hnn j) (hle j))
    summable_negMulLog_bertrandMass_one_three]
  exact ENNReal.ofReal_ne_top

/-- **Finite entropy does not force a row exponent below one.** The law
`Q(a_k) ∝ 1/((k+1) ln³(k+1))` on the terminal skeleton `R → a_1 | a_2 | …` is safe, has finite row
entropy, and has row exponent one. -/
theorem finiteEntropy_rowExponent_one :
    terminalSkeleton.IsSafeLaw cubeLogLaw ∧ terminalSkeleton.rowEntropy cubeLogLaw.rows () ≠ ⊤ ∧
      terminalSkeleton.rowExponent cubeLogLaw.rows () = 1 :=
  ⟨isSafeLaw_bertrandLaw _, rowEntropy_cubeLogLaw_ne_top, rowExponent_cubeLogLaw⟩

end FiniteEntropyRowWitness

open LeastFixedPointWitness HeavyTerminalProductionsWitness FiniteEntropyRowWitness in
/-- **The row exponent, whole.** On every countable skeleton, every row's entropy is at most
`Σ_p P(p|R)^β/(e(1 − β))` for every `β < 1`; so a law's row of infinite entropy has row exponent
one. The converse fails: on the terminal skeleton `R → a_1 | a_2 | …`, the law
`Q(a_k) ∝ 1/((k+1) ln³(k+1))` (`k ≥ 1`) is safe, of finite row entropy and row exponent one. -/
theorem rowEntropy_rowExponent {V : Type*} (G : CountableSkeleton V) :
    (∀ (P : ∀ R, G.Production R → ℝ≥0∞) (R : V) {β : ℝ}, β < 1 →
      G.rowEntropy P R ≤ ENNReal.ofReal (1 / (Real.exp 1 * (1 - β))) * ∑' p, P R p ^ β) ∧
    (∀ (Q : G.ProperLaw) (R : V), G.rowEntropy Q.rows R = ⊤ → G.rowExponent Q.rows R = 1) ∧
    ∃ Q : terminalSkeleton.ProperLaw, (∀ j, Q.rows () j = ENNReal.ofReal (bertrandMass 1 3 j)) ∧
      terminalSkeleton.IsSafeLaw Q ∧ terminalSkeleton.rowEntropy Q.rows () ≠ ⊤ ∧
      terminalSkeleton.rowExponent Q.rows () = 1 :=
  ⟨fun P R _ hβ => rowEntropy_le_tsum_rpow P R hβ,
    fun Q _ h => rowExponent_eq_one_of_rowEntropy_eq_top Q h,
    cubeLogLaw, fun _ => rfl, finiteEntropy_rowExponent_one⟩

end CountableSkeleton

end PricedGrammars
