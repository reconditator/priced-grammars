/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargedCensus
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Pricing.ExchangeRateAtWall
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Two critical classes, one above the other: the limit is read at the lower one

On `A → ⟨A⟩⟨A⟩ | ⟨B⟩`, `B → ⟨B⟩⟨B⟩ | b` let both rules take their double reference with probability
`1/2 − ε`. At `ε = 0` both rules are critical, and `A` leads to `B`. As `ε` decreases to `0` the
exchange rate from `A` tends to the quotient of the charges per node at `B` alone: from the unit
charge to the charge that is `1` at `A` and `3` at `B`, the limit is `3`.

## Main results

* `ChainedClassesWitness.tendsto_exchangeRate_rows` — the exchange rate from `A`, from the unit
  charge to the charge `1` at `A` and `3` at `B`, tends to `3`.
* `ChainedClassesWitness.isProperLaw_rows`, `ChainedClassesWitness.isSubcriticalLaw_rows` — the laws
  are proper for `0 ≤ ε ≤ 1/2`, and subcritical for `0 < ε ≤ 1/2`.

## Modeling decisions

* The rules are `Fin 2`. The laws are given, one for each `ε`; no charge and share vector are named
  whose pricing output they are.

## Scope

* One approach is shown, with the same `ε` at both rules. That every approach has the same limit is
  `Skeleton.tendsto_exchangeRate_of_critical_class_heightOne`.

## Tags

witness, exchange rate, wall, critical class of height one
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix

namespace PricedGrammars

namespace ChainedClassesWitness

open Skeleton

/-- **The witness grammar** `A → ⟨A⟩⟨A⟩ | ⟨B⟩`, `B → ⟨B⟩⟨B⟩ | b`: `A` is `0`, `B` is `1`, and the
production `true` references its own rule twice. -/
def chain : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if S = R then 2 else 0) else (if R = 0 ∧ S = 1 then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The laws on the witness grammar**: the production `true` with probability `1/2 − ε` and the
other with `1/2 + ε`, at both rules. At `ε = 0` both rules are critical. -/
def rows (ε : ℝ) : chain.ProdFun := fun _ (p : Bool) =>
  if p then 1 / 2 - ε else 1 / 2 + ε

theorem meanMatrix_rows (ε : ℝ) :
    chain.meanMatrix (rows ε) = !![1 - 2 * ε, 1 / 2 + ε; 0, 1 - 2 * ε] := by
  ext R S
  rw [meanMatrix_apply]
  change ∑ p : Bool, _ = _
  rw [Fintype.sum_bool]
  fin_cases R <;> fin_cases S <;> simp [chain, rows] <;> ring

/-- **The laws on the witness grammar are proper** for `0 ≤ ε ≤ 1/2`. -/
theorem isProperLaw_rows {ε : ℝ} (h0 : 0 ≤ ε) (h : ε ≤ 1 / 2) : chain.IsProperLaw (rows ε) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · change Bool at p
    cases p <;> simp [rows] <;> linarith
  · change (∑ p : Bool, if p then 1 / 2 - ε else 1 / 2 + ε : ℝ) = 1
    rw [Fintype.sum_bool]
    norm_num

/-- **The laws on the witness grammar are subcritical** for `0 < ε ≤ 1/2`. -/
theorem isSubcriticalLaw_rows {ε : ℝ} (h0 : 0 < ε) (h : ε ≤ 1 / 2) :
    chain.IsSubcriticalLaw (rows ε) := by
  refine isSubcriticalLaw_of_sum_mul_prodChargeFun_le chain (γ := fun _ _ => 1)
    (fun _ _ => one_pos) (isProperLaw_rows h0.le h)
    (x := ![(1 + (1 / 2 + ε) * (1 / (2 * ε))) / (2 * ε), 1 / (2 * ε)]) (fun R => ?_) fun R => ?_
  · have h1 : 0 ≤ (1 + (1 / 2 + ε) * (1 / (2 * ε))) / (2 * ε) := by positivity
    have h2 : 0 ≤ 1 / (2 * ε) := by positivity
    fin_cases R
    exacts [h1, h2]
  · change ∑ p : Bool, _ ≤ _
    rw [Fintype.sum_bool]
    refine le_of_eq ?_
    fin_cases R <;> simp [rows, chain, Skeleton.prodChargeFun, Skeleton.prodCharge] <;>
      field_simp <;> ring

theorem tendsto_rows : Tendsto rows (𝓝[>] 0) (𝓝 (rows 0)) := by
  refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds
  refine continuous_pi fun R => continuous_pi fun p => ?_
  change Bool at p
  cases p
  · exact (continuous_const.add continuous_id : Continuous fun ε : ℝ => 1 / 2 + ε)
  · exact (continuous_const.sub continuous_id : Continuous fun ε : ℝ => 1 / 2 - ε)

theorem reachable_one (R : Fin 2) : (chain.meanMatrix (rows 0)).Reachable R 1 := by
  refine ⟨1, one_pos, ?_⟩
  rw [pow_one, meanMatrix_rows]
  fin_cases R <;> norm_num

theorem not_reachable_one_zero : ¬ (chain.meanMatrix (rows 0)).Reachable 1 0 := by
  rintro ⟨k, -, hk⟩
  have h : ∀ k : ℕ, ((chain.meanMatrix (rows 0)) ^ k) 1 0 = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, meanMatrix_rows]; norm_num
  rw [h k] at hk
  exact lt_irrefl _ hk

theorem isClass_one :
    (chain.meanMatrix (rows 0)).IsClass (({1} : Finset (Fin 2)) : Set (Fin 2)) where
  nonempty := ⟨1, by simp⟩
  connected := by
    intro i hi j hj
    obtain rfl : i = 1 := by simpa using hi
    obtain rfl : j = 1 := by simpa using hj
    exact reachable_one 1
  maximal := by
    rintro v - ⟨c, hc, h⟩
    obtain rfl : c = 1 := by simpa using hc
    fin_cases v
    · exact absurd h not_reachable_one_zero
    · simp

/-- **The class above does not enter the limit**: on the witness grammar, at `ε = 0` the rules `A`
and `B` are both critical and `A` leads to `B`. The exchange rate from `A` under the laws `rows ε`,
from the unit charge to the charge `1` at `A` and `3` at `B`, tends to `3` as `ε` decreases to `0`,
the quotient of the charges per node at `B`. -/
theorem tendsto_exchangeRate_rows : Tendsto (fun ε => chain.exchangeRate (rows ε) (fun _ _ => 1)
    (fun R _ => if R = 0 then 1 else 3) 0) (𝓝[>] 0) (𝓝 3) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    exact ⟨hε.1, hε.2.le⟩
  have hsub := hev.mono fun ε h => isSubcriticalLaw_rows h.1 h.2
  have hpr := hev.mono fun ε h => isProperLaw_rows h.1.le h.2
  have hQ0 := (isProperLaw_rows (le_refl 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)).1
  have hC : (chain.meanMatrix (rows 0)).componentRadius {1} = 1 := by
    rw [Matrix.componentRadius_singleton (chain.meanMatrix_nonneg hQ0), meanMatrix_rows]
    norm_num
  have hρ := realRadius_eq_one_of_tendsto hsub hQ0 tendsto_rows hC
  have hu : chain.IsLeftPerronVector (rows 0) ![0, 1] := by
    refine ⟨fun R => by fin_cases R <;> simp, fun h => by simpa using congrFun h 1, ?_⟩
    rw [hρ, meanMatrix_rows]
    ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hs : ∀ R : Fin 2, Relation.ReflTransGen (Condensation.Refs chain) 0 R := by
    intro R
    fin_cases R
    · exact .refl
    · exact .single ⟨false, by simp [chain]⟩
  have h := tendsto_exchangeRate_of_critical_class_heightOne (s := (0 : Fin 2)) hpr hsub
    tendsto_rows
    isClass_one hC ⟨1, by simp, CountFlow.UsedReaches.refl.step (T := (0 : Fin 2)) false
      (by simp [rows]) (by simp [chain])⟩
    (fun K hK _ _ => by
      obtain ⟨T, hT⟩ := hK.nonempty
      exact ⟨T, hT, 1, by simp, reachable_one T⟩) hu (fun R hR => absurd (hs R) hR)
    (A := fun _ _ => 1) (fun _ _ => one_pos) (fun R _ => if R = 0 then 1 else 3)
  convert h using 2
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [chargePerNode]
  change _ = (_ * ∑ p : Bool, _ + _ * ∑ p : Bool, _) / (_ * ∑ p : Bool, _ + _ * ∑ p : Bool, _)
  simp only [Fintype.sum_bool]
  simp [rows]
  norm_num

end ChainedClassesWitness

end PricedGrammars

end
