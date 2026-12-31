/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.LawVisits
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.DerivationLaw.BranchingProcess.LawVisitsFinishing
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# Witnesses: visitation and finishing at critical and supercritical laws

Three witnesses on two hand-built witness grammars show what the identity "uses are visits
times the row" (`LawVisitation.uses_eq_visits_mul`) and the finishing results of
`LawVisitsFinishing` need. They are witnesses only: every statement is about one literal law on
one literal skeleton.

## Main definitions

* `LawVisitsFinishingWitness.binary` — one rule with a pair production `⟨R⟩⟨R⟩` and a terminal.
* `LawVisitsFinishingWitness.chain` — rules `0` and `1`, each with a production referencing
  rule `1` and a terminal.
* `LawVisitsFinishingWitness.superRows`, `LawVisitsFinishingWitness.condRows`,
  `LawVisitsFinishingWitness.chainRows` — the literal rows read below.

## Main results

* `LawVisitsFinishingWitness.binary_half_finishProb`,
  `LawVisitsFinishingWitness.binary_half_visits` — at `(1/2, 1/2)` on `binary` (spectral radius
  exactly one) a derivation finishes with probability one and the visitation is `∞`.
* `LawVisitsFinishingWitness.superRows_finishProb`, `LawVisitsFinishingWitness.superRows_visits`,
  `LawVisitsFinishingWitness.superRows_uses_terminal` — at `(3/5, 2/5)` on `binary` (spectral
  radius `6/5`) the finishing probability is `2/3`, the visitation `10/3` and the uses of the
  terminal `2`, while the visitation times the terminal's row is `4/3`.
* `LawVisitsFinishingWitness.prob_superRows`, `LawVisitsFinishingWitness.condRows_visits`,
  `LawVisitsFinishingWitness.condRows_uses_terminal` — under `superRows` every derivation has `2/3`
  times its probability under the conditioned rows `(2/5, 3/5)`, at which the visitation is `5` and
  the uses of the terminal `3`.
* `LawVisitsFinishingWitness.chainRows_finishProb_one`,
  `LawVisitsFinishingWitness.chainRows_finishProb_zero`,
  `LawVisitsFinishingWitness.chainRows_visits`,
  `LawVisitsFinishingWitness.chainRows_uses` — on `chain` with rows `(1/2, 1/2)` at `0` and
  `(1, 0)` at `1` (spectral radius one) rule `1` never finishes, rule `0` finishes with
  probability `1/2`, its visitation is `1/2` and the reference production at `0` is used `0`
  times, while the visitation times its row is `1/4`.
* `LawVisitsFinishingWitness.lawVisits_finishing_witness` — the three collected.

## Modeling decisions

* **Literal skeletons and rows.** The skeletons and the rows are written out; the rows are
  checked proper (`IsProperLaw`). Nothing here prices, builds or edits a row: each law is given
  and only measured.
* **The values are true values.** Finishing probabilities, visitations and uses are the
  `LawVisitation.finishProb`, `LawVisitation.visits` and `LawVisitation.uses`, sums over the
  complete derivations in `[0, ∞]`; `∞` is kept.
* **The supercritical values through a second law.** At `(3/5, 2/5)` every finite derivation has
  exactly `2/3` times its probability under the subcritical rows `(2/5, 3/5)`
  (`LawVisitsFinishingWitness.prob_superRows`), so every sum over derivations is `2/3` times the
  subcritical one, read off the Neumann series of a `1 × 1` mean matrix `4/5`. The rows
  `(2/5, 3/5)` serve only as a measuring device.
* **The critical binary law through the critical finishing theorem.** Finishing at `(1/2, 1/2)`
  is `LawVisitation.finishProb_eq_one_of_spectralRadius_le_one`, fed the terminal derivation of
  probability `1/2`.

## Scope

* These are witnesses, not theorems about grammars in general: they show that the uses identity
  fails without finishing (the supercritical law and the chain law), and that at a critical law
  that finishes the visitation can be infinite.
* The spectral radius of the chain law is one, and the chain law's rule `1` has a zero row entry;
  the witness says nothing about critical laws strictly positive on their support beyond what
  `LawVisitation.finishProb_eq_one_of_spectralRadius_le_one` proves.

## Tags

witness, finishing probability, visitation, critical law, supercritical law
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

open Matrix

namespace PricedGrammars

namespace LawVisitsFinishingWitness

open Skeleton LawVisitation

/-- **The binary skeleton**: one rule with the productions `⟨R⟩⟨R⟩` (production `0`) and a
terminal (production `1`). -/
@[reducible] def binary : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if (p : ℕ) = 0 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The chain skeleton**: rules `0` and `1`; `0 → ⟨1⟩ | b` and `1 → ⟨1⟩ | a`, production `0`
the reference to rule `1`, production `1` terminal, at both rules. -/
@[reducible] def chain : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p S := if (p : ℕ) = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-! ### The critical binary law -/

/-- The rows `(1/2, 1/2)` on `binary` are proper. -/
theorem binary_half_proper : binary.IsProperLaw (fun _ _ => 1 / 2) := by
  refine ⟨fun _ _ => by norm_num, fun _ => ?_⟩
  simp

/-- The mean matrix of `(1/2, 1/2)` on `binary` has spectral radius one. -/
theorem binary_half_spectralRadius :
    spectralRadius ℂ ((binary.meanMatrix (fun _ _ => 1 / 2)).map Complex.ofReal) = 1 := by
  have h := spectralRadius_eq_of_mulVec_eq (A := binary.meanMatrix (fun _ _ => (1 : ℝ) / 2))
    (v := fun _ => 1) (c := 1) (binary.meanMatrix_nonneg fun _ _ => by norm_num)
    (fun _ => one_pos) (fun i => by
      simp [Matrix.mulVec, dotProduct, Skeleton.meanMatrix_apply])
  rwa [ENNReal.ofReal_one] at h

/-- At `(1/2, 1/2)` on `binary` a derivation finishes with probability one. -/
theorem binary_half_finishProb :
    finishProb (G := binary) (fun _ _ => 1 / 2) () = 1 := by
  refine finishProb_eq_one_of_spectralRadius_le_one binary_half_proper
    binary_half_spectralRadius.le (fun R => ?_) ()
  let τ : binary.Derivation R := .node (1 : Fin 2) fun _ i => Fin.elim0 i
  have hτ : τ.prob (fun _ _ => (1 : ℝ) / 2) = 1 / 2 := by
    have : IsEmpty (Σ S : Unit, Fin (binary.mult R 1 S)) := ⟨fun c => c.2.elim0⟩
    rw [Derivation.prob_node, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
  rw [hτ]
  norm_num

/-- At `(1/2, 1/2)` on `binary` the visitation of the rule is `∞`. -/
theorem binary_half_visits :
    visits (G := binary) (fun _ _ => 1 / 2) () () = ⊤ := by
  rw [visits_eq_tsum_pow binary_half_proper binary_half_finishProb]
  have hM : DerivationLaw.lawMeanMatrix (binary.rowsLaw (fun _ _ => 1 / 2) binary_half_proper)
      = 1 := by
    ext i j
    rw [DerivationLaw.lawMeanMatrix_apply _]
    have hrow : ∀ p : binary.Production i,
        (binary.rowsLaw (fun _ _ => (1 : ℝ) / 2) binary_half_proper).productionLaw i p
          = ENNReal.ofReal (1 / 2) := fun _ => rfl
    simp only [hrow]
    simp only [one_div, Fin.val_eq_zero_iff, Fin.isValue,
      Nat.cast_ite, Nat.cast_ofNat, CharP.cast_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, one_apply_eq]
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simp only [hM, one_pow]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-! ### The supercritical binary law and its conditioned law -/

/-- The supercritical rows `(3/5, 2/5)` on the binary skeleton. -/
noncomputable abbrev superRows : binary.ProdFun := fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5

/-- The rows `(2/5, 3/5)` on the binary skeleton: under them each finite derivation has its
probability under `superRows` divided by `2/3` (`prob_superRows`). -/
noncomputable abbrev condRows : binary.ProdFun := fun _ p => if (p : ℕ) = 0 then 2 / 5 else 3 / 5

/-- The rows `(3/5, 2/5)` on `binary` are proper. -/
theorem superRows_proper : binary.IsProperLaw superRows := by
  refine ⟨fun _ p => by simp only [superRows]; split_ifs <;> norm_num, fun _ => ?_⟩
  simp [superRows]
  norm_num

/-- The rows `(2/5, 3/5)` on `binary` are proper. -/
theorem condRows_proper : binary.IsProperLaw condRows := by
  refine ⟨fun _ p => by simp only [condRows]; split_ifs <;> norm_num, fun _ => ?_⟩
  simp [condRows]
  norm_num

/-- The mean matrix of `(3/5, 2/5)` on `binary` has spectral radius `6/5`. -/
theorem superRows_spectralRadius :
    spectralRadius ℂ ((binary.meanMatrix superRows).map Complex.ofReal)
      = ENNReal.ofReal (6 / 5) :=
  spectralRadius_eq_of_mulVec_eq (v := fun _ => 1)
    (binary.meanMatrix_nonneg superRows_proper.1) (fun _ => one_pos) (fun i => by
      simp [Matrix.mulVec, dotProduct, Skeleton.meanMatrix_apply]
      norm_num)

/-- The rows `(2/5, 3/5)` on `binary` are subcritical: spectral radius `4/5`. -/
theorem condRows_subcritical : binary.IsSubcriticalLaw condRows := by
  rw [Skeleton.IsSubcriticalLaw, spectralRadius_eq_of_mulVec_eq (v := fun _ => 1) (c := 4 / 5)
    (binary.meanMatrix_nonneg condRows_proper.1) (fun _ => one_pos) (fun i => by
      simp [Matrix.mulVec, dotProduct, Skeleton.meanMatrix_apply]
      norm_num)]
  exact ENNReal.ofReal_lt_one.mpr (by norm_num)

/-- Every derivation of the binary skeleton is `2/3` times as likely under the supercritical rows
`(3/5, 2/5)` as under the conditioned rows `(2/5, 3/5)`. -/
theorem prob_superRows {R : Unit} (τ : binary.Derivation R) :
    τ.prob superRows = 2 / 3 * τ.prob condRows := by
  induction τ with
  | @node R p ch ih =>
      rw [Derivation.prob_node, Derivation.prob_node,
        Finset.prod_congr rfl fun c _ => ih c.1 c.2, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_sigma]
      obtain ⟨k, hk⟩ := p
      interval_cases k <;> simp <;> ring

/-- Every derivation of `binary` is `2/3` times as likely under the rows `(3/5, 2/5)` as under
`(2/5, 3/5)`, read in `[0, ∞]` (`prob_superRows`). -/
theorem ofReal_prob_superRows {R : Unit} (τ : binary.Derivation R) :
    ENNReal.ofReal (τ.prob superRows)
      = ENNReal.ofReal (2 / 3) * ENNReal.ofReal (τ.prob condRows) := by
  rw [prob_superRows, ENNReal.ofReal_mul (by norm_num)]

/-- At `(3/5, 2/5)` on `binary` a derivation finishes with probability `2/3`. -/
theorem superRows_finishProb : finishProb superRows () = ENNReal.ofReal (2 / 3) := by
  have h := Skeleton.tsum_ofReal_prob_eq_one condRows_proper condRows_subcritical ()
  rw [finishProb, tsum_congr fun τ => ofReal_prob_superRows τ, ENNReal.tsum_mul_left, h, mul_one]

/-- At `(2/5, 3/5)` on `binary` the visitation of the rule is `5`. -/
theorem condRows_visits : visits condRows () () = ENNReal.ofReal 5 := by
  have hpow : ∀ k : ℕ, (binary.meanMatrix condRows ^ k) () () = (4 / 5 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Fintype.sum_unique, ih, pow_succ]
        simp [Skeleton.meanMatrix_apply]
        norm_num
  rw [← ENNReal.ofReal_toReal (visits_ne_top condRows_proper condRows_subcritical () ()),
    toReal_visits condRows_proper condRows_subcritical, tsum_congr hpow,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- At `(2/5, 3/5)` on `binary` the terminal production is used `3` times in expectation. -/
theorem condRows_uses_terminal :
    uses condRows () (R := ()) (1 : Fin 2) = ENNReal.ofReal 3 := by
  rw [uses_eq_visits_mul condRows_proper
      (Skeleton.tsum_ofReal_prob_eq_one condRows_proper condRows_subcritical ()),
    condRows_visits, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- At `(3/5, 2/5)` on `binary` the visitation of the rule is `10/3`. -/
theorem superRows_visits : visits superRows () () = ENNReal.ofReal (10 / 3) := by
  rw [visits, tsum_congr fun τ => by rw [ofReal_prob_superRows τ, mul_assoc],
    ENNReal.tsum_mul_left, ← visits, condRows_visits, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- At `(3/5, 2/5)` on `binary` the terminal production is used `2` times in expectation. -/
theorem superRows_uses_terminal :
    uses superRows () (R := ()) (1 : Fin 2) = ENNReal.ofReal 2 := by
  rw [uses, tsum_congr fun τ => by rw [ofReal_prob_superRows τ, mul_assoc],
    ENNReal.tsum_mul_left, ← uses,
    uses_eq_visits_mul condRows_proper
      (Skeleton.tsum_ofReal_prob_eq_one condRows_proper condRows_subcritical ()),
    condRows_visits, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! ### The critical chain law with a zero row entry -/

/-- The chain rows on `chain`: `(1/2, 1/2)` at rule `0`, `(1, 0)` at rule `1`. -/
noncomputable abbrev chainRows : chain.ProdFun :=
  fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0

/-- The chain rows are proper. -/
theorem chainRows_proper : chain.IsProperLaw chainRows := by
  refine ⟨fun R p => by simp only [chainRows]; split_ifs <;> norm_num, fun R => ?_⟩
  fin_cases R <;> simp [chainRows]

/-- The mean matrix of the chain rows has spectral radius one. -/
theorem chainRows_spectralRadius :
    spectralRadius ℂ ((chain.meanMatrix chainRows).map Complex.ofReal) = 1 := by
  have hnn := chain.meanMatrix_nonneg chainRows_proper.1
  refine le_antisymm ?_ ?_
  · have h := spectralRadius_le_of_mulVec_le (v := fun _ => 1) (c := 1) hnn (fun _ => one_pos)
      zero_le_one (fun i => by
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Skeleton.meanMatrix_apply,
          chainRows]
        norm_num)
    rwa [ENNReal.ofReal_one] at h
  · have h := le_spectralRadius_apply_diag hnn 1
    have h1 : chain.meanMatrix chainRows 1 1 = 1 := by
      simp [Skeleton.meanMatrix_apply, chainRows]
    rwa [h1, ENNReal.ofReal_one] at h

/-- No derivation from rule `1` has positive probability under the chain rows. -/
theorem prob_chainRows_one {R : Fin 2} (τ : chain.Derivation R) (hR : R = 1) :
    τ.prob chainRows = 0 := by
  induction τ with
  | @node R p ch ih =>
      subst hR
      rw [Derivation.prob_node]
      obtain ⟨k, hk⟩ := p
      interval_cases k
      · rw [Finset.prod_eq_zero (i := ⟨1, ⟨0, by simp⟩⟩) (Finset.mem_univ _) (ih 1 _ rfl),
          mul_zero]
      · simp

/-- Under the chain rows rule `1` never finishes. -/
theorem chainRows_finishProb_one : finishProb chainRows 1 = 0 := by
  rw [finishProb, tsum_congr fun τ => by rw [prob_chainRows_one τ rfl, ENNReal.ofReal_zero],
    tsum_zero]

/-- Under the chain rows rule `0` finishes with probability `1/2`. -/
theorem chainRows_finishProb_zero : finishProb chainRows 0 = ENNReal.ofReal (1 / 2) := by
  have h1 := chainRows_finishProb_one
  rw [finishProb_eq_mass chainRows_proper] at h1 ⊢
  rw [DerivationLaw.mass_recursion _]
  have hr : ∀ p : chain.Production 0,
      (chain.rowsLaw chainRows chainRows_proper).productionLaw 0 p
        = ENNReal.ofReal (chainRows 0 p) := fun _ => rfl
  simp [Fin.sum_univ_two, Fin.prod_univ_two, hr, h1, chainRows]

/-- Under the chain rows a derivation from rule `0` of positive probability visits `0` once and
never applies the reference production `0 → ⟨1⟩`. -/
theorem chainRows_zero_counts (τ : chain.Derivation 0) :
    ENNReal.ofReal (τ.prob chainRows) * (τ.visitCount 0 : ℝ≥0∞)
        = ENNReal.ofReal (τ.prob chainRows) ∧
      ENNReal.ofReal (τ.prob chainRows) * (τ.useCount ⟨0, (0 : Fin 2)⟩ : ℝ≥0∞) = 0 := by
  cases τ with
  | node p ch =>
      rcases p with ⟨_ | _ | k, hk⟩
      · have h0 : (Derivation.node (⟨0, hk⟩ : chain.Production 0) ch).prob chainRows = 0 := by
          rw [Derivation.prob_node, Finset.prod_eq_zero (i := ⟨1, ⟨0, by simp⟩⟩)
            (Finset.mem_univ _) (prob_chainRows_one (ch 1 ⟨0, by simp⟩) rfl), mul_zero]
        rw [h0, ENNReal.ofReal_zero, zero_mul, zero_mul]
        exact ⟨rfl, rfl⟩
      · have : IsEmpty (Σ S : Fin 2, Fin (chain.mult 0 ⟨1, hk⟩ S)) := ⟨fun c => c.2.elim0⟩
        constructor
        · simp [Derivation.visitCount]
        · simp [Derivation.useCount]
      · omega

/-- Under the chain rows the visitation of rule `0` from rule `0` is `1/2`. -/
theorem chainRows_visits : visits chainRows 0 0 = ENNReal.ofReal (1 / 2) := by
  rw [visits, tsum_congr fun τ => (chainRows_zero_counts τ).1, ← finishProb,
    chainRows_finishProb_zero]

/-- Under the chain rows the reference production of rule `0` is never used. -/
theorem chainRows_uses : uses chainRows 0 (R := 0) (0 : Fin 2) = 0 := by
  rw [uses, tsum_congr fun τ => (chainRows_zero_counts τ).2, tsum_zero]

/-- **The three witnesses, collected.** (i) On the binary skeleton at `(1/2, 1/2)` (critical,
spectral radius one) a derivation finishes with probability one, the visitation is `∞`, and the uses
of each production and the visitation times its row are both `∞`. (ii) At `(3/5, 2/5)` (spectral
radius `6/5`) the finishing probability is `2/3`, the visitation `10/3`, the uses of the terminal
production `2`, and the visitation times its row `4/3 ≠ 2`. (iii) On the chain skeleton at the chain
rows (spectral radius one, a zero row entry at rule `1`) rule `1` never finishes, rule `0` finishes
with probability `1/2`, its visitation is `1/2`, the uses of `0 → ⟨1⟩` are `0`, and the visitation
times the row is `1/4 ≠ 0`. -/
theorem lawVisits_finishing_witness :
    (binary.IsProperLaw (fun _ _ => 1 / 2) ∧
      spectralRadius ℂ ((binary.meanMatrix (fun _ _ => 1 / 2)).map
        Complex.ofReal) = 1 ∧
      LawVisitation.finishProb (G := binary) (fun _ _ => 1 / 2) () = 1 ∧
      LawVisitation.visits (G := binary) (fun _ _ => 1 / 2) () () = ⊤ ∧
      ∀ p : Fin 2,
        LawVisitation.uses (G := binary) (fun _ _ => 1 / 2) () (R := ()) p = ⊤ ∧
        LawVisitation.visits (G := binary) (fun _ _ => 1 / 2) () () *
          ENNReal.ofReal (1 / 2) = ⊤) ∧
    (binary.IsProperLaw (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) ∧
      1 < spectralRadius ℂ ((binary.meanMatrix
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5)).map Complex.ofReal) ∧
      LawVisitation.finishProb (G := binary)
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () = 2 / 3 ∧
      LawVisitation.visits (G := binary)
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () () = 10 / 3 ∧
      LawVisitation.uses (G := binary)
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () (R := ()) (1 : Fin 2) = 2 ∧
      LawVisitation.visits (G := binary)
          (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () () *
        ENNReal.ofReal (2 / 5) = 4 / 3 ∧
      LawVisitation.uses (G := binary)
          (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () (R := ()) (1 : Fin 2) ≠
        LawVisitation.visits (G := binary)
          (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) () () * ENNReal.ofReal (2 / 5)) ∧
    (chain.IsProperLaw
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) ∧
      spectralRadius ℂ ((chain.meanMatrix
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0)).map
          Complex.ofReal) = 1 ∧
      LawVisitation.finishProb (G := chain)
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 1 = 0 ∧
      LawVisitation.finishProb (G := chain)
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0 = 1 / 2 ∧
      LawVisitation.visits (G := chain)
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0 0 = 1 / 2 ∧
      LawVisitation.uses (G := chain)
        (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0
          (R := 0) (0 : Fin 2) = 0 ∧
      LawVisitation.visits (G := chain)
          (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0 0 *
        ENNReal.ofReal (1 / 2) = 1 / 4 ∧
      LawVisitation.uses (G := chain)
          (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0
          (R := 0) (0 : Fin 2) ≠
        LawVisitation.visits (G := chain)
          (fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 else 0) 0 0 *
          ENNReal.ofReal (1 / 2)) := by
  have hhalf : ENNReal.ofReal (1 / 2) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hvis := binary_half_visits
  refine ⟨⟨binary_half_proper, binary_half_spectralRadius, binary_half_finishProb, hvis,
    fun p => ⟨?_, ?_⟩⟩, ⟨superRows_proper, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨chainRows_proper,
    chainRows_spectralRadius, chainRows_finishProb_one, ?_, ?_, chainRows_uses, ?_, ?_⟩⟩
  · rw [uses_eq_visits_mul binary_half_proper binary_half_finishProb p, hvis]
    exact ENNReal.top_mul (by norm_num)
  · rw [hvis]
    exact ENNReal.top_mul (by norm_num)
  · rw [superRows_spectralRadius]
    exact ENNReal.one_lt_ofReal.mpr (by norm_num)
  · rw [superRows_finishProb, ENNReal.ofReal_div_of_pos three_pos, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]
  · rw [superRows_visits, ENNReal.ofReal_div_of_pos three_pos, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]
  · rw [superRows_uses_terminal, ENNReal.ofReal_ofNat]
  · rw [superRows_visits, ← ENNReal.ofReal_mul (by norm_num),
      show (10 / 3 * (2 / 5) : ℝ) = 4 / 3 by norm_num, ENNReal.ofReal_div_of_pos three_pos,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  · rw [superRows_uses_terminal, superRows_visits, ← ENNReal.ofReal_mul (by norm_num),
      Ne, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)]
    norm_num
  · rw [chainRows_finishProb_zero, hhalf]
  · rw [chainRows_visits, hhalf]
  · rw [chainRows_visits, ← ENNReal.ofReal_mul (by norm_num),
      show (1 / 2 * (1 / 2) : ℝ) = 1 / 4 by norm_num, ENNReal.ofReal_div_of_pos four_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  · rw [chainRows_uses, chainRows_visits, ← ENNReal.ofReal_mul (by norm_num), Ne, eq_comm,
      ENNReal.ofReal_eq_zero, not_le]
    norm_num

end LawVisitsFinishingWitness

end PricedGrammars
