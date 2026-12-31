/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.StructureChange.HandOnSafety

/-!
# The strata at orders one and two do not determine the expected distinct count

The expected number of distinct derivations among independent draws is a sum over derivations,
`Σ_τ [1 − Π_k (1 − μ_k(τ))^{n_k}]` (`Occupancy.DrawFamily.expectedDistinct`; for a staged run it
is the mean distinct count, `StageClock.lintegral_distinctCount_prefix_sweepMeasure`). This
module shows by a labelled witness that it is not a function of the stratum sums
`strataSum P s n β` of the drawing law at the orders `β = 1` and `β = 2`.

The witness is one rule `S → a | b | c` with three terminal productions. The rows
`(1/2, 1/4, 1/4)` and `(1/6, 5/12, 5/12)` are proper, strictly positive and subcritical; their
stratum sums agree at every size for `β ∈ {1, 2}` (both rows have `Σ P² = 3/8`), while three
independent draws from their derivation laws have expected distinct counts `65/32` and
`583/288`.

## Main definitions

* `ExactRepeatWitness.skeleton` — the skeleton `S → a | b | c`, zero surcharge.
* `ExactRepeatWitness.derivEquiv` — its derivations are its three productions.

## Main results

* `ExactRepeatWitness.rows_isProperLaw_isPositiveLaw_isSubcriticalLaw` — each of the two rows
  is proper, strictly positive and subcritical.
* `ExactRepeatWitness.strataSum_eq` — the stratum sum of any rows at size `n` and order `β` is
  `Σ_e P(e)^β` at `n = 1` and `0` otherwise.
* `ExactRepeatWitness.expectedDistinct_threeDraws` — for proper rows, the expected distinct
  count of three draws from the derivation law is `Σ_e (1 − (1 − P(e))³)`.
* `ExactRepeatWitness.strataSum_eq_and_expectedDistinct_ne` — the two rows have equal stratum
  sums at every size for `β ∈ {1, 2}`, and expected distinct counts `65/32 ≠ 583/288` under
  three draws.

## Modeling decisions

* The rows are given as functions on the productions of the one rule; each is proper, strictly
  positive and subcritical (`ExactRepeatWitness.rows_isProperLaw_isPositiveLaw_isSubcriticalLaw`),
  so at every positive charge it is the pricing output of exactly one share vector
  (`Skeleton.existsUnique_chart_eq_of_isSubcriticalLaw`; the witness is productive). The module
  installs no row: it only measures the two laws.
* "Three draws from the one law" is the draw family of one stage of three draws from
  `skeleton.derivationMeasure P hPp 0`; its expected distinct count is the product formula
  `Occupancy.DrawFamily.expectedDistinct`, in `ℝ≥0∞`.
* Stratum sums are `Skeleton.strataSum` at the one rule.

## Scope

* This is a witness on one hand-built skeleton: it shows that the stratum sums at orders one and
  two cannot determine the expected distinct count in general. It proves nothing about which
  further information does determine it beyond the product formula itself.
* Only the orders `β = 1` and `β = 2` are compared.
* The general product formula for a staged run is not proved here; it is
  `StageClock.lintegral_distinctCount_prefix_sweepMeasure` with
  `StageClock.repeatFraction_runDrawFamily`.

## Tags

witness
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace ExactRepeatWitness

open Skeleton DerivationLaw

/-- **The witness skeleton** `S → a | b | c`: one rule with three terminal productions and zero
surcharge. -/
abbrev skeleton : Skeleton (Fin 1) where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The derivations of the witness are its productions**: the derivation applying production
`p` at the one rule and stopping. -/
def derivEquiv : Fin 3 ≃ skeleton.Derivation 0 where
  toFun p := .node p fun _ i => i.elim0
  invFun
    | .node p _ => p
  left_inv _ := rfl
  right_inv τ := by
    cases τ with
    | node p ch =>
      change Derivation.node p _ = _
      congr 1
      funext S i
      exact i.elim0

/-- Any nonnegative rows of the witness are subcritical: no production references a rule. -/
lemma isSubcriticalLaw {P : skeleton.ProdFun} (hP : ∀ e, 0 ≤ P 0 e) :
    skeleton.IsSubcriticalLaw P :=
  isSubcriticalLaw_of_rankDecreasing (rank := fun _ => 0)
    (fun R e => by rw [Subsingleton.elim R 0]; exact hP e) fun _ _ _ h => absurd rfl h

/-- **The stratum sums of the witness**: every derivation has one node, so the stratum sum is
`Σ_e P(e)^β` at size `1` and `0` at every other size. -/
lemma strataSum_eq (P : skeleton.ProdFun) (n : ℕ) (β : ℝ) :
    skeleton.strataSum P 0 n β =
      if n = 1 then ∑ e, ENNReal.ofReal (P 0 e) ^ β else 0 := by
  have hc (p : Fin 3) : nodeCount (derivEquiv p) = 1 :=
    Skeleton.nodeCount_node_of_forall_mult_eq_zero skeleton (R := 0) p
      (fun _ i => i.elim0) fun _ => rfl
  have hp (p : Fin 3) : (derivEquiv p).prob P = P 0 p :=
    Derivation.prob_node_of_mult_eq_zero P p (fun _ => rfl) _
  rw [Skeleton.strataSum_eq, ← derivEquiv.tsum_eq, tsum_fintype]
  simp only [hc, hp]
  by_cases h : n = 1
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **Both witness rows are proper, strictly positive and subcritical**: `(1/2, 1/4, 1/4)` and
`(1/6, 5/12, 5/12)`. -/
theorem rows_isProperLaw_isPositiveLaw_isSubcriticalLaw (P : skeleton.ProdFun)
    (hP : (∀ e, P 0 e = ![1 / 2, 1 / 4, 1 / 4] e) ∨ (∀ e, P 0 e = ![1 / 6, 5 / 12, 5 / 12] e)) :
    skeleton.IsProperLaw P ∧ skeleton.IsPositiveLaw P ∧ skeleton.IsSubcriticalLaw P := by
  have hpos : ∀ R e, 0 < P R e := by
    intro R e
    rw [Subsingleton.elim R 0]
    rcases hP with h | h <;> rw [h] <;> fin_cases e <;> norm_num
  refine ⟨⟨fun R e => (hpos R e).le, fun R => ?_⟩, hpos,
    isSubcriticalLaw fun e => (hpos 0 e).le⟩
  rw [Subsingleton.elim R 0, Fin.sum_univ_three]
  rcases hP with h | h <;> rw [h 0, h 1, h 2] <;> norm_num [Matrix.cons_val_two]

/-- **Three draws from the witness's derivation law**: for proper rows `P`, the expected number
of distinct derivations among three independent draws is `Σ_e (1 − (1 − P(e))³)`. -/
lemma expectedDistinct_threeDraws {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) :
    (⟨{0}, fun _ => skeleton.derivationMeasure P hPp 0, fun _ => 3⟩ :
        Occupancy.DrawFamily (skeleton.Derivation 0) ℕ).expectedDistinct =
      ENNReal.ofReal (∑ e, (1 - (1 - P 0 e) ^ 3)) := by
  have hsub := isSubcriticalLaw (P := P) fun e => hPp.1 0 e
  have hle : ∀ e, P 0 e ≤ 1 := fun e => by
    rw [← hPp.2 0]
    exact Finset.single_le_sum (fun e _ => hPp.1 0 e) (Finset.mem_univ e)
  have hnn : ∀ e, 0 ≤ 1 - (1 - P 0 e) ^ 3 := fun e =>
    sub_nonneg.2 (pow_le_one₀ (by linarith [hle e]) (by linarith [hPp.1 0 e]))
  rw [Occupancy.DrawFamily.expectedDistinct_eq, ← derivEquiv.tsum_eq, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun e _ => hnn e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Occupancy.DrawFamily.missProb_eq, Finset.prod_singleton]
  dsimp only
  rw [RootConditioning.derivationMeasure_singleton _ hPp hsub]
  change 1 - (1 - ENNReal.ofReal (Derivation.prob P (.node e _))) ^ 3 = _
  rw [Derivation.prob_node_of_mult_eq_zero P e (fun _ => rfl)]
  have h1 : 0 ≤ 1 - P 0 e := by linarith [hle e]
  rw [ENNReal.ofReal_sub _ (pow_nonneg h1 3), ENNReal.ofReal_pow h1,
    ENNReal.ofReal_sub _ (hPp.1 0 e), ENNReal.ofReal_one]

/-- **Equal strata at orders one and two, different expected distinct counts.** At the rows
`(1/2, 1/4, 1/4)` and `(1/6, 5/12, 5/12)` of the witness, the stratum sums agree at every size
for `β ∈ {1, 2}`, while three independent draws from the two derivation laws have expected
distinct counts `65/32` and `583/288`, which differ. -/
theorem strataSum_eq_and_expectedDistinct_ne (P Q : skeleton.ProdFun)
    (hPp : skeleton.IsProperLaw P) (hQp : skeleton.IsProperLaw Q)
    (hP : ∀ e, P 0 e = ![1 / 2, 1 / 4, 1 / 4] e) (hQ : ∀ e, Q 0 e = ![1 / 6, 5 / 12, 5 / 12] e) :
    (∀ n : ℕ, ∀ β ∈ ({1, 2} : Set ℝ),
        skeleton.strataSum P 0 n β = skeleton.strataSum Q 0 n β) ∧
      (⟨{0}, fun _ => skeleton.derivationMeasure P hPp 0, fun _ => 3⟩ :
          Occupancy.DrawFamily (skeleton.Derivation 0) ℕ).expectedDistinct =
        ENNReal.ofReal (65 / 32) ∧
      (⟨{0}, fun _ => skeleton.derivationMeasure Q hQp 0, fun _ => 3⟩ :
          Occupancy.DrawFamily (skeleton.Derivation 0) ℕ).expectedDistinct =
        ENNReal.ofReal (583 / 288) ∧
      ENNReal.ofReal (65 / 32) ≠ ENNReal.ofReal (583 / 288) := by
  refine ⟨fun n β hβ => ?_, ?_, ?_, ?_⟩
  · rw [strataSum_eq, strataSum_eq]
    split_ifs
    · rw [Fin.sum_univ_three, Fin.sum_univ_three, hP 0, hP 1, hP 2, hQ 0, hQ 1, hQ 2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      rcases hβ with rfl | rfl
      · simp only [ENNReal.rpow_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      · simp only [ENNReal.rpow_two]
        rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num
    · rfl
  · rw [expectedDistinct_threeDraws, Fin.sum_univ_three, hP 0, hP 1, hP 2]
    norm_num [Matrix.cons_val_two]
  · rw [expectedDistinct_threeDraws, Fin.sum_univ_three, hQ 0, hQ 1, hQ 2]
    norm_num [Matrix.cons_val_two]
  · rw [Ne, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)]
    norm_num

end ExactRepeatWitness

end PricedGrammars
