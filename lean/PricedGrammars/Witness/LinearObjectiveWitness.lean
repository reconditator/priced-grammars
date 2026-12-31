/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Estimation.CountConditions
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Solver.BracketVisitationEnclosure

/-!
# Witness: an optimum of a linear objective that no law attains

On the grammar `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c` (rules `S = 0`, `A = 1`), maximise the expected
uses of `A → b⟨A⟩` among the flows from `S` of expected size at most `L > 2`. A strictly positive
flow meets the size condition strictly, the value of this linear program is `L − 1`, and it is
attained on the flows only at the circulation on `A` that never enters `A` from `S`
(`N(S → ⟨A⟩) = 0`, `N(A → b⟨A⟩) = L − 1`). No probability law on derivations from `S` of finite mean
size has that circulation as expected uses: it is not anchored. Laws approach the value only by
entering `A` rarely and staying long.

## Main definitions

* `LinearObjectiveWitness.graph` — the skeleton, on `Fin 2`, productions indexed by `Bool`.
* `LinearObjectiveWitness.size` — the one count condition, weight `1` on every production.
* `LinearObjectiveWitness.lin` — the objective, `1` on `A → b⟨A⟩`.
* `LinearObjectiveWitness.circulation` — the optimal flow.
* `LinearObjectiveWitness.law` — rows entering `A` with probability `ε`, leaving at rate
  `ε/(L − 1)`.

## Main results

* `LinearObjectiveWitness.optimum_not_law` — for `L > 2`: a Slater point; the value `L − 1`; the
  circulation is the unique optimal flow and no law of finite mean size has it as expected uses; a
  law of finite mean size that meets the size condition and is within `ε ∈ (0, 1)` of the value
  enters `A` with probability at most `ε` and applies `A → b⟨A⟩` at least `(L − 1 − ε)/ε` times per
  entry; the rows `law L ε` have visitation-weighted uses of value `L − 1 − ε` and total `L`; a law
  of finite mean size that meets the size condition and always enters `A` has value at most `L − 2`.
* `LinearObjectiveWitness.treeLawVisitation_law` — the tree-law visitation of `law L ε` from `S` is
  `(1, L − 1)` for `L > 2` and `ε ∈ (0, 1)`.
* `LinearObjectiveWitness.not_isAnchored` — a vector with no use of `S → ⟨A⟩` and mass at `A` is not
  anchored at `𝟙_S`.

## Modeling decisions

* Production `true` references `A` once, `false` is terminal; the skeleton carries no cost.
* Laws are probability measures on `graph.Derivation 0` of finite mean size, with expected uses
  `Skeleton.expectedCountsUnder`; the value is the `EReal` supremum over the flows from `S`
  meeting the size condition. The rows `law L ε` are read through `Skeleton.treeLawVisitation`, the
  expected uses `v_S(R)·Q(p|R)` of the law of rows `Q`; they are an external law read on the
  skeleton, not a pricing output.

## Scope

One labelled witness grammar, at every size bound `L > 2`. It shows that an optimum of a linear
objective on expected uses need not be attained by a law; it says nothing about other grammars.

## Tags

witness, linear program, circulation, anchored, expected uses
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace LinearObjectiveWitness

open Skeleton

/-- The skeleton `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c` on `Fin 2` (`S = 0`, `A = 1`; the production
`true` references `A` once, `false` is terminal), with no traversal cost. -/
def graph : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p S := cond (show Bool from p) (if S = 1 then 1 else 0) 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The count condition "expected size at most `L`": every production of `graph` weighted `1`. -/
noncomputable def size : Fin 1 → graph.ProdFun := fun _ _ _ => 1

/-- The objective `t(A → b⟨A⟩)` on `graph`. -/
noncomputable def lin : graph.ProdFun :=
  fun R p => if R = 1 then cond (show Bool from p) 1 0 else 0

/-- The circulation on `A` of `graph`: `N(S → ⟨A⟩) = 0`, `N(S → a) = 1`, `N(A → b⟨A⟩) = L − 1`,
`N(A → c) = 0`. -/
noncomputable def circulation (L : ℝ) : graph.ProdFun :=
  fun R p => if R = 0 then cond (show Bool from p) 0 1 else cond (show Bool from p) (L - 1) 0

/-- The rows on `graph` entering `A` with probability `ε` and leaving it at rate `ε/(L − 1)`. At
`L = 1` the quotient `ε/(L − 1)` is read as `0`. -/
noncomputable def law (L ε : ℝ) : graph.ProdFun :=
  fun R p => if R = 0 then cond (show Bool from p) ε (1 - ε)
    else cond (show Bool from p) (1 - ε / (L - 1)) (ε / (L - 1))

/-- A sum over the productions of either rule of `graph` is the sum over `true` and `false`. -/
theorem sum_production (R : Fin 2) (f : graph.Production R → ℝ) :
    ∑ p : graph.Production R, f p = f true + f false :=
  Fintype.sum_bool f

/-- The references of a production of `graph`: `true` references `A` once. -/
theorem mult_apply (R : Fin 2) (p : graph.Production R) (S : Fin 2) :
    (graph.mult R p S : ℝ) = cond p (if S = 1 then 1 else 0) 0 := by
  cases p <;> simp [graph]

/-- The mass of a rule of `graph` is the sum over its two productions. -/
theorem ruleMass_apply (N : graph.ProdFun) (R : Fin 2) :
    graph.ruleMass N R = N R true + N R false :=
  sum_production R _

/-- No production of `graph` references `S`. -/
theorem countInflow_zero (N : graph.ProdFun) : graph.countInflow N 0 = 0 := by
  simp [countInflow, sum_production, mult_apply]

/-- The inflow into `A` in `graph` comes from `S → ⟨A⟩` and `A → b⟨A⟩`. -/
theorem countInflow_one (N : graph.ProdFun) : graph.countInflow N 1 = N 0 true + N 1 true := by
  simp [countInflow, Fin.sum_univ_two, sum_production, mult_apply]

/-- The flow equations of `graph` at `S` and at `A`, for a vector that conserves flow from `S`. -/
theorem flow_eqs {N : graph.ProdFun} (h : graph.ConservesFlow N (Pi.single 0 1)) :
    N 0 true + N 0 false = 1 ∧ N 1 false = N 0 true := by
  have h0 := h.balance 0
  have h1 := h.balance 1
  rw [ruleMass_apply, countInflow_zero] at h0
  rw [ruleMass_apply, countInflow_one] at h1
  rw [Pi.single_eq_same, add_zero] at h0
  rw [Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
  exact ⟨h0, by linarith⟩

/-- A nonnegative vector with the two flow equations conserves flow from `S` in `graph`. -/
theorem conservesFlow_of {N : graph.ProdFun} (hnn : ∀ R p, 0 ≤ N R p)
    (h0 : N 0 true + N 0 false = 1) (h1 : N 1 false = N 0 true) :
    graph.ConservesFlow N (Pi.single 0 1) := by
  refine ⟨hnn, fun R => ?_, fun R => ?_⟩
  · by_cases hR : R = 0
    · subst hR; simp
    · simp [hR]
  · rw [ruleMass_apply]
    obtain rfl | rfl : R = 0 ∨ R = 1 := by fin_cases R <;> simp
    · rw [countInflow_zero, Pi.single_eq_same, add_zero, h0]
    · rw [countInflow_one, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, h1]
      ring

/-- The expected size of a vector on `graph` is the sum of its four entries. -/
theorem size_sum (N : graph.ProdFun) (i : Fin 1) :
    ∑ R, ∑ p : graph.Production R, size i R p * N R p =
      N 0 true + N 0 false + (N 1 true + N 1 false) := by
  simp [size, Fin.sum_univ_two, sum_production]

/-- The objective reads the entry at `A → b⟨A⟩`. -/
theorem lin_sum (N : graph.ProdFun) :
    ∑ R, ∑ p : graph.Production R, lin R p * N R p = N 1 true := by
  simp [lin, sum_production]

/-- The mean matrix of rows `Q` on `graph`: the expected number of references to `A` is
`Q(R, true)`. -/
theorem meanMatrix_apply' (Q : graph.ProdFun) (R S : Fin 2) :
    graph.meanMatrix Q R S = if S = 1 then Q R true else 0 := by
  simp only [meanMatrix_apply, sum_production]
  simp only [graph]
  split_ifs <;> simp

/-- The tree-law visitation of the rows `law L ε` on `graph` from `S`: `S` is visited once, `A` on
average `L − 1` times. Here `2 < L` and `0 < ε < 1`. -/
theorem treeLawVisitation_law {L ε : ℝ} (hL : 2 < L) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    graph.treeLawVisitation (law L ε) 0 = ![1, L - 1] := by
  obtain ⟨hε0, hε1⟩ := hε
  have hL1 : 0 < L - 1 := by linarith
  have hq : 0 < ε / (L - 1) := div_pos hε0 hL1
  have hq1 : ε / (L - 1) < 1 := (div_lt_one hL1).2 (by linarith)
  have hr0 : 0 < 1 - ε / (L - 1) := by linarith
  have hnn : ∀ R (p : graph.Production R), 0 ≤ law L ε R p := by
    intro R p
    unfold law
    split_ifs <;> cases p <;> simp <;> linarith
  have hsum := summable_pow_meanMatrix_of_mulVec_le hnn (z := ![ε / (1 - ε / (L - 1)), 1])
    (ϑ := 1 - ε / (L - 1))
    (fun R => by fin_cases R <;> simp [div_pos hε0 hr0]) (by linarith) (fun R => by
      fin_cases R <;>
        simp [Matrix.mulVec, dotProduct, meanMatrix_apply', law, mul_div_cancel₀ _ hr0.ne'])
  rw [treeLawVisitation_eq]
  refine (Matrix.eq_neumannSolve (Matrix.summable_transpose_pow_entry hsum) ?_).symm
  funext R
  fin_cases R <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, meanMatrix_apply', law]
  field_simp
  ring

/-- A vector on `graph` conserving flow from `S` that meets the size condition at `L` carries
`N(A → b⟨A⟩) + N(S → ⟨A⟩) ≤ L − 1`. -/
theorem add_le_of_mem {L : ℝ} {N : graph.ProdFun} (hflow : graph.ConservesFlow N (Pi.single 0 1))
    (hmeets : graph.MeetsCountConditions size (fun _ => L) N) :
    N 1 true + N 0 true ≤ L - 1 := by
  obtain ⟨h0, h1⟩ := flow_eqs hflow
  have := hmeets 0
  rw [size_sum] at this
  linarith

/-- A vector on `graph` that does not use `S → ⟨A⟩`, the only production of `S` that references `A`,
and has mass at `A` is not anchored at `𝟙_S`. -/
theorem not_isAnchored {N : graph.ProdFun} (hS : N 0 true = 0) (hA : 0 < graph.ruleMass N 1) :
    ¬ graph.IsAnchored N (Pi.single 0 1) := by
  intro h
  obtain ⟨T, hT, hreach⟩ := h 1 hA
  have hT0 : T = 0 := by
    by_contra hne
    simp [Pi.single_eq_of_ne hne] at hT
  subst hT0
  have key : ∀ R, CountFlow.UsedReaches graph (fun T q => 0 < N T q) 0 R → R = 0 := by
    intro R hR
    induction hR with
    | refl => rfl
    | step _ q hq hm ih =>
      subst ih
      cases q
      · simp [graph] at hm
      · exact absurd hq (by simp [hS])
  exact absurd (key 1 hreach) (by decide)

/-- **An optimum of a linear objective that no law attains.** On `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`,
maximising `t(A → b⟨A⟩)` under expected size at most `L > 2`: a strictly positive flow meets the
condition strictly; the value is `L − 1`, attained on the flows exactly at the circulation on `A`,
which is not the expected uses of any probability law of finite mean size; for `0 < ε < 1` a law of
finite mean size that meets the condition and is within `ε` of the value enters `A` with probability
at most `ε` and applies `A → b⟨A⟩` at least `(L − 1 − ε)/ε` times per entry; for such `ε` the rows
`law L ε` have visitation-weighted uses of value `L − 1 − ε` and total `L`; a law of finite mean
size that meets the condition and always enters `A` has value at most `L − 2`. -/
theorem optimum_not_law (L : ℝ) (hL : 2 < L) :
    (∃ N : graph.ProdFun, (∀ R (p : graph.Production R), 0 < N R p) ∧
      graph.ConservesFlow N (Pi.single 0 1) ∧
      ∀ i, ∑ R, ∑ p : graph.Production R, size i R p * N R p < L) ∧
    (⨆ N ∈ {N : graph.ProdFun | graph.ConservesFlow N (Pi.single 0 1) ∧
        graph.MeetsCountConditions size (fun _ => L) N},
        ((∑ R, ∑ p : graph.Production R, lin R p * N R p : ℝ) : EReal)) =
      ((L - 1 : ℝ) : EReal) ∧
    circulation L ∈ {N : graph.ProdFun | graph.ConservesFlow N (Pi.single 0 1) ∧
        graph.MeetsCountConditions size (fun _ => L) N} ∧
    (∀ N ∈ {N : graph.ProdFun | graph.ConservesFlow N (Pi.single 0 1) ∧
        graph.MeetsCountConditions size (fun _ => L) N},
      ∑ R, ∑ p : graph.Production R, lin R p * N R p = L - 1 → N = circulation L) ∧
    (∀ μ : Measure (graph.Derivation 0), IsProbabilityMeasure μ →
      graph.HasFiniteMeanSize μ → graph.expectedCountsUnder μ ≠ circulation L) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ μ : Measure (graph.Derivation 0), IsProbabilityMeasure μ →
      graph.HasFiniteMeanSize μ →
      graph.MeetsCountConditions size (fun _ => L) (graph.expectedCountsUnder μ) →
      L - 1 - ε ≤ ∑ R, ∑ p : graph.Production R, lin R p * graph.expectedCountsUnder μ R p →
      graph.expectedCountsUnder μ 0 true ≤ ε ∧
      (L - 1 - ε) / ε * graph.expectedCountsUnder μ 0 true ≤
        graph.expectedCountsUnder μ 1 true) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      graph.treeLawVisitation (law L ε) 0 1 * law L ε 1 true = L - 1 - ε ∧
      ∑ R, ∑ p : graph.Production R, graph.treeLawVisitation (law L ε) 0 R * law L ε R p = L) ∧
    ∀ μ : Measure (graph.Derivation 0), IsProbabilityMeasure μ →
      graph.HasFiniteMeanSize μ →
      graph.MeetsCountConditions size (fun _ => L) (graph.expectedCountsUnder μ) →
      graph.expectedCountsUnder μ 0 true = 1 →
      ∑ R, ∑ p : graph.Production R, lin R p * graph.expectedCountsUnder μ R p ≤ L - 2 := by
  have hcirc : circulation L ∈ {N : graph.ProdFun | graph.ConservesFlow N (Pi.single 0 1) ∧
      graph.MeetsCountConditions size (fun _ => L) N} := by
    refine ⟨conservesFlow_of (fun R p => ?_) (by simp [circulation])
      (by simp [circulation]), fun i => ?_⟩
    · unfold circulation
      split_ifs <;> cases p <;> simp
      linarith
    · rw [size_sum]
      simp [circulation]
  refine ⟨⟨fun _ _ => 1 / 2, fun _ _ => by norm_num,
      conservesFlow_of (fun _ _ => by norm_num) (by norm_num) rfl,
      fun i => by rw [size_sum]; linarith⟩, ?_, hcirc, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (iSup₂_le fun N hN => ?_) ?_
    · rw [lin_sum, EReal.coe_le_coe_iff]
      have := add_le_of_mem hN.1 hN.2
      linarith [hN.1.count_nonneg 0 true]
    · refine le_iSup₂_of_le (f := fun N (_ : N ∈ {N : graph.ProdFun |
          graph.ConservesFlow N (Pi.single 0 1) ∧
          graph.MeetsCountConditions size (fun _ => L) N}) =>
          ((∑ R, ∑ p : graph.Production R, lin R p * N R p : ℝ) : EReal)) _ hcirc ?_
      rw [lin_sum]
      simp [circulation]
  · intro N hN hval
    rw [lin_sum] at hval
    obtain ⟨h0, h1⟩ := flow_eqs hN.1
    have hsize := hN.2 0
    rw [size_sum] at hsize
    have hA0 : N 1 false = 0 := le_antisymm (by linarith) (hN.1.count_nonneg 1 false)
    funext R p
    obtain rfl | rfl : R = 0 ∨ R = 1 := by fin_cases R <;> simp
    · cases p <;> simp [circulation] <;> linarith
    · cases p <;> simp [circulation] <;> linarith
  · intro μ _ hfin heq
    have hanch := isAnchored_expectedCountsUnder μ hfin
    rw [heq] at hanch
    refine not_isAnchored (by simp [circulation]) ?_ hanch
    rw [ruleMass_apply]
    simp [circulation]
    linarith
  · intro ε hε μ _ hfin hmeets hval
    obtain ⟨hε0, hε1⟩ := hε
    rw [lin_sum] at hval
    have hflow := conservesFlow_expectedCountsUnder μ hfin
    have hsum := add_le_of_mem hflow hmeets
    have hS : graph.expectedCountsUnder μ 0 true ≤ ε := by linarith
    refine ⟨hS, ?_⟩
    have hc : 0 ≤ (L - 1 - ε) / ε := div_nonneg (by linarith) hε0.le
    calc (L - 1 - ε) / ε * graph.expectedCountsUnder μ 0 true ≤ (L - 1 - ε) / ε * ε :=
          mul_le_mul_of_nonneg_left hS hc
      _ = L - 1 - ε := div_mul_cancel₀ _ hε0.ne'
      _ ≤ _ := hval
  · intro ε hε
    have hv := treeLawVisitation_law hL hε
    have hL1 : L - 1 ≠ 0 := by linarith
    rw [hv]
    refine ⟨?_, ?_⟩
    · simp [law]
      field_simp
    · simp [Fin.sum_univ_two, sum_production, law]
      field_simp
      ring
  · intro μ _ hfin hmeets h1
    rw [lin_sum]
    have hflow := conservesFlow_expectedCountsUnder μ hfin
    have := add_le_of_mem hflow hmeets
    linarith

end LinearObjectiveWitness

end PricedGrammars
