/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CriticalPairWitness
import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar

/-!
# Witness grammars for Kesten's tree on the grammar

Two one-rule grammars read against the statements of
`PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar`: a linear critical law whose
derivations never finish, and the critical binary law "branch or halt" at even odds, on which
the root's production given a deep node is the branching one in the limit.

## Main definitions

* `KestenTreeWitness.linearStay`, `KestenTreeWitness.linearStayLaw` — the skeleton
  `S → ⟨S⟩ | ε` and its law `(1, 0)`.

## Main results

* `KestenTreeWitness.linearStay_witness` — on `S → ⟨S⟩ | ε` at `(1, 0)`: productive, a proper law of
  spectral radius one, and the derivations from `S` carry total mass zero.
* `KestenTreeWitness.isIrreducible_meanMatrix_branchOrHaltLaw` — the mean matrix `[1]` of
  `CriticalPair.branchOrHalt` at even odds is irreducible.
* `KestenTreeWitness.branchOrHalt_root_witness` — on `S → ⟨S⟩⟨S⟩ | ε` at `(1/2, 1/2)`, the
  probability that the root's production is the branching one given a node at depth `n` tends
  to `1`, and the halting one to `0`.

## Modeling decisions

* The skeletons and laws are written as literals; "branch or halt" is the library's
  `CriticalPair.branchOrHalt` with `CriticalPair.branchOrHaltLaw`.
* The root limit is `Skeleton.tendsto_root_cond_lt_height` at `u = v = 1`; the values `1` and
  `0` are `Q(p) · Σ_S c_p(S) / 1` for the two productions.

## Scope

* These are concrete witnesses only: they check a limit's value and show what fails without a
  hypothesis; no general statement is made here.

## Tags

witness, Kesten's tree, critical branching, linear critical law
-/
@[expose] public section

open scoped ENNReal Matrix
open MeasureTheory Filter Topology ProbabilityTheory MultitypeGaltonWatson

namespace PricedGrammars.KestenTreeWitness

open Skeleton DerivationLaw CriticalPair

/-- **The one-rule skeleton "stay or halt"**: the single rule has two productions, production
`0` referring to the rule once and production `1` referring to nothing. -/
abbrev linearStay : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if (p : ℕ) = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The law that always stays**: value one on the staying production, zero on halting. -/
noncomputable abbrev linearStayLaw : linearStay.ProdFun :=
  fun _ p => if (p : ℕ) = 0 then 1 else 0

/-- **A linear critical law that never finishes.** On "stay or halt" at `(1, 0)`: the skeleton
derives, the law is proper with spectral radius one, and the derivations from the rule carry total
mass zero. -/
theorem linearStay_witness :
    linearStay.Productive ∧ linearStay.IsProperLaw linearStayLaw ∧
    (linearStay.meanMatrix linearStayLaw).realRadius = 1 ∧
    ∀ h : linearStay.IsProperLaw linearStayLaw,
      DerivationLaw.mass (linearStay.rowsLaw linearStayLaw h) () = 0 := by
  refine ⟨fun _ => IsProductive.step (1 : Fin 2) (fun _ hS => absurd rfl hS), ?_, ?_, ?_⟩
  · refine ⟨fun R p => ?_, fun R => ?_⟩
    · change (0 : ℝ) ≤ if (p : ℕ) = 0 then 1 else 0
      split_ifs <;> norm_num
    · change ∑ p : Fin 2, (if (p : ℕ) = 0 then (1 : ℝ) else 0) = 1
      simp
  · have hM : linearStay.meanMatrix linearStayLaw () () = 1 := by
      rw [meanMatrix_apply]
      change ∑ p : Fin 2, (if (p : ℕ) = 0 then (1 : ℝ) else 0) *
        ((if (p : ℕ) = 0 then 1 else 0 : ℕ) : ℝ) = 1
      simp
    rw [Matrix.realRadius_unit (hM ▸ zero_le_one), hM]
  · intro h
    rw [DerivationLaw.mass]
    have h0 : ∀ (R : Unit) (τ : linearStay.Derivation R),
        DerivationLaw.derivMass (linearStay.rowsLaw linearStayLaw h) τ = 0 := by
      intro R τ
      induction τ with
      | @node R p ch ih =>
        rw [DerivationLaw.derivMass]
        by_cases hp : (p : ℕ) = 0
        · have hm : 0 < linearStay.mult R p R := by simp [hp]
          exact mul_eq_zero_of_right _
            (Finset.prod_eq_zero (Finset.mem_univ ⟨R, ⟨0, hm⟩⟩) (ih _ _))
        · refine mul_eq_zero_of_left ?_ _
          rw [Skeleton.rowsLaw_productionLaw_apply]
          change ENNReal.ofReal (if (p : ℕ) = 0 then 1 else 0) = 0
          rw [if_neg hp, ENNReal.ofReal_zero]
    simp [h0 ()]

/-- `M_Q = [1]` on "branch or halt" at even odds is irreducible. -/
theorem isIrreducible_meanMatrix_branchOrHaltLaw :
    (branchOrHalt.meanMatrix branchOrHaltLaw).IsIrreducible := by
  rw [meanMatrix_branchOrHaltLaw]
  refine (Matrix.isIrreducible_iff_exists_pow_pos ?_).mpr fun i j => ⟨1, one_pos, ?_⟩
  · intro i j; simp
  · rw [pow_one]; simp

open scoped Classical in
/-- **A derivation that reaches a great depth branches at its root.** On "branch or halt" at
even odds, the probability that the root's production is the branching one given a node at depth
`n` tends to `1`, and the halting one to `0`. -/
theorem branchOrHalt_root_witness :
    ∀ h : branchOrHalt.IsProperLaw branchOrHaltLaw,
      Tendsto (fun n : ℕ =>
          (∑' τ : branchOrHalt.Derivation (), if (∃ ch, τ = .node (0 : Fin 2) ch) ∧
              n < DerivationLaw.height τ then
            DerivationLaw.derivMass (branchOrHalt.rowsLaw branchOrHaltLaw h) τ
            else 0).toReal /
          (∑' τ : branchOrHalt.Derivation (), if n < DerivationLaw.height τ then
            DerivationLaw.derivMass (branchOrHalt.rowsLaw branchOrHaltLaw h) τ
            else 0).toReal) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ =>
          (∑' τ : branchOrHalt.Derivation (), if (∃ ch, τ = .node (1 : Fin 2) ch) ∧
              n < DerivationLaw.height τ then
            DerivationLaw.derivMass (branchOrHalt.rowsLaw branchOrHaltLaw h) τ
            else 0).toReal /
          (∑' τ : branchOrHalt.Derivation (), if n < DerivationLaw.height τ then
            DerivationLaw.derivMass (branchOrHalt.rowsLaw branchOrHaltLaw h) τ
            else 0).toReal) atTop (𝓝 0) := by
  intro h
  have hone : ∀ x : Unit → ℝ, x = (fun _ => 1) → branchOrHalt.meanMatrix branchOrHaltLaw *ᵥ x = x ∧
      x ᵥ* branchOrHalt.meanMatrix branchOrHaltLaw = x := by
    rintro x rfl
    rw [meanMatrix_branchOrHaltLaw]
    constructor <;> funext i <;> simp [Matrix.mulVec, Matrix.vecMul, dotProduct]
  have hnl : ∃ R, ∃ p : branchOrHalt.Production R, 0 < branchOrHaltLaw R p ∧
      2 ≤ ∑ S, branchOrHalt.mult R p S := ⟨(), (0 : Fin 2), by norm_num, by simp⟩
  have hlim := fun p => Skeleton.tendsto_root_cond_lt_height h
    isIrreducible_meanMatrix_branchOrHaltLaw hnl (u := fun _ => 1) (v := fun _ => 1)
    (fun _ => one_pos) (fun _ => one_pos) (hone _ rfl).2 (hone _ rfl).1 (by simp)
    (R := ()) p
  refine ⟨?_, ?_⟩
  · convert hlim (0 : Fin 2) using 2
    norm_num
  · convert hlim (1 : Fin 2) using 2
    simp

end PricedGrammars.KestenTreeWitness
