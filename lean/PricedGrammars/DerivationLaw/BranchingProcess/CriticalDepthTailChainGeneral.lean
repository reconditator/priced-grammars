/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainFin2

/-!
# The critical chain of a closed pair of rules inside a general finite system

Rule `A` references only `A` and `C`, rule `C` references only `C`, inside a probabilistic system on
any finite set of rules: the closed pair `{A, C}` carries the chain, and the other rules do not
matter.

## Main results

* `DepthTail.pairSystem` — the system on `Fin 2` read off the pair `(A, C)`.
* `DepthTail.chain_general` — the chain theorem for a closed pair `A`, `C` of critical rules, with
  `B_A = ½ ∂²_{AA}𝔉_A(𝟙)`, `B_C = ½ 𝔉_C″(1)` and `β = M A C` positive (`M` the mean matrix), in a
  probabilistic system `𝔉` on any finite set of rules.

## Modeling decisions

* The pair is a two-rule system `pairSystem F A C` whose iterates agree with those of `F` at `A`
  and `C`, because positive-coefficient monomials of the pair reference nothing else; then
  `DepthTail.chain_fin2` applies.

## Scope

A probabilistic system on a finite type, two distinct rules `A`, `C` with `C` closed under
references to itself and `A` closed under references to `{A, C}`.

## Tags

chain, critical, depth tail, closed pair
-/

@[expose] public section

noncomputable section

open Filter Topology Set

namespace PricedGrammars.DepthTail

open MonotonePolySystem

variable {V : Type*} [Fintype V]

/-- The system on `Fin 2` read off the pair of rules `(A, C)`: their monomials, with the references
to other rules dropped. -/
def pairSystem (F : MonotonePolySystem V) (A C : V) : MonotonePolySystem (Fin 2) where
  Monomial i := F.Monomial (![A, C] i)
  monomialFintype i := F.monomialFintype (![A, C] i)
  coeff i k := F.coeff (![A, C] i) k
  coeff_nonneg i k := F.coeff_nonneg (![A, C] i) k
  exponent i k j := F.exponent (![A, C] i) k (![A, C] j)

variable (F : MonotonePolySystem V) {A C : V}

theorem pairSystem_evalReal (hAC : A ≠ C)
    (hA : ∀ k, 0 < F.coeff A k → ∀ S, S ≠ A → S ≠ C → F.exponent A k S = 0)
    (hC : ∀ k, 0 < F.coeff C k → ∀ S, S ≠ C → F.exponent C k S = 0)
    (x : V → ℝ) (i : Fin 2) :
    (pairSystem F A C).evalReal (fun j => x (![A, C] j)) i = F.evalReal x (![A, C] i) := by
  classical
  have hz : ∀ k, 0 < F.coeff (![A, C] i) k → ∀ S, S ≠ A → S ≠ C →
      F.exponent (![A, C] i) k S = 0 := by
    fin_cases i
    · exact hA
    · intro k hk S _ h2; exact hC k hk S h2
  unfold evalReal
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases (F.coeff_nonneg (![A, C] i) k).lt_or_eq with h | h
  · have h1 : ∏ S : V, x S ^ F.exponent (![A, C] i) k S =
        ∏ S ∈ ({A, C} : Finset V), x S ^ F.exponent (![A, C] i) k S := by
      refine (Finset.prod_subset (Finset.subset_univ _) fun S _ hS => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      rw [hz k h S hS.1 hS.2, pow_zero]
    rw [h1, Finset.prod_pair hAC]
    simp [pairSystem, Fin.prod_univ_two]
  · simp [pairSystem, ← h]

theorem pairSystem_iterate (hAC : A ≠ C)
    (hA : ∀ k, 0 < F.coeff A k → ∀ S, S ≠ A → S ≠ C → F.exponent A k S = 0)
    (hC : ∀ k, 0 < F.coeff C k → ∀ S, S ≠ C → F.exponent C k S = 0)
    (n : ℕ) (i : Fin 2) :
    (F.evalReal)^[n] 0 (![A, C] i) = ((pairSystem F A C).evalReal)^[n] 0 i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← pairSystem_evalReal F hAC hA hC]
    congr 2
    funext j
    exact ih j

variable [DecidableEq V] in
/-- **The chain theorem on a general finite system.** Two distinct rules `A`, `C` of a
probabilistic system on a finite set of rules; `C` references only `C`, `A` references only `A`
and `C`; both classes critical (`M A A = 1`, `M C C = 1`); `B_A = ½ ∂²_{AA}F_A(𝟙) > 0`,
`B_C = ½ F_C″(1) > 0`, `β = M A C > 0`. Then `√n (𝟙 − 𝔉^n(0))_A → √(β / (B_A B_C))` and
`n (𝟙 − 𝔉^n(0))_A → ∞`. -/
theorem chain_general (hF : F.IsProbabilistic) (hAC : A ≠ C)
    (hA : ∀ k, 0 < F.coeff A k → ∀ S, S ≠ A → S ≠ C → F.exponent A k S = 0)
    (hC : ∀ k, 0 < F.coeff C k → ∀ S, S ≠ C → F.exponent C k S = 0)
    (hAA : F.meanMatrix A A = 1) (hCC : F.meanMatrix C C = 1)
    (hBA : 0 < F.hessianOne (Pi.single A 1) A / 2) (hBC : 0 < F.hessianOne (Pi.single C 1) C / 2)
    (hβ : 0 < F.meanMatrix A C) :
    Tendsto (fun n : ℕ => Real.sqrt n * (1 - (F.evalReal)^[n] 0 A)) atTop
        (𝓝 (Real.sqrt (F.meanMatrix A C /
          ((F.hessianOne (Pi.single A 1) A / 2) * (F.hessianOne (Pi.single C 1) C / 2))))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - (F.evalReal)^[n] 0 A)) atTop atTop := by
  have hCA : C ≠ A := hAC.symm
  have hH : ∀ i : Fin 2, (pairSystem F A C).hessianOne (Pi.single i 1) i =
      F.hessianOne (Pi.single (![A, C] i) 1) (![A, C] i) := by
    intro i
    unfold hessianOne
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [pairSystem, Pi.single_apply]
  have hP : (pairSystem F A C).IsProbabilistic := by
    unfold IsProbabilistic
    funext i
    have := pairSystem_evalReal F hAC hA hC (fun _ => 1) i
    have h1 := congrFun hF (![A, C] i)
    rw [Pi.one_apply] at h1 ⊢
    exact this.trans h1
  have key := chain_fin2 (pairSystem F A C) hP
    (fun k hk => hC k hk A hAC)
    hAA hCC (by rw [hH 0]; exact hBA) (by rw [hH 1]; exact hBC) hβ
  have e0 : ∀ n, ((pairSystem F A C).evalReal)^[n] 0 0 = (F.evalReal)^[n] 0 A := fun n => by
    simpa using (pairSystem_iterate F hAC hA hC n 0).symm
  simp only [e0] at key
  have hm : (pairSystem F A C).meanMatrix 0 1 = F.meanMatrix A C := rfl
  rw [hm, hH 0, hH 1] at key
  simpa using key

end PricedGrammars.DepthTail
