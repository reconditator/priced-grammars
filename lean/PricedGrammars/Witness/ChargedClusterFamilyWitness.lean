/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.CertificateFrameShares
public import PricedGrammars.Solver.SolverCalculus
public import PricedGrammars.Witness.ClusterFamilyWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ConcaveUniqueness
import PricedGrammars.Solver.ChargedOneBitEnvelope
import PricedGrammars.Solver.StepChargeEqualShareBridge

/-!
# The split-root family in the charged frame: a quantitative failure at every depth

The split-root family `famGraph N` (a root with `700` references to `Y₁`, `300` to `Y₂` and one
costed exit; each `Y_i` with `N + 61` self-references and one costed exit), its fixed point
`Γ̄ ≡ 1000·(N + 61)` and the supersolution `x = (1 + η)Γ̄`, `η = (17/20, 1, 1/2)`, are built and
estimated in `ClusterFamilyWitness`. This file proves that the depth-`K` rule fails at the root by a
margin of `11/1000·Γ̄` when `1 ≤ K` and `61·K ≤ N + 61`, and reads the family in the charged frame
at the step charge `1 + cost` and equal shares.

## Main results

* `famGraph_isAdmissibleGrammar` — every member is admissible at the root and its step charge.
* `errorNorm_famSolvedCharge_famx` — `‖x − Γ̄‖_{Γ̄} = 1`.
* `ladder_le_famPsi_sub` — the depth-`K` ladder at the root lies at least `11/1000·Γ̄` below the
  certificate profile whenever `1 ≤ K` and `61·K ≤ N + 61`.
* `chargedDepthSlack_root_le` — the same margin for the charged depth-`K` slack at the root.
* `famGraph_bounded_depth_defeated` — for `K ≥ 1`, the member with `61·K` self-references at each
  `Y_i`: its solved charge is `1000·61·K` at every rule, its supersolution has relative errors
  `(17/20, 1, 1/2)`, the one-bit bound holds and every certificate of depth at most `K` fails at the
  root by `11/1000·Γ̄`.
* `exists_charged_bounded_depth_defeated` — for every `K ≥ 1` an admissible grammar, a
  nonnegative fixed point at equal shares and a strict supersolution at error norm `1` on which
  the one-bit bound holds and every certificate of depth at most `K` fails at one rule by
  `11/1000·Γ̄`.

## Modeling decisions

* The charge is the step charge `1 + cost`, since the family carries nonzero exit costs; the
  shares are equal. The charged objects are identified with the harmonic ones through
  `StepChargeEqualShareBridge`.
* The member defeating depth `K` is `N = 61·(K − 1)`; it defeats every depth `j ≤ K` at once.

## Scope

This module is a witness: a hand-built family of grammars showing that no fixed certificate depth
`K` suffices, at the step charge `1 + cost` and equal shares, for a strict supersolution that meets
the one-bit bound; nothing here is a result about every admissible grammar.

One family, one supersolution per member, the failing rule is the root. No statement is made
about certificates reading anything other than the depth-`K` ladder, nor about other charges or
shares.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ClusterFamilyWitness

open Skeleton

/-- Every rule of a member is reachable from the root. -/
theorem famGraph_isPreconditioned (N : ℕ) : (famGraph N).IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl
      (show (famGraph N).Production 0 from (⟨0, by decide⟩ : Fin 1001)) trivial (by simp [famGraph])
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl
      (show (famGraph N).Production 0 from (⟨700, by decide⟩ : Fin 1001)) trivial (by
          simp [famGraph])

/-- Every member is productive: it has a nonnegative fixed point. -/
theorem famGraph_productive (N : ℕ) : (famGraph N).Productive :=
  ((famGraph N).exists_nonneg_fixedPoint_iff_productive).1
    ⟨famSolvedCharge N, fun R => (famSolvedCharge_pos N R).le, isFixedPoint_famSolvedCharge N⟩

/-- Every member is admissible at the root and its step charge. -/
theorem famGraph_isAdmissibleGrammar (N : ℕ) :
    (famGraph N).IsAdmissibleGrammar 0 (famGraph N).stepCharge :=
  ⟨famGraph_isPreconditioned N, famGraph_productive N,
    (famGraph N).isActiveCharge_stepCharge 0⟩

/-- The supersolution has error norm `1`. -/
theorem errorNorm_famSolvedCharge_famx (N : ℕ) : errorNorm (famSolvedCharge N) (famx N) = 1 :=
  errorNorm_eq_of_le_of_eq (famSolvedCharge_pos N) (famSolvedCharge_le_famx N) zero_le_one
      (sub_famSolvedCharge_le_one_mul N)
    ⟨1, by change 2 * blockScale N - blockScale N = 1 * blockScale N; ring⟩

/-- **The depth-`K` ladder fails at the root by `11/1000·Γ̄`.** On the member `N` with `1 ≤ K` and
`61·K ≤ N + 61`, `Σ_{k<K} A_qᵏ r + A_q^K ψ₂ ≤ ψ₂ − 11/1000·Γ̄` at the root. -/
theorem ladder_le_famPsi_sub (N K : ℕ) (hK : 1 ≤ K) (h : 61 * K ≤ N + 61) :
    ∑ k ∈ Finset.range K, (famGraph N).aqIter (famx N) (famr N) k 0
      + (famGraph N).aqIter (famx N) (famPsi N) K 0 ≤
        famPsi N 0 - 11 / 1000 * blockScale N := by
  obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
  have hM0 : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
  have hMN : (61:ℝ) * ((M:ℝ) + 1) ≤ (N:ℝ) + 61 := by
    have : (61 * (M + 1) : ℕ) ≤ N + 61 := h
    exact_mod_cast this
  have hVM : 61000 * ((M:ℝ) + 1) ≤ blockScale N := by
    have hb : blockScale N = 1000 * ((N:ℝ) + 61) := rfl
    rw [hb]; linarith
  have hsum : ∑ k ∈ Finset.range (M + 1), (famGraph N).aqIter (famx N) (famr N) k 0
      = (bA N * famr N 1) * (∑ i ∈ Finset.range M, (cA N)^i)
        + (bB N * famr N 2) * (∑ i ∈ Finset.range M, (cB N)^i)
        + famr N 0 := by
    rw [Finset.sum_range_succ']
    have hstep : ∀ i ∈ Finset.range M,
        (famGraph N).aqIter (famx N) (famr N) (i + 1) 0
          = (bA N * famr N 1) * (cA N)^i + (bB N * famr N 2) * (cB N)^i := by
      intro i _; rw [aqIter_root_succ]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rfl
  have hfinal : ∑ k ∈ Finset.range (M + 1), (famGraph N).aqIter (famx N) (famr N) k 0
      + (famGraph N).aqIter (famx N) (famPsi N) (M + 1) 0
      = famr N 0 + bA N * famPsi N 1 + bB N * famPsi N 2
        - (bA N * defA N) * (∑ i ∈ Finset.range M, (cA N)^i)
        - (bB N * defB N) * (∑ i ∈ Finset.range M, (cB N)^i) := by
    rw [hsum, aqIter_root_succ]
    have hrA : famr N 1 = famPsi N 1 * (1 - cA N) - defA N := by rw [defA]; ring
    have hrB : famr N 2 = famPsi N 2 * (1 - cB N) - defB N := by rw [defB]; ring
    rw [hrA, hrB]
    linear_combination (bA N * famPsi N 1) * geomA_mul N M
      + (bB N * famPsi N 2) * geomB_mul N M
  rw [hfinal]
  have hA : (bA N * defA N) * (M:ℝ) ≤ (bA N * defA N) * (∑ i ∈ Finset.range M, (cA N)^i) :=
    mul_le_mul_of_nonpos_left (geomA_le N M)
      (mul_nonpos_of_nonneg_of_nonpos (bA_nonneg N) (defA_nonpos N))
  have hB : (bB N * defB N) * (M:ℝ) ≤ (bB N * defB N) * (∑ i ∈ Finset.range M, (cB N)^i) :=
    mul_le_mul_of_nonpos_left (geomB_le N M)
      (mul_nonpos_of_nonneg_of_nonpos (bB_nonneg N) (defB_nonpos N))
  have hA2 : -(3179/10 : ℝ) * (M:ℝ) ≤ (bA N * defA N) * (M:ℝ) :=
    mul_le_mul_of_nonneg_right (bA_defA_ge N) hM0
  have hB2 : -(360 : ℝ) * (M:ℝ) ≤ (bB N * defB N) * (M:ℝ) :=
    mul_le_mul_of_nonneg_right (bB_defB_ge N) hM0
  have hdz := defZ_ge N
  rw [defZ] at hdz
  linarith

/-- **The charged depth-`K` slack at the root is at most `−11/1000·Γ̄`** on the member `N`
whenever `1 ≤ K` and `61·K ≤ N + 61`, at the step charge and equal shares. -/
theorem chargedDepthSlack_root_le (N K : ℕ) (hK : 1 ≤ K) (h : 61 * K ≤ N + 61) :
    (famGraph N).chargedDepthSlack (famGraph N).stepCharge (famGraph N).equalShares
        (famSolvedCharge N)
      (famx N) K 0 ≤ -(11 / 1000 * famSolvedCharge N 0) := by
  rw [(famGraph N).chargedDepthSlack_stepCharge_equalShares (isFixedPoint_famSolvedCharge N),
    errorNorm_famSolvedCharge_famx]
  have := ladder_le_famPsi_sub N K hK h
  change ∑ k ∈ Finset.range K, (famGraph N).aqIter (famx N) (famr N) k 0 +
    (famGraph N).aqIter (famx N) (famPsi N) K 0 - famPsi N 0 ≤ -(11 / 1000 * blockScale N)
  linarith

/-- **The member that defeats depth `K`.** For `K ≥ 1`, on the member with `61·K` self-references
at each block rule (`N = 61·(K − 1)`), at the step charge and equal shares: the grammar is
admissible at the root, its nonnegative fixed point is `1000·61·K` at every rule, the state
`(37/20, 2, 3/2)·Γ̄` is a strict supersolution of error norm `1`, the one-bit bound holds, and at
the root every certificate of depth at most `K` fails by at least `0.011·Γ̄`. -/
theorem famGraph_bounded_depth_defeated {K : ℕ} (hK : 1 ≤ K) :
    (famGraph (61 * (K - 1))).IsAdmissibleGrammar 0 (famGraph (61 * (K - 1))).stepCharge ∧
    (famGraph (61 * (K - 1))).IsNonnegFixedPoint (famGraph (61 * (K - 1))).stepCharge
      (famGraph (61 * (K - 1))).equalShares (famSolvedCharge (61 * (K - 1))) ∧
    (∀ R, famSolvedCharge (61 * (K - 1)) R = 1000 * (61 * K)) ∧
    (famGraph (61 * (K - 1))).IsStrictSupersolution (famGraph (61 * (K - 1))).stepCharge
      (famGraph (61 * (K - 1))).equalShares (famx (61 * (K - 1))) ∧
    (famx (61 * (K - 1)) 0 = (1 + 17 / 20) * famSolvedCharge (61 * (K - 1)) 0 ∧
      famx (61 * (K - 1)) 1 = (1 + 1) * famSolvedCharge (61 * (K - 1)) 1 ∧
      famx (61 * (K - 1)) 2 = (1 + 1 / 2) * famSolvedCharge (61 * (K - 1)) 2) ∧
    errorNorm (famSolvedCharge (61 * (K - 1))) (famx (61 * (K - 1))) = 1 ∧
    errorNorm (famSolvedCharge (61 * (K - 1)))
        ((famGraph (61 * (K - 1))).newtonStep (famGraph (61 * (K - 1))).stepCharge
          (famGraph (61 * (K - 1))).equalShares (famx (61 * (K - 1)))) ≤
      errorNorm (famSolvedCharge (61 * (K - 1))) (famx (61 * (K - 1))) ^ 2 /
        (2 * errorNorm (famSolvedCharge (61 * (K - 1))) (famx (61 * (K - 1))) + 1) ∧
    ∀ dep : Fin 3 → ℕ, IsDepthAssignment dep → IsCertificateOfDepthAt K dep 0 →
      (famGraph (61 * (K - 1))).chargedDepthSlack (famGraph (61 * (K - 1))).stepCharge
        (famGraph (61 * (K - 1))).equalShares (famSolvedCharge (61 * (K - 1)))
        (famx (61 * (K - 1))) (dep 0) 0 ≤ -(0.011 * famSolvedCharge (61 * (K - 1)) 0) := by
  set N := 61 * (K - 1) with hN
  have hadm := famGraph_isAdmissibleGrammar N
  have hΓ : (famGraph N).IsNonnegFixedPoint (famGraph N).stepCharge (famGraph N).equalShares
      (famSolvedCharge N) :=
    ((famGraph N).isNonnegFixedPoint_stepCharge_equalShares_iff (famSolvedCharge N)).2
      ⟨fun R => (famSolvedCharge_pos N R).le, isFixedPoint_famSolvedCharge N⟩
  have hx : (famGraph N).IsStrictSupersolution (famGraph N).stepCharge (famGraph N).equalShares
      (famx N) :=
    ((famGraph N).isStrictSupersolution_stepCharge_equalShares_iff (famx N)).2
      ⟨fun R => (famSolvedCharge_pos N R).le.trans (famSolvedCharge_le_famx N R), Phi_famx_lt N⟩
  have hscale : blockScale N = 1000 * (61 * K) := by
    have h : ((N : ℕ) : ℝ) + 61 = 61 * K := by
      have : N + 61 = 61 * K := by omega
      exact_mod_cast this
    change 1000 * ((N : ℝ) + 61) = _
    rw [h]
  refine ⟨hadm, hΓ, fun _ => hscale, hx, ⟨?_, ?_, ?_⟩, errorNorm_famSolvedCharge_famx N,
    (errorNorm_newtonStep_le_and_le_min hadm.charge_pos
      isShareVector_equalShares.1 hΓ hx.isSupersolution).1, fun dep hdep hcert => ?_⟩
  · change 37 / 20 * blockScale N = (1 + 17 / 20) * blockScale N
    ring
  · change 2 * blockScale N = (1 + 1) * blockScale N
    ring
  · change 3 / 2 * blockScale N = (1 + 1 / 2) * blockScale N
    ring
  · have h011 : (0.011 : ℝ) = 11 / 1000 := by norm_num
    rw [h011]
    exact chargedDepthSlack_root_le N (dep 0) (hdep 0) (by have := hcert.2; omega)

/-- **No certificate of bounded depth certifies one bit.** For every `K ≥ 1` there are an admissible
grammar, a charge, a nonnegative fixed point at equal shares and a strict supersolution at
error norm `1` on which the one-bit bound holds and, at one rule, every certificate of depth at most
`K` fails by at least `0.011·Γ`. -/
theorem exists_charged_bounded_depth_defeated :
    ∀ K : ℕ, 1 ≤ K →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Skeleton V) (s : V)
        (γ : G.ProdFun) (Γ x : V → ℝ),
        G.IsAdmissibleGrammar s γ ∧ G.IsNonnegFixedPoint γ G.equalShares Γ ∧
        G.IsStrictSupersolution γ G.equalShares x ∧ errorNorm Γ x = 1 ∧
        errorNorm Γ (G.newtonStep γ G.equalShares x) ≤
          errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) ∧
        ∃ R : V, ∀ dep : V → ℕ, IsDepthAssignment dep → IsCertificateOfDepthAt K dep R →
          G.chargedDepthSlack γ G.equalShares Γ x (dep R) R ≤ -(0.011 * Γ R) := by
  intro K hK
  obtain ⟨hadm, hΓ, -, hx, -, hnorm, hbit, hfail⟩ := famGraph_bounded_depth_defeated hK
  exact ⟨Fin 3, inferInstance, inferInstance, famGraph (61 * (K - 1)), 0, _, _, _, hadm, hΓ, hx,
    hnorm, hbit, 0, hfail⟩

end ClusterFamilyWitness

end PricedGrammars
