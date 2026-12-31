/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Estimation.ChargeInference
import PricedGrammars.Estimation.ChargeInferenceSelection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Choice matrices of radius below one make a strictly positive law subcritical

On a finite skeleton, take a proper strictly positive law `Q`. A choice matrix picks
one production `σ(R)` at every rule and has rows `n_R·Q(σ(R)|R)·c_{σ(R)}`
(`Skeleton.selectionMatrix`). If every choice matrix has spectral radius below one, the law is
subcritical: the inference region is then nonempty (`Skeleton.inferenceRegion_nonempty_iff`), and
a vector `E` of it has `n_R·Q(p|R)·Σ_S c_p(S)E(S) < E(R)` at every production, so averaging over
the `n_R` productions of each rule gives `M_Q E < E`, a strict test vector for the mean matrix.

The converse fails: a law can be subcritical while a choice matrix has radius at least one (the
stay/exit witness `StayExitInference.stayExit_inference_witness`, at a stay probability
`1/2 ≤ q < 1`); such a matrix shows only that no positive charge makes the law the equal-share
pricing output, not that the law fails to finish.

## Main results

* `Skeleton.isSubcriticalLaw_of_realRadius_selectionMatrix_lt_one` — on a finite skeleton,
  a proper strictly positive law whose choice matrices all have spectral radius below one is
  subcritical.

## Modeling decisions

* The choice matrices and the inference region are the estimation library's
  (`Skeleton.selectionMatrix`, `Skeleton.inferenceRegion`); the spectral radius is
  `Matrix.realRadius`; subcriticality is `Skeleton.IsSubcriticalLaw`.

## Scope

A finite skeleton; the statement is one direction only.

## Tags

choice matrix, selection matrix, subcritical, spectral radius, inference region
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Choice matrices of radius below one make the law subcritical**: on a finite skeleton, a proper
strictly positive law whose choice matrices all have spectral radius below one is subcritical. -/
theorem isSubcriticalLaw_of_realRadius_selectionMatrix_lt_one
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hρ : ∀ σ : (R : V) → G.Production R,
      (G.selectionMatrix Q σ).realRadius < 1) :
    G.IsSubcriticalLaw Q := by
  obtain ⟨E, hE⟩ := (inferenceRegion_nonempty_iff hQp hQpos).2 hρ
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (fun R p => (hQpos R p).le) hE.1 fun R => ?_
  have hn : (0 : ℝ) < G.n R := by
    have : 0 < G.n R := Nat.pos_of_ne_zero (G.n_ne_zero R)
    exact_mod_cast this
  have key : ∀ p : G.Production R,
      Q R p * ∑ S, (G.mult R p S : ℝ) * E S < E R / G.n R := by
    intro p
    have h := hE.2 R p
    rw [candidateCharge_apply, sub_pos, lt_div_iff₀ (mul_pos hn (hQpos R p))] at h
    rw [lt_div_iff₀ hn]
    linarith
  have hne : (Finset.univ : Finset (G.Production R)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.1 (by exact_mod_cast hn)
  calc (G.meanMatrix Q).mulVec E R = ∑ p, Q R p * ∑ S, (G.mult R p S : ℝ) * E S := by
        simp only [Matrix.mulVec, dotProduct, meanMatrix, Matrix.of_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
    _ < ∑ _p : G.Production R, E R / G.n R := Finset.sum_lt_sum_of_nonempty hne fun p _ => key p
    _ = E R := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [n] at hn ⊢
        field_simp

end Skeleton

end PricedGrammars
