/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.ChargePointedSpine
public import PricedGrammars.Witness.PointedNodeWitness

/-!
# The occupation and the stopping law of the spine differ

On the two-rule skeleton `s → e | ⟨A⟩`, `A → a`, priced at the unit charge and equal shares, the
spine of the charge-pointed derivations occupies `s` with expectation `1` and `A` with expectation
`1/4`, but stops at `s` with probability `3/4` and at `A` with probability `1/4`: the expected
occupation and the stopping law are different readings of the spine.

## Main results

* `PointedNodeWitness.spineKernel_eq` — at every pricing of the skeleton at the unit charge and
  equal shares, the spine kernel is `𝔎(s, A) = 1/4` with every other entry `0`.
* `PointedNodeWitness.spine_witness` — such a pricing exists, and at every such pricing the Green
  function from `s` is `(1, 1/4)` on `(s, A)` and the stopping law from `s` is `(3/4, 1/4)`.

## Modeling decisions

* **The skeleton is `PointedNodeWitness.skeleton`** (rule `s = 0` with the exit `0` and the
  reference `1` to `A = 1`, rule `A = 1` with one terminal production), and the solved charges
  `Γ̄(A) = 1`, `Γ̄(s) = 4/3` and the row `(2/3, 1/3)` of `s` are the pricing output read from
  `PointedNodeWitness.solvedCharge_eq` and `PointedNodeWitness.output_eq`; no probability is
  chosen.
* **Occupation and stopping law are series.** The occupation is `Σ_k 𝔎^k(s, ·)` and the stopping
  law `Σ_k 𝔎^k(s, R)·kill(R)`, stated as `HasSum`s; since `𝔎² = 0` both are finite sums.

## Scope

One skeleton, one charge and one share vector: a labelled witness that the occupation of the
spine is not its stopping law. It says nothing about how the two compare on other grammars.

## Tags

witness, spine, charge-pointed derivation, occupation, stopping law
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace PointedNodeWitness

open Skeleton

/-- The spine kernel of a pricing of `s → e | ⟨A⟩`, `A → a` at the unit charge and equal shares:
`𝔎(s, A) = 1/4` and every other entry `0`. -/
theorem spineKernel_eq (P : skeleton.PricedGrammar) (hc : P.charge = skeleton.unitCharge)
    (hs : P.shares = skeleton.equalShares) : P.spineKernel = !![0, 1 / 4; 0, 0] := by
  obtain ⟨h1, h0⟩ := solvedCharge_eq P hc hs
  obtain ⟨o0, o1⟩ := output_eq P hc hs
  have hK : ∀ R S : Fin 2, P.spineKernel R S =
      (∑ p, P.output R p * (skeleton.mult R p S : ℝ)) * P.solvedCharge S / P.solvedCharge R :=
    fun R S => by
      rw [PricedGrammar.spineKernel, Matrix.diagConj_apply, PricedGrammar.meanMat_eq, meanMat_apply,
        ← PricedGrammar.output_eq]
  have h00 : P.spineKernel 0 0 = 0 := by rw [hK]; simp [skeleton]
  have h01 : P.spineKernel 0 1 = 1 / 4 := by
    have m0 : (skeleton.mult 0 (0 : Fin 2) 1 : ℝ) = 0 := by simp [skeleton]
    have m1 : (skeleton.mult 0 (1 : Fin 2) 1 : ℝ) = 1 := by simp [skeleton]
    rw [hK, sum_production_zero, m0, m1, o0, o1, h0, h1]
    norm_num
  have h10 : P.spineKernel 1 0 = 0 := by rw [hK]; simp [skeleton]
  have h11 : P.spineKernel 1 1 = 0 := by rw [hK]; simp [skeleton]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- **Occupation and stopping law of the spine differ.** On `s → e | ⟨A⟩`, `A → a` a pricing
exists at the unit charge and equal shares, and at every such pricing the spine from `s` occupies
`s` with expectation `1` and `A` with expectation `1/4`, but stops at `s` with probability `3/4`
and at `A` with probability `1/4`. -/
theorem spine_witness :
    (∃ P : skeleton.PricedGrammar,
      P.charge = skeleton.unitCharge ∧ P.shares = skeleton.equalShares) ∧
    ∀ P : skeleton.PricedGrammar,
      P.charge = skeleton.unitCharge → P.shares = skeleton.equalShares →
      HasSum (fun k : ℕ => (P.spineKernel ^ k) 0 0) 1 ∧
      HasSum (fun k : ℕ => (P.spineKernel ^ k) 0 1) (1 / 4) ∧
      HasSum (fun k : ℕ => (P.spineKernel ^ k) 0 0 * P.spineKilling 0) (3 / 4) ∧
      HasSum (fun k : ℕ => (P.spineKernel ^ k) 0 1 * P.spineKilling 1) (1 / 4) := by
  refine ⟨exists_pricedGrammar, fun P hc hs => ?_⟩
  obtain ⟨h1, h0⟩ := solvedCharge_eq P hc hs
  have hK := spineKernel_eq P hc hs
  have h2 : P.spineKernel ^ 2 = 0 := by
    rw [hK, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hge : ∀ k : ℕ, P.spineKernel ^ (k + 2) = 0 := fun k => by rw [pow_add, h2, mul_zero]
  have e00 : ∀ k : ℕ, k ≠ 0 → (P.spineKernel ^ k) 0 0 = 0 := by
    rintro (_ | _ | k) hk
    · exact absurd rfl hk
    · simp [hK]
    · simp [hge]
  have e01 : ∀ k : ℕ, k ≠ 1 → (P.spineKernel ^ k) 0 1 = 0 := by
    rintro (_ | _ | k) hk
    · simp
    · exact absurd rfl hk
    · simp [hge]
  have hd : ∀ R : Fin 2, P.chargePerNode R = 1 := fun R => by
    rw [PricedGrammar.chargePerNode_eq, chargePerNodeOfOutput_apply, ← PricedGrammar.output_eq, hc]
    simpa [unitCharge] using P.output_isProperLaw.2 R
  have k0 : P.spineKilling 0 = 3 / 4 := by
    change P.chargePerNode 0 / P.solvedCharge 0 = 3 / 4
    rw [hd, h0]
    norm_num
  have k1 : P.spineKilling 1 = 1 := by
    change P.chargePerNode 1 / P.solvedCharge 1 = 1
    rw [hd, h1, div_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hasSum_single 0 e00
  · simpa [hK] using hasSum_single 1 e01
  · simpa [k0] using hasSum_single (f := fun k : ℕ => (P.spineKernel ^ k) 0 0 * P.spineKilling 0)
      0 fun k hk => by rw [e00 k hk, zero_mul]
  · simpa [hK, k1] using hasSum_single (f := fun k : ℕ =>
      (P.spineKernel ^ k) 0 1 * P.spineKilling 1) 1 fun k hk => by rw [e01 k hk, zero_mul]

end PointedNodeWitness

end PricedGrammars
