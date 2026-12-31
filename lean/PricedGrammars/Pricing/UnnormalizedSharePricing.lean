/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ChargedUnproductiveDivergence
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Classical.NonnegMatrix.SupersolutionDefect

/-!
# The charged operator at unnormalised shares

The charged operator at shares `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹`
(`Skeleton.chargedPhiAtShares`, production charge `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)`) is studied
here at a positive charge `γ` and positive shares `m` that need not sum to the out-degree
`n_R`. Two groups of results are proved.

At every positive share family, the solve theory keeps its shape: a nonnegative fixed point
is unique, every fair scheduled iteration from a nonnegative start converges to it whenever it
exists, and on a productive skeleton it exists, with the floor `n_R·γ_min / Σ_p m_p` (`γ_min` the
least charge) and the structural bound `bnd_{γ,m}` as ceiling.

When the shares are subnormalised, `Σ_p m_p ≤ n_R` at every rule, the pricing output
`P(p|R) = m_p·Γ̄(R)/(n_R·γ_{Γ̄}(p))` at a fixed point `Γ̄` is a proper law of spectral radius below
one, and its expected charge `Γ̄^γ_P = Σ_k M^k·d` (the expected charge of
the output law) is at most `Γ̄`, with equality at every rule exactly when `Σ_p m_p = n_R` at
every rule. Every non-productive coordinate of the iteration from `0` still diverges.

## Main results

* `UnnormalizedSharePricing.le_of_isNonnegFixedPoint_floor` — the floor `n_R·γ_min / Σ_p
  m_p` of a fixed point at unnormalised shares.
* `UnnormalizedSharePricing.exists_isNonnegFixedPoint_bounds` — on a productive skeleton,
  at a positive charge and positive unnormalised shares, a fixed point exists between
  the floor and the structural bound; uniqueness and the convergence of every fair iteration are
  `ChargedSolveDynamics.isNonnegFixedPoint_unique` and
  `ChargedSolveDynamics.tendsto_chargedIter`.
* `UnnormalizedSharePricing.pricingOutput_pos`,
  `UnnormalizedSharePricing.chargePerNode_pricingOutput_pos` — at a fixed point the
  output and its charge vector read as a law are positive.
* `UnnormalizedSharePricing.isProperLaw_pricingOutput_of_isClosedShare` — at a closed share vector
  and a nonnegative fixed point the output is a proper law.
* `UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput` — the output is subcritical when
  `Σ_p m_p ≤ n_R`.
* `UnnormalizedSharePricing.expectedCharge_pricingOutput_le`,
  `UnnormalizedSharePricing.expectedCharge_pricingOutput_eq_iff` — the expected
  charge is at most `Γ̄`, with equality everywhere iff the shares sum to the out-degree everywhere.
* `UnnormalizedSharePricing.pricingOutput_theory_of_sum_le` — divergence off the productive set,
  subcriticality, the comparison and the equality criterion, bundled.
* `UnnormalizedSharePricing.sub_expectedCharge_pricingOutput_eq_neumannSolve` — the defect
  identity `Γ̄ − Γ̄^γ_P = Σ_k M^k·ζ` at subnormalised shares, with `ζ(R) = (1 − Σ_p m_p/n_R)·Γ̄(R)`.
* `ImportedLaw.pricingOutput_ne_of_not_isSubcriticalLaw` — the refusal of a law whose mean matrix
  is not subcritical: no pricing output is ever such a law.

## Modeling decisions

* **Uniqueness, convergence, existence and the ceiling are read from the share-general solve
  theory.** `ChargedSolveDynamics` proves them at positive unnormalised shares; this file only adds
  the floor `n_R·γ_min / Σ_p m_p` (`Skeleton.mul_leastCharge_div_sum_le_chargedPhiAtShares` at the
  fixed point) and the existence between floor and ceiling.
* **The divergence** is `Skeleton.tendsto_chargedIter_atTop_of_sum_le`, which
  needs `Σ_p m_p ≤ n_R` only at non-productive rules.
* **The affine inequality carries the gap.** At a fixed point the output is proper whatever the
  shares (`Skeleton.sum_chargedPAtShares`), and its average production charge is
  `(Σ_p m_p/n_R)·Γ̄(R)`; so `d + M·Γ̄ = Γ̄ − r` with the residual
  `r(R) = (1 − Σ_p m_p/n_R)·Γ̄(R) ≥ 0`. Subcriticality is
  the one-step Collatz–Wielandt certificate `M·Γ̄ < Γ̄` at `Γ̄ > 0`
  (`Matrix.spectralRadius_lt_one_of_pow_mulVec_lt`), the comparison is
  `Matrix.neumannSolve_le_of_residual_nonneg`, and the equality criterion reads the
  defect identity `Γ̄^γ_P = Γ̄ − Σ_k M^k·r` (`Matrix.neumannSolve_eq_sub_defect`): the sum
  vanishes iff its first term `r` does.
* **Expectation as the law's expected charge.** The expected charge of the
  output is the `Skeleton.expectedCharge` of the output law, the Neumann sum `Σ_k M^k·d`.

## Scope

Every result assumes a positive charge, and every result but
`UnnormalizedSharePricing.isProperLaw_pricingOutput_of_isClosedShare` (a closed share vector, which
may vanish) assumes positive unnormalised shares; the subcriticality, comparison and equality
results assume `Σ_p m_p ≤ n_R` at every rule. Nothing is claimed about the output when the shares
sum above the out-degree at some rule, where it can fail to be subcritical
(`UnnormalizedSharePricingWitness.overweight_not_isSubcriticalLaw`). No probability row is formed,
reweighted or normalised: the output is read off the charge, the shares and the fixed point.
-/

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators

namespace PricedGrammars

namespace UnnormalizedSharePricing

open Skeleton

variable {V : Type*} [Fintype V]

/-! ### The fixed point at unnormalised shares -/

section FixedPoint

variable {G : Skeleton V} {γ m : G.ProdFun}

/-- **The floor at unnormalised shares**: a nonnegative fixed point at a positive charge and
positive unnormalised shares is at least `n_R·γ_min / Σ_p m_p`, with `γ_min` the least charge. -/
theorem le_of_isNonnegFixedPoint_floor [Nonempty ((R : V) × G.Production R)]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p) ≤ Γ R :=
  (mul_leastCharge_div_sum_le_chargedPhiAtShares hγ hm hΓ.1 R).trans_eq (hΓ.2 R)

/-- **A fixed point at unnormalised shares exists between its floor and its ceiling.** On a
productive skeleton, at a positive charge and positive unnormalised shares, there is a
nonnegative fixed point `Γ`, and at every rule it lies between `n_R·γ_min / Σ_p m_p` and the
structural bound. -/
theorem exists_isNonnegFixedPoint_bounds [Nonempty ((R : V) × G.Production R)]
    (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    ∃ Γ, G.IsNonnegFixedPoint γ m Γ ∧
      ∀ R, (G.n R : ℝ) * G.leastCharge γ / (∑ p : G.Production R, m R p) ≤ Γ R ∧
        Γ R ≤ G.structuralBound γ m R :=
  (ChargedSolveDynamics.exists_isNonnegFixedPoint hγ hm hG).elim fun Γ hΓ =>
    ⟨Γ, hΓ, fun R => ⟨le_of_isNonnegFixedPoint_floor hγ hm hΓ R,
      le_structuralBound_of_isNonnegFixedPoint hG hγ hm hΓ R⟩⟩

end FixedPoint

/-! ### The pricing output at a fixed point -/

section Output

variable {G : Skeleton V} {γ m : G.ProdFun} {Γ : V → ℝ}

/-- On a skeleton, the pricing output at a nonnegative fixed point, a positive charge
and positive unnormalised shares is positive. -/
theorem pricingOutput_pos (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares
    m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) (p : G.Production R) :
    0 < G.pricingOutput γ m Γ R p := by
  rw [pricingOutput_apply]
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  exact div_pos (mul_pos (hm R p) (nonnegFixedPoint_pos hγ hm hΓ R))
    (mul_pos hn (ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p))

/-- On a skeleton, the charge vector of the output at a nonnegative fixed point, a
positive charge and positive unnormalised shares is positive. -/
theorem chargePerNode_pricingOutput_pos (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    0 < G.chargePerNode γ (G.pricingOutput γ m Γ) R := by
  have := G.nonempty R
  exact Finset.sum_pos (fun p _ => mul_pos (pricingOutput_pos hγ hm hΓ R p) (hγ R p))
    Finset.univ_nonempty

/-- **The pricing output at a closed share vector is a proper law.** Here `γ` is a positive charge
and `Γ` is a nonnegative fixed point of the charged operator at `γ` and the closed share vector
`mbar`. -/
theorem isProperLaw_pricingOutput_of_isClosedShare {G : Skeleton V} {γ mbar : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hmbar : G.IsClosedShare mbar) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ mbar Γ) : G.IsProperLaw (G.pricingOutput γ mbar Γ) := by
  have hcond : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ Γ p := fun _ p =>
    ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p
  refine ⟨fun R p => G.chargedPAtShares_nonneg hmbar.1 hΓ.1 (fun S q => (hcond S q).le) p,
    fun R => ?_⟩
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : G.Production R, 0 < mbar R p₀ := by
    by_contra hcon
    have hz : ∑ p : G.Production R, mbar R p = 0 :=
      Finset.sum_eq_zero fun p _ =>
        le_antisymm (not_lt.mp fun h => hcon ⟨p, h⟩) (hmbar.1 R p)
    rw [hmbar.2 R] at hz
    exact hn hz
  have hD : 0 < ∑ p : G.Production R, mbar R p * (G.prodCharge γ Γ p)⁻¹ :=
    Finset.sum_pos' (fun p _ => mul_nonneg (hmbar.1 R p) (inv_nonneg.mpr (hcond R p).le))
      ⟨p₀, Finset.mem_univ p₀, mul_pos hp₀ (inv_pos.mpr (hcond R p₀))⟩
  have hΓR : Γ R = (G.n R : ℝ) / ∑ p : G.Production R, mbar R p * (G.prodCharge γ Γ p)⁻¹ := by
    rw [← hΓ.2 R, chargedPhiAtShares_apply]
  calc ∑ p : G.Production R, G.pricingOutput γ mbar Γ R p
      = Γ R / (G.n R : ℝ) * ∑ p : G.Production R, mbar R p * (G.prodCharge γ Γ p)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hwp : G.prodCharge γ Γ p ≠ 0 := (hcond R p).ne'
        rw [pricingOutput_apply]
        field_simp
    _ = 1 := by
        have hD' : (∑ p : G.Production R, mbar R p / G.prodCharge γ Γ p) ≠ 0 := by
          simp_rw [div_eq_mul_inv]
          exact hD.ne'
        rw [hΓR]
        field_simp

variable [DecidableEq V]

/-- **The output is subcritical under `Σ_p m_p ≤ n_R`**: on a skeleton, at a
nonnegative fixed point, a positive charge and positive unnormalised shares summing to at most the
out-degree at every rule, the mean matrix of the pricing output has spectral radius below one. -/
theorem isSubcriticalLaw_pricingOutput (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hsub : ∀ R, ∑ p : G.Production R, m R p ≤ (G.n R : ℝ))
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : G.IsSubcriticalLaw (G.pricingOutput γ m Γ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · change spectralRadius ℂ ((G.meanMatrix (G.pricingOutput γ m Γ)).map Complex.ofReal) < 1
    rw [spectralRadius, spectrum.of_subsingleton]
    simp
  · refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (d := Γ) (K := 1)
      (G.meanMatrix_nonneg (isProperLaw_pricingOutput hγ hm hΓ).1) (nonnegFixedPoint_pos
          hγ hm hΓ)
      one_pos fun R => ?_
    rw [pow_one]
    have hle := chargePerNode_add_meanMatrix_mulVec_le hγ hsub hΓ R
    have hd := chargePerNode_pricingOutput_pos hγ hm hΓ R
    change (G.meanMatrix (G.pricingOutput γ m Γ) *ᵥ Γ) R < Γ R
    linarith

/-- **The expected charge of the output is at most `Γ`** under `Σ_p m_p ≤ n_R`. Here `Γ` is a
nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a positive charge and `m` is
a vector of unnormalised shares. -/
theorem expectedCharge_pricingOutput_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hsub : ∀ R, ∑ p : G.Production R, m R p ≤ (G.n R : ℝ))
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    G.expectedCharge γ (G.pricingOutput γ m Γ) R ≤ Γ R :=
  neumannSolve_le_of_residual_nonneg
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (isSubcriticalLaw_pricingOutput hγ hm hsub hΓ))
    (G.meanMatrix_nonneg (isProperLaw_pricingOutput hγ hm hΓ).1)
    (fun i => chargePerNode_add_meanMatrix_mulVec_le hγ hsub hΓ i) R

/-- **Equality exactly at the share normalisation**: under `Σ_p m_p ≤ n_R`, the expected charge of
the output equals `Γ` at every rule iff the shares sum to the out-degree at every rule. Here `Γ` is
a nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a positive charge and `m`
is a vector of unnormalised shares. -/
theorem expectedCharge_pricingOutput_eq_iff (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hsub : ∀ R, ∑ p : G.Production R, m R p ≤ (G.n R : ℝ))
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    (∀ R, G.expectedCharge γ (G.pricingOutput γ m Γ) R = Γ R) ↔
      ∀ R, ∑ p : G.Production R, m R p = (G.n R : ℝ) := by
  have hsum : ∀ i j, Summable fun k => (G.meanMatrix (G.pricingOutput γ m Γ) ^ k) i j :=
    Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (isSubcriticalLaw_pricingOutput hγ hm hsub hΓ)
  have hM : ∀ i j, 0 ≤ G.meanMatrix (G.pricingOutput γ m Γ) i j :=
    G.meanMatrix_nonneg (isProperLaw_pricingOutput hγ hm hΓ).1
  have hn : ∀ R, (G.n R : ℝ) ≠ 0 := fun R => Nat.cast_ne_zero.2 (G.n_ne_zero R)
  constructor
  · intro heq R
    have hE : (G.meanMatrix (G.pricingOutput γ m Γ)).neumannSolve
        (G.chargePerNode γ (G.pricingOutput γ m Γ)) = Γ := funext heq
    have hdef := congrFun (neumannSolve_eq_sub_defect hsum
      (G.chargePerNode γ (G.pricingOutput γ m Γ)) Γ) R
    rw [hE] at hdef
    have hr : ∀ j, 0 ≤ (Γ - (G.chargePerNode γ (G.pricingOutput γ m Γ) +
        G.meanMatrix (G.pricingOutput γ m Γ) *ᵥ Γ)) j := fun j => by
      have := chargePerNode_add_meanMatrix_mulVec_le hγ hsub hΓ j
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith
    have hzero : (G.meanMatrix (G.pricingOutput γ m Γ)).neumannSolve
        (Γ - (G.chargePerNode γ (G.pricingOutput γ m Γ) +
          G.meanMatrix (G.pricingOutput γ m Γ) *ᵥ Γ)) R = 0 := by
      simp only [Pi.sub_apply] at hdef
      linarith
    have hle : (Γ - (G.chargePerNode γ (G.pricingOutput γ m Γ) +
          G.meanMatrix (G.pricingOutput γ m Γ) *ᵥ Γ)) R ≤
        (G.meanMatrix (G.pricingOutput γ m Γ)).neumannSolve
          (Γ - (G.chargePerNode γ (G.pricingOutput γ m Γ) +
            G.meanMatrix (G.pricingOutput γ m Γ) *ᵥ Γ)) R := by
      have hs := summable_pow_mulVec_of_summable_apply hsum (Γ - (G.chargePerNode γ
        (G.pricingOutput γ m Γ) + G.meanMatrix (G.pricingOutput γ m Γ) *ᵥ Γ)) R
      refine le_of_eq_of_le ?_ (hs.le_tsum 0 fun k _ =>
        mulVec_nonneg (Matrix.pow_apply_nonneg hM k) hr R)
      rw [pow_zero, Matrix.one_mulVec]
    have hr0 := le_antisymm (hle.trans hzero.le) (hr R)
    have haff := chargePerNode_add_meanMatrix_mulVec hγ hΓ R
    simp only [Pi.sub_apply, Pi.add_apply] at hr0
    have hΓR := nonnegFixedPoint_pos hγ hm hΓ R
    have hone : (∑ p : G.Production R, m R p) / (G.n R : ℝ) = 1 := by
      have h1 : ((∑ p : G.Production R, m R p) / (G.n R : ℝ) - 1) * Γ R = 0 := by
        rw [sub_mul, one_mul]
        linarith
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · exact absurd h hΓR.ne'
    exact (div_eq_one_iff_eq (hn R)).1 hone
  · intro hs R
    have hx : Γ = G.chargePerNode γ (G.pricingOutput γ m Γ) +
        G.meanMatrix (G.pricingOutput γ m Γ) *ᵥ Γ := funext fun S => by
      rw [Pi.add_apply, chargePerNode_add_meanMatrix_mulVec hγ hΓ S, hs S, div_self (hn S), one_mul]
    exact congrFun (neumannSolve_eq_of_residual_eq_zero hsum hx) R

/-- **The pricing output under subnormalised shares, bundled.** On a skeleton, at a positive charge
and positive unnormalised shares: if `Σ_p m_p ≤ n_R` at every non-productive rule, every
non-productive coordinate of every fair iteration from `0` tends to `+∞`; and if `Σ_p m_p ≤ n_R` at
every rule, then at every nonnegative fixed point `Γ`, the pricing output is subcritical, its
expected charge is at most `Γ`, and equality holds at every rule iff `Σ_p m_p = n_R` at every rule.
-/
theorem pricingOutput_theory_of_sum_le (G : Skeleton V) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    ((∀ R, ¬ G.IsProductive R → ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) →
      ∀ U : ℕ → Finset V, Skeleton.IsFair U →
        ∀ R, ¬ G.IsProductive R → Tendsto (fun t => G.chargedIter γ m U 0 t R) atTop atTop) ∧
    ((∀ R, ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) →
      ∀ Γ : V → ℝ, G.IsNonnegFixedPoint γ m Γ →
      G.IsSubcriticalLaw (G.pricingOutput γ m Γ) ∧
      (∀ R, G.expectedCharge γ (G.pricingOutput γ m Γ) R ≤ Γ R) ∧
      ((∀ R, G.expectedCharge γ (G.pricingOutput γ m Γ) R = Γ R) ↔
        ∀ R, ∑ p : G.Production R, m R p = (G.n R : ℝ))) :=
  ⟨fun hsub _ hU _ hR =>
      tendsto_chargedIter_atTop_of_sum_le hγ hm hsub hU (fun _ => le_rfl) hR,
    fun hsub _ hΓ => ⟨isSubcriticalLaw_pricingOutput hγ hm hsub hΓ,
      expectedCharge_pricingOutput_le hγ hm hsub hΓ,
      expectedCharge_pricingOutput_eq_iff hγ hm hsub hΓ⟩⟩

end Output

/-! ### The defect at subnormalised shares -/

section Defect

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {γ m : G.ProdFun}
  {Γ : V → ℝ}

/-- **The defect identity at subnormalised shares.** On a skeleton, at a
positive charge and positive unnormalised shares with `Σ_p m_p ≤ n_R` at every rule, and at a
nonnegative fixed point `Γ`, `Γ` minus the expected charge of the pricing output is the
Neumann sum of the output's mean matrix at the defect `ζ(R) = (1 − Σ_p m_p/n_R)·Γ(R)`. -/
theorem sub_expectedCharge_pricingOutput_eq_neumannSolve
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hsub : ∀ R, ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)) (hΓ : G.IsNonnegFixedPoint γ m
        Γ)
    (R : V) :
    Γ R - G.expectedCharge γ (G.pricingOutput γ m Γ) R =
      (G.meanMatrix (G.pricingOutput γ m Γ)).neumannSolve
        (fun S => (1 - (∑ p : G.Production S, m S p) / (G.n S : ℝ)) * Γ S) R := by
  have hsum : ∀ i j, Summable fun k => (G.meanMatrix (G.pricingOutput γ m Γ) ^ k) i j :=
    Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (isSubcriticalLaw_pricingOutput hγ hm hsub hΓ)
  have hres : (Γ - (G.chargePerNode γ (G.pricingOutput γ m Γ) +
      G.meanMatrix (G.pricingOutput γ m Γ) *ᵥ Γ)) =
      fun S => (1 - (∑ p : G.Production S, m S p) / (G.n S : ℝ)) * Γ S := by
    funext S
    rw [Pi.sub_apply, Pi.add_apply, chargePerNode_add_meanMatrix_mulVec hγ hΓ S]
    ring
  have hdef := congrFun (neumannSolve_eq_sub_defect hsum
    (G.chargePerNode γ (G.pricingOutput γ m Γ)) Γ) R
  rw [hres, Pi.sub_apply] at hdef
  rw [expectedCharge, hdef]
  ring

end Defect

end UnnormalizedSharePricing

/-! ### The refusal of a law that is not subcritical -/

namespace ImportedLaw

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A law whose mean matrix is not subcritical has no reading.** On a skeleton, at a
charge positive on every production and a share vector with a nonnegative fixed point of the
charged operator, the pricing output is a subcritical law; so it is never a law that fails to be
subcritical. -/
theorem pricingOutput_ne_of_not_isSubcriticalLaw {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {Q : G.ProdFun} (hcrit : ¬ G.IsSubcriticalLaw Q) :
    G.pricingOutput γ m Γ ≠ Q := fun h =>
  hcrit (h ▸ UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput hγ hm.1
    (fun R => (hm.2 R).le) hΓ)

end ImportedLaw

end PricedGrammars
