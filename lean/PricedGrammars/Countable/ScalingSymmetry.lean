/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Moments
public import PricedGrammars.Countable.PricingSystem

/-!
# The scaling symmetry: a production's share, charge and references move together

On a countable skeleton, at a charge `γ` and unnormalised shares `m` (`0 < m_p < ∞`), the charged
operator reads a production only through its *resistance* `γ(p)/m_p` and its *reference resistances*
`c_p(S)/m_p`: `Φ_m(x)(R)⁻¹ = Σ_{p ∈ out(R)} (γ(p)/m_p + Σ_S (c_p(S)/m_p)·x(S))⁻¹`, and the pricing
output is `P_x(p|R) = x(R)/(γ(p)/m_p + Σ_S (c_p(S)/m_p)·x(S))`. Hence scaling a production's share,
charge and references by one factor `sc_p ∈ (0, ∞)` leaves the charged operator and the pricing
output unchanged at every vector, while the charge per node, the mean matrix and the share scale
change.

## Main results

* `CountableSkeleton.inv_chargedPhiAtShares_eq_tsum_resistance` — the resistance form of the
  pricing equation, at unnormalised shares (`0 < m_p < ∞`).
* `CountableSkeleton.pricingOutput_eq_div_resistance` — the resistance form of the pricing
  output, at unnormalised shares, at every vector (no fixed-point hypothesis).
* `CountableSkeleton.chargedPhiAtShares_scale` — scaling share, charge and references of every
  production by a positive real factor leaves the charged operator unchanged (any shares, any
  charge).
* `CountableSkeleton.pricingOutput_scale` — the same scaling leaves the pricing output unchanged
  at every vector.
* `CountableSkeleton.chargedLfp_scale`, `CountableSkeleton.isSolvedCharge_scale_iff`,
  `CountableSkeleton.isSolvedPair_scale_iff` — the least fixed point, the solved charges and the
  solved pairs are the same.
* `CountableSkeleton.shareScale_scale`, `CountableSkeleton.chargePerNode_scale`,
  `CountableSkeleton.meanMatrix_scale` — what the scaling changes: the share scale becomes
  `Σ_p sc_p·m_p`, the charge per node and the mean matrix at a row function read the scaled charge
  and the scaled reference multiset.

## Modeling decisions

* **The scaled skeleton.** Scaling the references gives a second skeleton with the same productions;
  it is written `{ G with mult := b }`, so that a charge or shares on `G` are, unchanged, a charge
  or shares on it. The new reference multiset `b` is any natural-valued reference multiset with
  `b_p(S) = sc_p·c_p(S)`, which is the clause's condition that `sc_p c_p` be natural-valued.
* **The factor is a positive real** `sc_p ∈ ℝ≥0`, `sc_p > 0`, so that the scaled charge
  `sc_p·γ(p)` is again a charge in `ℝ≥0`. A production may keep the factor one.
* **The new share scale is stated as a series** `Σ_p sc_p·m_p`, never as the old share scale plus
  a difference: in `[0, ∞]` the difference `Σ_p (sc_p − 1)·m_p` of the clause is not a series of
  nonnegative terms.

## Scope

A grammar on which no charge floor and an unbounded share scale are one equation (a production
family scaled by `4^n`) is in
`CountableSkeleton.SolvedChargeContinuumWitness.chargedPhiAtShares_scaledChain`,
`CountableSkeleton.SolvedChargeContinuumWitness.exists_lt_shareScale_scaledShares`. The change of
the charge floor is the change of the charge itself (`γ' = sc·γ`); no statement about its infimum is
made.

## Tags

countable skeleton, resistance, scaling symmetry, charged operator, pricing output, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The resistance form -/

/-- The production charge divided by its share is the resistance plus the
reference resistances read at `x`: `γ_x(p)/m_p = γ(p)/m_p + Σ_S (c_p(S)/m_p)·x(S)`. -/
theorem prodCharge_div_eq_resistance (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) {R : V} (p : G.Production R) :
    G.prodCharge γ x p / m R p =
      (γ R p : ℝ≥0∞) / m R p + ∑' S, (G.mult R p S : ℝ≥0∞) / m R p * x S := by
  rw [prodCharge_eq_tsum, ENNReal.add_div]
  congr 1
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun S => ?_
  rw [div_eq_mul_inv, mul_right_comm]

/-- **The resistance form of the pricing equation**: at unnormalised shares,
`Φ_m(x)(R)⁻¹ = Σ_{p ∈ out(R)} (γ(p)/m_p + Σ_S (c_p(S)/m_p)·x(S))⁻¹` at every `x ∈ [0, ∞]^V`. -/
theorem inv_chargedPhiAtShares_eq_tsum_resistance {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (x : V → ℝ≥0∞) (R : V) :
    (G.chargedPhiAtShares γ m x R)⁻¹ =
      ∑' p, ((γ R p : ℝ≥0∞) / m R p + ∑' S, (G.mult R p S : ℝ≥0∞) / m R p * x S)⁻¹ := by
  rw [chargedPhiAtShares_apply, inv_inv]
  refine tsum_congr fun p => ?_
  rw [← prodCharge_div_eq_resistance, ENNReal.inv_div (Or.inl (hm R p).2) (Or.inl (hm R p).1.ne')]

/-- **The resistance form of the pricing output**: at unnormalised shares and every vector `x`,
`P_x(p|R) = x(R)/(γ(p)/m_p + Σ_S (c_p(S)/m_p)·x(S))`. -/
theorem pricingOutput_eq_div_resistance {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (x : V → ℝ≥0∞) (R : V)
    (p : G.Production R) :
    G.pricingOutput γ m x R p =
      x R / ((γ R p : ℝ≥0∞) / m R p + ∑' S, (G.mult R p S : ℝ≥0∞) / m R p * x S) := by
  rw [← prodCharge_div_eq_resistance, pricingOutput_apply, div_eq_mul_inv (x R),
    ENNReal.inv_div (Or.inl (hm R p).2) (Or.inl (hm R p).1.ne'), ← mul_div_assoc, mul_comm (x R)]

/-! ### The scaling symmetry -/

/-- Scaling the charge and the references of every production `p` by a factor `sc_p` scales the
production charge of `p` at `x` by `sc_p`. -/
theorem prodCharge_scale {γ γ' : ∀ R, G.Production R → ℝ≥0} {sc : ∀ R, G.Production R → ℝ≥0}
    {b : ∀ R, G.Production R → V →₀ ℕ} (hγ : ∀ R p, γ' R p = sc R p * γ R p)
    (hb : ∀ R p S, (b R p S : ℝ≥0) = sc R p * G.mult R p S) (x : V → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    ({ G with mult := b } : CountableSkeleton V).prodCharge γ' x p =
      (sc R p : ℝ≥0∞) * G.prodCharge γ x p := by
  rw [prodCharge_eq_tsum, prodCharge_eq_tsum, mul_add, ← ENNReal.tsum_mul_left, hγ,
    ENNReal.coe_mul]
  congr 1
  refine tsum_congr fun S => ?_
  have h := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (hb R p S)
  simp only [ENNReal.coe_natCast, ENNReal.coe_mul] at h
  change ((b R p S : ℕ) : ℝ≥0∞) * x S = _
  rw [h, mul_assoc]

/-- **The scaling symmetry of the charged operator.** Scaling the share, the charge and the
references of every production by a factor `sc_p > 0` (a factor one leaves a production alone)
leaves the charged operator unchanged, at any charge and any shares. -/
theorem chargedPhiAtShares_scale {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m m' : ∀ R, G.Production R → ℝ≥0∞} {sc : ∀ R, G.Production R → ℝ≥0}
    {b : ∀ R, G.Production R → V →₀ ℕ} (hsc : ∀ R p, 0 < sc R p)
    (hγ : ∀ R p, γ' R p = sc R p * γ R p) (hm : ∀ R p, m' R p = sc R p * m R p)
    (hb : ∀ R p S, (b R p S : ℝ≥0) = sc R p * G.mult R p S) :
    ({ G with mult := b } : CountableSkeleton V).chargedPhiAtShares γ' m' =
      G.chargedPhiAtShares γ m := by
  ext x R
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  congr 1
  refine tsum_congr fun p => ?_
  rw [prodCharge_scale hγ hb, hm, ENNReal.mul_div_mul_left _ _
    (ENNReal.coe_ne_zero.mpr (hsc R p).ne') ENNReal.coe_ne_top]

/-- **The scaling symmetry of the pricing output**: scaling the share, the charge and the references
of every production by a factor `sc_p > 0` leaves the pricing output unchanged at every vector. -/
theorem pricingOutput_scale {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m m' : ∀ R, G.Production R → ℝ≥0∞} {sc : ∀ R, G.Production R → ℝ≥0}
    {b : ∀ R, G.Production R → V →₀ ℕ} (hsc : ∀ R p, 0 < sc R p)
    (hγ : ∀ R p, γ' R p = sc R p * γ R p) (hm : ∀ R p, m' R p = sc R p * m R p)
    (hb : ∀ R p S, (b R p S : ℝ≥0) = sc R p * G.mult R p S) :
    ({ G with mult := b } : CountableSkeleton V).pricingOutput γ' m' = G.pricingOutput γ m := by
  ext x R p
  rw [pricingOutput_apply, pricingOutput_apply]
  rw [prodCharge_scale hγ hb, hm, mul_assoc, ENNReal.mul_div_mul_left _ _
    (ENNReal.coe_ne_zero.mpr (hsc R p).ne') ENNReal.coe_ne_top]

/-- Scaling the share, the charge and the references of every production by a factor `sc_p > 0`
leaves the least fixed point of the charged operator unchanged. -/
theorem chargedLfp_scale {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m m' : ∀ R, G.Production R → ℝ≥0∞} {sc : ∀ R, G.Production R → ℝ≥0}
    {b : ∀ R, G.Production R → V →₀ ℕ} (hsc : ∀ R p, 0 < sc R p)
    (hγ : ∀ R p, γ' R p = sc R p * γ R p) (hm : ∀ R p, m' R p = sc R p * m R p)
    (hb : ∀ R p S, (b R p S : ℝ≥0) = sc R p * G.mult R p S) :
    ({ G with mult := b } : CountableSkeleton V).chargedLfp γ' m' =
      G.chargedLfp γ m := by
  rw [chargedLfp, chargedLfp, chargedPhiAtShares_scale hsc hγ hm hb]

/-- Scaling the share, the charge and the references of every production by a factor `sc_p > 0`
leaves the solved charges unchanged: a vector is a solved charge after the scaling exactly when it
is one before. -/
theorem isSolvedCharge_scale_iff {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m m' : ∀ R, G.Production R → ℝ≥0∞} {sc : ∀ R, G.Production R → ℝ≥0}
    {b : ∀ R, G.Production R → V →₀ ℕ} (hsc : ∀ R p, 0 < sc R p)
    (hγ : ∀ R p, γ' R p = sc R p * γ R p) (hm : ∀ R p, m' R p = sc R p * m R p)
    (hb : ∀ R p S, (b R p S : ℝ≥0) = sc R p * G.mult R p S) {y : V → ℝ≥0∞} :
    ({ G with mult := b } : CountableSkeleton V).IsSolvedCharge γ' m' y ↔
      G.IsSolvedCharge γ m y := by
  constructor
  · rintro ⟨hpos, hfin, hfix⟩
    exact ⟨hpos, hfin, by rwa [chargedPhiAtShares_scale hsc hγ hm hb] at hfix⟩
  · rintro ⟨hpos, hfin, hfix⟩
    exact ⟨hpos, hfin, by rwa [chargedPhiAtShares_scale hsc hγ hm hb]⟩

/-- Scaling the share, the charge and the references of every production by a factor `sc_p > 0`
leaves the solved pairs unchanged. -/
theorem isSolvedPair_scale_iff {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m m' : ∀ R, G.Production R → ℝ≥0∞} {sc : ∀ R, G.Production R → ℝ≥0}
    {b : ∀ R, G.Production R → V →₀ ℕ} (hsc : ∀ R p, 0 < sc R p)
    (hγ : ∀ R p, γ' R p = sc R p * γ R p) (hm : ∀ R p, m' R p = sc R p * m R p)
    (hb : ∀ R p S, (b R p S : ℝ≥0) = sc R p * G.mult R p S) {y : V → ℝ≥0∞} :
    ({ G with mult := b } : CountableSkeleton V).IsSolvedPair γ' m' y ↔
      G.IsSolvedPair γ m y := by
  have hsh : ({ G with mult := b } : CountableSkeleton V).IsUnnormalizedShares m' ↔
      G.IsUnnormalizedShares m := by
    refine forall_congr' fun R => forall_congr' fun p => ?_
    have h0 : (sc R p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (hsc R p).ne'
    rw [hm, ENNReal.mul_pos_iff, ne_eq, ENNReal.mul_eq_top]
    simp [h0, pos_iff_ne_zero]
  exact ⟨fun ⟨h1, h2⟩ => ⟨hsh.mp h1, (isSolvedCharge_scale_iff hsc hγ hm hb).mp h2⟩,
    fun ⟨h1, h2⟩ => ⟨hsh.mpr h1, (isSolvedCharge_scale_iff hsc hγ hm hb).mpr h2⟩⟩

/-- **What the scaling changes: the share scale.** After each share `m_p` is multiplied by `sc_p`,
the share scale is the series `Σ_{p ∈ out(R)} sc_p·m_p`. -/
theorem shareScale_scale {m m' : ∀ R, G.Production R → ℝ≥0∞} {sc : ∀ R, G.Production R → ℝ≥0}
    (b : ∀ R, G.Production R → V →₀ ℕ) (hm : ∀ R p, m' R p = sc R p * m R p) (R : V) :
    ({ G with mult := b } : CountableSkeleton V).shareScale m' R = ∑' p, sc R p * m R p :=
  tsum_congr fun p => hm R p

/-- **What the scaling changes: the charge per node.** At a row function `Q` (for instance the
common pricing output), the charge per node after each charge `γ(p)` is multiplied by `sc_p` is
`Σ_p Q(p|R)·sc_p·γ(p)`. -/
theorem chargePerNode_scale {γ γ' : ∀ R, G.Production R → ℝ≥0} {sc : ∀ R, G.Production R → ℝ≥0}
    (b : ∀ R, G.Production R → V →₀ ℕ) (hγ : ∀ R p, γ' R p = sc R p * γ R p)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    ({ G with mult := b } : CountableSkeleton V).chargePerNode γ' Q R =
      ∑' p, Q R p * (sc R p * γ R p : ℝ≥0) :=
  tsum_congr fun p => by rw [hγ]

/-- **What the scaling changes: the mean matrix.** At a row function `Q` (for instance the common
pricing output), the mean matrix after the reference multiset of each production is multiplied by
`sc_p` is `M'(R,S) = Σ_p Q(p|R)·sc_p·c_p(S)`. -/
theorem meanMatrix_scale {sc : ∀ R, G.Production R → ℝ≥0} {b : ∀ R, G.Production R → V →₀ ℕ}
    (hb : ∀ R p S, (b R p S : ℝ≥0) = sc R p * G.mult R p S) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (R S : V) :
    ({ G with mult := b } : CountableSkeleton V).meanMatrix Q R S =
      ∑' p, Q R p * ((sc R p : ℝ≥0∞) * G.mult R p S) := by
  refine tsum_congr fun p => ?_
  have h := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (hb R p S)
  simp only [ENNReal.coe_natCast, ENNReal.coe_mul] at h
  change Q R p * ((b R p S : ℕ) : ℝ≥0∞) = _
  rw [h]

end CountableSkeleton

end PricedGrammars

end
