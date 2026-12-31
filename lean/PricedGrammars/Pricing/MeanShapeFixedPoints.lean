/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.RowNormalizedLaw
public import PricedGrammars.Pricing.MeanShape
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.PricedOutputCharacterization

/-!
# Fixed points of mean-shape operators: coherence, equal shares, and share coordinates

The mean-shape operator `Skeleton.meanShapeOp` averages the production charges
`γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` of a rule's productions under the weights `m_p·φ(γ_x(p))`. This
file shows what its fixed points are, at a general charge `γ` positive on every production and a
general shape `φ` positive on the positive reals: each nonnegative fixed point is, at positive
unnormalised shares, the expected charge of the law its own weights induce; at equal shares that law
gives equal contributions within every rule, and is then the pricing output, exactly when
`u ↦ u·φ(u)` is constant on each rule's production charges, and at equal shares and positive
production charges the operator itself is the charged operator `Skeleton.chargedPhiAtShares` read at
a share vector the shape induces.

## Main results

* `Skeleton.meanShapeOp_fixedPoint_coherent` — on a skeleton, at a positive
  charge, positive unnormalised shares `m` and a shape positive on the positive reals, a nonnegative
  fixed point `x` and the law `Q_x(p|R) = m_p·φ(γ_x(p)) / Σ_q m_q·φ(γ_x(q))` form a coherent
  pair; `Q_x` is proper and subcritical, and its expected charge is `x`.
* `Skeleton.meanShape_equalShares_law` — at equal shares, the same hypotheses: the
  contributions `Q_x(p|R)·γ_x(p)` are equal within every rule iff `u·φ(u)` takes one value on
  each rule's production charges, and then `Q_x` is the output of every priced grammar at the charge
  `γ` and equal shares.
* `Skeleton.meanShapeOp_eq_chargedPhiAtShares` — at every state whose production charges are
  positive (no sign condition on `γ` or `x` beyond that), the equal-share
  mean-shape operator equals the charged operator at the shares
  `m^φ_p = n_R·h(γ_x(p)) / Σ_q h(γ_x(q))`, `h(u) = u·φ(u)`; these shares form a share vector,
  and they are all `1` at a rule exactly when `h` is constant on its production charges.
* `Skeleton.rungOp_eq_chargedPhiAtShares_rungShares` — the power-shape case at a
  positive charge and a nonnegative state: the rung shares `Skeleton.rungShares` at equal
  shares are a share vector, the rung operator is the charged operator at them, and at
  `r = −1` they are the equal shares.
* `Skeleton.rungOp_neg_one_eq_chargedPhiAtShares` — at a positive charge, a share vector and a
  nonnegative state the charged operator is the rung `r = −1`.

## Modeling decisions

* The law a fixed point induces is `Skeleton.rowNormalizedLaw` applied to the weights
  `m_p·φ(γ_x(p))`; at equal shares it is written out as `φ(γ_x(p)) / Σ_q φ(γ_x(q))`. It is an
  output computed from the charge, the shares and the fixed point, not an edit of a law.
* "Equal contributions" is read with the production charges `γ_x(p)`; by the coherence result these
  are the production charges at the expected charge of `Q_x`, so this is the
  equal-contribution property of `PricedOutputCharacterization.equalContribution_iff_eq_output`.
* The shape is any `φ : ℝ → ℝ`; only its values at positive arguments are used, and those are
  assumed positive. The production charges are positive as soon as the charge is positive and the
  state nonnegative.

## Scope

* Fixed points are assumed, never constructed: nothing here says a mean-shape operator has a
  fixed point on a given skeleton.
* The coherence and equal-share results need a charge positive on every
  production and a nonnegative fixed point; productivity is not assumed.
* The share-coordinate identity is pointwise in the state; it does not say that the induced shares
  are constant along any iteration, nor that the shares at a fixed point are the shares of a
  given priced grammar.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **Every fixed point of every mean-shape operator is coherent.** On a skeleton,
at a positive charge, positive unnormalised shares and a shape positive on the positive reals, a
nonnegative fixed point `x` forms a coherent pair with the law its weights induce; that law is
proper and subcritical, and its expected charge is `x`. -/
theorem meanShapeOp_fixedPoint_coherent [DecidableEq V] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {φ : ℝ → ℝ}
    (hφ : ∀ u : ℝ, 0 < u → 0 < φ u) {x : V → ℝ} (hx : 0 ≤ x)
    (hfix : ∀ R, G.meanShapeOp γ m φ x R = x R) :
    G.IsProperLaw (G.rowNormalizedLaw fun R p => m R p * φ (G.prodCharge γ x p)) ∧
      G.IsCoherentPair γ x (G.rowNormalizedLaw fun R p => m R p * φ (G.prodCharge γ x p)) ∧
      G.IsSubcriticalLaw (G.rowNormalizedLaw fun R p => m R p * φ (G.prodCharge γ x p)) ∧
      ∀ R, G.expectedCharge γ
        (G.rowNormalizedLaw fun R p => m R p * φ (G.prodCharge γ x p)) R = x R := by
  have ht : ∀ R (p : G.Production R), 0 < m R p * φ (G.prodCharge γ x p) := fun R p =>
    mul_pos (hm R p) (hφ _ (G.prodChargeFun_pos_of_nonneg hγ hx R p))
  have hQ : G.IsCoherentPair γ x
      (G.rowNormalizedLaw fun R p => m R p * φ (G.prodCharge γ x p)) := by
    refine ⟨fun R p => G.rowNormalizedLaw_nonneg _ R (ht R) p,
      fun R => G.rowNormalizedLaw_normalized _ R (ht R), fun R => ?_⟩
    rw [G.pricedAvg_rowNormalizedLaw, ← hfix R, meanShapeOp_apply]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  have hP : G.IsProperLaw (G.rowNormalizedLaw fun R p => m R p * φ (G.prodCharge γ x p)) :=
    ⟨hQ.nonneg, hQ.normalized⟩
  exact ⟨hP, hQ, (G.expectedCharge_supersolution_and_coherence γ hγ _ hP x hx).2 hQ⟩

/-- **Equal shares and the harmonic law.** At a nonnegative fixed point of the equal-share
mean-shape operator (positive charge, shape positive on the positive reals), the
induced law gives equal contributions `Q_x(p|R)·γ_x(p)` within every rule iff `u·φ(u)` is
constant on each rule's production charges; in that case the induced law is the output of every
priced grammar at the charge `γ` and equal shares. -/
theorem meanShape_equalShares_law (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (φ : ℝ → ℝ)
    (hφ : ∀ u : ℝ, 0 < u → 0 < φ u) (x : V → ℝ) (hx : 0 ≤ x)
    (hfix : ∀ R, G.meanShapeOp γ G.equalShares φ x R = x R) :
    let Q : G.ProdFun := fun R p =>
      φ (G.prodChargeFun γ x R p) / ∑ q, φ (G.prodChargeFun γ x R q)
    ((∀ R (p q : G.Production R),
        Q R p * G.prodChargeFun γ x R p = Q R q * G.prodChargeFun γ x R q) ↔
      ∀ R (p q : G.Production R), G.prodChargeFun γ x R p * φ (G.prodChargeFun γ x R p) =
        G.prodChargeFun γ x R q * φ (G.prodChargeFun γ x R q)) ∧
    ((∀ R (p q : G.Production R),
        Q R p * G.prodChargeFun γ x R p = Q R q * G.prodChargeFun γ x R q) →
      ∀ P : G.PricedGrammar, P.charge = γ → P.shares = G.equalShares → Q = P.output) := by
  classical
  intro Q
  have hu := G.prodChargeFun_pos_of_nonneg hγ hx
  have hS : ∀ R (p : G.Production R), 0 < ∑ q, φ (G.prodChargeFun γ x R q) := fun R p =>
    Finset.sum_pos (fun q _ => hφ _ (hu R q)) ⟨p, Finset.mem_univ _⟩
  refine ⟨forall_congr' fun R => forall_congr' fun p => forall_congr' fun q => ?_, ?_⟩
  · simp only [Q]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj' (hS R p).ne',
      mul_comm (φ _), mul_comm (φ _)]
  · intro H P hPc hPs
    have hQ : Q = G.rowNormalizedLaw fun R p => G.equalShares R p * φ (G.prodCharge γ x p) := by
      funext R p
      simp only [Q, rowNormalizedLaw, equalShares, unitCharge, one_mul]
      rfl
    obtain ⟨hP, -, hsub, hdoor⟩ := G.meanShapeOp_fixedPoint_coherent hγ
      isShareVector_equalShares.1 hφ hx hfix
    rw [← hQ] at hP hsub hdoor
    have hd : G.expectedCharge γ Q = x := funext hdoor
    refine (PricedOutputCharacterization.equalContribution_iff_eq_output P hPs Q).mp
      ⟨hP, hsub, ?_⟩
    rw [hPc]
    simpa only [prodChargeAtExpected, hd] using H

/-- **Every mean-shape operator is a charged operator at its own shares.** At a state with positive
production charges and a shape `φ` positive on the positive reals, the equal-share mean-shape
operator equals the charged operator at `m^φ_p = n_R·h(γ_x(p)) / Σ_q h(γ_x(q))`, `h(u) = u·φ(u)`;
`m^φ` is a share vector, and it is `1` on a rule exactly when `h` is constant on that rule's
production charges. -/
theorem meanShapeOp_eq_chargedPhiAtShares (γ : G.ProdFun) (φ : ℝ → ℝ)
    (hφ : ∀ u : ℝ, 0 < u → 0 < φ u) (x : V → ℝ)
    (hu : ∀ R (p : G.Production R), 0 < G.prodChargeFun γ x R p) :
    let ms : G.ProdFun := fun R p =>
      (G.n R : ℝ) * (G.prodChargeFun γ x R p * φ (G.prodChargeFun γ x R p)) /
        ∑ q, G.prodChargeFun γ x R q * φ (G.prodChargeFun γ x R q)
    G.IsShareVector ms ∧
    (∀ R, G.meanShapeOp γ G.equalShares φ x R = G.chargedPhiAtShares γ ms x R) ∧
    ∀ R, ((∀ p : G.Production R, ms R p = 1) ↔
      ∀ p q : G.Production R, G.prodChargeFun γ x R p * φ (G.prodChargeFun γ x R p) =
        G.prodChargeFun γ x R q * φ (G.prodChargeFun γ x R q)) := by
  intro ms
  have hh : ∀ R (p : G.Production R),
      0 < G.prodChargeFun γ x R p * φ (G.prodChargeFun γ x R p) := fun R p =>
    mul_pos (hu R p) (hφ _ (hu R p))
  have hH : ∀ R (p : G.Production R),
      0 < ∑ q, G.prodChargeFun γ x R q * φ (G.prodChargeFun γ x R q) := fun R p =>
    Finset.sum_pos (fun q _ => hh R q) ⟨p, Finset.mem_univ _⟩
  have hn : ∀ R (p : G.Production R), (0 : ℝ) < G.n R := fun R p =>
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  refine ⟨⟨fun R p => div_pos (mul_pos (hn R p) (hh R p)) (hH R p), fun R => ?_⟩,
    fun R => ?_, fun R => ⟨fun h p q => ?_, fun h p => ?_⟩⟩
  · obtain ⟨p⟩ := G.nonempty R
    simp only [ms, ← Finset.sum_div, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ _ (hH R p).ne'
  · rw [meanShapeOp_apply, chargedPhiAtShares]
    obtain ⟨p⟩ := G.nonempty R
    have hc : ∀ q : G.Production R, G.prodCharge γ x q = G.prodChargeFun γ x R q := fun _
        => rfl
    have key : ∑ q, ms R q * (G.prodCharge γ x q)⁻¹ = (G.n R : ℝ) *
        (∑ q, φ (G.prodChargeFun γ x R q)) /
          ∑ q, G.prodChargeFun γ x R q * φ (G.prodChargeFun γ x R q) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [ms, hc]
      field_simp
      calc _ = G.prodChargeFun γ x R q * ((G.n R : ℝ) * φ (G.prodChargeFun γ x R q)) /
            (G.prodChargeFun γ x R q * ∑ q', G.prodChargeFun γ x R q' *
              φ (G.prodChargeFun γ x R q')) := by ring
        _ = _ := mul_div_mul_left _ _ (hu R q).ne'
    rw [key]
    simp only [equalShares, unitCharge, one_mul, hc]
    field_simp [(hn R p).ne', (hH R p).ne']
  · have hp := h p
    have hq := h q
    simp only [ms] at hp hq
    rw [div_eq_one_iff_eq (hH R p).ne'] at hp hq
    have := hp.trans hq.symm
    exact mul_left_cancel₀ (hn R p).ne' this
  · simp only [ms]
    rw [div_eq_one_iff_eq (hH R p).ne', Finset.sum_congr rfl fun q _ => (h q p)]
    simp [n]

/-- **The rung axis is a curve in share coordinates.** At a positive charge and a nonnegative
state, the equal-share rung shares form a share vector, the rung-`r` operator equals the
charged operator at them, and at `r = −1` they are the equal shares. -/
theorem rungOp_eq_chargedPhiAtShares_rungShares (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (r : ℝ) (x : V → ℝ) (hx : 0 ≤ x) :
    G.IsShareVector (G.rungShares γ G.equalShares r x) ∧
    G.rungOp γ G.equalShares r x =
      G.chargedPhiAtShares γ (G.rungShares γ G.equalShares r x) x ∧
    G.rungShares γ G.equalShares (-1) x = G.equalShares := by
  have hu := G.prodChargeFun_pos_of_nonneg hγ hx
  have hms : G.rungShares γ G.equalShares r x = fun R p =>
      (G.n R : ℝ) * (G.prodChargeFun γ x R p * G.prodChargeFun γ x R p ^ r) /
        ∑ q, G.prodChargeFun γ x R q * G.prodChargeFun γ x R q ^ r := by
    funext R p
    have hc : ∀ q : G.Production R, G.prodCharge γ x q ^ (r + 1) =
        G.prodChargeFun γ x R q * G.prodChargeFun γ x R q ^ r := fun q => by
      change G.prodChargeFun γ x R q ^ (r + 1) = _
      rw [Real.rpow_add_one (hu R q).ne', mul_comm]
    simp only [rungShares_apply, equalShares, unitCharge, one_mul, hc]
  obtain ⟨h1, h2, -⟩ := G.meanShapeOp_eq_chargedPhiAtShares γ (fun u => u ^ r)
    (fun u hu => Real.rpow_pos_of_pos hu r) x hu
  refine ⟨hms ▸ h1, hms ▸ funext h2, ?_⟩
  funext R p
  simp only [rungShares_apply, equalShares, unitCharge, show (-1 : ℝ) + 1 = 0 by norm_num,
    Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by simp [n])

/-- **The charged operator is the rung `r = −1`** at every share vector: there the self-weighted
mean is the weighted harmonic mean of the production charges. Here `γ` is a positive charge and `x`
is nonnegative. -/
theorem rungOp_neg_one_eq_chargedPhiAtShares {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {x : V → ℝ} (hx : 0 ≤ x) :
    G.rungOp γ m (-1) x = G.chargedPhiAtShares γ m x := by
  have hu := G.prodChargeFun_pos_of_nonneg hγ hx
  funext R
  rw [rungOp_apply, chargedPhiAtShares]
  congr 1
  · rw [← hm.2 R]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : G.prodCharge γ x p ≠ 0 := (hu R p).ne'
    rw [Real.rpow_neg_one, mul_assoc, mul_inv_cancel₀ hp, mul_one]
  · exact Finset.sum_congr rfl fun p _ => by rw [Real.rpow_neg_one]

/-- **The law of a mean-shape fixed point is a strictly positive coherent subcritical law.** On a
skeleton, at a positive charge `γ`, positive unnormalised shares `m` and a shape `φ`
positive on the positive reals, a nonnegative fixed point `x` of the mean-shape operator induces the
law `Q_x(p|R) = m_p·φ(γ_x(p)) / Σ_q m_q·φ(γ_x(q))`; it is proper, strictly positive, coherent with
`x`, subcritical, and its expected charge is `x`. -/
theorem meanShapeOp_fixedPoint_coherent_positive {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (φ : ℝ → ℝ)
    (hφ : ∀ (u : ℝ), (0 : ℝ) < u → (0 : ℝ) < φ u) (x : V → ℝ) (hx : (0 : V → ℝ) ≤ x)
    (hfix : ∀ (R : V), G.meanShapeOp γ m φ x R = x R) : G.IsProperLaw (G.rowNormalizedLaw fun R
      p ↦ m
    R p * φ (G.prodChargeFun γ x R p)) ∧ G.IsPositiveLaw (G.rowNormalizedLaw fun R p ↦ m R p *
    φ (G.prodChargeFun γ x R p)) ∧ G.IsCoherentPair γ x (G.rowNormalizedLaw fun R p ↦ m R p * φ
    (G.prodChargeFun γ x R p)) ∧ G.IsSubcriticalLaw (G.rowNormalizedLaw fun R p ↦ m R p * φ
    (G.prodChargeFun γ x R p)) ∧ ∀ (R : V), G.expectedCharge γ (G.rowNormalizedLaw fun R p
    ↦ m R p * φ (G.prodChargeFun γ x R p)) R = x R := by
  obtain ⟨hP, hC, hS, hD⟩ := G.meanShapeOp_fixedPoint_coherent hγ hm hφ hx hfix
  have ht : ∀ R (p : G.Production R), 0 < m R p * φ (G.prodChargeFun γ x R p) := fun R p =>
    mul_pos (hm R p) (hφ _ (G.prodChargeFun_pos_of_nonneg hγ hx R p))
  refine ⟨hP, fun R p => div_pos (ht R p) (Finset.sum_pos (fun q _ => ht R q) ⟨p, by simp⟩),
    hC, hS, hD⟩

end Skeleton

end PricedGrammars
