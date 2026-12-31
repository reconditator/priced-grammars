/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.MeanShape
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann
import PricedGrammars.Classical.NonnegMatrix.NeumannAffineSystem
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.DerivationLaw.Moments.ChargeCensus

/-!
# Supersolutions of a law's operator bound its expected charge

An external law `Q` is read by the chart through its mean matrix `M_Q(R,S) = Σ_p Q(p|R)·c_p(S)`, its
charge vector `d^γ_Q(R) = Σ_p Q(p|R)·γ(p)` and its expected charge `Γ̄^γ_Q = Σ_{k≥0} M_Q^k d^γ_Q`
(the `meanMatrix`, `chargePerNode`, `expectedCharge`). A vector `x ≥ 0` with
`Σ_p Q(p|R)·γ_x(p) ≤ x(R)` at every rule, where `γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` are the production
charges (the `prodChargeFun`), is a supersolution of the affine map `y ↦ d^γ_Q + M_Q·y` (the law's
operator `Φ_Q`, whose fixed point is `Γ̄^γ_Q`). This file proves, at a general charge positive on
every production and a general proper law on a skeleton, that such a supersolution certifies
subcriticality of `Q` and bounds `Γ̄^γ_Q` from above, and that a coherent pair (the equality case,
the `IsCoherentPair`, whatever weighted-mean operator produced it) determines `Γ̄^γ_Q` exactly.

## Main results

* `Skeleton.chargePerNode_pos_of_isPositiveLaw` — a strictly positive law has, at a positive charge,
  a positive charge vector `d^γ_Q` at every rule of a skeleton.
* `Skeleton.isSubcriticalLaw_of_meanMatrix_mulVec_lt` — a strict test vector for the law's
  mean matrix `M_Q` certifies subcriticality.
* `Skeleton.isSubcriticalLaw_of_sum_mul_prodChargeFun_le` — a supersolution with `x ≥ 0`
  makes `Q` subcritical (Collatz–Wielandt at the strictly subinvariant vector `x`).
* `Skeleton.expectedCharge_le_of_sum_mul_prodChargeFun_le` — and then `Γ̄^γ_Q ≤ x`.
* `Skeleton.IsCoherentPair.expectedCharge_eq` — a coherent pair `(x, Q)` with `x ≥ 0` has
  `Q` subcritical and `Γ̄^γ_Q = x`.
* `Skeleton.expectedCharge_supersolution_and_coherence` — the two statements together;
  `Skeleton.isSubcriticalLaw_iff_summable_chargePerNode` — on a skeleton, at a positive charge and a
  proper law: `ρ(M_Q) < 1` iff the series `Σ_k M_Q^k·d^γ_Q` converges at every rule.
* `Skeleton.isSubcriticalLaw_iff_exists_one_add_mulVec_le` — `ρ(M_Q) < 1` iff some `x ≥ 0`
  has `𝟙 + M_Q·x ≤ x`.
* `Skeleton.isSubcriticalLaw_iff_isUnit_and_inv_mulVec_nonneg` — `ρ(M_Q) < 1` iff `I − M_Q`
  is invertible and `(I − M_Q)⁻¹·𝟙 ≥ 0`: one linear solve and a sign check.
* `Skeleton.affine_iff_eq_expectedCharge` — under `ρ(M_Q) < 1`, a real vector solves
  `y = d^γ_Q + M_Q·y` iff it is `Γ̄^γ_Q`.
* `Skeleton.leastCharge_le_expectedCharge` — under `ρ(M_Q) < 1`, at a nonnegative function in place
  of the charge on a skeleton and for a proper law, `Γ̄^γ_Q ≥ γ_min`;
  `Skeleton.isSubcriticalLaw_of_eq_off_unreferenced` — a law changed only at a rule that no
  production references stays subcritical.
* `EmphasisGradient.expectedCharge_eq_zero_of_chargePerNode_eq_zero` — a statistic centred on every
  rule has expected charge zero at a subcritical law.
* `Skeleton.isSubcriticalLaw_iff_summable_chargePerNode_unitCharge`,
  `Skeleton.leastCharge_le_expectedCharge_of_isPositiveCharge` — the subcriticality test
  through the charge vector at the unit charge, and the least charge against the expected
  charges at a positive charge.

## Modeling decisions

* **The charge is a separate argument.** The supersolution and coherence statements take
  `γ : G.ProdFun` positive on every production (`IsPositiveCharge`); the skeleton's `cost` field is
  never read, and no cost family is singled out.
* **Laws are read, never edited.** `Q` enters only through its mean matrix, charge vector and
  expected charge; nothing here forms a law from another law, and the vectors `x` are
  the only objects compared.
* **The empty rule type** is handled separately: the complexified mean matrix is then the zero
  matrix, whose spectral radius is `0`.

## Scope

The supersolution clause needs only a positive charge, `Q ≥ 0` with rows summing to one, `x ≥ 0` and
the inequality at every rule; no strict positivity of `Q` or `x`, no productivity and no nonempty
rule type is assumed. The equality clause needs only a positive charge, the coherent pair and
`x ≥ 0`. Nothing here proves that a supersolution or a coherent pair exists, nor anything about the
chart.

## Tags

external law, accumulated charge, supersolution, coherence, spectral radius, Collatz–Wielandt
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

variable [DecidableEq V]

section PositiveLaw

variable {G}

omit [DecidableEq V] in
/-- The charge vector of a strictly positive `Q` at a positive charge is positive at every rule of a
skeleton. -/
theorem chargePerNode_pos_of_isPositiveLaw {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsPositiveLaw Q) (R : V) : 0 < G.chargePerNode γ Q R := by
  have := G.nonempty R
  rw [chargePerNode_apply]
  exact Finset.sum_pos (fun p _ => mul_pos (hQ R p) (hγ R p)) Finset.univ_nonempty

/-- **A strict test vector certifies subcriticality**: a nonnegative `Q` whose mean matrix `M_Q`
maps some positive vector strictly below itself is subcritical. -/
theorem isSubcriticalLaw_of_meanMatrix_mulVec_lt {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0
    ≤ Q
    R p)
    {d : V → ℝ} (hd : ∀ R, 0 < d R) (h : ∀ R, (G.meanMatrix Q *ᵥ d) R < d R) :
    G.IsSubcriticalLaw Q := by
  rcases isEmpty_or_nonempty V with hV | hV
  · change spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1
    rw [spectralRadius, spectrum.of_subsingleton]
    simp
  · refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (G.meanMatrix_nonneg hQ) hd one_pos
      fun R => ?_
    rw [pow_one]
    exact h R

end PositiveLaw

/-- **Subcriticality from a supersolution.** On a skeleton, at a charge positive
on every production, a proper law `Q` and a vector `x ≥ 0` with
`Σ_p Q(p|R)·γ_x(p) ≤ x(R)` at every rule, `Q` is subcritical. -/
theorem isSubcriticalLaw_of_sum_mul_prodChargeFun_le {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) {x : V → ℝ} (hx : 0 ≤ x)
    (h : ∀ R, ∑ p : G.Production R, Q R p * G.prodChargeFun γ x R p ≤ x R) :
    G.IsSubcriticalLaw Q := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : (G.meanMatrix Q).map Complex.ofReal = (0 : Matrix V V ℝ).map Complex.ofReal :=
      Subsingleton.elim _ _
    unfold IsSubcriticalLaw
    rw [h0, Matrix.spectralRadius_zero_map_ofReal]
    exact zero_lt_one
  · have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg hQ.1
    have hMx : ∀ R, 0 ≤ (G.meanMatrix Q *ᵥ x) R := fun R =>
      Finset.sum_nonneg fun S _ => mul_nonneg (hM R S) (hx S)
    have haff := G.chargePerNode_add_mulVec_le_of_sum_mul_prodChargeFun_le h
    have hd := G.chargePerNode_pos hγ hQ
    have hlt : ∀ R, (G.meanMatrix Q *ᵥ x) R < x R := fun R => by
      have h1 := haff R
      have h2 := hd R
      simp only [Pi.add_apply] at h1
      linarith
    have hxpos : ∀ R, 0 < x R := fun R => lt_of_le_of_lt (hMx R) (hlt R)
    exact Matrix.spectralRadius_lt_one_of_pow_mulVec_lt hM hxpos Nat.one_pos
      (fun R => by rw [pow_one]; exact hlt R)

/-- **The accumulated charge is below a supersolution.** On a skeleton, at a
charge positive on every production, a proper law `Q` and a vector `x ≥ 0` with
`Σ_p Q(p|R)·γ_x(p) ≤ x(R)` at every rule satisfy `Γ̄^γ_Q ≤ x`. -/
theorem expectedCharge_le_of_sum_mul_prodChargeFun_le {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) {x : V → ℝ} (hx : 0 ≤ x)
    (h : ∀ R, ∑ p : G.Production R, Q R p * G.prodChargeFun γ x R p ≤ x R) (R : V) :
    G.expectedCharge γ Q R ≤ x R :=
  Matrix.neumannSolve_le_of_affine_le (G.meanMatrix_nonneg hQ.1)
    (fun S => (G.chargePerNode_pos hγ hQ S).le) hx
    (G.chargePerNode_add_mulVec_le_of_sum_mul_prodChargeFun_le h) R

/-- **Coherent pairs determine the accumulated charge.** On a skeleton, at a charge
positive on every production, a coherent pair `(x, Q)` with `x ≥ 0` has `Q` subcritical and
`Γ̄^γ_Q = x`. The coherent pair may come from any weighted-mean operator. -/
theorem IsCoherentPair.expectedCharge_eq {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {x : V → ℝ} (hx : 0 ≤ x) (hc : G.IsCoherentPair γ x Q) :
    G.IsSubcriticalLaw Q ∧ ∀ R, G.expectedCharge γ Q R = x R := by
  have hQ : G.IsProperLaw Q := ⟨hc.nonneg, hc.normalized⟩
  have hsum : ∀ R, ∑ p : G.Production R, Q R p * G.prodChargeFun γ x R p = x R := fun R =>
    hc.expect R
  have hsub := G.isSubcriticalLaw_of_sum_mul_prodChargeFun_le hγ hQ hx fun R => (hsum R).le
  have haff : x = G.chargePerNode γ Q + (G.meanMatrix Q).mulVec x := by
    funext R
    have hR := hsum R
    simp only [prodChargeFun] at hR
    rw [sum_mul_prodCharge] at hR
    exact hR.symm
  have heq := G.eq_expectedCharge_of_affine hsub haff
  exact ⟨hsub, fun R => (congrFun heq R).symm⟩

/-! ### The equivalent readings of subcriticality, and what they buy -/

section ExternalLaw

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **Subcriticality iff the accumulated charge is finite.** On a skeleton, at a charge positive on
every production and a proper law `Q`: `ρ(M_Q) < 1` iff the Neumann series `Σ_k M_Q^k·d^γ_Q`
converges at every rule. -/
theorem isSubcriticalLaw_iff_summable_chargePerNode {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) :
    G.IsSubcriticalLaw Q ↔
      ∀ R, Summable fun k => ((G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q) R := by
  refine ⟨fun h R => Matrix.summable_pow_mulVec_of_spectralRadius_lt_one h _ R, fun hs => ?_⟩
  refine G.isSubcriticalLaw_of_sum_mul_prodChargeFun_le hγ hQ (x :=
      G.expectedCharge γ Q)
    (fun R => G.expectedCharge_nonneg (fun S p => (hγ S p).le) hQ.1 R) fun R => ?_
  have hsum := sum_mul_prodCharge Q γ (G.expectedCharge γ Q) R
  have hfix := tsum_pow_mulVec_eq_add_mulVec_tsum hs R
  change ∑ p : G.Production R,
      Q R p * G.prodCharge γ (G.expectedCharge γ Q) p ≤ G.expectedCharge γ Q R
  rw [hsum]
  exact hfix.ge

/-- **The affine certificate.** For a nonnegative law `Q`: `ρ(M_Q) < 1` iff some `x ≥ 0` has
`𝟙 + M_Q·x ≤ x` coordinatewise. -/
theorem isSubcriticalLaw_iff_exists_one_add_mulVec_le {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) :
    G.IsSubcriticalLaw Q ↔ ∃ x : V → ℝ, 0 ≤ x ∧ ∀ R, 1 + (G.meanMatrix Q *ᵥ x) R ≤ x R := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ => ⟨0, le_rfl, fun R => isEmptyElim R⟩, fun _ => G.isSubcriticalLaw_of_isEmpty Q⟩
  · have hM := G.meanMatrix_nonneg hQ
    refine ⟨fun h => ?_, fun ⟨x, hx0, hx⟩ => ?_⟩
    · obtain ⟨v, hv0, hv⟩ := (Matrix.spectralRadius_lt_one_iff_exists_affine hM).1 h
      exact ⟨v, hv0, fun R => (hv R).ge⟩
    · exact Matrix.spectralRadius_lt_one_of_affine_le (d := fun _ => (1 : ℝ)) hM
        (fun _ => zero_le_one) (fun _ => Or.inr le_rfl) (fun _ h => absurd h one_ne_zero)
        hx0 hx

/-- **One linear solve and a sign check.** For a nonnegative law `Q`: `ρ(M_Q) < 1` iff `I − M_Q`
is invertible and `(I − M_Q)⁻¹·𝟙 ≥ 0` coordinatewise. -/
theorem isSubcriticalLaw_iff_isUnit_and_inv_mulVec_nonneg {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) :
    G.IsSubcriticalLaw Q ↔
      IsUnit (1 - G.meanMatrix Q) ∧ ∀ R, 0 ≤ ((1 - G.meanMatrix Q)⁻¹ *ᵥ fun _ => (1 : ℝ)) R := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨fun _ => ⟨?_, fun R => isEmptyElim R⟩, fun _ => G.isSubcriticalLaw_of_isEmpty Q⟩
    exact ⟨1, Subsingleton.elim _ _⟩
  · have hM := G.meanMatrix_nonneg hQ
    refine ⟨fun h => ⟨G.isUnit_one_sub_meanMatrix h, fun R => ?_⟩, fun ⟨hu, hx⟩ => ?_⟩
    · rw [Matrix.inv_one_sub_mulVec_eq_neumannSolve
          ((Matrix.spectralRadius_lt_one_iff_summable_pow_apply hM).1 h)]
      exact Matrix.neumannSolve_nonneg hM (fun _ => zero_le_one) R
    · refine (Matrix.spectralRadius_lt_one_iff_exists_affine hM).2 ⟨_, hx, fun R => ?_⟩
      have h1 : (1 - G.meanMatrix Q) *ᵥ ((1 - G.meanMatrix Q)⁻¹ *ᵥ fun _ => (1 : ℝ)) =
          fun _ => 1 := by
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.one_mulVec]
      have h2 := congrFun h1 R
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at h2
      change _ = 1 + (G.meanMatrix Q *ᵥ _) R
      linarith

/-- **Uniqueness of the affine solution of an external law.** Under `ρ(M_Q) < 1`, a real vector
solves `y = d^γ_Q + M_Q·y` iff it is `Γ̄^γ_Q`. -/
theorem affine_iff_eq_expectedCharge {γ Q : G.ProdFun} (h : G.IsSubcriticalLaw Q) (y : V → ℝ) :
    (∀ R, y R = G.chargePerNode γ Q R + (G.meanMatrix Q *ᵥ y) R) ↔ y = G.expectedCharge γ Q := by
  refine ⟨fun hy => G.eq_expectedCharge_of_affine h (funext hy), ?_⟩
  rintro rfl R
  exact congrFun (G.expectedCharge_affine h) R

/-- **The floor at the least charge.** On a skeleton, at a nonnegative function in place of the
charge and a proper law with `ρ(M_Q) < 1`: `γ_min ≤ Γ̄^γ_Q(R)` at every rule. -/
theorem leastCharge_le_expectedCharge [Nonempty ((R : V) × G.Production R)]
    {γ Q : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hQ : G.IsProperLaw Q)
    (h : G.IsSubcriticalLaw Q) (R : V) : G.leastCharge γ ≤ G.expectedCharge γ Q R := by
  have hE := congrFun (G.expectedCharge_affine (γ := γ) h) R
  have hME : 0 ≤ (G.meanMatrix Q *ᵥ G.expectedCharge γ Q) R :=
    Matrix.mulVec_nonneg (G.meanMatrix_nonneg hQ.1) (G.expectedCharge_nonneg hγ hQ.1) R
  have hd : G.leastCharge γ ≤ G.chargePerNode γ Q R :=
    calc G.leastCharge γ = ∑ p : G.Production R, Q R p * G.leastCharge γ := by
          rw [← Finset.sum_mul, hQ.2 R, one_mul]
      _ ≤ ∑ p : G.Production R, Q R p * γ R p :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (leastCharge_le γ R p) (hQ.1 R p)
  rw [Pi.add_apply] at hE
  change G.leastCharge γ ≤ G.expectedCharge γ Q R
  linarith

end ExternalLaw

/-- **Supersolutions and coherent pairs of an external law.** On a skeleton, at a
charge positive on every production, a proper law `Q` and a vector `x ≥ 0`: if
`Σ_p Q(p|R)·γ_x(p) ≤ x(R)` at every rule then `Q` is subcritical and `Γ̄^γ_Q ≤ x`; and if
`(x, Q)` is a coherent pair then `Q` is subcritical and `Γ̄^γ_Q = x`. -/
theorem expectedCharge_supersolution_and_coherence (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (x : V → ℝ)
    (hx : 0 ≤ x) :
    ((∀ R, ∑ p : G.Production R, Q R p * G.prodChargeFun γ x R p ≤ x R) →
      G.IsSubcriticalLaw Q ∧ ∀ R, G.expectedCharge γ Q R ≤ x R) ∧
    (G.IsCoherentPair γ x Q → G.IsSubcriticalLaw Q ∧ ∀ R, G.expectedCharge γ Q R = x R) :=
  ⟨fun h => ⟨G.isSubcriticalLaw_of_sum_mul_prodChargeFun_le hγ hQ hx h,
      G.expectedCharge_le_of_sum_mul_prodChargeFun_le hγ hQ hx h⟩,
    fun hc => IsCoherentPair.expectedCharge_eq G hγ hx hc⟩

open MeasureTheory in
open scoped ENNReal NNReal in
/-- **Changing a law at a rule that no production references keeps it subcritical**: if `Q` is a
nonnegative subcritical law and `Q'` a nonnegative law equal to `Q` at every rule but `r₀`, and no
production of `H` references `r₀`, then `Q'` is subcritical. -/
theorem isSubcriticalLaw_of_eq_off_unreferenced {W : Type*} [Fintype W] [DecidableEq W]
    (H : PricedGrammars.Skeleton W) {r₀ : W}
    (hr : ∀ (R : W) (e : H.Production R), H.mult R e r₀ = (0 : ℕ)) {Q Q' : H.ProdFun}
    (hQ0 : ∀ (R : W) (e : H.Production R), (0 : ℝ) ≤ Q R e)
    (hQ'0 : ∀ (R : W) (e : H.Production R), (0 : ℝ) ≤ Q' R e)
    (heq : ∀ (R : W), R ≠ r₀ → ∀ (e : H.Production R), Q' R e = Q R e) (hQ : H.IsSubcriticalLaw Q) :
    H.IsSubcriticalLaw Q' := by
  obtain ⟨x, hx0, hx⟩ := (H.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ0).1 hQ
  rw [H.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ'0]
  set x' : W → ℝ := Function.update x r₀ (1 + (H.meanMatrix Q').mulVec x r₀) with hx'
  have hmv : ∀ R, (H.meanMatrix Q').mulVec x' R = (H.meanMatrix Q').mulVec x R := by
    intro R
    simp only [Matrix.mulVec, dotProduct, meanMatrix_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = r₀
    · subst hS
      simp [hr]
    · rw [hx', Function.update_of_ne hS]
  have hmvQ : ∀ R, R ≠ r₀ → (H.meanMatrix Q').mulVec x R = (H.meanMatrix Q).mulVec x R := by
    intro R hR
    simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, heq R hR]
  have hnn : 0 ≤ (H.meanMatrix Q').mulVec x r₀ := by
    simp only [Matrix.mulVec, dotProduct, meanMatrix_apply]
    exact Finset.sum_nonneg fun S _ => mul_nonneg (Finset.sum_nonneg fun e _ =>
      mul_nonneg (hQ'0 _ _) (Nat.cast_nonneg _)) (hx0 S)
  refine ⟨x', fun R => ?_, fun R => ?_⟩
  · by_cases hR : R = r₀
    · subst hR
      rw [hx', Function.update_self, Pi.zero_apply]
      linarith
    · rw [hx', Function.update_of_ne hR]
      exact hx0 R
  · rw [hmv]
    by_cases hR : R = r₀
    · subst hR
      rw [hx', Function.update_self]
    · rw [hmvQ R hR, hx', Function.update_of_ne hR]
      exact hx R

end Skeleton

open PricedGrammars.Skeleton in
/-- **A statistic centred on every rule has expected charge zero** at a subcritical
law. -/
theorem EmphasisGradient.expectedCharge_eq_zero_of_chargePerNode_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {H : PricedGrammars.Skeleton V} {Q y : H.ProdFun}
    (hQ : H.IsSubcriticalLaw Q) (hy : H.chargePerNode y Q = (0 : V
        → ℝ)) : H.expectedCharge y Q = (0 : V →
    ℝ) :=
    by
  refine ((H.affine_iff_eq_expectedCharge hQ (0 : V → ℝ)).mp fun R => ?_).symm
  rw [hy, Matrix.mulVec_zero]
  simp

open MeasureTheory in
open scoped ENNReal in
/-- The subcriticality test through the charge vector, at the unit charge. Here `Q` is proper. -/
theorem Skeleton.isSubcriticalLaw_iff_summable_chargePerNode_unitCharge {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) : G.IsSubcriticalLaw Q ↔ ∀ (R : V), Summable fun k ↦ (G.meanMatrix Q ^
    k).mulVec (G.chargePerNode G.unitCharge Q) R :=
  G.isSubcriticalLaw_iff_summable_chargePerNode (fun _ _ => one_pos) hQ

open MeasureTheory in
open scoped ENNReal in
/-- At a positive charge and proper subcritical rows on a skeleton, the least charge
is at most the law's expected charge at every rule. -/
theorem Skeleton.leastCharge_le_expectedCharge_of_isPositiveCharge {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    [Nonempty ((R : V) × G.Production R)] {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (h : G.IsSubcriticalLaw Q) (R : V) :
    G.leastCharge γ ≤ G.expectedCharge γ Q R :=
  G.leastCharge_le_expectedCharge (fun S p => (hγ S p).le) hQ h R

end PricedGrammars
