/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Pricing.SolvedChargeExponentRules
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Pricing.ExpectedSizeChargeBound
import PricedGrammars.Pricing.SolvedChargeExponentPositive
import PricedGrammars.Pricing.SolvedChargeParityEmbedding

/-!
# The exponents of the pricing output and of the expected size

On a productive skeleton, at a fixed positive charge, take the powers `k = −ln m` at a share vector
`m`. The solved charge of `R` is, up to a constant factor, `e` to its exponent `𝔵_R(k)`. This module
gives the same for the pricing output and for the expected size. A probability `P(p|R)` is, up to a
constant factor, `e` to minus the *slack* of `p`: the excess of the power of `p` over the least one
at `R`, plus the exponent of the references of `p`, less `𝔵_R(k)`. The expected number of nodes of a
derivation from `s` is, up to a constant factor, `e^{𝔵_s(k)}`. The constants serve all share
vectors.

## Main definitions

* `Skeleton.productionSlack` — the slack of a production in the equation of the exponents.

## Main results

On a productive skeleton, at a fixed positive charge:

* `Skeleton.exists_forall_abs_log_output_add_productionSlack_le` — there is `K` with
  `|ln P(p|R) + productionSlack| ≤ K` at every priced grammar with this charge, the powers being
  minus the logarithms of the shares.
* `Skeleton.exists_forall_abs_log_lintegral_nodeCount_sub_exponent_le` — there is `K` with
  `|ln 𝔼(size) − 𝔵_s(−ln m)| ≤ K` at every such priced grammar with shares `m` and every start `s`.
* `Skeleton.productionSlack_nonneg`, `Skeleton.exists_productionSlack_eq_zero` — the slacks are
  nonnegative and every rule has a production with slack zero.
* `Skeleton.productionSlack_smul` — the slack is homogeneous in the powers under nonnegative
  factors.

## Modeling decisions

* A priced grammar carries its charge, its shares and its solved charges; the constants depend on
  the charge and the skeleton, not on the shares.
* The expected size is the expected number of nodes under the derivation measure of the output.

## Scope

* The estimates are up to a constant factor. No limit of a probability is proved here.

## Tags

pricing output, expected size, exponent, solved charge
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The slack of a production** in the equation of the exponents: the excess of its power over the
least one, plus the exponent of its references, less the exponent of its rule. On a productive
skeleton, at a positive charge, a share vector `m` and the powers `−ln m`, the probability of the
production in the pricing output at the shares `m` is, up to a constant factor, `e` to minus the
slack (`exists_forall_abs_log_output_add_productionSlack_le`). -/
noncomputable def productionSlack (k : G.ProdFun) (R : V) (p : G.Production R) : ℝ :=
  k R p - leastPower k R + G.referenceExponent k (G.mult R p) - G.solvedChargeExponent k R

/-- On a productive skeleton the slack of a production is nonnegative. -/
theorem productionSlack_nonneg (hG : G.Productive) (k : G.ProdFun) (R : V) (p : G.Production R) :
    0 ≤ productionSlack k R p := by
  have h := solvedChargeExponent_le_of_references hG k p
    (referenceExponent_nonneg hG k (G.mult R p)) fun S hS => le_referenceExponent k hS
  exact sub_nonneg.2 h

/-- On a productive skeleton every rule has a production with slack zero. -/
theorem exists_productionSlack_eq_zero (hG : G.Productive) (k : G.ProdFun) (R : V) :
    ∃ p, productionSlack k R p = 0 := by
  have : Nonempty (G.Production R) := G.nonempty R
  obtain ⟨p, hp⟩ := exists_eq_ciInf_of_finite
    (f := fun p => k R p - leastPower k R + G.referenceExponent k (G.mult R p))
  exact ⟨p, by rw [productionSlack, solvedChargeExponent_eq_iInf hG k R, ← hp, sub_self]⟩

/-- The slack of a production is homogeneous in the powers under nonnegative factors, on a
productive skeleton. -/
theorem productionSlack_smul (hG : G.Productive) (k : G.ProdFun) {t : ℝ} (ht : 0 ≤ t) (R : V)
    (p : G.Production R) : productionSlack (t • k) R p = t * productionSlack k R p := by
  rw [productionSlack, productionSlack, leastPower_smul _ _ ht, referenceExponent_smul hG k ht,
    solvedChargeExponent_smul hG k ht, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The exponents of the pricing output.** On a productive skeleton, at a positive charge, there
is `K` such that at every priced grammar with this charge every probability `P(p|R)` is, up to a
factor of at most `e^K` either way, `e` to minus the slack of `p` at the powers `−ln m`, `m` the
shares. -/
theorem exists_forall_abs_log_output_add_productionSlack_le (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    ∃ K : ℝ, ∀ P : G.PricedGrammar, P.charge = γ → ∀ (R : V) (p : G.Production R),
      |Real.log (P.output R p) +
        productionSlack (fun S q => -Real.log (P.shares S q)) R p| ≤ K := by
  obtain ⟨K₁, _, hK₁⟩ := exists_forall_abs_log_chargedLfp_sub_exponent_le hG hγ
  choose K₂ hK₂ using fun (i : Σ R, G.Production R) =>
    exists_forall_abs_log_add_sum_sub_referenceExponent_le hG hγ (hγ i.1 i.2) (G.mult i.1 i.2)
  refine ⟨K₁ + ∑ i, |K₂ i| + ∑ R, (G.n R : ℝ), fun P hP R p => ?_⟩
  subst hP
  have hm := P.isShareVector
  set k : G.ProdFun := fun S q => -Real.log (P.shares S q)
  have hk : G.softmaxShare (-k) = P.shares := by
    have h := softmaxShare_log_eq G hm.1 hm.2
    convert h using 2
    funext S q
    simp [k]
  have h1 := abs_le.1 (hK₁ k R)
  have h2 := abs_le.1 (hK₂ ⟨R, p⟩ k)
  have h3 := abs_le.1 (abs_log_softmaxShare_neg_add k R p)
  rw [hk] at h1 h2 h3
  have h4 : |K₂ ⟨R, p⟩| ≤ ∑ i, |K₂ i| :=
    Finset.single_le_sum (f := fun i => |K₂ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have h5 : (G.n R : ℝ) ≤ ∑ R, (G.n R : ℝ) :=
    Finset.single_le_sum (f := fun R => (G.n R : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ R)
  have h6 := le_abs_self (K₂ ⟨R, p⟩)
  have hΓ := chargedLfp_pos hG P.charge_pos hm.1
  have hp : 0 < G.prodCharge P.charge (G.chargedLfp P.charge P.shares) p :=
    prodCharge_pos_of_pos_charge P.charge_pos (fun S => (hΓ S).le) p
  have hn := cast_n_pos (G := G) R
  have h7 : Real.log (P.output R p) = Real.log (P.shares R p / G.n R) +
      Real.log (G.chargedLfp P.charge P.shares R) -
        Real.log (G.prodCharge P.charge (G.chargedLfp P.charge P.shares) p) := by
    rw [← Real.log_mul (div_pos (hm.1 R p) hn).ne' (hΓ R).ne',
      ← Real.log_div (mul_pos (div_pos (hm.1 R p) hn) (hΓ R)).ne' hp.ne', PricedGrammar.output,
      pricingOutput_apply, ← ChargedLfp.chargedLfp_eq_solvedCharge G P]
    congr 1
    field_simp
  rw [h7, productionSlack, prodCharge, abs_le]
  constructor <;> linarith

/-- **The exponent of the expected size.** On a productive skeleton, at a positive charge, there is
`K` such that at every priced grammar with this charge and every start `s` the expected number of
nodes of a derivation is, up to a factor of at most `e^K` either way, `e^{𝔵_s(−ln m)}`, `m` the
shares. -/
theorem exists_forall_abs_log_lintegral_nodeCount_sub_exponent_le [DecidableEq V]
    (hG : G.Productive) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    ∃ K : ℝ, ∀ P : G.PricedGrammar, P.charge = γ → ∀ s : V,
      |Real.log (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂G.derivationMeasure P.output P.output_isProperLaw s).toReal -
        G.solvedChargeExponent (fun S q => -Real.log (P.shares S q)) s| ≤ K := by
  obtain ⟨K, _, hK⟩ := exists_forall_abs_log_chargedLfp_sub_exponent_neg_log_le hG hγ
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, fun _ _ s => (hV.false s).elim⟩
  have hne : Nonempty ((R : V) × G.Production R) :=
    ⟨⟨hV.some, (G.nonempty hV.some).some⟩⟩
  have hc0 := (leastCharge_pos_iff γ).mpr hγ
  obtain ⟨i, hi⟩ := Finite.exists_max fun i : (R : V) × G.Production R => γ i.1 i.2
  refine ⟨K + |Real.log (G.leastCharge γ)| + |Real.log (γ i.1 i.2)|, fun P hP s => ?_⟩
  subst hP
  have h1 := P.mul_toReal_lintegral_nodeCount_le_solvedCharge (leastCharge_le P.charge) s
  have h2 := P.solvedCharge_le_mul_toReal_lintegral_nodeCount (fun R p => hi ⟨R, p⟩) s
  set E := (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
    ∂G.derivationMeasure P.output P.output_isProperLaw s).toReal
  have h3 := abs_le.1 (hK P.shares P.isShareVector s)
  have hΓ := chargedLfp_pos hG P.charge_pos P.isShareVector.1 s
  rw [← ChargedLfp.chargedLfp_eq_solvedCharge G P] at h1 h2
  have hE : 0 < E := pos_of_mul_pos_right (hΓ.trans_le h2) (P.charge_pos _ _).le
  have h4 := Real.log_le_log (mul_pos hc0 hE) h1
  have h5 := Real.log_le_log hΓ h2
  rw [Real.log_mul hc0.ne' hE.ne'] at h4
  rw [Real.log_mul (P.charge_pos _ _).ne' hE.ne'] at h5
  have h6 := neg_abs_le (Real.log (G.leastCharge P.charge))
  have h7 := le_abs_self (Real.log (P.charge i.1 i.2))
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (Real.log (G.leastCharge P.charge)),
    abs_nonneg (Real.log (P.charge i.1 i.2))]

end Skeleton

end PricedGrammars
