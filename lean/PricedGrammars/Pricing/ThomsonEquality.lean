/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ThomsonEnergy
public import PricedGrammars.Skeleton.ReferenceComponents
public import PricedGrammars.Solver.PolicyEvaluation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# Thomson's principle: the value and the equality case

The energy of the pricing output is the solved charge, and the energy of a proper law equals the
solved charge at a rule exactly when the law is the pricing output on every rule reachable from
it.

## Main definitions

* `Skeleton.energyMatrix` — the matrix `E_Q(R,S) = Σ_p (Q(p|R)²·n_R/m_p)·c_p(S)` of the energy
  system of a law.

## Main results

* `Skeleton.energy_pricingOutput` — at a productive skeleton, a positive charge and positive
  unnormalised shares, the energy of the pricing output at the solved charge is the solved charge.
* `Skeleton.sum_mul_inv_prodCharge_fixed`, `Skeleton.IsShareVector.sum_div_mul_inv_prodCharge` — the
  pricing equation as a harmonic sum at a rule, at a fixed point, and with normalised shares at the
  solved charge of a share vector.
* `Skeleton.energyMatrix_one` — at equal shares the energy matrix is `polMatrix`.
* `Skeleton.energyMatrix_pricingOutput_apply` — the energy matrix at the pricing output is
  `Γ̄(R)²/n_R·Σ_p m_p·c_p(S)/γ_Γ̄(p)²`.
* `Skeleton.energy_eq_iff_eq_pricingOutput` — for a proper law `Q`, `e_Q(s) = Γ̄(s)` iff `Q` is the
  pricing output `P` on every rule reachable from `s`.

## Modeling decisions

* The skeleton is productive and the charge and shares are positive: the standing hypotheses of
  the solved charge. Reachability is the reflexive transitive closure of the reference relation.
* The energy of a law is `Skeleton.energy`; equality is read in `ℝ≥0∞`.

## Scope

The identification of `Skeleton.energyMatrix` at the pricing output with the derivative of the
charged operator at the solved charge is not proved here: only the closed form of its entries.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}

/-- The matrix `E_Q(R,S) = Σ_p (Q(p|R)²·n_R/m_p)·c_p(S)` of the energy system of a law. JUNK VALUE:
a production with `m_p = 0` enters as `0`. -/
noncomputable def energyMatrix (Q m : G.ProdFun) : Matrix V V ℝ :=
  Matrix.of fun R S => ∑ p : G.Production R, Q R p ^ 2 * (G.n R : ℝ) / m R p * (G.mult R p S : ℝ)

/-- At equal shares the energy matrix of a law is the policy matrix of the law. -/
lemma energyMatrix_one (Q : G.ProdFun) : G.energyMatrix Q (fun _ _ => 1) = G.polMatrix Q := by
  ext R S
  simp only [energyMatrix, polMatrix, Matrix.of_apply, div_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

lemma ofReal_prodCharge_eq (hγ : G.IsPositiveCharge γ) {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S) {R : V}
    (p : G.Production R) : ENNReal.ofReal (G.prodCharge γ y p) =
      ENNReal.ofReal (γ R p) + ∑ S, (G.mult R p S : ℝ≥0∞) * ENNReal.ofReal (y S) := by
  have hpcnn : 0 ≤ ∑ S, (G.mult R p S : ℝ) * y S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S)
  simp only [prodCharge]
  rw [ENNReal.ofReal_add (hγ R p).le hpcnn, ENNReal.ofReal_sum_of_nonneg
    fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S)]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp

lemma eq_of_sum_eq_of_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ≥0∞) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hg : ∀ i ∈ s, g i ≠ ⊤) (h : ∑ i ∈ s, f i = ∑ i ∈ s, g i) : ∀ i ∈ s, f i = g i := by
  have hf : ∀ i ∈ s, f i ≠ ⊤ := fun i hi => ne_top_of_le_ne_top (hg i hi) (hfg i hi)
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum hf, ENNReal.toReal_sum hg] at h2
  have := (Finset.sum_eq_sum_iff_of_le (fun i hi =>
    ENNReal.toReal_mono (hg i hi) (hfg i hi))).1 h2
  exact fun i hi => (ENNReal.toReal_eq_toReal_iff' (hf i hi) (hg i hi)).1 (this i hi)

section Fixed

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
  {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)

include hΓ in
/-- **The harmonic sum at a fixed point**: `Σ_p m_p/Γ(p) = n_R/Γ(R)` at every rule. Here `Γ` is a
nonnegative fixed point of the charged operator at a charge `γ` and shares `m`, and `Γ(p)` is the
production charge of `p` at `Γ`. -/
lemma sum_mul_inv_prodCharge_fixed (R : V) :
    ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ = (G.n R : ℝ) / Γ R := by
  have h := hΓ.2 R
  rw [chargedPhiAtShares_apply] at h
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  rw [← h, div_div_eq_mul_div, mul_div_cancel_left₀ _ hn]

include hγ hm hΓ in
/-- The energy system of the pricing output read at `Γ` has `Γ` as a solution. Here `γ` is a
positive charge, `m` is a vector of unnormalised shares and `Γ` is a nonnegative fixed point of the
charged operator at `γ` and `m`. -/
lemma energyStep_pricingOutput (R : V) :
    G.energyStep (G.pricingOutput γ m Γ) γ m (fun S => ENNReal.ofReal (Γ S)) R
      = ENNReal.ofReal (Γ R) := by
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hGp := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have hGpos : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p := fun p =>
    prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hterm : ∀ p : G.Production R, 0 ≤ G.pricingOutput γ m Γ R p ^ 2 * (G.n R : ℝ) / m R p *
      G.prodCharge γ Γ p := fun p =>
    mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hn.le) (hm R p).le) (hGpos p).le
  unfold energyStep
  have h1 : ∀ p : G.Production R, ENNReal.ofReal (G.pricingOutput γ m Γ R p ^ 2 * (G.n R : ℝ) /
      m R p) * (ENNReal.ofReal (γ R p) + ∑ S, (G.mult R p S : ℝ≥0∞) * ENNReal.ofReal (Γ S))
      = ENNReal.ofReal (G.pricingOutput γ m Γ R p ^ 2 * (G.n R : ℝ) / m R p *
        G.prodCharge γ Γ p) := fun p => by
    rw [← ofReal_prodCharge_eq hγ hΓ.1 p, ENNReal.ofReal_mul (div_nonneg
      (mul_nonneg (sq_nonneg _) hn.le) (hm R p).le)]
  rw [Finset.sum_congr rfl fun p _ => h1 p, ← ENNReal.ofReal_sum_of_nonneg fun p _ => hterm p]
  congr 1
  have h2 : ∀ p : G.Production R, G.pricingOutput γ m Γ R p ^ 2 * (G.n R : ℝ) / m R p *
      G.prodCharge γ Γ p = Γ R ^ 2 / (G.n R : ℝ) * (m R p * (G.prodCharge γ Γ p)⁻¹) := by
    intro p
    have := (hm R p).ne'
    have := (hGpos p).ne'
    have := hn.ne'
    rw [pricingOutput_apply]
    field_simp
  rw [Finset.sum_congr rfl fun p _ => h2 p, ← Finset.mul_sum,
    sum_mul_inv_prodCharge_fixed hΓ R]
  field_simp

variable (hG : G.Productive)

include hγ hm hG in
/-- **Thomson's principle at the pricing output.** On a productive skeleton, at a positive charge
and positive unnormalised shares, the energy of the pricing output at the solved charge is the
solved charge. -/
theorem energy_pricingOutput (R : V) :
    G.energy (G.pricingOutput γ m (G.chargedLfp γ m)) γ m R
      = ENNReal.ofReal (G.chargedLfp γ m R) := by
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hQ := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ
  refine le_antisymm ?_ (ofReal_chargedLfp_le_energy hγ hm hQ R)
  exact energy_le_of_energyStep_le (le_of_eq (funext (energyStep_pricingOutput hγ hm hΓ))) R

end Fixed

/-- The pricing equation at one rule with normalised shares: on a productive skeleton, at a positive
charge and a share vector, `Σ_p (m_p/n_R)/Γ̄(p) = 1/Γ̄(R)`. -/
lemma IsShareVector.sum_div_mul_inv_prodCharge (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (R : V) :
    ∑ p : G.Production R, m R p / G.n R * (G.prodCharge γ (G.chargedLfp γ m) p)⁻¹ =
      (G.chargedLfp γ m R)⁻¹ := by
  have h := sum_mul_inv_prodCharge_fixed (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG) R
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  calc _ = (∑ p : G.Production R, m R p * (G.prodCharge γ (G.chargedLfp γ m) p)⁻¹) / G.n R := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ = _ := by rw [h]; field_simp

section Matrix

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
  {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)

include hγ hm hΓ in
/-- The entries of the energy matrix at the pricing output. Here `Γ` is a nonnegative fixed point of
the charged operator at `γ` and `m`, `γ` is a positive charge and `m` is a vector of unnormalised
shares. -/
lemma energyMatrix_pricingOutput_apply (R S : V) :
    G.energyMatrix (G.pricingOutput γ m Γ) m R S =
      Γ R ^ 2 / (G.n R : ℝ) *
        ∑ p : G.Production R, m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p ^ 2 := by
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  simp only [energyMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := (hm R p).ne'
  have := (prodCharge_pos_of_pos_charge hγ hΓ.1 p).ne'
  rw [pricingOutput_apply]
  field_simp

end Matrix

section Equality

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
  {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)

include hγ hm hΓ in
/-- **The equality case at one rule.** If a pre-solution `e` of the energy system of a proper law
lies above the solved charge and meets it at `R`, then the law is the pricing output on the row of
`R` and `e` meets the solved charge at every rule referenced from `R`. Here `γ` is a positive charge
and `m` unnormalised shares. -/
lemma eq_pricingOutput_of_energy_eq (hQ : G.IsProperLaw Q) {e : V → ℝ≥0∞}
    (he : G.energyStep Q γ m e ≤ e) (hge : ∀ S, ENNReal.ofReal (Γ S) ≤ e S) {R : V}
    (hR : e R = ENNReal.ofReal (Γ R)) :
    (∀ p : G.Production R, Q R p = G.pricingOutput γ m Γ R p) ∧
      ∀ S, (∃ p : G.Production R, G.mult R p S ≠ 0) → e S = ENNReal.ofReal (Γ S) := by
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hΓR := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have hGpos : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p := fun p =>
    prodCharge_pos_of_pos_charge hγ hΓ.1 p
  set a : G.Production R → ℝ≥0∞ := fun p => ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p)
    with ha
  set T : G.Production R → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (γ R p) + ∑ S, (G.mult R p S : ℝ≥0∞) * e S with hT
  have hRe : ∑ p, a p * T p ≤ e R := he R
  have hTge : ∀ p, ENNReal.ofReal (G.prodCharge γ Γ p) ≤ T p := fun p => by
    rw [ofReal_prodCharge_eq hγ hΓ.1 p]
    change _ ≤ ENNReal.ofReal (γ R p) + ∑ S, (G.mult R p S : ℝ≥0∞) * e S
    gcongr with S
    exact hge S
  have hcoef : ∀ p : G.Production R, 0 ≤ Q R p ^ 2 * (G.n R : ℝ) / m R p :=
    fun p => div_nonneg (mul_nonneg (sq_nonneg _) hn.le) (hm R p).le
  have hlow : ∑ p, a p * ENNReal.ofReal (G.prodCharge γ Γ p)
      = ENNReal.ofReal (∑ p, Q R p ^ 2 * (G.n R : ℝ) / m R p * G.prodCharge γ Γ p) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hcoef p) (hGpos p).le]
    exact Finset.sum_congr rfl fun p _ => (ENNReal.ofReal_mul (hcoef p)).symm
  have hlowle : ∑ p, a p * ENNReal.ofReal (G.prodCharge γ Γ p) ≤ ∑ p, a p * T p :=
    Finset.sum_le_sum fun p _ => by gcongr; exact hTge p
  set A : ℝ := ∑ p, Q R p ^ 2 * (G.n R : ℝ) / m R p * G.prodCharge γ Γ p with hA
  have hAle : A ≤ Γ R := by
    have := hlow ▸ hlowle.trans (hRe.trans hR.le)
    exact (ENNReal.ofReal_le_ofReal_iff (hΓ.1 R)).1 this
  -- the square identity
  set sq : G.Production R → ℝ := fun p =>
    (Q R p * G.prodCharge γ Γ p * (G.n R : ℝ) / m R p - Γ R) ^ 2 *
      (m R p / ((G.n R : ℝ) * G.prodCharge γ Γ p)) with hsq
  have hsqnn : ∀ p, 0 ≤ sq p := fun p =>
    mul_nonneg (sq_nonneg _) (div_nonneg (hm R p).le (mul_nonneg hn.le (hGpos p).le))
  have hid : ∀ p, Q R p ^ 2 * (G.n R : ℝ) / m R p * G.prodCharge γ Γ p =
      sq p + 2 * Γ R * Q R p - Γ R ^ 2 * (m R p / ((G.n R : ℝ) * G.prodCharge γ Γ p)) := by
    intro p
    have := (hm R p).ne'
    have := (hGpos p).ne'
    have := hn.ne'
    simp only [hsq]
    field_simp
    ring
  have hw : ∑ p : G.Production R, m R p / ((G.n R : ℝ) * G.prodCharge γ Γ p) = 1 / Γ R := by
    have h1 := sum_mul_inv_prodCharge_fixed hΓ R
    have : ∀ p : G.Production R, m R p / ((G.n R : ℝ) * G.prodCharge γ Γ p) =
        (m R p * (G.prodCharge γ Γ p)⁻¹) / (G.n R : ℝ) := fun p => by
      have := hn.ne'
      field_simp
    rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.sum_div, h1]
    field_simp
  have hAeq : A = ∑ p, sq p + Γ R := by
    rw [hA, Finset.sum_congr rfl fun p _ => hid p, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hQ.2 R, hw]
    field_simp
    ring
  have hsq0 : ∑ p, sq p = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun p _ => hsqnn p)
  have hA' : A = Γ R := by rw [hAeq, hsq0, zero_add]
  have hPeq : ∀ p : G.Production R, Q R p = G.pricingOutput γ m Γ R p := by
    intro p
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hsqnn p).1 hsq0 p (Finset.mem_univ p)
    have hwpos : 0 < m R p / ((G.n R : ℝ) * G.prodCharge γ Γ p) :=
      div_pos (hm R p) (mul_pos hn (hGpos p))
    have h1 : (Q R p * G.prodCharge γ Γ p * (G.n R : ℝ) / m R p - Γ R) ^ 2 = 0 := by
      simp only [hsq] at h0
      exact (mul_eq_zero.1 h0).resolve_right hwpos.ne'
    have h2 := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h1)
    rw [pricingOutput_apply]
    have := (hm R p).ne'
    have := (hGpos p).ne'
    have := hn.ne'
    field_simp at h2 ⊢
    linarith
  refine ⟨hPeq, fun S ⟨q, hq⟩ => ?_⟩
  -- equality in the lower bound termwise
  have hRfin : e R ≠ ⊤ := by rw [hR]; exact ENNReal.ofReal_ne_top
  have hsumeq : ∑ p, a p * ENNReal.ofReal (G.prodCharge γ Γ p) = ∑ p, a p * T p := by
    refine le_antisymm hlowle (hRe.trans ?_)
    rw [hlow, hA', hR]
  have hpt := eq_of_sum_eq_of_le Finset.univ _ _ (fun p _ => by gcongr; exact hTge p)
    (fun p _ => ne_top_of_le_ne_top hRfin
      ((Finset.single_le_sum (f := fun p => a p * T p) (fun _ _ => zero_le)
        (Finset.mem_univ p)).trans hRe)) hsumeq
  have hapos : ∀ p, a p ≠ 0 := fun p => by
    simp only [ha, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have hQp : 0 < Q R p := by
      rw [hPeq p]
      exact UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ R p
    exact div_pos (mul_pos (pow_pos hQp 2) hn) (hm R p)
  have hTq : T q = ENNReal.ofReal (G.prodCharge γ Γ q) :=
    ((ENNReal.mul_right_inj (hapos q) ENNReal.ofReal_ne_top).1 (hpt q (Finset.mem_univ q))).symm
  rw [ofReal_prodCharge_eq hγ hΓ.1 q] at hTq
  have hS1 : ∑ S', (G.mult R q S' : ℝ≥0∞) * e S' =
      ∑ S', (G.mult R q S' : ℝ≥0∞) * ENNReal.ofReal (Γ S') :=
    (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hTq
  have hS2 := eq_of_sum_eq_of_le Finset.univ
    (fun S' => (G.mult R q S' : ℝ≥0∞) * ENNReal.ofReal (Γ S'))
    (fun S' => (G.mult R q S' : ℝ≥0∞) * e S') (fun S' _ => by gcongr; exact hge S')
    (fun S' _ => by
      refine ne_top_of_le_ne_top ?_ (Finset.single_le_sum (f := fun S' =>
        (G.mult R q S' : ℝ≥0∞) * e S') (fun _ _ => zero_le) (Finset.mem_univ S'))
      rw [hS1]
      exact ENNReal.sum_ne_top.2 fun S' _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        ENNReal.ofReal_ne_top) hS1.symm S (Finset.mem_univ S)
  have hm0 : (G.mult R q S : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq
  exact ((ENNReal.mul_right_inj hm0 (ENNReal.natCast_ne_top _)).1 hS2).symm

end Equality

section Iff

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive)

include hγ hm hG in
/-- **Thomson's equality case.** For a proper law `Q`, the energy `e_Q(s)` equals the solved charge
at `s` iff `Q` is the pricing output on every rule reachable from `s` (reflexively and transitively
along references). Here `G` is productive, `γ` a positive charge and `m` unnormalised shares. -/
theorem energy_eq_iff_eq_pricingOutput (hQ : G.IsProperLaw Q) (s : V) :
    G.energy Q γ m s = ENNReal.ofReal (G.chargedLfp γ m s) ↔
      ∀ T, Relation.ReflTransGen (Condensation.Refs G) s T → ∀ p : G.Production T,
        Q T p = G.pricingOutput γ m (G.chargedLfp γ m) T p := by
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hge : ∀ S, ENNReal.ofReal (G.chargedLfp γ m S) ≤ G.energy Q γ m S :=
    fun S => ofReal_chargedLfp_le_energy hγ hm hQ S
  constructor
  · intro hs
    have hall : ∀ T, Relation.ReflTransGen (Condensation.Refs G) s T →
        G.energy Q γ m T = ENNReal.ofReal (G.chargedLfp γ m T) := by
      intro T hT
      induction hT with
      | refl => exact hs
      | tail _ hbc ih =>
        exact (eq_pricingOutput_of_energy_eq hγ hm hΓ hQ (le_of_eq G.energyStep_energy) hge
          ih).2 _ hbc
    intro T hT
    exact (eq_pricingOutput_of_energy_eq hγ hm hΓ hQ (le_of_eq G.energyStep_energy) hge
      (hall T hT)).1
  · intro hP
    classical
    refine le_antisymm ?_ (hge s)
    set e' : V → ℝ≥0∞ := fun R =>
      if Relation.ReflTransGen (Condensation.Refs G) s R then
        ENNReal.ofReal (G.chargedLfp γ m R) else ⊤ with he'
    have hstep : G.energyStep Q γ m e' ≤ e' := by
      intro R
      by_cases hR : Relation.ReflTransGen (Condensation.Refs G) s R
      · have hR' : e' R = ENNReal.ofReal (G.chargedLfp γ m R) := by simp [he', hR]
        rw [hR']
        have hrow : ∀ p : G.Production R, Q R p = G.pricingOutput γ m (G.chargedLfp γ m) R p :=
          hP R hR
        have : G.energyStep Q γ m e' R =
            G.energyStep (G.pricingOutput γ m (G.chargedLfp γ m)) γ m
              (fun S => ENNReal.ofReal (G.chargedLfp γ m S)) R := by
          unfold energyStep
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hrow p]
          congr 2
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases h0 : G.mult R p S = 0
          · simp [h0]
          · have : e' S = ENNReal.ofReal (G.chargedLfp γ m S) := by
              simp only [he']
              rw [if_pos (hR.tail ⟨p, h0⟩)]
            rw [this]
        rw [this, energyStep_pricingOutput hγ hm hΓ R]
      · have : e' R = ⊤ := by simp [he', hR]
        rw [this]; exact le_top
    have := energy_le_of_energyStep_le hstep s
    exact this.trans (by simp only [he']; rw [if_pos Relation.ReflTransGen.refl])

end Iff

end Skeleton

end PricedGrammars
