/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.ResolveChange
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.MaskChargeLimit

/-!
# The limit operator of a mask whose restricted skeleton does not derive everywhere

Fix a skeleton `G`, a positive charge `γ`, a share vector `m` and a kept set `A`. Let `F` be the set
of rules that derive in the restricted skeleton `G.maskSub A` and `V_div` its complement. Price the
productions off the kept set at `g·γ` and keep `γ` on the kept set; as `g → ∞` the solved charges at
the rules of `V_div` diverge, and this module identifies their rate. Divided by `g`, the solved
charges converge, at every rule, to the largest fixed point of the **limit operator**: the charged
operator at the limit function `γlim` in place of the charge (zero on the kept productions, `γ` off
them), read at states that vanish on `F`. The limit is strictly positive on `V_div`, and the pricing
output along the family converges there to the pricing output of the limit, which on a productive
skeleton is a proper, strictly positive, subcritical law on the rules of `V_div` and does not depend
on the charges on the kept set.

## Main definitions

- `MaskLimitOperator.IsLimitFixedPoint`: a fixed point of the limit operator, with the equation
  written so that no division by zero is read.

## Main results

- `MaskLimitOperator.tendsto_div_and_isLargest`: along the family (`γ` on `A`, `g·γ` off `A`,
  fixed points `Γg g` for `g > 0`), `Γg g / g` converges at every rule to a state that is zero on
  `F`, positive and fixed by the limit operator with nonzero production charges on `V_div`, and
  largest among the fixed points of the limit operator; the rows at the rules of `V_div` converge to
  its pricing output.
- `MaskLimitOperator.limit_fixedPoint`: every kept production of a rule of `V_div` references a
  rule of `V_div`; the zero state is a fixed point of the limit operator; the limit operator has a
  largest fixed point, zero on `F`, strictly positive and fixed with nonzero production charges on
  `V_div`. Needs `G.Productive`.
- `MaskLimitOperator.tendsto_div`, `MaskLimitOperator.tendsto_pricingOutput`: the convergence of
  the rescaled solved charges and of the rows to any state given as the largest fixed point.
- `MaskLimitOperator.limit_pos`, `MaskLimitOperator.limit_proper`: at the rules of `V_div` the
  pricing output of the largest fixed point is strictly positive at every production, the
  productions off the kept set included, and each row sums to one. Need `G.Productive`.
- `MaskLimitOperator.limit_subcritical`: that pricing output, read on the layer skeleton over `F`,
  is subcritical. Needs `G.Productive`.
- `MaskLimitOperator.limit_indep`: two positive charges that agree off `A` give the same limits.
  Needs `G.Productive`.
- `Skeleton.isProductive_maskSub_iff`: at a kept set, a rule derives in the restricted skeleton
  exactly when it derives through the kept productions (`IsMaskProductive`).
- Steps: `MaskLimitOperator.exists_ref_not_isProductive`,
  `MaskLimitOperator.le_of_forall_eq_zero_or` (comparison below a fixed point at a larger
  positive charge), `MaskLimitOperator.exists_isLargest`, `MaskLimitOperator.pos_of_isLargest`,
  `MaskLimitOperator.limFun_nonneg`.

## Modeling decisions

- The standing hypotheses are `G.IsPositiveCharge γ`, `G.IsShareVector m` and `G.IsKeptSet A`;
  `G.Productive` is added where a fixed point at a positive charge must exist without being
  supplied, or where a priced-out production must be reached. These cover every admissible grammar
  at every positive charge. The restricted skeleton is formed on the kept set `⟨A, hA⟩`;
  `IsLimitFixedPoint` and `exists_ref_not_isProductive` need no kept set and read productivity
  through the productions of a plain family (`G.IsMaskProductive A`), which agrees with productivity
  in the restricted skeleton at a kept set (`Skeleton.isProductive_maskSub_iff`).
- The family is any `γg : ℝ → G.ProdFun` with `γg g = γ` on `A` and `γg g = g·γ` off `A`, and any
  `Γg` that is a fixed point at `γg g` for every `g > 0`; nothing is read at `g ≤ 0`.
- The limit function `γlim` is a production function given by its values (`0` on `A`, `γ` off `A`).
  Because it vanishes on the kept productions, a production charge of the limit operator can be `0`,
  where Lean's `1/0 = 0` would make the operator's value meaningless. `IsLimitFixedPoint` therefore
  says, at each rule of `V_div`, EITHER some production charge is `0` and the state is `0`, OR every
  production charge is nonzero and the charged operator fixes the state. The zero state is such a
  fixed point, so maximality (not uniqueness) singles out the limit.
- The largest fixed point is handled by its defining properties (`hWlim`, `hWlimMax`); its
  existence is `limit_fixedPoint`. The rescaled solved charges `Γg g / g` are the fixed points at
  the rescaled charge `g⁻¹ • γg g`, which decreases in `g` to `γlim`; the limit is their infimum.
- The layer law is the pricing output read at the rules off `F` on `G.layerSkeleton Fset`, with
  `Fset` the finite set of the rules of `F` given as a binder.
- No probability is edited: every law here is the pricing output of a charge, a share vector and
  a state.

## Scope

- Only the rules of `V_div` are described by the limit law: at the rules of `F` the solved charges
  stay bounded (`MaskChargeLimit.exists_bound_of_isProductive`) and their rescaled values tend to
  `0`, and the rows there are not addressed here.
- The charge family is the linear one, `g·γ` off the kept set with `γ` on it; other rates of
  divergence are not covered.
- Uniqueness of the positive fixed point of the limit operator is not stated; the limit is
  identified as the largest fixed point.
- Subcriticality is of the layer law (references into `F` deleted); a derivation entering `F`
  continues under the law of the restricted skeleton, which this module does not treat.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **A rule derives in the restricted skeleton of a kept set exactly when it derives through the
kept productions**: productivity in `G.maskSub K` is the masked productivity test of `K`. -/
theorem isProductive_maskSub_iff (K : G.KeptSet) {R : V} :
    (G.maskSub K).IsProductive R ↔ G.IsMaskProductive K R :=
  ⟨G.isMaskProductive_of_isProductive_maskSub K, G.isProductive_maskSub_of_isMaskProductive K⟩

end Skeleton

namespace MaskLimitOperator

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A fixed point of the limit operator** at a family of productions `A`, a limit function
`γlim` in place of the charge and shares `m`: a nonnegative state, zero at every rule that derives
through the productions of `A` (`G.IsMaskProductive A`), which at every other rule `R` either
vanishes together with the production charge of some production of `R`, or has every production
charge of `R` nonzero and is fixed there by the charged operator `G.chargedPhiAtShares γlim m`. At
a kept set the rules that derive through `A` are those that derive in the restricted skeleton
`G.maskSub A` (`Skeleton.isProductive_maskSub_iff`). -/
def IsLimitFixedPoint (A : ∀ R, Finset (G.Production R)) (γlim m : G.ProdFun) (y : V → ℝ) : Prop :=
  (∀ S : V, 0 ≤ y S) ∧ (∀ S : V, G.IsMaskProductive A S → y S = 0) ∧
    ∀ R : V, ¬ G.IsMaskProductive A R →
      ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
      ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧ G.chargedPhiAtShares γlim m y R = y R)

/-- **A production of `A` at a rule that does not derive through the productions of `A`
references a rule that does not derive through them either.** -/
theorem exists_ref_not_isProductive {A : ∀ R, Finset (G.Production R)} {R : V}
    (hR : ¬ G.IsMaskProductive A R) {p : G.Production R} (hp : p ∈ A R) :
    ∃ S : V, ¬ G.IsMaskProductive A S ∧ G.mult R p S ≠ 0 := by
  by_contra h
  exact hR (IsMaskProductive.step p hp fun S hS => by_contra fun hn => h ⟨S, hn, hS⟩)

/-- **Comparison below a fixed point at a larger positive charge.** A nonnegative state that at
every rule either vanishes or is fixed by the operator at a charge `γ₁` with positive production
charges lies below the fixed point at any positive charge `γ₂ ≥ γ₁`. Here `m` is a vector of
positive unnormalised shares. -/
theorem le_of_forall_eq_zero_or {γ₁ γ₂ m : G.ProdFun} {Γ y : V → ℝ}
    (hm : G.IsUnnormalizedShares m) (hγ₂ : G.IsPositiveCharge γ₂)
    (hle : ∀ (R : V) (p : G.Production R), γ₁ R p ≤ γ₂ R p)
    (hΓ : G.IsNonnegFixedPoint γ₂ m Γ) (hy : ∀ S, 0 ≤ y S)
    (h : ∀ R, y R = 0 ∨ ((∀ p : G.Production R, 0 < G.prodCharge γ₁ y p) ∧
      G.chargedPhiAtShares γ₁ m y R = y R)) : ∀ S, y S ≤ Γ S := by
  have hsub : G.IsSubsolution γ₂ m y := by
    refine ⟨hy, fun R => ?_⟩
    rcases h R with h0 | ⟨hpos, heq⟩
    · rw [h0, chargedPhiAtShares_apply]
      exact div_nonneg (Nat.cast_nonneg _) (sum_mul_inv_prodCharge_pos hm
        (fun p => ChargedSolveDynamics.prodCharge_pos hγ₂ hy p)).le
    · calc y R = G.chargedPhiAtShares γ₁ m y R := heq.symm
        _ ≤ G.chargedPhiAtShares γ₂ m y R :=
          chargedPhiAtShares_le_chargedPhiAtShares_of_prodCharge_le_at hm hpos
            (fun p => by simp only [prodCharge]; linarith [hle R p])
  exact fun S => ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ₂ hm hsub
    hΓ.isSupersolution S

/-- **The rescaled solved charges converge to the largest fixed point of the limit operator.** Along
the charge family equal to `γ` on the kept set `A` and to `g·γ` off it, with fixed points `Γg g` at
every `g > 0`, the rescaled solved charges `Γg g / g` converge at every rule to a state `Γ`; `Γ`
vanishes on the rules that derive in `G.maskSub A`, is strictly positive and fixed by the limit
operator (with nonzero production charges) at every other rule, dominates every fixed point of the
limit operator, and the pricing output along the family converges to the pricing output of `(γlim,
m, Γ)` at every production of a rule that does not derive in `G.maskSub A`. Here `γ` is a positive
charge, `m` is a share vector and the fixed points `Γg g` are nonnegative. -/
theorem tendsto_div_and_isLargest {γ m : G.ProdFun} {A : ∀ R, Finset (G.Production R)}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (hA : G.IsKeptSet A) (γg : ℝ → G.ProdFun)
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∉ A R → γg g R p = g * γ R p)
    (Γg : ℝ → V → ℝ) (hΓg : ∀ g : ℝ, 0 < g → G.IsNonnegFixedPoint (γg g) m (Γg g))
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p) :
    ∃ Γ : V → ℝ, (∀ S : V, Tendsto (fun g => Γg g S / g) atTop (𝓝 (Γ S))) ∧
      (∀ S : V, 0 ≤ Γ S) ∧ (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → Γ S = 0) ∧
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R → 0 < Γ R) ∧
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
        (∀ p : G.Production R, G.prodCharge γlim Γ p ≠ 0) ∧
        G.chargedPhiAtShares γlim m Γ R = Γ R) ∧
      (∀ y : V → ℝ, IsLimitFixedPoint A γlim m y → ∀ S : V, y S ≤ Γ S) ∧
      ∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R → ∀ p : G.Production R,
        Tendsto (fun g => G.pricingOutput (γg g) m (Γg g) R p) atTop
          (𝓝 (G.pricingOutput γlim m Γ R p)) := by
  classical
  have hiff : ∀ S, (G.maskSub ⟨A, hA⟩).IsProductive S ↔ G.IsMaskProductive A S := fun S =>
    G.isProductive_maskSub_iff ⟨A, hA⟩
  set γr : ℝ → G.ProdFun := fun g => g⁻¹ • γg g with hγr
  set U : ℝ → V → ℝ := fun g => g⁻¹ • Γg g with hU
  have hγr_keep : ∀ g R (p : G.Production R), p ∈ A R → γr g R p = g⁻¹ * γ R p :=
    fun g R p hp => by simp only [hγr, Pi.smul_apply, smul_eq_mul, hγgkeep g R p hp]
  have hγr_off : ∀ g, g ≠ 0 → ∀ R (p : G.Production R), p ∉ A R → γr g R p = γ R p :=
    fun g hg R p hp => by
      simp only [hγr, Pi.smul_apply, smul_eq_mul, hγgoff g R p hp]
      field_simp
  have hγr_pos : ∀ g, 0 < g → G.IsPositiveCharge (γr g) := fun g hg R p => by
    by_cases hp : p ∈ A R
    · rw [hγr_keep g R p hp]; exact mul_pos (inv_pos.2 hg) (hγ R p)
    · rw [hγr_off g hg.ne' R p hp]; exact hγ R p
  have hUfp : ∀ g, 0 < g → G.IsNonnegFixedPoint (γr g) m (U g) := fun g hg =>
    (ChargeRescale.isNonnegFixedPoint_smul_iff G (γg g) m (Γg g)
      (inv_pos.2 hg)).1 (hΓg g hg)
  have hU_apply : ∀ g S, U g S = Γg g S / g := fun g S => by
    simp only [hU, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  have hlim_le : ∀ g, 0 < g → ∀ R (p : G.Production R), γlim R p ≤ γr g R p := fun g hg R p => by
    by_cases hp : p ∈ A R
    · rw [hlimKeep R p hp, hγr_keep g R p hp]; exact (mul_pos (inv_pos.2 hg) (hγ R p)).le
    · rw [hlimOff R p hp, hγr_off g hg.ne' R p hp]
  have hlim_nn : ∀ R (p : G.Production R), 0 ≤ γlim R p := fun R p => by
    by_cases hp : p ∈ A R
    · rw [hlimKeep R p hp]
    · rw [hlimOff R p hp]; exact (hγ R p).le
  have hanti : ∀ g g', 0 < g → g ≤ g' → ∀ S, U g' S ≤ U g S := by
    intro g g' hg hgg'
    have hg' : 0 < g' := hg.trans_le hgg'
    refine le_of_forall_eq_zero_or hm.1 (hγr_pos g hg) (fun R p => ?_) (hUfp g hg)
      (hUfp g' hg').1 (fun R => Or.inr ⟨fun p => ChargedSolveDynamics.prodCharge_pos
        (hγr_pos g' hg') (hUfp g' hg').1 p, (hUfp g' hg').2 R⟩)
    by_cases hp : p ∈ A R
    · rw [hγr_keep g' R p hp, hγr_keep g R p hp]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hg hgg') (hγ R p).le
    · rw [hγr_off g' hg'.ne' R p hp, hγr_off g hg.ne' R p hp]
  have hmax1 : ∀ g : ℝ, 0 < max g 1 := fun g => lt_of_lt_of_le one_pos (le_max_right g 1)
  set f : V → ℝ → ℝ := fun S g => U (max g 1) S with hf
  have hf_anti : ∀ S, Antitone (f S) := fun S g g' hgg' =>
    hanti _ _ (hmax1 g) (max_le_max hgg' le_rfl) S
  have hf_nn : ∀ S g, 0 ≤ f S g := fun S g => (hUfp _ (hmax1 g)).1 S
  have hf_bdd : ∀ S, BddBelow (Set.range (f S)) :=
    fun S => ⟨0, by rintro _ ⟨g, rfl⟩; exact hf_nn S g⟩
  set Γ : V → ℝ := fun S => ⨅ g, f S g with hΓdef
  have htU : ∀ S, Tendsto (fun g => U g S) atTop (𝓝 (Γ S)) := fun S =>
    (tendsto_atTop_ciInf (hf_anti S) (hf_bdd S)).congr'
      ((eventually_ge_atTop 1).mono fun g hg => by simp only [hf, max_eq_left hg])
  have htΓ : ∀ S, Tendsto (fun g => Γg g S / g) atTop (𝓝 (Γ S)) := fun S => by
    simpa only [hU_apply] using htU S
  have hΓnn : ∀ S, 0 ≤ Γ S := fun S => le_ciInf fun g => hf_nn S g
  have hγgpos : ∀ g, 0 < g → G.IsPositiveCharge (γg g) := fun g hg R p => by
    by_cases hp : p ∈ A R
    · rw [hγgkeep g R p hp]; exact hγ R p
    · rw [hγgoff g R p hp]; exact mul_pos hg (hγ R p)
  have hΓF : ∀ S, (G.maskSub ⟨A, hA⟩).IsProductive S → Γ S = 0 := by
    intro S hS
    obtain ⟨C, hC⟩ := MaskChargeLimit.exists_bound_of_isProductive (γ := γ) (A := ⟨A, hA⟩)
      (γg := fun g => γg (max g 1)) (Γg := fun g => Γg (max g 1)) hm.1
      (fun g => hγgpos _ (hmax1 g)) (fun g R p hp => hγgkeep _ R p hp)
      (fun g => hΓg _ (hmax1 g)) hS
    have hup : Tendsto (fun g : ℝ => C / g) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h0 : Tendsto (fun g => Γg g S / g) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with g hg
        rw [← hU_apply]; exact (hUfp g hg).1 S
      · filter_upwards [eventually_ge_atTop 1] with g hg
        have hb := hC g
        simp only [max_eq_left hg] at hb
        exact div_le_div_of_nonneg_right hb (zero_le_one.trans hg)
    exact tendsto_nhds_unique (htΓ S) h0
  have hΓpos : ∀ S, ¬ G.IsMaskProductive A S → 0 < Γ S := by
    intro S hS
    obtain ⟨p, -⟩ := hA S
    have : Nonempty ((R : V) × G.Production R) := ⟨⟨S, p⟩⟩
    have hc : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
    refine lt_of_lt_of_le hc (le_ciInf fun g => ?_)
    exact MaskChargeLimit.charge_floor_le (γg := fun _ => γr (max g 1))
      (Γg := fun _ => U (max g 1)) hm (fun _ => hγr_pos _ (hmax1 g))
      (fun _ => hUfp _ (hmax1 g)) 0 (G.leastCharge γ)
      (fun R p hp => (hγr_off _ (hmax1 g).ne' R p hp).symm ▸ leastCharge_le γ R p) hS
  have hcm_pos : ∀ R, ¬ G.IsMaskProductive A R → ∀ p : G.Production R,
      0 < G.prodCharge γlim Γ p := by
    intro R hR p
    have hsum_nn : 0 ≤ ∑ S, (G.mult R p S : ℝ) * Γ S :=
      Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hΓnn S)
    by_cases hp : p ∈ A R
    · obtain ⟨S, hS, hmS⟩ := exists_ref_not_isProductive hR hp
      have hpos : 0 < (G.mult R p S : ℝ) * Γ S :=
        mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hmS)) (hΓpos S hS)
      have hle : (G.mult R p S : ℝ) * Γ S ≤ ∑ S', (G.mult R p S' : ℝ) * Γ S' :=
        Finset.single_le_sum (f := fun S' => (G.mult R p S' : ℝ) * Γ S')
          (fun S' _ => mul_nonneg (Nat.cast_nonneg _) (hΓnn S')) (Finset.mem_univ S)
      simp only [prodCharge, hlimKeep R p hp, zero_add]
      linarith
    · simp only [prodCharge, hlimOff R p hp]
      linarith [hγ R p]
  have hγr_tend : ∀ R (p : G.Production R), Tendsto (fun g => γr g R p) atTop (𝓝 (γlim R p)) := by
    intro R p
    by_cases hp : p ∈ A R
    · simp only [hγr_keep _ R p hp, hlimKeep R p hp]
      simpa using tendsto_inv_atTop_zero.mul_const (γ R p)
    · rw [hlimOff R p hp]
      exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun g hg =>
        (hγr_off g hg.ne' R p hp).symm)
  have hcm_tend : ∀ R (p : G.Production R), Tendsto (fun g => G.prodCharge (γr g) (U g) p) atTop
      (𝓝 (G.prodCharge γlim Γ p)) := fun R p =>
    (hγr_tend R p).add (tendsto_finsetSum _ fun S _ => (htU S).const_mul _)
  have hfix : ∀ R, ¬ G.IsMaskProductive A R →
      G.chargedPhiAtShares γlim m Γ R = Γ R := by
    intro R hR
    have hPhi : Tendsto (fun g => G.chargedPhiAtShares (γr g) m (U g) R) atTop
        (𝓝 (G.chargedPhiAtShares γlim m Γ R)) := by
      simp only [chargedPhiAtShares_apply]
      exact tendsto_const_nhds.div (tendsto_finsetSum _ fun p _ =>
        ((hcm_tend R p).inv₀ (hcm_pos R hR p).ne').const_mul _)
        (sum_mul_inv_prodCharge_pos hm.1 (hcm_pos R hR)).ne'
    have hU' : Tendsto (fun g => U g R) atTop (𝓝 (G.chargedPhiAtShares γlim m Γ R)) :=
      hPhi.congr' ((eventually_gt_atTop 0).mono fun g hg => (hUfp g hg).2 R)
    exact tendsto_nhds_unique hU' (htU R)
  refine ⟨Γ, htΓ, hΓnn, hΓF, fun S hS => hΓpos S (mt (hiff S).2 hS),
    fun R hR => ⟨fun p => (hcm_pos R (mt (hiff R).2 hR) p).ne', hfix R (mt (hiff R).2 hR)⟩,
    fun y hy S => ?_, fun R hR p => ?_⟩
  · refine le_ciInf fun g => ?_
    refine le_of_forall_eq_zero_or hm.1 (hγr_pos _ (hmax1 g)) (hlim_le _ (hmax1 g))
      (hUfp _ (hmax1 g)) hy.1 (fun R => ?_) S
    by_cases hR : G.IsMaskProductive A R
    · exact Or.inl (hy.2.1 R hR)
    · rcases hy.2.2 R hR with ⟨-, h0⟩ | ⟨hne, heq⟩
      · exact Or.inl h0
      · refine Or.inr ⟨fun p => lt_of_le_of_ne ?_ (hne p).symm, heq⟩
        exact add_nonneg (hlim_nn R p)
          (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy.1 S))
  · have hrow : Tendsto (fun g => G.pricingOutput (γr g) m (U g) R p) atTop
        (𝓝 (G.pricingOutput γlim m Γ R p)) := by
      simp only [pricingOutput_apply]
      exact ((htU R).const_mul _).div ((hcm_tend R p).const_mul _)
        (mul_ne_zero (Nat.cast_ne_zero.2 (G.n_ne_zero R)) (hcm_pos R (mt (hiff R).2 hR) p).ne')
    refine hrow.congr' ((eventually_gt_atTop 0).mono fun g hg => ?_)
    exact congrFun (congrFun (ChargeRescale.pricingOutput_smul_smul G (γg g) m (Γg g)
      (inv_ne_zero hg.ne')) R) p

/-- The limit function in place of the charge is nonnegative: zero on the kept set and a positive
charge off it. -/
theorem limFun_nonneg {γ γlim : G.ProdFun} {A : ∀ R, Finset (G.Production R)}
    (hγ : G.IsPositiveCharge γ) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p) (R : V) (p : G.Production
        R) :
    0 ≤ γlim R p := by
  by_cases hp : p ∈ A R
  · rw [hlimKeep R p hp]
  · rw [hlimOff R p hp]; exact (hγ R p).le

/-- **The limit operator has a largest fixed point**, strictly positive and fixed with nonzero
production charges at every rule that does not derive in the restricted skeleton, and zero on the
rules that do; it is the limit of the rescaled solved charges of `tendsto_div_and_isLargest`. Here
`G` is productive, `γ` a positive charge and `m` a share vector, and `A` is a kept set. -/
theorem exists_isLargest {γ m : G.ProdFun} {A : ∀ R, Finset (G.Production R)}
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (hA : G.IsKeptSet A) (γlim : G.ProdFun)
    (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p) :
    ∃ Γ : V → ℝ, (∀ S : V, 0 ≤ Γ S) ∧
      (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → Γ S = 0) ∧
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R → 0 < Γ R) ∧
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
        (∀ p : G.Production R, G.prodCharge γlim Γ p ≠ 0) ∧
        G.chargedPhiAtShares γlim m Γ R = Γ R) ∧
      ∀ y : V → ℝ, IsLimitFixedPoint A γlim m y → ∀ S : V, y S ≤ Γ S := by
  classical
  set γg : ℝ → G.ProdFun := fun g R p => if p ∈ A R then γ R p else g * γ R p with hγg
  have hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p :=
    fun g R p hp => by simp only [hγg, if_pos hp]
  have hγgoff : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∉ A R → γg g R p = g * γ R p :=
    fun g R p hp => by simp only [hγg, if_neg hp]
  have hγgpos : ∀ g, 0 < g → G.IsPositiveCharge (γg g) := fun g hg R p => by
    by_cases hp : p ∈ A R
    · rw [hγgkeep g R p hp]; exact hγ R p
    · rw [hγgoff g R p hp]; exact mul_pos hg (hγ R p)
  have hex : ∀ g, 0 < g → ∃ Γ, G.IsNonnegFixedPoint (γg g) m Γ := fun g hg =>
    ChargedSolveDynamics.exists_isNonnegFixedPoint (hγgpos g hg) hm.1 hG
  set Γg : ℝ → V → ℝ := fun g => if h : 0 < g then (hex g h).choose else 0 with hΓgdef
  have hΓg : ∀ g, 0 < g → G.IsNonnegFixedPoint (γg g) m (Γg g) := fun g hg => by
    simp only [hΓgdef, dif_pos hg]
    exact (hex g hg).choose_spec
  obtain ⟨Γ, -, h1, h2, h3, h4, h5, -⟩ := tendsto_div_and_isLargest hγ hm hA γg hγgkeep hγgoff
    Γg hΓg γlim hlimKeep hlimOff
  exact ⟨Γ, h1, h2, h3, h4, h5⟩

/-- **The limit fixed point.** Every kept production of a rule that does not derive in the
restricted skeleton references such a rule; the zero state is a fixed point of the limit operator
there; and the limit operator has a largest fixed point, zero on the rules that derive in the
restricted skeleton, strictly positive and fixed with nonzero production charges at every other
rule. Here `G` is productive, `γ` is a positive charge, `m` is a share vector, `A` keeps a
production at every rule and the limit function in place of the charge is zero on `A` and `γ` off
it.

Kept, though the proof does not read it: that the rule does not derive in the restricted skeleton,
in the clause that the zero state is a fixed point. The limit operator acts on those rules, and a
fixed point is asked to solve the equation there. -/
theorem limit_fixedPoint (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : (R : V) → Finset (G.Production R)) (hA : G.IsKeptSet A)
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p) :
    (∀ (R : V), ¬ (G.maskSub ⟨A, hA⟩).IsProductive R → ∀ p ∈ A R,
      ∃ S : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive S ∧ G.mult R p S ≠ 0) ∧
    (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
      ((∃ p : G.Production R, G.prodCharge γlim (0 : V → ℝ) p = 0) ∧ (0 : V → ℝ) R = 0) ∨
      ((∀ p : G.Production R, G.prodCharge γlim (0 : V → ℝ) p ≠ 0) ∧
        G.chargedPhiAtShares γlim m (0 : V → ℝ) R = (0 : V → ℝ) R)) ∧
    ∃ Γlim : V → ℝ,
      (∀ S : V, 0 ≤ Γlim S) ∧
      (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → Γlim S = 0) ∧
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R → 0 < Γlim R) ∧
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
        (∀ p : G.Production R, G.prodCharge γlim Γlim p ≠ 0) ∧
        G.chargedPhiAtShares γlim m Γlim R = Γlim R) ∧
      ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
        (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → y S = 0) →
        (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
          ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
          ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
            G.chargedPhiAtShares γlim m y R = y R)) →
        ∀ S : V, y S ≤ Γlim S := by
  have hiff : ∀ S, (G.maskSub ⟨A, hA⟩).IsProductive S ↔ G.IsMaskProductive A S := fun S =>
    G.isProductive_maskSub_iff ⟨A, hA⟩
  obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := exists_isLargest hG hγ hm hA γlim hlimKeep hlimOff
  refine ⟨fun R hR p hp => ?_, fun R _ => ?_, Γ, h1, h2, h3, h4,
    fun y hy1 hy2 hy3 => h5 y ⟨hy1, fun S hS => hy2 S ((hiff S).2 hS),
      fun R hR => hy3 R (mt (hiff R).1 hR)⟩⟩
  · obtain ⟨S, hS, hmS⟩ := exists_ref_not_isProductive (mt (hiff R).2 hR) hp
    exact ⟨S, mt (hiff S).1 hS, hmS⟩
  · obtain ⟨p, hp⟩ := hA R
    refine Or.inl ⟨⟨p, ?_⟩, rfl⟩
    simp [prodCharge, hlimKeep R p hp]

/-- **Convergence of the rescaled solved charges**: along the family `γ` on the kept set and `g·γ`
off it, `Γg g / g` converges at every rule to the largest fixed point `xlim` of the limit operator
(to `0` at the rules that derive in the restricted skeleton). Here `γ` is a positive charge, `m` is
a share vector and `Γg g` is a nonnegative fixed point at every `g > 0`. -/
theorem tendsto_div (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : (R : V) → Finset (G.Production R)) (hA : G.IsKeptSet A)
    (γg : ℝ → G.ProdFun)
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∉ A R → γg g R p = g * γ R p)
    (Γg : ℝ → V → ℝ) (hΓg : ∀ g : ℝ, 0 < g → G.IsNonnegFixedPoint (γg g) m (Γg g))
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (xlim : V → ℝ) (hxlim : IsLimitFixedPoint A γlim m xlim)
    (hxlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ xlim S) :
    ∀ S : V, Tendsto (fun g => Γg g S / g) atTop (𝓝 (xlim S)) := by
  obtain ⟨Γ, htΓ, hΓnn, hΓF, -, hfp, hmax, -⟩ := tendsto_div_and_isLargest hγ hm hA γg
    hγgkeep hγgoff Γg hΓg γlim hlimKeep hlimOff
  have heq : xlim = Γ := funext fun S => le_antisymm (hmax xlim hxlim S)
    (hxlimMax Γ hΓnn hΓF (fun R hR => Or.inr (hfp R hR)) S)
  subst heq
  exact htΓ

/-- **Convergence of the rows**: along the same family, the pricing output at every production of a
rule that does not derive in the restricted skeleton converges to the pricing output of the largest
fixed point `xlim` of the limit operator at the limit function in place of the charge. Here `γ` is a
positive charge, `m` is a share vector, `A` is a kept set and, at every `g > 0`, `Γg g` is a
nonnegative fixed point at the charge of the family. -/
theorem tendsto_pricingOutput (G : Skeleton V)
    (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : (R : V) → Finset (G.Production R)) (hA : G.IsKeptSet A)
    (γg : ℝ → G.ProdFun)
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∉ A R → γg g R p = g * γ R p)
    (Γg : ℝ → V → ℝ) (hΓg : ∀ g : ℝ, 0 < g → G.IsNonnegFixedPoint (γg g) m (Γg g))
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (xlim : V → ℝ) (hxlim : IsLimitFixedPoint A γlim m xlim)
    (hxlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ xlim S) :
    ∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R → ∀ p : G.Production R,
      Tendsto (fun g => G.pricingOutput (γg g) m (Γg g) R p) atTop
        (𝓝 (G.pricingOutput γlim m xlim R p)) := by
  obtain ⟨Γ, -, hΓnn, hΓF, -, hfp, hmax, hrow⟩ := tendsto_div_and_isLargest hγ hm hA γg
    hγgkeep hγgoff Γg hΓg γlim hlimKeep hlimOff
  have heq : xlim = Γ := funext fun S => le_antisymm (hmax xlim hxlim S)
    (hxlimMax Γ hΓnn hΓF (fun R hR => Or.inr (hfp R hR)) S)
  subst heq
  exact hrow

/-- **The largest fixed point of the limit operator is strictly positive, with positive production
charges, and fixed by the limit operator at every rule that does not derive in the restricted
skeleton.** Here `G` is productive, `γ` is a positive charge, `m` is a share vector and `A` is a
kept set. -/
theorem pos_of_isLargest (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : (R : V) → Finset (G.Production R)) (hA : G.IsKeptSet A)
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (Γlim : V → ℝ) (hΓlim : IsLimitFixedPoint A γlim m Γlim)
    (hΓlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ Γlim S) :
    ∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
      0 < Γlim R ∧ (∀ p : G.Production R, 0 < G.prodCharge γlim Γlim p) ∧
        G.chargedPhiAtShares γlim m Γlim R = Γlim R := by
  obtain ⟨Γ, h1, h2, h3, h4, -⟩ := exists_isLargest hG hγ hm hA γlim hlimKeep hlimOff
  intro R hR
  have hpos : 0 < Γlim R :=
    (h3 R hR).trans_le (hΓlimMax Γ h1 h2 (fun R hR => Or.inr (h4 R hR)) R)
  rcases hΓlim.2.2 R (mt (G.isProductive_maskSub_iff ⟨A, hA⟩).2 hR) with ⟨-, h0⟩ | ⟨hne, hfix⟩
  · exact absurd h0 hpos.ne'
  · refine ⟨hpos, fun p => lt_of_le_of_ne ?_ (hne p).symm, hfix⟩
    exact add_nonneg (limFun_nonneg hγ hlimKeep hlimOff R p)
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hΓlim.1 S))

/-- **The limit law is strictly positive**: at every rule that does not derive in the restricted
skeleton the pricing output of the largest fixed point of the limit operator is strictly positive at
every production, the productions off the kept set included. Here `G` is productive, `γ` a positive
charge and `m` a share vector. -/
theorem limit_pos (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : (R : V) → Finset (G.Production R)) (hA : G.IsKeptSet A)
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (xlim : V → ℝ) (hxlim : IsLimitFixedPoint A γlim m xlim)
    (hxlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ xlim S) :
    ∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R → ∀ p : G.Production R,
      0 < G.pricingOutput γlim m xlim R p := by
  intro R hR p
  obtain ⟨hpos, hcm, -⟩ :=
    pos_of_isLargest G hG γ m hγ hm A hA γlim hlimKeep hlimOff xlim hxlim hxlimMax R hR
  rw [pricingOutput_apply]
  exact div_pos (mul_pos (hm.1 R p) hpos)
    (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))) (hcm p))

/-- **The limit law is proper**: at every rule that does not derive in the restricted skeleton the
pricing output of the largest fixed point of the limit operator is nonnegative and its row sums to
one. Here `G` is productive, `γ` a positive charge and `m` a share vector, and `A` is a kept set. -/
theorem limit_proper (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : (R : V) → Finset (G.Production R)) (hA : G.IsKeptSet A)
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (xlim : V → ℝ) (hxlim : IsLimitFixedPoint A γlim m xlim)
    (hxlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ xlim S) :
    ∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
      (∀ p : G.Production R, 0 ≤ G.pricingOutput γlim m xlim R p) ∧
      ∑ p : G.Production R, G.pricingOutput γlim m xlim R p = 1 := by
  intro R hR
  obtain ⟨-, hcm, hfix⟩ :=
    pos_of_isLargest G hG γ m hγ hm A hA γlim hlimKeep hlimOff xlim hxlim hxlimMax R hR
  refine ⟨fun p => (limit_pos G hG γ m hγ hm A hA γlim hlimKeep hlimOff xlim hxlim
    hxlimMax R hR p).le, ?_⟩
  rw [Finset.sum_congr rfl fun p _ => pricingOutput_eq_div_sum hfix p,
    ← Finset.sum_div]
  exact div_self (sum_mul_inv_prodCharge_pos hm.1 hcm).ne'

/-- **The limit law is subcritical** on the layer skeleton over the rules that derive in the
restricted skeleton: the pricing output of the largest fixed point of the limit operator, read at
the rules that do not derive there with their references into the deriving rules deleted, has mean
matrix of spectral radius below one. The route is a positive subinvariant vector (the fixed point
itself), strict at every rule with a production off the kept set, and reached from every rule of the
layer by productivity. Here `G` is productive, `γ` a positive charge and `m` a share vector. -/
theorem limit_subcritical [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (A : (R : V) → Finset (G.Production R)) (hA : G.IsKeptSet A)
    (Fset : Finset V) (hF : ∀ S : V, S ∈ Fset ↔ (G.maskSub ⟨A, hA⟩).IsProductive S)
    (γlim : G.ProdFun) (hlimKeep : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0)
    (hlimOff : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p)
    (xlim : V → ℝ) (hxlim : IsLimitFixedPoint A γlim m xlim)
    (hxlimMax : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ xlim S) :
    (G.layerSkeleton Fset).IsSubcriticalLaw
      (fun (R : {R : V // R ∉ Fset}) (p : (G.layerSkeleton Fset).Production R) =>
        G.pricingOutput γlim m xlim R.1 p) := by
  have hiff : ∀ S, (G.maskSub ⟨A, hA⟩).IsProductive S ↔ G.IsMaskProductive A S := fun S =>
    G.isProductive_maskSub_iff ⟨A, hA⟩
  have hP := pos_of_isLargest G hG γ m hγ hm A hA γlim hlimKeep hlimOff xlim hxlim hxlimMax
  have hQpos := limit_pos G hG γ m hγ hm A hA γlim hlimKeep hlimOff xlim hxlim hxlimMax
  rcases isEmpty_or_nonempty {R : V // R ∉ Fset} with hE | hne
  · exact isSubcriticalLaw_of_isEmpty _ _
  have hD : ∀ R : {R : V // R ∉ Fset}, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R.1 :=
    fun R h => R.2 ((hF R.1).2 h)
  have hW0 : ∀ S, S ∈ Fset → xlim S = 0 := fun S hS => hxlim.2.1 S ((hiff S).1 ((hF S).1 hS))
  set M : Matrix {R : V // R ∉ Fset} {R : V // R ∉ Fset} ℝ := (G.layerSkeleton Fset).meanMatrix
    (fun (R : {R : V // R ∉ Fset}) (p : (G.layerSkeleton Fset).Production R) =>
      G.pricingOutput γlim m xlim R.1 p) with hM
  have hMapp : ∀ i j, M i j
      = ∑ p : G.Production i.1, G.pricingOutput γlim m xlim i.1 p * (G.mult i.1 p j.1 : ℝ) :=
    fun i j => rfl
  have hMnn : ∀ i j, 0 ≤ M i j := fun i j => by
    rw [hMapp]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hQpos _ (hD i) p).le (Nat.cast_nonneg _)
  set v : {R : V // R ∉ Fset} → ℝ := fun j => xlim j.1 with hv
  have hMv : ∀ i, M.mulVec v i
      = xlim i.1 - ∑ p : G.Production i.1, G.pricingOutput γlim m xlim i.1 p * γlim i.1 p := by
    intro i
    obtain ⟨-, hcm, -⟩ := hP i.1 (hD i)
    have hsub : ∀ p : G.Production i.1, ∑ j : {R : V // R ∉ Fset}, (G.mult i.1 p j.1 : ℝ) * xlim j.1
        = ∑ S : V, (G.mult i.1 p S : ℝ) * xlim S := by
      intro p
      rw [← Finset.sum_filter_of_ne (p := fun S => S ∉ Fset)
        (fun S _ hS hmem => hS (by rw [hW0 S hmem, mul_zero]))]
      exact (Finset.sum_subtype (Finset.univ.filter fun S => S ∉ Fset) (p := fun S => S ∉ Fset)
        (fun S => by simp) (fun S => (G.mult i.1 p S : ℝ) * xlim S)).symm
    have hident : ∑ p : G.Production i.1, G.pricingOutput γlim m xlim i.1 p * G.prodCharge γlim xlim
        p
        = xlim i.1 := by
      have h := sum_chargedPAtShares_mul_prodCharge (γ := γlim) (m := m) (x := xlim) (R := i.1)
        (fun p => (hcm p).ne')
      rw [hm.2 i.1, div_self (Nat.cast_ne_zero.2 (G.n_ne_zero i.1)), one_mul] at h
      exact h
    calc M.mulVec v i = ∑ j, M i j * v j := rfl
      _ = ∑ p : G.Production i.1, G.pricingOutput γlim m xlim i.1 p *
            ∑ j : {R : V // R ∉ Fset}, (G.mult i.1 p j.1 : ℝ) * xlim j.1 := by
          simp only [hMapp, hv, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ p : G.Production i.1, G.pricingOutput γlim m xlim i.1 p *
            (G.prodCharge γlim xlim p - γlim i.1 p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hsub p]
          simp only [prodCharge]
          ring
      _ = _ := by
          simp only [mul_sub, Finset.sum_sub_distrib, hident]
  have hnn : ∀ i : {R : V // R ∉ Fset},
      0 ≤ ∑ p : G.Production i.1, G.pricingOutput γlim m xlim i.1 p * γlim i.1 p :=
    fun i => Finset.sum_nonneg fun p _ =>
      mul_nonneg (hQpos _ (hD i) p).le (limFun_nonneg hγ hlimKeep hlimOff _ p)
  have hstrict : ∀ j : {R : V // R ∉ Fset}, (∃ p : G.Production j.1, p ∉ A j.1) →
      M.mulVec v j < v j := by
    rintro j ⟨p, hp⟩
    rw [hMv]
    have hterm : 0 < G.pricingOutput γlim m xlim j.1 p * γlim j.1 p := by
      rw [hlimOff _ p hp]
      exact mul_pos (hQpos _ (hD j) p) (hγ _ p)
    have hle := Finset.single_le_sum
      (f := fun q => G.pricingOutput γlim m xlim j.1 q * γlim j.1 q)
      (fun q _ => mul_nonneg (hQpos _ (hD j) q).le (limFun_nonneg hγ hlimKeep hlimOff _ q))
      (Finset.mem_univ p)
    change _ < xlim j.1
    linarith
  have hclaim : ∀ i : {R : V // R ∉ Fset},
      ∃ j, Matrix.ReachesPos M i j ∧ ∃ p : G.Production j.1, p ∉ A j.1 := by
    intro i
    by_contra hcon
    have key : ∀ T, G.IsProductive T → ∀ hT : T ∉ Fset,
        Matrix.ReachesPos M i ⟨T, hT⟩ → False := by
      intro T hTp
      induction hTp with
      | @step T p _ ih =>
        intro hT hreach
        have hpA : p ∈ A T := by
          by_contra hpA
          exact hcon ⟨⟨T, hT⟩, hreach, p, hpA⟩
        obtain ⟨S, hS, hmS⟩ :=
          exists_ref_not_isProductive (fun h => hT ((hF T).2 ((hiff T).2 h))) hpA
        have hSF : S ∉ Fset := fun h => hS ((hiff S).1 ((hF S).1 h))
        refine ih S hmS hSF (hreach.step ?_)
        rw [hMapp]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum
          (f := fun q => G.pricingOutput γlim m xlim T q * (G.mult T q S : ℝ))
          (fun q _ => mul_nonneg (hQpos T (hD ⟨T, hT⟩) q).le (Nat.cast_nonneg _))
          (Finset.mem_univ p))
        exact mul_pos (hQpos T (hD ⟨T, hT⟩) p) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hmS))
    exact key i.1 (hG i.1) i.2 Matrix.ReachesPos.refl
  unfold IsSubcriticalLaw
  refine Matrix.spectralRadius_lt_one_of_mulVec_le_of_reach (v := v) hMnn
    (fun i => (hP i.1 (hD i)).1) (fun i => ?_) (fun i => ?_)
  · rw [hMv]
    change _ ≤ xlim i.1
    linarith [hnn i]
  · obtain ⟨j, hreach, hj⟩ := hclaim i
    obtain ⟨k, hk⟩ := Matrix.exists_pow_pos_of_reachesPos hMnn hreach
    exact ⟨j, k, hk, hstrict j hj⟩

/-- **The limits do not depend on the charges on the kept set**: two positive charges that agree off
the kept set give, along their families `γ` on the kept set and `g·γ` off it, one common limit of
the rescaled solved charges and one common limit of the rows at every rule that does not derive in
the restricted skeleton. Here `G` is productive and `m` a share vector. -/
theorem limit_indep (G : Skeleton V)
    (hG : G.Productive) (γ γ' m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m)
    (A : (R : V) → Finset (G.Production R)) (hA : G.IsKeptSet A)
    (hagree : ∀ (R : V) (p : G.Production R), p ∉ A R → γ R p = γ' R p)
    (γg Γ' : ℝ → G.ProdFun)
    (hγgkeep : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → γg g R p = γ R p)
    (hγgoff : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∉ A R → γg g R p = g * γ R p)
    (hγgkeep' : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∈ A R → Γ' g R p = γ' R p)
    (hγgoff' : ∀ (g : ℝ) (R : V) (p : G.Production R), p ∉ A R → Γ' g R p = g * γ' R p)
    (Γg Γg' : ℝ → V → ℝ)
    (hΓg : ∀ g : ℝ, 0 < g → G.IsNonnegFixedPoint (γg g) m (Γg g))
    (hΓg' : ∀ g : ℝ, 0 < g → G.IsNonnegFixedPoint (Γ' g) m (Γg' g)) :
    ∃ (w : V → ℝ) (Q : G.ProdFun), ∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
      Tendsto (fun g => Γg g R / g) atTop (𝓝 (w R)) ∧
      Tendsto (fun g => Γg' g R / g) atTop (𝓝 (w R)) ∧
      ∀ p : G.Production R,
        Tendsto (fun g => G.pricingOutput (γg g) m (Γg g) R p) atTop (𝓝 (Q R p)) ∧
        Tendsto (fun g => G.pricingOutput (Γ' g) m (Γg' g) R p) atTop (𝓝 (Q R p)) := by
  classical
  set γlim : G.ProdFun := fun R p => if p ∈ A R then 0 else γ R p with hγlim
  have hk : ∀ (R : V) (p : G.Production R), p ∈ A R → γlim R p = 0 :=
    fun R p hp => by simp only [hγlim, if_pos hp]
  have ho : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ R p :=
    fun R p hp => by simp only [hγlim, if_neg hp]
  have ho' : ∀ (R : V) (p : G.Production R), p ∉ A R → γlim R p = γ' R p :=
    fun R p hp => (ho R p hp).trans (hagree R p hp)
  have hiff : ∀ S, (G.maskSub ⟨A, hA⟩).IsProductive S ↔ G.IsMaskProductive A S := fun S =>
    G.isProductive_maskSub_iff ⟨A, hA⟩
  obtain ⟨Γ, h1, h2, -, h4, h5⟩ := exists_isLargest hG hγ hm hA γlim hk ho
  have hΓl : IsLimitFixedPoint A γlim m Γ := ⟨h1, fun S hS => h2 S ((hiff S).2 hS),
    fun R hR => Or.inr (h4 R (mt (hiff R).1 hR))⟩
  have hΓm : ∀ y : V → ℝ, (∀ S : V, 0 ≤ y S) →
      (∀ S : V, (G.maskSub ⟨A, hA⟩).IsProductive S → y S = 0) →
      (∀ R : V, ¬ (G.maskSub ⟨A, hA⟩).IsProductive R →
        ((∃ p : G.Production R, G.prodCharge γlim y p = 0) ∧ y R = 0) ∨
        ((∀ p : G.Production R, G.prodCharge γlim y p ≠ 0) ∧
          G.chargedPhiAtShares γlim m y R = y R)) →
      ∀ S : V, y S ≤ Γ S := fun y a b c =>
    h5 y ⟨a, fun S hS => b S ((hiff S).2 hS), fun R hR => c R (mt (hiff R).1 hR)⟩
  refine ⟨Γ, G.pricingOutput γlim m Γ, fun R hR => ⟨?_, ?_, fun p => ⟨?_, ?_⟩⟩⟩
  · exact tendsto_div G γ m hγ hm A hA γg hγgkeep hγgoff Γg hΓg γlim hk ho Γ hΓl hΓm R
  · exact tendsto_div G γ' m hγ' hm A hA Γ' hγgkeep' hγgoff' Γg' hΓg' γlim hk ho' Γ hΓl hΓm R
  · exact tendsto_pricingOutput G γ m hγ hm A hA γg hγgkeep hγgoff Γg hΓg γlim hk ho Γ hΓl hΓm
      R hR p
  · exact tendsto_pricingOutput G γ' m hγ' hm A hA Γ' hγgkeep' hγgoff' Γg' hΓg' γlim hk ho'
      Γ hΓl hΓm R hR p

end MaskLimitOperator

end PricedGrammars
