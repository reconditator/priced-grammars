/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.Order.EngelCauchySchwarz
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.ThomsonEquality

/-!
# Concavity of the reciprocal solved charge in the reciprocal charges on a productive skeleton

At fixed unnormalised shares on a productive skeleton, the reciprocal `1/Γ̄(R)` of the solved
charge is a concave and positively homogeneous function of the conductances `κ_p = 1/γ(p)` on the
open orthant.

## Main results

* `Skeleton.harmonicSum_concave` — the harmonic sum `(Σ_j 1/v_j)⁻¹` is concave in positive `v`.
* `Skeleton.concaveOn_inv_chargedLfp` — `κ ↦ 1/Γ̄_{1/κ,m}(R)` is concave on the positive orthant.
* `Skeleton.inv_chargedLfp_smul` — it is positively homogeneous of degree one.

## Modeling decisions

* Shares are unnormalised and positive; `Γ̄` is `Skeleton.chargedLfp`.

## Scope

The representation of `1/Γ̄` as a minimum over policies of quantities linear in `κ` is not
proved here.

## Implementation notes

By a supersolution comparison.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-- **The harmonic sum is concave**: for positive `v`, `w` and a convex combination,
`a·(Σ 1/v)⁻¹ + b·(Σ 1/w)⁻¹ ≤ (Σ 1/(a v + b w))⁻¹`. -/
lemma harmonicSum_concave {ι : Type*} [Fintype ι] [Nonempty ι] (v w : ι → ℝ)
    (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 < w j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (∑ j, (v j)⁻¹)⁻¹ + b * (∑ j, (w j)⁻¹)⁻¹ ≤ (∑ j, (a * v j + b * w j)⁻¹)⁻¹ := by
  have hu : ∀ j, 0 < a * v j + b * w j := fun j => by
    rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this
      simpa using hw j
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hv j)) (mul_nonneg hb (hw j).le)
  set S : ℝ := ∑ j, (a * v j + b * w j)⁻¹ with hS
  have hSpos : 0 < S := Finset.sum_pos (fun j _ => inv_pos.2 (hu j)) Finset.univ_nonempty
  set q : ι → ℝ := fun j => (a * v j + b * w j)⁻¹ / S with hq
  have hq1 : ∑ j, q j = 1 := by
    simp only [hq]
    rw [← Finset.sum_div]
    exact div_self hSpos.ne'
  have key : ∀ z : ι → ℝ, (∀ j, 0 < z j) → (∑ j, (z j)⁻¹)⁻¹ ≤ ∑ j, q j ^ 2 * z j := by
    intro z hz
    have hZ : 0 < ∑ j, (z j)⁻¹ := Finset.sum_pos (fun j _ => inv_pos.2 (hz j))
      Finset.univ_nonempty
    have h := Finset.sq_sum_le_sum_mul_sum_div Finset.univ (fun j => (z j)⁻¹) q
      (fun j _ => (inv_pos.2 (hz j)).le) (fun j _ h => absurd h (inv_pos.2 (hz j)).ne')
    rw [hq1, one_pow] at h
    have h2 : ∑ j, q j ^ 2 / (z j)⁻¹ = ∑ j, q j ^ 2 * z j :=
      Finset.sum_congr rfl fun j _ => by rw [div_inv_eq_mul]
    rw [h2] at h
    exact (inv_le_iff_one_le_mul₀ hZ).2 (by rwa [mul_comm] at h)
  have h1 := key v hv
  have h2 := key w hw
  calc a * (∑ j, (v j)⁻¹)⁻¹ + b * (∑ j, (w j)⁻¹)⁻¹
      ≤ a * ∑ j, q j ^ 2 * v j + b * ∑ j, q j ^ 2 * w j :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = ∑ j, q j ^ 2 * (a * v j + b * w j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = S⁻¹ := by
        have : ∀ j, q j ^ 2 * (a * v j + b * w j) = (a * v j + b * w j)⁻¹ / S ^ 2 := fun j => by
          have := (hu j).ne'
          simp only [hq]
          field_simp
        rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_div, ← hS]
        field_simp

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The production charge at the charge `1/κ` is the sum of the reciprocals of the conductance and
of the reciprocal states along the reference occurrences. -/
lemma prodCharge_inv_eq_sum_option (κ : G.ProdFun) (Γ : V → ℝ) {R : V} (p : G.Production R) :
    G.prodCharge (fun R p => (κ R p)⁻¹) Γ p = ∑ j : Option (Σ S : V, Fin (G.mult R p S)),
      (j.elim (κ R p) fun o => (Γ o.1)⁻¹)⁻¹ := by
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, inv_inv, prodCharge]
  rw [Finset.sum_sigma_eq_sum_nsmul _ Γ]

/-- The positive orthant of conductances `κ`. -/
def posOrthant (G : Skeleton V) : Set G.ProdFun := {κ | ∀ R (p : G.Production R), 0 < κ R p}

lemma convex_posOrthant : Convex ℝ G.posOrthant := by
  intro x hx y hy a b ha hb hab R p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · subst h
    have : b = 1 := by linarith
    subst this
    simpa using hy R p
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hx R p)) (mul_nonneg hb (hy R p).le)

variable {m : G.ProdFun}

/-- **Concavity of `1/Γ̄` in the conductances.** At positive unnormalised shares on a productive
skeleton, `κ ↦ 1/Γ̄_{1/κ,m}(R)` is concave on the positive orthant. -/
theorem concaveOn_inv_chargedLfp (hm : G.IsUnnormalizedShares m) (hG : G.Productive) (R : V) :
    ConcaveOn ℝ G.posOrthant
      (fun κ : G.ProdFun => (G.chargedLfp (fun R p => (κ R p)⁻¹) m R)⁻¹) := by
  refine ⟨convex_posOrthant, fun κ0 h0 κ1 h1 a b ha hb hab => ?_⟩
  set γ0 : G.ProdFun := fun R p => (κ0 R p)⁻¹ with hγ0
  set γ1 : G.ProdFun := fun R p => (κ1 R p)⁻¹ with hγ1
  set κt : G.ProdFun := a • κ0 + b • κ1 with hκt
  have ht : κt ∈ G.posOrthant := convex_posOrthant h0 h1 ha hb hab
  set γt : G.ProdFun := fun R p => (κt R p)⁻¹ with hγt
  have hγ0p : G.IsPositiveCharge γ0 := fun R p => inv_pos.2 (h0 R p)
  have hγ1p : G.IsPositiveCharge γ1 := fun R p => inv_pos.2 (h1 R p)
  have hγtp : G.IsPositiveCharge γt := fun R p => inv_pos.2 (ht R p)
  have hΓ0 := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ0p hm hG
  have hΓ1 := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ1p hm hG
  set Γ0 := G.chargedLfp γ0 m with hΓ0d
  set Γ1 := G.chargedLfp γ1 m with hΓ1d
  have hΓ0p : ∀ S, 0 < Γ0 S := fun S => UnnormalizedSharePricing.nonnegFixedPoint_pos hγ0p hm hΓ0 S
  have hΓ1p : ∀ S, 0 < Γ1 S := fun S => UnnormalizedSharePricing.nonnegFixedPoint_pos hγ1p hm hΓ1 S
  set yt : V → ℝ := fun S => a * (Γ0 S)⁻¹ + b * (Γ1 S)⁻¹ with hyt
  have hytp : ∀ S, 0 < yt S := fun S => by
    rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this
      change 0 < 0 * (Γ0 S)⁻¹ + 1 * (Γ1 S)⁻¹
      simpa using hΓ1p S
    · exact add_pos_of_pos_of_nonneg (mul_pos h (inv_pos.2 (hΓ0p S)))
        (mul_nonneg hb (inv_pos.2 (hΓ1p S)).le)
  set H : V → ℝ := fun S => (yt S)⁻¹ with hH
  have hHp : ∀ S, 0 < H S := fun S => inv_pos.2 (hytp S)
  have hsuper : G.IsSupersolution γt m H := by
    refine ⟨fun S => (hHp S).le, fun R => ?_⟩
    have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
    have hpc : ∀ p : G.Production R, 0 < G.prodCharge γt H p := fun p =>
      prodCharge_pos_of_pos_charge hγtp (fun S => (hHp S).le) p
    have hD := sum_mul_inv_prodCharge_pos hm (x := H) hpc
    have hper : ∀ p : G.Production R, a * (G.prodCharge γ0 Γ0 p)⁻¹ + b * (G.prodCharge γ1 Γ1 p)⁻¹
        ≤ (G.prodCharge γt H p)⁻¹ := by
      intro p
      have e0 := prodCharge_inv_eq_sum_option κ0 Γ0 p
      have e1 := prodCharge_inv_eq_sum_option κ1 Γ1 p
      have et := prodCharge_inv_eq_sum_option κt H p
      have hneg := harmonicSum_concave
        (fun j : Option (Σ S : V, Fin (G.mult R p S)) => j.elim (κ0 R p) fun o => (Γ0 o.1)⁻¹)
        (fun j : Option (Σ S : V, Fin (G.mult R p S)) => j.elim (κ1 R p) fun o => (Γ1 o.1)⁻¹)
        (fun j => by rcases j with _ | o; exacts [h0 R p, inv_pos.2 (hΓ0p _)])
        (fun j => by rcases j with _ | o; exacts [h1 R p, inv_pos.2 (hΓ1p _)]) ha hb hab
      have hcongr : ∀ j : Option (Σ S : V, Fin (G.mult R p S)),
          (j.elim (κt R p) fun o => (H o.1)⁻¹) =
          a * (j.elim (κ0 R p) fun o => (Γ0 o.1)⁻¹) +
            b * (j.elim (κ1 R p) fun o => (Γ1 o.1)⁻¹) := by
        intro j
        rcases j with _ | o
        · simp [hκt]
        · simp [hH, hyt]
      rw [et, Finset.sum_congr rfl fun j _ => by rw [hcongr j]]
      rw [e0, e1] at *
      exact hneg
    have hsum : a * ∑ p : G.Production R, m R p * (G.prodCharge γ0 Γ0 p)⁻¹ +
        b * ∑ p : G.Production R, m R p * (G.prodCharge γ1 Γ1 p)⁻¹ ≤
        ∑ p : G.Production R, m R p * (G.prodCharge γt H p)⁻¹ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have := mul_le_mul_of_nonneg_left (hper p) (hm R p).le
      linarith
    rw [sum_mul_inv_prodCharge_fixed hΓ0 R, sum_mul_inv_prodCharge_fixed hΓ1 R]
      at hsum
    have hytR : (G.n R : ℝ) * yt R ≤ ∑ p : G.Production R, m R p * (G.prodCharge γt H p)⁻¹ := by
      refine le_trans (le_of_eq ?_) hsum
      simp only [hyt]
      field_simp
    rw [chargedPhiAtShares_apply, div_le_iff₀ hD]
    have hyR := (hytp R).ne'
    have hHR : H R = (yt R)⁻¹ := rfl
    rw [hHR]
    calc (G.n R : ℝ) = (yt R)⁻¹ * ((G.n R : ℝ) * yt R) := by field_simp
      _ ≤ (yt R)⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γt H p)⁻¹ :=
        mul_le_mul_of_nonneg_left hytR (inv_nonneg.2 (hytp R).le)
      _ = _ := by ring
  have hle := ChargedLfp.chargedLfp_le_of_isSupersolution hγtp hm hsuper R
  have hfin : (H R)⁻¹ ≤ (G.chargedLfp γt m R)⁻¹ := by
    have hpos : 0 < G.chargedLfp γt m R := by
      have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp hγtp hm hG
      exact UnnormalizedSharePricing.nonnegFixedPoint_pos hγtp hm hfp R
    exact inv_anti₀ hpos hle
  simp only [hH, inv_inv] at hfin
  simpa [hyt, hγt, hκt] using hfin

/-- **Homogeneity of `1/Γ̄` in the conductances**: scaling every `κ_p` by `t > 0` scales
`1/Γ̄` by `t`. -/
theorem inv_chargedLfp_smul (m : G.ProdFun) {t : ℝ} (ht : 0 < t) (κ : G.ProdFun) (R : V) :
    (G.chargedLfp (fun R p => ((t • κ) R p)⁻¹) m R)⁻¹ =
      t * (G.chargedLfp (fun R p => (κ R p)⁻¹) m R)⁻¹ := by
  have : (fun R p => ((t • κ) R p)⁻¹) = t⁻¹ • (fun R (p : G.Production R) => (κ R p)⁻¹) := by
    funext R p
    simp [mul_comm]
  classical
  rw [this, ChargeRescale.chargedLfp_smul G _ m (inv_nonneg.2 ht.le)]
  simp [mul_comm]

end Skeleton

end PricedGrammars
