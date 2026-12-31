/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Pricing.ThinnedSkeleton

/-!
# The chart of the thinned grammar

Let `Q` be a law on a skeleton `G` and `𝔰 > 1` a share scale. The thinned skeleton `G^thin`
(`Skeleton.thinned`) keeps each reference of a production independently, and the thinned law
`Q^thin_𝔰` (`Skeleton.thinnedLaw`) keeps it with probability `1/𝔰`. This module computes the pricing
reading of `Q^thin_𝔰` on `G^thin`: its mean matrix is `M_Q/𝔰`, its expected charges are
`𝔰·Γ̄^{γ,𝔰}_Q`, and, at a proper strictly positive `Q` and `𝔰 > ρ(M_Q)`, its chart read-off over the
production count `n^thin_R`, summed over the kept sets, is the read-off of the chart at share scale
`𝔰` on `G` over `n_R`.

## Main results

* `Finset.sum_ite_mem_pow_mul_pow` — summed over all subsets `A` of a finite type of `N` points,
  `[i ∈ A]·t^{|A|}·(1 − t)^{N − |A|}` totals `t`: a point is kept with probability `t`.
* `Skeleton.sum_thinnedLaw_mul_thinned_mult` — summed over the kept sets of `p`, the thinned law
  times the references to `S` is `Q(p|R)·c_p(S)/𝔰`.
* `Skeleton.thinned_meanMatrix_thinnedLaw` — `M^thin = 𝔰⁻¹·M_Q`.
* `Skeleton.thinned_chargePerNode_thinnedLaw` — the charge per node of the thinned law is `d^γ_Q`.
* `Skeleton.thinned_expectedCharge_thinnedLaw` — the expected charges of the thinned law are
  `𝔰·Γ̄^{γ,𝔰}_Q`, at every `𝔰 ≠ 0` (junk values included).
* `Skeleton.thinned_productive`, `Skeleton.thinned_isPreconditioned` — `G^thin` is productive
  (each `(p, ∅)` is terminal) and preconditioned at every start where `G` is.
* `Skeleton.thinned_chart` — the whole reading at `𝔰 > max(1, ρ(M_Q))` for a proper strictly
  positive `Q` on `G`, with the identity of read-offs at share scale one.

## Modeling decisions

* **The charge of `G^thin`** is `G.thinnedProdFun γ`, the charge of `p` at every `(p, A)`; the
  expected charges of `Q^thin_𝔰` are its `expectedCharge`, the Neumann solve of its mean
  matrix at its charge per node, and its read-off is the chart read-off `Skeleton.chartInv`.
* **The rule type is in `Type`**, as for `Skeleton.thinned`.
* **The thinned law is a reading of `Q`**: a function of `Q` and `𝔰`, installed nowhere.

## Scope

* In this module positivity and properness of the thinned law are stated at `𝔰 > 1` only
  (`1 − 1/𝔰 > 0`).
* No productivity of `G` and no positivity of the real function in place of the charge is read.
-/

@[expose] public section

open scoped BigOperators

/-- **A point is kept with probability `t`**: over all subsets `A` of a finite type with `N`
points, `[i ∈ A]·t^{|A|}·(1 − t)^{N − |A|}` sums to `t`. -/
theorem Finset.sum_ite_mem_pow_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (t : ℝ) :
    ∑ A : Finset ι, (if i ∈ A then t ^ A.card * (1 - t) ^ (Fintype.card ι - A.card) else 0) =
      t := by
  have hi : i ∉ Finset.univ.erase i := Finset.notMem_erase i _
  have hN : Fintype.card ι = (Finset.univ.erase i).card + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩)]
  have key := Finset.sum_pow_mul_eq_add_pow t (1 - t) (Finset.univ.erase i)
  rw [add_sub_cancel, one_pow] at key
  rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ i),
    Finset.sum_powerset_insert hi]
  rw [Finset.sum_eq_zero fun B hB => if_neg fun h => hi (Finset.mem_powerset.1 hB h), zero_add]
  calc _ = t * ∑ B ∈ (Finset.univ.erase i).powerset,
        t ^ B.card * (1 - t) ^ ((Finset.univ.erase i).card - B.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hB' : i ∉ B := fun h => hi (Finset.mem_powerset.1 hB h)
        rw [if_pos (Finset.mem_insert_self i B), Finset.card_insert_of_notMem hB', hN,
          Nat.add_sub_add_right, pow_succ]
        ring
    _ = t := by rw [key, mul_one]

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Expected references of a thinned production**: summed over the kept sets of `p`, the
thinned law times the references to `S` is `Q(p|R)·(𝔰⁻¹·c_p(S))`. -/
theorem sum_thinnedLaw_mul_thinned_mult (Q : G.ProdFun) (s : ℝ) {R : V} (p : G.Production R)
    (S : V) :
    ∑ A : Finset (G.ChildRef p), G.thinnedLaw Q s R ⟨p, A⟩ * (G.thinned.mult R ⟨p, A⟩ S : ℝ) =
      Q R p * (s⁻¹ * G.mult R p S) := by
  classical
  set T : Finset (G.ChildRef p) := Finset.univ.filter fun i => i.1 = S
  have hcard : ∀ A : Finset (G.ChildRef p),
      (G.thinned.mult R ⟨p, A⟩ S : ℝ) = ∑ i ∈ T, if i ∈ A then (1 : ℝ) else 0 := fun A => by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, thinned_mult]
    congr 2
    ext i
    simp [T, and_comm]
  have hT : (T.card : ℝ) = G.mult R p S := by
    rw [← thinned_mult_univ G p S, thinned_mult]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hN : ∀ A : Finset (G.ChildRef p), (∑ S, G.mult R p S) - A.card =
      Fintype.card (G.ChildRef p) - A.card := fun A => by rw [card_childRef]
  calc _ = ∑ i ∈ T, Q R p * ∑ A : Finset (G.ChildRef p),
        (if i ∈ A then s⁻¹ ^ A.card * (1 - s⁻¹) ^ (Fintype.card (G.ChildRef p) - A.card)
          else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [thinnedLaw_apply, hN]
        split_ifs <;> ring
    _ = _ := by
        simp_rw [Finset.sum_ite_mem_pow_mul_pow]
        rw [Finset.sum_const, nsmul_eq_mul, hT]
        ring

/-- **The mean matrix of the thinned law** is `M_Q / 𝔰`. -/
theorem thinned_meanMatrix_thinnedLaw (Q : G.ProdFun) (s : ℝ) :
    G.thinned.meanMatrix (G.thinnedLaw Q s) = s⁻¹ • G.meanMatrix Q := by
  ext R S
  rw [meanMatrix_apply, show ∑ q : G.thinned.Production R, G.thinnedLaw Q s R q *
      (G.thinned.mult R q S : ℝ) = _ from Fintype.sum_sigma _, Matrix.smul_apply, meanMatrix_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_thinnedLaw_mul_thinned_mult]
  ring

/-- **The charge per node of the thinned law** is the charge per node of `Q`. -/
theorem thinned_chargePerNode_thinnedLaw (γ Q : G.ProdFun) (s : ℝ) :
    G.thinned.chargePerNode (G.thinnedProdFun γ) (G.thinnedLaw Q s) = G.chargePerNode γ Q := by
  funext R
  simp only [chargePerNode]
  rw [show ∑ q : G.thinned.Production R, G.thinnedLaw Q s R q * G.thinnedProdFun γ R q = _
    from Fintype.sum_sigma _]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [thinnedProdFun_apply]
  rw [← Finset.sum_mul, sum_thinnedLaw]

/-- **The expected charges of the thinned law** are `𝔰·Γ̄^{γ,𝔰}_Q`, at every nonzero share scale
(junk values included). -/
theorem thinned_expectedCharge_thinnedLaw (γ Q : G.ProdFun) {s : ℝ} (hs : s ≠ 0) :
    G.thinned.expectedCharge (G.thinnedProdFun γ) (G.thinnedLaw Q s) =
      s • G.discountedExpectedCharge γ Q s := by
  rw [expectedCharge, thinned_meanMatrix_thinnedLaw, thinned_chargePerNode_thinnedLaw,
    discountedExpectedCharge, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- **The thinned skeleton is productive** on a skeleton: keeping no reference gives a
terminal production. -/
theorem thinned_productive : G.thinned.Productive := fun R => by
  obtain ⟨p⟩ : Nonempty (G.Production R) :=
    Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  exact IsProductive.step (G := G.thinned) (⟨p, ∅⟩ : G.thinned.Production R)
    fun S h => absurd (thinned_mult_empty G p S) h

/-- **Preconditioning passes to the thinned skeleton**: a rule reachable from `s` in `G` is
reachable in `G^thin` through the productions that keep every reference. -/
theorem thinned_isPreconditioned {s : V} (h : G.IsPreconditioned s) :
    G.thinned.IsPreconditioned s := fun R =>
  reach_of_addProductions G G.thinned (fun _ p => ⟨p, Finset.univ⟩)
    (fun _ p S => thinned_mult_univ G p S) (h R)

variable (G) in
/-- **The chart of the thinned grammar.** On a skeleton, at a proper strictly positive
law `Q` and a share scale `𝔰 > max(1, ρ(M_Q))`: the thinned law is a proper strictly positive law
on `G^thin`, which is productive and preconditioned wherever `G` is; its mean matrix is
`M_Q/𝔰`, so it is safe; its expected charges are `𝔰·Γ̄^{γ,𝔰}_Q`; and its chart read-off summed over
the kept sets gives the read-off at share scale `𝔰`,
`m′(𝔰)_p / n_R = Σ_A χ_γ^{-1}(Q^thin_𝔰)_{(p,A)} / n^thin_R`. At share scale one the read-off is
the chart's read-off. -/
theorem thinned_chart (γ : G.ProdFun) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) :
    (∀ 𝔰 : ℝ, 1 < 𝔰 → (G.meanMatrix Q).realRadius < 𝔰 →
      G.thinned.IsProperLaw (G.thinnedLaw Q 𝔰) ∧
      G.thinned.IsPositiveLaw (G.thinnedLaw Q 𝔰) ∧
      G.thinned.Productive ∧
      (∀ s : V, G.IsPreconditioned s → G.thinned.IsPreconditioned s) ∧
      G.thinned.meanMatrix (G.thinnedLaw Q 𝔰) = 𝔰⁻¹ • G.meanMatrix Q ∧
      (G.thinned.meanMatrix (G.thinnedLaw Q 𝔰)).realRadius < 1 ∧
      G.thinned.expectedCharge (G.thinnedProdFun γ) (G.thinnedLaw Q 𝔰) =
        𝔰 • G.discountedExpectedCharge γ Q 𝔰 ∧
      ∀ R (p : G.Production R),
        G.shareScaleReadOff γ 𝔰 Q R p / G.n R =
          (∑ A : Finset (G.ChildRef p),
            G.thinned.chartInv (G.thinnedProdFun γ) (G.thinnedLaw Q 𝔰) R ⟨p, A⟩) /
            G.thinned.n R) ∧
    G.shareScaleReadOff γ 1 Q = G.chartInv γ Q := by
  refine ⟨fun s h1 hρ => ?_, shareScaleReadOff_one G γ Q⟩
  have hs0 : 0 < s := one_pos.trans h1
  refine ⟨isProperLaw_thinnedLaw hQ h1.le, fun R q => ?_, thinned_productive,
    fun _ h => thinned_isPreconditioned h, thinned_meanMatrix_thinnedLaw Q s, ?_,
    thinned_expectedCharge_thinnedLaw γ Q hs0.ne', fun R p => ?_⟩
  · exact mul_pos (mul_pos (hQpos R q.1) (pow_pos (inv_pos.2 hs0) _))
      (pow_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ h1)) _)
  · rw [thinned_meanMatrix_thinnedLaw, Matrix.realRadius_smul_of_nonneg
      (G.meanMatrix_nonneg hQ.1) (inv_pos.2 hs0), inv_mul_lt_one₀ hs0]
    exact hρ
  · have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    have hn' : (G.thinned.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.thinned.n_ne_zero R)
    have hΓ := thinned_expectedCharge_thinnedLaw γ Q hs0.ne' (G := G)
    have hc : ∀ A : Finset (G.ChildRef p),
        G.thinned.chartInv (G.thinnedProdFun γ) (G.thinnedLaw Q s) R ⟨p, A⟩ =
          (G.thinned.n R : ℝ) * G.thinnedLaw Q s R ⟨p, A⟩ *
          G.thinned.prodCharge (G.thinnedProdFun γ) (s • G.discountedExpectedCharge γ Q s)
            (⟨p, A⟩ : G.thinned.Production R) / (s • G.discountedExpectedCharge γ Q s) R :=
      fun A => by unfold chartInv prodChargeAtExpected prodChargeFun; rw [hΓ]
    rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply,
      Finset.sum_congr rfl fun A _ => hc A]
    have hsum : ∑ A : Finset (G.ChildRef p), G.thinnedLaw Q s R ⟨p, A⟩ *
        G.thinned.prodCharge (G.thinnedProdFun γ) (s • G.discountedExpectedCharge γ Q s)
          (⟨p, A⟩ : G.thinned.Production R) =
        Q R p * (γ R p + ∑ S, (G.mult R p S : ℝ) * G.discountedExpectedCharge γ Q s S) := by
      simp only [prodCharge, thinnedProdFun_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      rw [← Finset.sum_mul, sum_thinnedLaw, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      have := sum_thinnedLaw_mul_thinned_mult Q s p S
      calc _ = (∑ A : Finset (G.ChildRef p), G.thinnedLaw Q s R ⟨p, A⟩ *
            (G.thinned.mult R ⟨p, A⟩ S : ℝ)) * (s * G.discountedExpectedCharge γ Q s S) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun A _ => by ring
        _ = _ := by rw [this]; field_simp
    have hsum' : ∑ A : Finset (G.ChildRef p), (G.thinned.n R : ℝ) *
        G.thinnedLaw Q s R ⟨p, A⟩ *
        G.thinned.prodCharge (G.thinnedProdFun γ) (s • G.discountedExpectedCharge γ Q s)
          (⟨p, A⟩ : G.thinned.Production R) / (s • G.discountedExpectedCharge γ Q s) R =
        (G.thinned.n R : ℝ) *
          (Q R p * (γ R p + ∑ S, (G.mult R p S : ℝ) * G.discountedExpectedCharge γ Q s S)) /
          (s • G.discountedExpectedCharge γ Q s) R := by
      rw [← hsum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun A _ => by ring
    rw [hsum', Pi.smul_apply, smul_eq_mul]
    field_simp

end Skeleton

end PricedGrammars
