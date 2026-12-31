/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.MeanShape
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.Order.FiniteHeightFixedPoint
import PricedGrammars.Pricing.MeanShapeForcing

/-!
# Existence of a fixed point of the rung operator between the harmonic and arithmetic rungs

The rung operator `Skeleton.rungOp` at equal shares averages a rule's production charges
`u_p = γ_x(p)` by the Lehmer average `Σ_p u_p^{r+1} / Σ_p u_p^r`. This file proves that on a
productive skeleton, at every charge positive on every production and every
`r ∈ [−1, 0)`, the operator has a nonnegative fixed point.

The route: on `r ∈ [−1, 0]` the operator is monotone in the nonnegative state; an explicit
supersolution is built by productive depth (`Skeleton.rungLadder`); and the order interval
between `0` and the supersolution is a complete lattice mapped into itself, so the
Knaster–Tarski theorem gives the fixed point.

## Main definitions

* `Skeleton.rungLadder` — the depth ladder `a₀ = 0`,
  `a_{d+1} = c·(c(1+t))^{r+1} / (c(1+a_d))^r`, the value the supersolution takes at productive depth
  `d`.

## Main results

* `Skeleton.tendsto_rungLadder_div` — for `c > 0` and `r < 0`, every rung of the ladder
  is `o(t)` as `t → ∞`.
* `Skeleton.exists_rungOp_supersolution` — on a productive skeleton, at a
  positive charge and `r ∈ [−1, 0)`, a nonnegative state `y` with `rungOp y ≤ y` at equal shares.
* `Skeleton.exists_rungOp_fixedPoint` — on a productive skeleton, at a
  positive charge and `r ∈ [−1, 0)`, a nonnegative fixed point of the equal-share rung operator.

## Modeling decisions

* The operator is `rungOp γ equalShares r`, the mean-shape operator at the power shape
  `u ↦ u^r` with every share one; the charge `γ` is general, positive on every production.
* "Productive skeleton" is `G.Productive`; the depth is the productive
  depth `Skeleton.depth`, and each rule has a production whose referenced rules lie at
  smaller productive depth (`Skeleton.exists_witness_production`).
* The supersolution takes the value `rungLadder c r t (depth R)` at `R`, where `c` dominates
  every production count, charge and total multiplicity, and `t` is large enough that the top
  rung is at most `t`.

## Scope

* Existence only: no uniqueness, no minimality and no convergence of an iteration is claimed.
* The rung range is `[−1, 0)`. At `r = −1` existence is also the harmonic existence theorem
  (`ChargedSolveDynamics.exists_isNonnegFixedPoint`); for `r ≥ 0` a nonnegative fixed point can fail
  to exist (the branching witness `R → t | ⟨R⟩⟨R⟩` of
  `Skeleton.branchingSelfLoop_rungOp_no_fixedPoint`); for `r < −1` the operator need not be monotone
  (`Skeleton.rungOp_mono_bounded_iff`) and this file says nothing.
* Only equal shares are treated.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The depth ladder** of the rung supersolution: `a₀ = 0` and
`a_{d+1} = c·(c(1+t))^{r+1} / (c(1+a_d))^r`. For `−1 ≤ r < 0`, at a positive charge and a
nonnegative state, with `c` dominating the production counts, the charges and the multiplicities,
and `t` an upper bound of the state, `a_{d+1}` bounds the rung operator at a rule of productive
depth `d + 1` whose witness production references rules valued at most `a_d`. -/
def rungLadder (c r t : ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => c * (c * (1 + t)) ^ (r + 1) / (c * (1 + rungLadder c r t d)) ^ r

theorem rungLadder_zero (c r t : ℝ) : rungLadder c r t 0 = 0 := rfl

theorem rungLadder_succ (c r t : ℝ) (d : ℕ) :
    rungLadder c r t (d + 1) =
      c * (c * (1 + t)) ^ (r + 1) / (c * (1 + rungLadder c r t d)) ^ r := rfl

/-- The ladder is nonnegative and nondecreasing in the depth, for `c > 0`, `t ≥ 0`, `r ≤ 0`. -/
theorem rungLadder_nonneg_monotone {c r t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hr : r ≤ 0) :
    (∀ d, 0 ≤ rungLadder c r t d) ∧ Monotone (rungLadder c r t) := by
  have hA : 0 < c * (1 + t) := mul_pos hc (by linarith)
  have hnn : ∀ d, 0 ≤ rungLadder c r t d := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [rungLadder_succ]
      exact div_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hA.le _))
        (Real.rpow_nonneg (mul_nonneg hc.le (by linarith)) _)
  refine ⟨hnn, monotone_nat_of_le_succ fun d => ?_⟩
  induction d with
  | zero => exact hnn 1
  | succ d ih =>
    have hB : 0 < c * (1 + rungLadder c r t d) := mul_pos hc (by linarith [hnn d])
    have hB' : 0 < c * (1 + rungLadder c r t (d + 1)) := mul_pos hc (by linarith [hnn (d + 1)])
    have hle : c * (1 + rungLadder c r t d) ≤ c * (1 + rungLadder c r t (d + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    rw [rungLadder_succ c r t (d + 1), rungLadder_succ c r t d]
    exact div_le_div_of_nonneg_left (mul_nonneg hc.le (Real.rpow_nonneg hA.le _))
      (Real.rpow_pos_of_pos hB' _) (Real.rpow_le_rpow_of_nonpos hB hle hr)

/-- **Every rung of the ladder is sublinear in the top value**: for `c > 0` and `r < 0`,
`rungLadder c r t d / t → 0` as `t → ∞`. -/
theorem tendsto_rungLadder_div {c r : ℝ} (hc : 0 < c) (hr : r < 0) (d : ℕ) :
    Tendsto (fun t => rungLadder c r t d / t) atTop (𝓝 0) := by
  induction d with
  | zero => simp [rungLadder_zero]
  | succ d ih =>
    have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun t : ℝ => c * t⁻¹ + c) atTop (𝓝 c) := by
      simpa using (hinv.const_mul c).add_const c
    have h2 : Tendsto (fun t : ℝ => c * t⁻¹ + c * (rungLadder c r t d / t)) atTop (𝓝 0) := by
      simpa using (hinv.const_mul c).add (ih.const_mul c)
    have h3 := ((h1.rpow_const (p := r + 1) (Or.inl hc.ne')).mul
      (h2.rpow_const (p := -r) (Or.inr (by linarith)))).const_mul c
    rw [Real.zero_rpow (by linarith), mul_zero, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hnn := (rungLadder_nonneg_monotone hc ht.le hr.le).1 d
    have hA : 0 < c * (1 + t) := mul_pos hc (by linarith)
    have hB : 0 < c * (1 + rungLadder c r t d) := mul_pos hc (by linarith)
    have e1 : c * t⁻¹ + c = c * (1 + t) / t := by field_simp
    have e2 : c * t⁻¹ + c * (rungLadder c r t d / t) = c * (1 + rungLadder c r t d) / t := by
      field_simp
    rw [e1, e2, rungLadder_succ, Real.div_rpow hA.le ht.le, Real.div_rpow hB.le ht.le,
      Real.rpow_neg hB.le, Real.rpow_neg ht.le, Real.rpow_add_one ht.ne']
    have htr : 0 < t ^ r := Real.rpow_pos_of_pos ht r
    have hBr : 0 < (c * (1 + rungLadder c r t d)) ^ r := Real.rpow_pos_of_pos hB r
    field_simp

/-- For `c > 0` and `r < 0` some `t ≥ 0` has its `D`-th ladder rung at most `t`. -/
theorem exists_rungLadder_le {c r : ℝ} (hc : 0 < c) (hr : r < 0) (D : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ rungLadder c r t D ≤ t := by
  obtain ⟨t, ht1, ht⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rungLadder_div hc hr D).eventually_lt_const one_pos)).exists
  refine ⟨t, by linarith, ?_⟩
  rw [div_lt_one (by linarith)] at ht
  exact ht.le

/-- **A rung supersolution by productive depth.** On a productive skeleton, at a
positive charge and `r ∈ [−1, 0)`, some nonnegative state `y` satisfies `rungOp y ≤ y` at equal
shares. -/
theorem exists_rungOp_supersolution (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {r : ℝ} (hr₁ : -1 ≤ r) (hr : r < 0) :
    ∃ y : V → ℝ, 0 ≤ y ∧ G.rungOp γ G.equalShares r y ≤ y := by
  set c : ℝ := 1 + ∑ R, ((G.n R : ℝ) + ∑ p : G.Production R, (γ R p + ∑ S, (G.mult R p S : ℝ)))
    with hc_def
  have hterm : ∀ R, 0 ≤ (G.n R : ℝ) + ∑ p : G.Production R, (γ R p + ∑ S, (G.mult R p S : ℝ)) :=
    fun R => add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ =>
      add_nonneg (hγ R p).le (Finset.sum_nonneg fun S _ => Nat.cast_nonneg _))
  have hrow : ∀ R, (G.n R : ℝ) + ∑ p : G.Production R, (γ R p + ∑ S, (G.mult R p S : ℝ)) ≤ c :=
    fun R => by
      rw [hc_def]
      have := Finset.single_le_sum (fun R _ => hterm R) (Finset.mem_univ R)
      linarith
  have hc : 0 < c := by
    rw [hc_def]; linarith [Finset.sum_nonneg fun R (_ : R ∈ Finset.univ) => hterm R]
  have hn : ∀ R, (G.n R : ℝ) ≤ c := fun R => by
    have := hrow R
    linarith [Finset.sum_nonneg fun p (_ : p ∈ (Finset.univ : Finset (G.Production R))) =>
      add_nonneg (hγ R p).le (Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) =>
        (Nat.cast_nonneg (G.mult R p S) : (0 : ℝ) ≤ _))]
  have hprod : ∀ R (p : G.Production R), γ R p + ∑ S, (G.mult R p S : ℝ) ≤ c := fun R p => by
    have h1 := hrow R
    have h2 := Finset.single_le_sum (f := fun p : G.Production R => γ R p + ∑ S, (G.mult R p S : ℝ))
      (fun p _ => add_nonneg (hγ R p).le (Finset.sum_nonneg fun S _ => Nat.cast_nonneg _))
      (Finset.mem_univ p)
    have h3 : (0 : ℝ) ≤ G.n R := Nat.cast_nonneg _
    linarith
  obtain ⟨t, ht, htD⟩ := exists_rungLadder_le hc hr (Fintype.card V)
  obtain ⟨hnn, hmono⟩ := rungLadder_nonneg_monotone hc ht hr.le
  set a := rungLadder c r t with ha_def
  refine ⟨fun S => a (G.depth S), fun S => hnn _, fun R => ?_⟩
  have hy : (0 : V → ℝ) ≤ fun S => a (G.depth S) := fun S => hnn _
  have hyt : ∀ S, a (G.depth S) ≤ t := fun S => (hmono (G.depth_le_card (hG S))).trans htD
  have hu : ∀ p : G.Production R, 0 < G.prodCharge γ (fun S => a (G.depth S)) p :=
    G.prodChargeFun_pos_of_nonneg hγ hy R
  obtain ⟨d, hd⟩ : ∃ d, G.depth R = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have hmem := G.mem_prodStage_depth (hG R)
      rw [h0] at hmem
      simp [prodStage] at hmem
  obtain ⟨q, hq⟩ := G.exists_witness_production (hG R)
  have hA : 0 < c * (1 + t) := mul_pos hc (by linarith)
  have hB : 0 < c * (1 + a d) := mul_pos hc (by linarith [hnn d])
  -- every production charge is at most `c (1 + t)`
  have hup : ∀ p : G.Production R, G.prodCharge γ (fun S => a (G.depth S)) p ≤ c * (1 + t) := by
    intro p
    have hs : ∑ S, (G.mult R p S : ℝ) * a (G.depth S) ≤ (∑ S, (G.mult R p S : ℝ)) * t := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hyt S) (Nat.cast_nonneg _)
    have hm : (0 : ℝ) ≤ ∑ S, (G.mult R p S : ℝ) := Finset.sum_nonneg fun S _ => Nat.cast_nonneg _
    have := hprod R p
    have hγc : γ R p ≤ c := by linarith
    have hmc : ∑ S, (G.mult R p S : ℝ) ≤ c := by linarith [(hγ R p).le]
    change γ R p + ∑ S, (G.mult R p S : ℝ) * a (G.depth S) ≤ c * (1 + t)
    nlinarith
  -- the witness production charge is at most `c (1 + a d)`
  have huq : G.prodCharge γ (fun S => a (G.depth S)) q ≤ c * (1 + a d) := by
    have hs : ∑ S, (G.mult R q S : ℝ) * a (G.depth S) ≤ (∑ S, (G.mult R q S : ℝ)) * a d := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : G.mult R q S = 0
      · simp [hS]
      · exact mul_le_mul_of_nonneg_left (hmono (by have := hq S hS; omega)) (Nat.cast_nonneg _)
    have hm : (0 : ℝ) ≤ ∑ S, (G.mult R q S : ℝ) := Finset.sum_nonneg fun S _ => Nat.cast_nonneg _
    have := hprod R q
    have hγc : γ R q ≤ c := by linarith
    have hmc : ∑ S, (G.mult R q S : ℝ) ≤ c := by linarith [(hγ R q).le]
    change γ R q + ∑ S, (G.mult R q S : ℝ) * a (G.depth S) ≤ c * (1 + a d)
    nlinarith [hnn d]
  have hyR : a (G.depth R) = c * (c * (1 + t)) ^ (r + 1) / (c * (1 + a d)) ^ r := by
    rw [hd, ha_def, rungLadder_succ]
  rw [rungOp_apply]
  have hnum : ∑ p : G.Production R, G.equalShares R p * G.prodCharge γ (fun S => a (G.depth S)) p *
      G.prodCharge γ (fun S => a (G.depth S)) p ^ r ≤ c * (c * (1 + t)) ^ (r + 1) := by
    calc _ ≤ ∑ _p : G.Production R, (c * (1 + t)) ^ (r + 1) := Finset.sum_le_sum fun p _ => by
            have hp := hu p
            rw [show G.equalShares R p = 1 from rfl, one_mul, mul_comm,
              ← Real.rpow_add_one hp.ne']
            exact Real.rpow_le_rpow hp.le (hup p) (by linarith)
      _ = (G.n R : ℝ) * (c * (1 + t)) ^ (r + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ c * (c * (1 + t)) ^ (r + 1) :=
            mul_le_mul_of_nonneg_right (hn R) (Real.rpow_nonneg hA.le _)
  have hden : (c * (1 + a d)) ^ r ≤
      ∑ p : G.Production R, G.equalShares R p * G.prodCharge γ (fun S => a (G.depth S)) p ^ r := by
    calc (c * (1 + a d)) ^ r ≤ G.prodCharge γ (fun S => a (G.depth S)) q ^ r :=
          Real.rpow_le_rpow_of_nonpos (hu q) huq hr.le
      _ = G.equalShares R q * G.prodCharge γ (fun S => a (G.depth S)) q ^ r := by
          rw [show G.equalShares R q = 1 from rfl, one_mul]
      _ ≤ _ := Finset.single_le_sum (f := fun p : G.Production R =>
          G.equalShares R p * G.prodCharge γ (fun S => a (G.depth S)) p ^ r)
          (fun p _ => by
            rw [show G.equalShares R p = 1 from rfl, one_mul]
            exact (Real.rpow_pos_of_pos (hu p) r).le) (Finset.mem_univ q)
  exact (div_le_div₀ (mul_nonneg hc.le (Real.rpow_nonneg hA.le _)) hnum
    (Real.rpow_pos_of_pos hB r) hden).trans_eq hyR.symm

/-- **Existence of a rung fixed point between the harmonic and arithmetic rungs.** On a
productive skeleton, at a charge positive on every production and every
`r ∈ [−1, 0)`, the equal-share rung operator has a nonnegative fixed point. -/
theorem exists_rungOp_fixedPoint (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {r : ℝ} (hr₁ : -1 ≤ r) (hr₂ : r < 0) :
    ∃ x : V → ℝ, 0 ≤ x ∧ G.rungOp γ G.equalShares r x = x := by
  obtain ⟨y, hy, hTy⟩ := G.exists_rungOp_supersolution hG hγ hr₁ hr₂
  have hφ : ∀ u : ℝ, 0 < u → 0 < u ^ r := fun u hu => Real.rpow_pos_of_pos hu r
  have hanti : AntitoneOn (fun u : ℝ => u ^ r) (Set.Ioi 0) := fun u hu v _ huv =>
    Real.rpow_le_rpow_of_nonpos hu huv hr₂.le
  have hmono : MonotoneOn (fun u : ℝ => u * u ^ r) (Set.Ioi 0) := fun u hu v hv huv => by
    have hu' : (0 : ℝ) < u := hu
    have hv' : (0 : ℝ) < v := hv
    simp only
    rw [mul_comm u, mul_comm v, ← Real.rpow_add_one hu'.ne', ← Real.rpow_add_one hv'.ne']
    exact Real.rpow_le_rpow hu'.le huv (by linarith)
  have hT : ∀ {x x' : V → ℝ}, 0 ≤ x → x ≤ x' →
      G.rungOp γ G.equalShares r x ≤ G.rungOp γ G.equalShares r x' := fun hx hxx' =>
    G.meanShapeOp_mono_of_antitoneOn hγ isShareVector_equalShares.1 hφ hanti hmono hx hxx'
  have hT0 : ∀ x : V → ℝ, 0 ≤ x → 0 ≤ G.rungOp γ G.equalShares r x := fun x hx R => by
    have hu := G.prodChargeFun_pos_of_nonneg hγ hx R
    rw [rungOp_apply]
    exact div_nonneg
      (Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg zero_le_one (hu p).le)
        (Real.rpow_pos_of_pos (hu p) r).le)
      (Finset.sum_nonneg fun p _ => mul_nonneg zero_le_one (Real.rpow_pos_of_pos (hu p) r).le)
  obtain ⟨x, hx, hfix⟩ := MonotoneOn.exists_isFixedPt_of_monotoneOn_Icc hy
    (f := G.rungOp γ G.equalShares r)
    (fun x hx => ⟨hT0 x hx.1, (hT hx.1 hx.2).trans hTy⟩)
    (fun x hx _ _ hxx' => hT hx.1 hxx')
  exact ⟨x, hx.1, hfix⟩

end Skeleton

end PricedGrammars
