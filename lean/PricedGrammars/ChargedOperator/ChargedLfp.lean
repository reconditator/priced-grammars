/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# The from-zero solve is the fixed point

`Skeleton.chargedLfp γ m` is defined as the real supremum of the synchronous iterates
`Φ_{γ,m}^[k](0)` of the charged operator at shares, with no hypothesis and a junk value `0` at
coordinates whose orbit is unbounded. This file identifies it: at a positive charge and positive
unnormalised shares, whenever the operator has a supersolution the iterates from `0` increase to
`chargedLfp γ m`, which is then a fixed point, the least supersolution and the unique
nonnegative fixed point. On a productive skeleton a fixed point exists, so these identifications
hold there at every positive charge and positive unnormalised shares. Off the productive set this
file identifies nothing: the value `chargedLfp` takes there is not stated here.

## Main results

* `ChargedLfp.chargedLfp_nonneg` — the from-zero solve is nonnegative
  at a nonnegative function in place of the charge and nonnegative unnormalised shares.
* `ChargedLfp.tendsto_iterate_zero_of_isSupersolution`,
  `ChargedLfp.isNonnegFixedPoint_chargedLfp_of_isSupersolution`,
  `ChargedLfp.chargedLfp_le_of_isSupersolution` — given a supersolution,
  the iterates from `0` converge to `chargedLfp γ m`, which is a fixed point below every
  supersolution.
* `ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint` — every
  nonnegative fixed point is `chargedLfp γ m`.
* `ChargedLfp.chargedLfp_eq_solvedCharge` — the solved-charge vector
  of a priced grammar is the from-zero solve of its own charge and shares.
* `ChargedLfp.isNonnegFixedPoint_chargedLfp`,
  `ChargedLfp.isNonnegFixedPoint_iff_chargedLfp_eq`,
  `ChargedLfp.tendsto_iterate_zero_chargedLfp` — on a productive
  skeleton, `chargedLfp γ m` is the fixed point and the synchronous iteration from `0`
  converges to it.
* `ChargedLfp.chart_eq_pricingOutput` — the chart at `m`, which prices through
  the from-zero solve, is the pricing output read at any nonnegative fixed point.
* `Skeleton.eq_of_forall_prodChargeFun_eq` — at a fixed point and a share vector the value at a rule
  whose productions carry the same production charge is that value. (That the pricing output is the
  normalized share over the production charge, `Skeleton.pricingOutput_eq_div_sum`, is proved in
  `PricedGrammars.Pricing.PricingOutput`.)
* `Skeleton.chargedLfp_eq_iff_sum_div_prodChargeFun_eq` — on a
  productive skeleton at a positive charge, a share vector `m` prices to a positive target `E`
  exactly when every rule
  satisfies `Σ_p m_p / γ_E(p) = n_R / E(R)`.

## Modeling decisions

* **A supersolution, not productivity, is the working hypothesis.** The identification needs only
  a bound on the orbit, which any supersolution supplies; no statement before the productive
  corollaries assumes a productive skeleton.
* **The synchronous schedule is the bridge.** Monotonicity, the supersolution bound and the
  limit-is-a-fixed-point step are the facts about the scheduled iteration, read along the
  schedule that updates every rule at every step.

## Scope

Every identification assumes a positive charge and positive unnormalised shares. Nothing here bounds
a rate of convergence, treats a nonpositive charge, or says anything about `chargedLfp` at
a non-productive rule beyond its junk value. No probability row is formed.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace ChargedLfp

open Skeleton

variable {V : Type*} [Fintype V]

variable {G : Skeleton V} {γ m : ∀ R, G.Production R → ℝ}

/-- The iterates from `0` are nonnegative at a nonnegative function in place of the charge and
nonnegative unnormalised shares. -/
theorem iterate_zero_nonneg (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p)
    (k : ℕ) (R : V) : 0 ≤ (G.chargedPhiAtShares γ m)^[k] 0 R := by
  induction k generalizing R with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact chargedPhiAtShares_nonneg hm hγ ih R

/-- **The from-zero solve is nonnegative** at a nonnegative function in place of the charge
and nonnegative unnormalised shares (at an unbounded coordinate it is the junk value `0`). -/
theorem chargedLfp_nonneg (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R
    p)
    (R : V) : 0 ≤ G.chargedLfp γ m R :=
  Real.iSup_nonneg fun k => iterate_zero_nonneg hγ hm k R

/-- At a positive charge and positive unnormalised shares the iterates from `0` are
nondecreasing. -/
theorem monotone_iterate_zero (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    Monotone fun k => (G.chargedPhiAtShares γ m)^[k] 0 := by
  classical
  intro a b hab
  have h := ChargedSolveDynamics.monotone_chargedIter_of_isSubsolution
    (U := fun _ => Finset.univ) hγ hm (ChargedSolveDynamics.isSubsolution_zero hγ hm) hab
  rwa [chargedIter_univ_eq_iterate, chargedIter_univ_eq_iterate] at h

/-- At a positive charge and positive unnormalised shares every iterate from `0` lies below every
supersolution. -/
theorem iterate_zero_le_of_isSupersolution (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares
    m)
    {y : V → ℝ} (hy : G.IsSupersolution γ m y) (k : ℕ) (R : V) :
    (G.chargedPhiAtShares γ m)^[k] 0 R ≤ y R := by
  classical
  rw [← chargedIter_univ_eq_iterate]
  exact ChargedSolveDynamics.chargedIter_le_of_isSupersolution hγ hm hy (fun _ => le_rfl) hy.1 k R

/-- **Convergence from `0`, given a supersolution**: at a positive charge and positive
unnormalised shares, if `Φ_{γ,m}` has a supersolution then every coordinate of the iterates from `0`
converges to the from-zero solve. -/
theorem tendsto_iterate_zero_apply_of_isSupersolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y : V → ℝ} (hy : G.IsSupersolution γ m y) (R : V) :
    Tendsto (fun k => (G.chargedPhiAtShares γ m)^[k] 0 R) atTop (𝓝 (G.chargedLfp γ m R)) :=
  tendsto_atTop_ciSup (fun _ _ hab => monotone_iterate_zero hγ hm hab R)
    ⟨y R, by
      rintro _ ⟨k, rfl⟩
      exact iterate_zero_le_of_isSupersolution hγ hm hy k R⟩

/-- **Convergence from `0`, given a supersolution**, as states. Here `γ` is a positive charge and
`m` unnormalised shares. -/
theorem tendsto_iterate_zero_of_isSupersolution (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y : V → ℝ} (hy : G.IsSupersolution γ m y) :
    Tendsto (fun k => (G.chargedPhiAtShares γ m)^[k] 0) atTop (𝓝 (G.chargedLfp γ m)) :=
  tendsto_pi_nhds.2 fun R => tendsto_iterate_zero_apply_of_isSupersolution hγ hm hy R

/-- **The from-zero solve is below every supersolution**, at a positive charge and positive
unnormalised shares. -/
theorem chargedLfp_le_of_isSupersolution (hγ : G.IsPositiveCharge γ) (hm :
    G.IsUnnormalizedShares m)
    {y : V → ℝ} (hy : G.IsSupersolution γ m y) (R : V) : G.chargedLfp γ m R ≤ y R :=
  le_of_tendsto' (tendsto_iterate_zero_apply_of_isSupersolution hγ hm hy R) fun k =>
    iterate_zero_le_of_isSupersolution hγ hm hy k R

/-- **Given a supersolution, the from-zero solve is a fixed point**, at a positive charge and
positive unnormalised shares. -/
theorem isNonnegFixedPoint_chargedLfp_of_isSupersolution (hγ :
    G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y : V → ℝ} (hy : G.IsSupersolution γ m y) :
    G.IsNonnegFixedPoint γ m (G.chargedLfp γ m) := by
  classical
  refine ChargedSolveBracket.isNonnegFixedPoint_of_tendsto_chargedIter hγ
      hm isFair_const_univ
    (x₀ := 0) (chargedLfp_nonneg (fun R p => (hγ R p).le) fun R p => (hm R p).le) ?_
  have h := tendsto_iterate_zero_of_isSupersolution hγ hm hy
  exact h.congr fun t => (chargedIter_univ_eq_iterate G γ m 0 t).symm

/-- **Every nonnegative fixed point is the from-zero solve**, at a positive charge and
positive unnormalised shares, on every skeleton. -/
theorem chargedLfp_eq_of_isNonnegFixedPoint (hγ : G.IsPositiveCharge γ) (hm :
    G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) : G.chargedLfp γ m = Γ :=
  ChargedSolveDynamics.isNonnegFixedPoint_unique hγ hm
    (isNonnegFixedPoint_chargedLfp_of_isSupersolution hγ hm hΓ.isSupersolution) hΓ

/-- **On a productive skeleton the from-zero solve is the fixed point**, at a positive charge
and positive unnormalised shares. -/
theorem isNonnegFixedPoint_chargedLfp (hγ : G.IsPositiveCharge γ) (hm :
    G.IsUnnormalizedShares m)
    (hG : G.Productive) : G.IsNonnegFixedPoint γ m (G.chargedLfp γ m) := by
  obtain ⟨Γ, hΓ⟩ := ChargedSolveDynamics.exists_isNonnegFixedPoint hγ hm hG
  rw [chargedLfp_eq_of_isNonnegFixedPoint hγ hm hΓ]
  exact hΓ

/-- On a productive skeleton, at a positive charge and positive unnormalised shares, a state is a
nonnegative fixed point iff it is the from-zero solve. -/
theorem isNonnegFixedPoint_iff_chargedLfp_eq (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hG : G.Productive) {Γ : V → ℝ} :
    G.IsNonnegFixedPoint γ m Γ ↔ G.chargedLfp γ m = Γ :=
  ⟨chargedLfp_eq_of_isNonnegFixedPoint hγ hm,
    fun h => h ▸ isNonnegFixedPoint_chargedLfp hγ hm hG⟩

/-- **The iterates from `0` converge to the from-zero solve** on a productive skeleton, at a
positive charge and positive unnormalised shares. -/
theorem tendsto_iterate_zero_chargedLfp (hγ : G.IsPositiveCharge γ) (hm :
    G.IsUnnormalizedShares m)
    (hG : G.Productive) :
    Tendsto (fun k => (G.chargedPhiAtShares γ m)^[k] 0) atTop (𝓝 (G.chargedLfp γ m)) :=
  tendsto_iterate_zero_of_isSupersolution hγ hm
    (isNonnegFixedPoint_chargedLfp hγ hm hG).isSupersolution

/-- **The chart prices through any fixed point**: at a positive charge and positive unnormalised
shares, the chart at `m` (the pricing output read at the from-zero solve) is the pricing
output read at every nonnegative fixed point. -/
theorem chart_eq_pricingOutput {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    G.chart γ m = G.pricingOutput γ m Γ := by
  rw [chart_eq, chargedLfp_eq_of_isNonnegFixedPoint hγ hm hΓ]

/-- The solved-charge vector of a priced grammar is the from-zero solve of its own charge and
shares. -/
theorem chargedLfp_eq_solvedCharge (G : Skeleton V) (P : G.PricedGrammar) :
    G.chargedLfp P.charge P.shares = P.solvedCharge :=
  chargedLfp_eq_of_isNonnegFixedPoint P.charge_pos P.isShareVector.1 P.isFixedPoint

end ChargedLfp

open Matrix Filter in
open scoped BigOperators Topology in
open Skeleton in
/-- **The solve is nondecreasing in the charge.** Raising every charge coordinate raises the fixed
point at every rule, on a productive skeleton at positive charges and positive unnormalised
shares. -/
theorem SolveSensitivity.chargedLfp_mono_charge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsUnnormalizedShares m)
    (hle : ∀ (R : V) (p : G.Production R),
        γ R p ≤ γ' R p) (R : V) : G.chargedLfp γ m R ≤ G.chargedLfp
    γ' m R :=
  ChargedLfp.chargedLfp_le_of_isSupersolution hγ hm
    (ChargedSolveBracket.isSupersolution_of_charge_le hγ hm (fun R p => hle R p)
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm
          hG).isSupersolution) R

open Matrix Filter in
open scoped BigOperators Topology in
open Skeleton in
/-- **The solve is nonincreasing in the unnormalised shares.** Raising every share coordinate lowers
the fixed point at every rule, on a productive skeleton at a positive charge and positive
unnormalised shares. -/
theorem SolveSensitivity.chargedLfp_anti_mult {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {γ m m' : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hm' : G.IsUnnormalizedShares m')
    (hle : ∀ (R : V) (p : G.Production R),
        m R p ≤ m' R p) (R : V) : G.chargedLfp γ m' R ≤ G.chargedLfp
    γ m R := by
  have hW := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  refine ChargedLfp.chargedLfp_le_of_isSupersolution hγ hm' ⟨hW.1,
      fun S => ?_⟩ R
  exact le_trans (chargedPhiAtShares_anti_mult hm hle
    (fun _ p => ChargedSolveDynamics.prodCharge_pos hγ hW.1 p) S) (hW.2 S).le

open Filter Topology Asymptotics in
/-- **Charges monotone in a real parameter give fixed points monotone in it**: at positive
unnormalised shares, if `g ↦ γ_g` is monotone with every `γ_g` positive and `Γ_g` is a fixed
point at `γ_g` for every `g`, then `g ↦ Γ_g` is monotone. -/
theorem MaskChargeLimit.monotone {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {m : G.ProdFun} {γg : ℝ → G.ProdFun}
    {Γg : ℝ → V → ℝ} (hm : G.IsUnnormalizedShares m) (hγgpos : ∀ (g : ℝ), G.IsPositiveCharge (γg g))
    (hγgmono : Monotone γg) (hΓg : ∀ (g : ℝ),
        G.IsNonnegFixedPoint (γg g) m (Γg g)) : Monotone Γg := by
  intro a b hab R
  have hsuper : G.IsSupersolution (γg a) m (Γg b) := by
    refine ⟨(hΓg b).1, fun S => ?_⟩
    have h := G.chargedPhiAtShares_mono_charge (γ := γg a) (γ' := γg b) (m := m) (x := Γg b) hm
      (fun R p => hγgmono hab R p)
      (fun R p => ChargedSolveDynamics.prodCharge_pos (hγgpos a) (hΓg b).1 p) S
    rwa [(hΓg b).2 S] at h
  have h1 :=
      ChargedLfp.chargedLfp_le_of_isSupersolution (hγgpos a) hm hsuper R
  rwa [ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (hγgpos a)
      hm (hΓg a)] at h1

/-- **At a rule whose productions all carry the same production charge, the fixed point's value at
the rule is that value**: at a fixed point of the charged operator, a share vector and a rule. -/
theorem Skeleton.eq_of_forall_prodChargeFun_eq {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} {γ m : H.ProdFun} {Γ : V → ℝ} {y : V}
    (hfix : H.chargedPhiAtShares γ m Γ y = Γ y) (hm : H.IsShareVector m) {a : ℝ}
    (ha : ∀ (e : H.Production y), H.prodChargeFun γ Γ y e = a) : Γ y = a := by
  rw [← hfix, chargedPhiAtShares_apply]
  have hsum : ∑ p : H.Production y, m y p * (H.prodCharge γ Γ p)⁻¹ = (H.n y : ℝ) * a⁻¹ := by
    rw [← hm.2 y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [← ha p]; rfl
  have hn : (H.n y : ℝ) ≠ 0 := by exact_mod_cast (H.n_ne_zero y)
  rw [hsum, div_mul_eq_div_div, div_self hn, one_div, inv_inv]

open MeasureTheory in
open scoped ENNReal in
/-- **The fiber of a target, rule by rule.** On a productive skeleton at a positive
charge, a share vector `m` prices to the positive target `E` exactly when at every rule
`Σ_p m_p / γ_E(p) = n_R / E(R)`. -/
theorem Skeleton.chargedLfp_eq_iff_sum_div_prodChargeFun_eq {V :
    Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} (hpr : H.Productive)
    {γ m : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector m) {E : V → ℝ}
    (hE : ∀ (R : V), (0 : ℝ) < E R) : H.chargedLfp γ m = E ↔ ∀ (R : V), ∑ p,
        m R p / H.prodChargeFun γ
    E R p = (↑(H.n R) : ℝ) / E R := by
  rw [← ChargedLfp.isNonnegFixedPoint_iff_chargedLfp_eq
      hγ hm.1 hpr]
  have key : ∀ R, H.chargedPhiAtShares γ m E R = E R ↔
      ∑ p : H.Production R, m R p / H.prodChargeFun γ E R p = (H.n R : ℝ) / E R := by
    intro R
    rw [chargedPhiAtShares_apply]
    have hn : (H.n R : ℝ) ≠ 0 := by exact_mod_cast H.n_ne_zero R
    have hsum : ∑ p, m R p * (H.prodCharge γ E p)⁻¹ =
        ∑ p : H.Production R, m R p / H.prodChargeFun γ E R p := by
      simp only [div_eq_mul_inv, prodChargeFun]
    rw [hsum]
    have hER := (hE R).ne'
    constructor
    · intro h
      have hS : ∑ p : H.Production R, m R p / H.prodChargeFun γ E R p ≠ 0 := by
        intro h0
        rw [h0, div_zero] at h
        exact hER h.symm
      rw [eq_div_iff hER, ← h, mul_div_cancel₀ _ hS]
    · intro h
      rw [h, div_div_cancel₀ hn]
  exact ⟨fun h R => (key R).1 (h.2 R), fun h => ⟨fun R => (hE R).le, fun R => (key R).2 (h R)⟩⟩

end PricedGrammars
