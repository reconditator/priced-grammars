/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SecantWalkActiveCharge
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ComparisonAtInfinity
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.MeanMatrixCauchySchwarz
import PricedGrammars.Countable.TangentPotential

/-!
# The greatest solved charge, read through the secant walk

On a countable skeleton, at a positive charge `γ` and unnormalised shares `m`, let the greatest
fixed point `Γ̂` of the charged operator `Φ` be a solved charge. Then:

* `Γ̂` dies out under its own tangent map: `(D_Γ̂^n Γ̂)(R) → 0` at every rule, so `Γ̂` is the
  potential of its own tangent linearisation;
* for every solved charge `x` the secant map of `(Γ̂, x)` makes `x` die out, so the secant walk of
  `(Γ̂, x)` stops almost surely and, from every rule `s`, `x(s)/Γ̂(s)` plus the probability that
  the secant walk of `(x, Γ̂)` never stops is one;
* `Γ̂` is alone: a solved charge `x` with `Γ̂ ≤ c·x` for a finite `c`, at every rule or only
  outside a finite set of rules, is `Γ̂`; so a solved charge other than `Γ̂` has `Γ̂/x` unbounded
  along the rules.

The step behind all of it is a geometric-mean bound: every solved charge `x` satisfies
`x(R)² ≤ P_x(R)·Γ̂(R)`, `P_x` the potential `Σ_k D_x^k τ_x` of the tangent linearisation of `x`;
equivalently the harmonic part `h_x` of `x` under its own tangent map satisfies
`h_x(R)·Γ̂(R) ≤ x(R)·(Γ̂(R) − x(R))`. It is proved by induction from the top: the iterates
`Φ^N(⊤)` decrease to `Γ̂`, the iterates of the tangent affine map of `x` from zero increase to
`P_x`, and at each depth `x(R)² ≤ (T_x^{N+1} 0)(R)·Φ^N(⊤)(R)`, from a finite Cauchy–Schwarz
inequality inside each production. The statements on `Γ̂`'s own tangent map, on `Γ̂` alone and
on the gap also hold at a charge positive on the active productions of a start only, on the rules
the start reaches.

## Main results

* `ENNReal.sq_sum_le_sum_mul_sum_of_sq_le_mul` — Cauchy–Schwarz for finite sums in `[0, ∞]`:
  `r_i² ≤ f_i·g_i` for every `i` gives `(Σ r_i)² ≤ (Σ f_i)·(Σ g_i)`.
* `PricedGrammars.CountableSkeleton.prodCharge_sq_le_mul` — any charge: `y² ≤ z·w` at every rule
  gives `γ_y(p)² ≤ γ_z(p)·γ_w(p)` for the production charges at every production `p`.
* `PricedGrammars.CountableSkeleton.IsSolvedCharge.tangentConst_ne_zero` — positive charge,
  unnormalised shares: the tangent constant of a solved charge is nonzero at every rule.
* `PricedGrammars.CountableSkeleton.IsSolvedCharge.sq_le_iterate_mul_iterate_top` — positive
  charge, unnormalised shares, `x` a solved charge: `x(R)² ≤ (T_x^{N+1} 0)(R)·Φ^N(⊤)(R)` at every
  depth `N`.
* `PricedGrammars.CountableSkeleton.IsSolvedCharge.sq_le_potential_mul_gfp` — the same
  hypotheses: `x(R)² ≤ P_x(R)·Γ̂(R)` (no hypothesis on `Γ̂`).
* `PricedGrammars.CountableSkeleton.IsSolvedCharge.harmonicPart_tangentMap_mul_gfp_le` — the same
  hypotheses: `h_x(R)·Γ̂(R) ≤ x(R)·(Γ̂(R) − x(R))`.
* `PricedGrammars.CountableSkeleton.gfp_eq_potential_tangentMap`,
  `PricedGrammars.CountableSkeleton.tendsto_tangentMap_gfp_pow_smul_gfp` — positive charge,
  unnormalised shares, `Γ̂` a solved charge: `Γ̂ = P_Γ̂`, and `(D_Γ̂^n Γ̂)(R) → 0` at every rule.
* `PricedGrammars.CountableSkeleton.tendsto_secantMap_gfp_pow_smul` — the same hypotheses, `x` any
  solved charge: the powers of the secant map of `(Γ̂, x)` applied to `x` tend to zero at every
  rule.
* `PricedGrammars.CountableSkeleton.eq_gfp_of_gfp_le_smul`,
  `PricedGrammars.CountableSkeleton.eq_gfp_of_eventually_gfp_le_mul` — the same hypotheses: a
  solved charge `x` with `Γ̂ ≤ c·x`, `c` finite, at every rule or outside a finite set of rules,
  is `Γ̂`.
* `PricedGrammars.CountableSkeleton.eq_gfp_or_frequently_mul_lt_gfp` — the same hypotheses: a
  solved charge `x` is `Γ̂`, or for every finite `c` the rules with `c·x < Γ̂` form an infinite
  set.
* `PricedGrammars.CountableSkeleton.secantWalkLaw_gfp_neverStops_eq_zero` — `[Countable V]`, the
  same hypotheses, `x` any solved charge: the secant walk of `(Γ̂, x)` stops almost surely from
  every rule.
* `PricedGrammars.CountableSkeleton.div_gfp_add_secantWalkLaw_neverStops` — `[Countable V]`, the
  same hypotheses, `x` any solved charge: `x(s)/Γ̂(s)` plus the probability that the secant walk of
  `(x, Γ̂)` from `s` never stops is one, at every rule `s`.
* `PricedGrammars.CountableSkeleton.tendsto_tangentMap_gfp_pow_smul_gfp_of_isActiveCharge`,
  `PricedGrammars.CountableSkeleton.eq_gfp_of_gfp_le_mul_of_isActiveCharge`,
  `PricedGrammars.CountableSkeleton.eq_gfp_of_eventually_gfp_le_mul_of_isActiveCharge`,
  `PricedGrammars.CountableSkeleton.div_gfp_add_secantWalkLaw_neverStops_of_isActiveCharge` — the
  same at a charge positive on the active productions of a start `s`, shares unnormalised on the
  reach, `Γ̂` and `x` solved charges on the reach, on the preconditioned skeleton.

## Modeling decisions

* Vectors are in `[0, ∞]`; a solved charge is `CountableSkeleton.IsSolvedCharge` (positive, finite
  and fixed at every rule); the greatest fixed point is `OrderHom.gfp` of
  `CountableSkeleton.chargedPhiAtShares`. That it is a solved charge is a hypothesis; on a
  productive skeleton the positive rule floor gives it (`CountableSkeleton.isSolvedCharge_gfp`).
* The tangent linearisation of `x` is the affine map `z ↦ τ_x + D_x z` with
  `τ_x = CountableSkeleton.tangentConst` and `D_x = CountableSkeleton.tangentMap`; its potential is
  `NonnegKernel.potential`, its harmonic part `NonnegKernel.harmonicPart`. The secant map, the
  secant walk and its path law are `CountableSkeleton.secantMap`, `CountableSkeleton.secantWalkLaw`;
  "never stops" is `∀ n, ω n ≠ none`.
* "Outside a finite set of rules" is `∀ᶠ R in Filter.cofinite`; "the rules with `c·x < Γ̂` form an
  infinite set" is `∃ᶠ R in Filter.cofinite`.
* The forms at a charge positive on the active productions are read on `G.precondition s`, the
  vectors of `G` read on the reachable rules, as in
  `PricedGrammars.Countable.SecantWalkActiveCharge`.

## Scope

* Where the greatest fixed point is not a solved charge nothing is said, apart from the
  geometric-mean bound `x(R)² ≤ P_x(R)·Γ̂(R)` and the harmonic-part bound, which need no hypothesis
  on `Γ̂`. The least fixed point need not be a solved charge anywhere in this module.
* The path-law statement on all of `G` assumes `[Countable V]`; the form on the reach does not.
* The forms at a charge positive on the active productions say nothing at a rule the start does
  not reach.

## Tags

greatest fixed point, solved charge, uniqueness, tangent map, potential, harmonic part, secant map,
secant walk, Cauchy–Schwarz, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace ENNReal

/-- **Cauchy–Schwarz for finite sums in `[0, ∞]`**: if `r i ^ 2 ≤ f i * g i` for every `i ∈ s`,
then `(Σ r)^2 ≤ (Σ f)·(Σ g)`. -/
theorem sq_sum_le_sum_mul_sum_of_sq_le_mul {ι : Type*} (s : Finset ι) {r f g : ι → ℝ≥0∞}
    (h : ∀ i ∈ s, r i ^ 2 ≤ f i * g i) :
    (∑ i ∈ s, r i) ^ 2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  by_cases hf : ∑ i ∈ s, f i = ⊤
  · by_cases hg : ∑ i ∈ s, g i = 0
    · have hg0 : ∀ i ∈ s, g i = 0 := Finset.sum_eq_zero_iff.mp hg
      have hr0 : ∀ i ∈ s, r i = 0 := fun i hi ↦ by
        have := h i hi
        rw [hg0 i hi, mul_zero, nonpos_iff_eq_zero] at this
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      rw [Finset.sum_eq_zero hr0]; simp
    · rw [hf, ENNReal.top_mul hg]; exact le_top
  by_cases hg : ∑ i ∈ s, g i = ⊤
  · by_cases hf0 : ∑ i ∈ s, f i = 0
    · have hf0' : ∀ i ∈ s, f i = 0 := Finset.sum_eq_zero_iff.mp hf0
      have hr0 : ∀ i ∈ s, r i = 0 := fun i hi ↦ by
        have := h i hi
        rw [hf0' i hi, zero_mul, nonpos_iff_eq_zero] at this
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      rw [Finset.sum_eq_zero hr0]; simp
    · rw [hg, ENNReal.mul_top hf0]; exact le_top
  have hfi : ∀ i ∈ s, f i ≠ ⊤ := fun i hi ↦ ENNReal.sum_ne_top.1 hf i hi
  have hgi : ∀ i ∈ s, g i ≠ ⊤ := fun i hi ↦ ENNReal.sum_ne_top.1 hg i hi
  have hri : ∀ i ∈ s, r i ≠ ⊤ := fun i hi ↦ by
    intro hr
    have := h i hi
    rw [hr, ENNReal.top_pow two_ne_zero, top_le_iff] at this
    exact ENNReal.mul_ne_top (hfi i hi) (hgi i hi) this
  have key : (∑ i ∈ s, (r i).toNNReal) ^ 2 ≤
      (∑ i ∈ s, (f i).toNNReal) * ∑ i ∈ s, (g i).toNNReal :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ ↦ bot_le) (fun _ _ ↦ bot_le)
      fun i hi ↦ by
        have := h i hi
        rw [← ENNReal.coe_toNNReal (hri i hi), ← ENNReal.coe_toNNReal (hfi i hi),
          ← ENNReal.coe_toNNReal (hgi i hi)] at this
        exact_mod_cast this
  have := ENNReal.coe_le_coe.mpr key
  push_cast at this
  rwa [Finset.sum_congr rfl fun i hi ↦ ENNReal.coe_toNNReal (hri i hi),
    Finset.sum_congr rfl fun i hi ↦ ENNReal.coe_toNNReal (hfi i hi),
    Finset.sum_congr rfl fun i hi ↦ ENNReal.coe_toNNReal (hgi i hi)] at this

end ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-! ### The geometric-mean bound -/

/-- **The production charge at a geometric mean is at most the geometric mean of the production
charges**: any charge; if `y(S)² ≤ z(S)·w(S)` at every rule `S`, then `γ_y(p)² ≤ γ_z(p)·γ_w(p)` at
every production `p`. -/
theorem prodCharge_sq_le_mul (γ : ∀ R, G.Production R → ℝ≥0) {y z w : V → ℝ≥0∞}
    (h : ∀ S, y S ^ 2 ≤ z S * w S) {R : V} (p : G.Production R) :
    G.prodCharge γ y p ^ 2 ≤ G.prodCharge γ z p * G.prodCharge γ w p := by
  classical
  simp only [CountableSkeleton.prodCharge]
  have := ENNReal.sq_sum_le_sum_mul_sum_of_sq_le_mul (Finset.insertNone (G.mult R p).support)
    (r := fun o ↦ o.elim (γ R p : ℝ≥0∞) fun S ↦ (G.mult R p S : ℝ≥0∞) * y S)
    (f := fun o ↦ o.elim (γ R p : ℝ≥0∞) fun S ↦ (G.mult R p S : ℝ≥0∞) * z S)
    (g := fun o ↦ o.elim (γ R p : ℝ≥0∞) fun S ↦ (G.mult R p S : ℝ≥0∞) * w S)
    (fun o _ ↦ by
      cases o with
      | none => simp [sq]
      | some S =>
        simp only [Option.elim]
        calc ((G.mult R p S : ℝ≥0∞) * y S) ^ 2 = (G.mult R p S : ℝ≥0∞) ^ 2 * y S ^ 2 := by
              ring
          _ ≤ (G.mult R p S : ℝ≥0∞) ^ 2 * (z S * w S) := by gcongr; exact h S
          _ = _ := by ring)
  simpa [Finset.sum_insertNone] using this

/-- **One step of the geometric-mean bound**: positive charge; `y` finite at every rule and
`y(S)² ≤ z(S)·w(S)` at every rule; then `Φ(y)(R)² · Σ_p m_p/γ_z(p) ≤ (τ_y + D_y w)(R)`. -/
theorem sq_mul_tsum_le_tangentAffine (hγ : G.IsPositiveCharge γ) {y z w : V → ℝ≥0∞}
    (hyt : ∀ S, y S ≠ ⊤) (h : ∀ S, y S ^ 2 ≤ z S * w S) (R : V) :
    G.chargedPhiAtShares γ m y R ^ 2 * ∑' p, m R p / G.prodCharge γ z p ≤
      G.tangentAffine γ m y w R := by
  rw [CountableSkeleton.tangentAffine_apply_eq_tsum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  rw [mul_assoc]
  gcongr
  have hy0 : G.prodCharge γ y p ≠ 0 := (prodCharge_pos y (hγ R p)).ne'
  have hyt' : G.prodCharge γ y p ≠ ⊤ := prodCharge_ne_top γ hyt p
  have hsq0 : G.prodCharge γ y p ^ 2 ≠ 0 := pow_ne_zero 2 hy0
  have hsqt : G.prodCharge γ y p ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hyt'
  have hcs := prodCharge_sq_le_mul γ h p
  apply ENNReal.div_le_of_le_mul
  calc m R p = m R p / G.prodCharge γ y p ^ 2 * G.prodCharge γ y p ^ 2 :=
        (ENNReal.div_mul_cancel hsq0 hsqt).symm
    _ ≤ m R p / G.prodCharge γ y p ^ 2 * (G.prodCharge γ z p * G.prodCharge γ w p) := by
        gcongr
    _ = m R p / G.prodCharge γ y p ^ 2 * G.prodCharge γ w p * G.prodCharge γ z p := by ring

/-- **The tangent constant of a solved charge is nonzero** at every rule: positive charge,
unnormalised shares. -/
theorem IsSolvedCharge.tangentConst_ne_zero (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (R : V) :
    G.tangentConst γ m x R ≠ 0 := by
  classical
  rw [tangentConst_apply]
  obtain ⟨p⟩ := G.nonempty R
  intro h0
  have := (ENNReal.tsum_eq_zero.mp h0) p
  rw [congrFun hx.fixed R] at this
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hx.pos R).ne')
    (ENNReal.div_ne_zero.2 ⟨(hm R p).1.ne', ENNReal.pow_ne_top (prodCharge_ne_top γ hx.ne_top p)⟩))
    (by exact_mod_cast (hγ R p).ne') this

open NonnegKernel in
/-- **The geometric-mean bound at a finite depth**: positive charge, unnormalised shares, `x` a
solved charge; at every depth `N` and rule `R`, `x(R)² ≤ (T_x^{N+1} 0)(R)·Φ^N(⊤)(R)`, where `T_x`
is the tangent affine map `z ↦ τ_x + D_x z` of `x`. By induction on `N` from the top. -/
theorem IsSolvedCharge.sq_le_iterate_mul_iterate_top (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (N : ℕ)
    (R : V) :
    x R ^ 2 ≤ (affineOrderHom (G.tangentMap γ m x) (G.tangentConst γ m x))^[N + 1] 0 R *
      (G.chargedPhiAtShares γ m)^[N] ⊤ R := by
  set T := affineOrderHom (G.tangentMap γ m x) (G.tangentConst γ m x)
  have hT : ∀ w, T w = G.tangentAffine γ m x w := fun w ↦ by
    rw [tangentAffine_apply]; rfl
  induction N generalizing R with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Pi.top_apply]
    rw [hT, tangentAffine_apply]
    simp only [smul_zero, add_zero]
    rw [ENNReal.mul_top (hx.tangentConst_ne_zero hγ hm R)]; exact le_top
  | succ N ih =>
    set z := (G.chargedPhiAtShares γ m)^[N] ⊤
    set w := T^[N + 1] 0
    have hxz : x ≤ z := (iterate_zero_le_and_le_iterate_top γ m hx.fixed N).2
    have hstep := sq_mul_tsum_le_tangentAffine (m := m) hγ hx.ne_top (z := z) (w := w)
      (fun S ↦ by rw [mul_comm]; exact ih S) R
    rw [congrFun hx.fixed R] at hstep
    rw [Function.iterate_succ_apply' T, Function.iterate_succ_apply' (G.chargedPhiAtShares γ m),
      hT]
    set sz := ∑' p, m R p / G.prodCharge γ z p with hsz
    have hphi : G.chargedPhiAtShares γ m z R = sz⁻¹ := rfl
    rw [hphi]
    by_cases h0 : sz = 0
    · rw [h0, ENNReal.inv_zero, ENNReal.mul_top]
      · exact le_top
      · intro ht
        have : G.tangentConst γ m x R ≤ G.tangentAffine γ m x w R := by
          rw [tangentAffine_apply]; exact le_self_add
        exact hx.tangentConst_ne_zero hγ hm R (le_antisymm (ht ▸ this) bot_le)
    by_cases ht : sz = ⊤
    · exfalso
      have h1 : x R ≤ G.chargedPhiAtShares γ m z R := by
        rw [← congrFun hx.fixed R]; exact (G.chargedPhiAtShares γ m).monotone hxz R
      rw [hphi, ht, ENNReal.inv_top] at h1
      exact (hx.pos R).ne' (le_antisymm h1 bot_le)
    calc x R ^ 2 = x R ^ 2 * sz * sz⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel h0 ht, mul_one]
      _ ≤ G.tangentAffine γ m x w R * sz⁻¹ := by gcongr

open NonnegKernel in
/-- **Every solved charge is a geometric mean below the greatest fixed point**: positive charge,
unnormalised shares, `x` a solved charge; `x(R)² ≤ P_x(R)·Γ̂(R)` at every rule, with
`P_x = Σ_k D_x^k τ_x` the potential of the tangent linearisation of `x` and `Γ̂` the greatest fixed
point of the charged operator. -/
theorem IsSolvedCharge.sq_le_potential_mul_gfp (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (R : V) :
    x R ^ 2 ≤ (G.tangentMap γ m x).potential (G.tangentConst γ m x) R *
      OrderHom.gfp (G.chargedPhiAtShares γ m) R := by
  have hsol := hx.tangentConst_add_tangentMap_smul hm
  have hpx : (G.tangentMap γ m x).potential (G.tangentConst γ m x) ≤ x :=
    potential_le_of_le _ (le_of_eq hsol.symm)
  have hp0 : (G.tangentMap γ m x).potential (G.tangentConst γ m x) R ≠ 0 := by
    intro h0
    have : G.tangentConst γ m x R ≤
        (G.tangentMap γ m x).potential (G.tangentConst γ m x) R := by
      rw [potential_eq_iSup_iterate, iSup_apply]
      refine le_trans ?_ (le_iSup (fun n ↦ (affineOrderHom (G.tangentMap γ m x)
        (G.tangentConst γ m x))^[n] 0 R) 1)
      simp [affineOrderHom_apply]
    exact hx.tangentConst_ne_zero hγ hm R (le_antisymm (h0 ▸ this) bot_le)
  have hpt : (G.tangentMap γ m x).potential (G.tangentConst γ m x) R ≠ ⊤ :=
    ne_top_of_le_ne_top (hx.ne_top R) (hpx R)
  rw [gfp_eq_iInf_iterate_top, iInf_apply, ENNReal.mul_iInf_of_ne hp0 hpt]
  refine le_iInf fun N ↦ (hx.sq_le_iterate_mul_iterate_top hγ hm N R).trans ?_
  gcongr
  rw [potential_eq_iSup_iterate, iSup_apply]
  exact le_iSup (fun n ↦ (affineOrderHom (G.tangentMap γ m x)
    (G.tangentConst γ m x))^[n] 0 R) (N + 1)

/-- **What a solved charge delivers at infinity is at most `x(Γ̂ − x)/Γ̂`**: positive charge,
unnormalised shares, `x` a solved charge; the harmonic part `h_x` of `x` under its own tangent map
satisfies `h_x(R)·Γ̂(R) ≤ x(R)·(Γ̂(R) − x(R))` at every rule, `Γ̂` the greatest fixed point. -/
theorem IsSolvedCharge.harmonicPart_tangentMap_mul_gfp_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (R : V) :
    (G.tangentMap γ m x).harmonicPart x R * OrderHom.gfp (G.chargedPhiAtShares γ m) R ≤
      x R * (OrderHom.gfp (G.chargedPhiAtShares γ m) R - x R) := by
  set g := OrderHom.gfp (G.chargedPhiAtShares γ m) R
  set P := (G.tangentMap γ m x).potential (G.tangentConst γ m x) R
  set h := (G.tangentMap γ m x).harmonicPart x R
  have hsum : P + h = x R :=
    congrFun (NonnegKernel.potential_add_harmonicPart (hx.tangentConst_add_tangentMap_smul hm)) R
  have hxt := hx.ne_top R
  have hPt : P ≠ ⊤ := ne_top_of_le_ne_top hxt (hsum ▸ le_self_add)
  have hh : h = x R - P := by
    rw [← hsum, ENNReal.add_sub_cancel_left hPt]
  have hsq := hx.sq_le_potential_mul_gfp hγ hm R
  by_cases hg : g = ⊤
  · have hx0 := (hx.pos R).ne'
    rw [hg, ENNReal.top_sub hxt, ENNReal.mul_top hx0]; exact le_top
  rw [hh, ENNReal.sub_mul fun _ _ ↦ hg, ENNReal.mul_sub fun _ _ ↦ hxt, ← sq]
  exact tsub_le_tsub_left hsq _

/-! ### The greatest dies out under its own tangent map -/

/-- **The greatest fixed point is the potential of its own tangent linearisation**: positive
charge, unnormalised shares, `Γ̂` a solved charge; `Γ̂ = Σ_k D_Γ̂^k τ_Γ̂`. -/
theorem gfp_eq_potential_tangentMap (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hT : G.IsSolvedCharge γ m (OrderHom.gfp (G.chargedPhiAtShares γ m))) :
    OrderHom.gfp (G.chargedPhiAtShares γ m) =
      (G.tangentMap γ m (OrderHom.gfp (G.chargedPhiAtShares γ m))).potential
        (G.tangentConst γ m (OrderHom.gfp (G.chargedPhiAtShares γ m))) := by
  set g := OrderHom.gfp (G.chargedPhiAtShares γ m)
  have hpx : (G.tangentMap γ m g).potential (G.tangentConst γ m g) ≤ g :=
    NonnegKernel.potential_le_of_le _ (le_of_eq (hT.tangentConst_add_tangentMap_smul hm).symm)
  funext S
  refine le_antisymm ?_ (hpx S)
  have h := hT.sq_le_potential_mul_gfp hγ hm S
  rw [sq] at h
  exact (ENNReal.mul_le_mul_iff_left (hT.pos S).ne' (hT.ne_top S)).mp h

/-- **The greatest fixed point dies out under its own tangent map**: positive charge, unnormalised
shares, `Γ̂` a solved charge; `(D_Γ̂^n Γ̂)(R) → 0` at every rule `R`. -/
theorem tendsto_tangentMap_gfp_pow_smul_gfp (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m)
    (hT : G.IsSolvedCharge γ m (OrderHom.gfp (G.chargedPhiAtShares γ m))) (R : V) :
    Tendsto (fun n ↦ (G.tangentMap γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)) ^ n •
      OrderHom.gfp (G.chargedPhiAtShares γ m)) R) atTop (𝓝 0) :=
  (hT.eq_potential_tangentMap_iff hm).mp (gfp_eq_potential_tangentMap hγ hm hT) R

/-- **The secant map of the greatest and any solved charge makes the solved charge die out**:
positive charge, unnormalised shares, `Γ̂` a solved charge, `x` any solved charge; the powers of
the secant map of `(Γ̂, x)` applied to `x` tend to zero at every rule. By the Cauchy–Schwarz
inequality for the powers of mean matrices, between the tangent maps at `Γ̂` and at `x`. -/
theorem tendsto_secantMap_gfp_pow_smul (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m)
    (hT : G.IsSolvedCharge γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)))
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (R : V) :
    Tendsto (fun n ↦ (G.secantMap γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)) x ^ n • x) R)
      atTop (𝓝 0) := by
  set Γ := OrderHom.gfp (G.chargedPhiAtShares γ m) with hΓdef
  have hΓfix : G.chargedPhiAtShares γ m Γ = Γ := hT.fixed
  have hQ : ∀ R (p : G.Production R), ∃ ρ : ℝ≥0∞, ρ ≠ 0 ∧ ρ ≠ ⊤ ∧
      G.secantRow γ m Γ x R p * ρ ≤
        G.chargedPhiAtShares γ m Γ R ^ 2 * (m R p / G.prodCharge γ Γ p ^ 2) ∧
      G.secantRow γ m Γ x R p * ρ⁻¹ ≤
        G.chargedPhiAtShares γ m x R ^ 2 * (m R p / G.prodCharge γ x p ^ 2) := by
    intro R p
    have ga0 : G.prodCharge γ Γ p ≠ 0 := (prodCharge_pos Γ (hγ R p)).ne'
    have gat : G.prodCharge γ Γ p ≠ ⊤ := prodCharge_ne_top γ hT.ne_top p
    have gb0 : G.prodCharge γ x p ≠ 0 := (prodCharge_pos x (hγ R p)).ne'
    have gbt : G.prodCharge γ x p ≠ ⊤ := prodCharge_ne_top γ hx.ne_top p
    set a := Γ R / G.prodCharge γ Γ p with ha
    set b := x R / G.prodCharge γ x p with hb
    have a0 : a ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(hT.pos R).ne', gat⟩
    have at' : a ≠ ⊤ := ENNReal.div_ne_top (hT.ne_top R) ga0
    have b0 : b ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(hx.pos R).ne', gbt⟩
    have bt : b ≠ ⊤ := ENNReal.div_ne_top (hx.ne_top R) gb0
    refine ⟨a * b⁻¹, mul_ne_zero a0 (ENNReal.inv_ne_zero.mpr bt),
      ENNReal.mul_ne_top at' (ENNReal.inv_ne_top.mpr b0), le_of_eq ?_, le_of_eq ?_⟩
    · rw [congrFun hΓfix R]
      have e : Γ R ^ 2 * (m R p / G.prodCharge γ Γ p ^ 2) = m R p * a ^ 2 := by
        rw [ha]; simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
      rw [e]
      calc G.secantRow γ m Γ x R p * (a * b⁻¹) = m R p * a ^ 2 * (b * b⁻¹) := by
            simp only [secantRow, ← ha, ← hb]; ring
        _ = m R p * a ^ 2 := by rw [ENNReal.mul_inv_cancel b0 bt, mul_one]
    · rw [congrFun hx.fixed R]
      have e : x R ^ 2 * (m R p / G.prodCharge γ x p ^ 2) = m R p * b ^ 2 := by
        rw [hb]; simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
      rw [e, ENNReal.mul_inv (Or.inl a0) (Or.inl at'), inv_inv]
      calc G.secantRow γ m Γ x R p * (a⁻¹ * b) = m R p * b ^ 2 * (a * a⁻¹) := by
            simp only [secantRow, ← ha, ← hb]; ring
        _ = m R p * b ^ 2 := by rw [ENNReal.mul_inv_cancel a0 at', mul_one]
  have hle : x ≤ Γ := OrderHom.le_gfp _ (le_of_eq hx.fixed.symm)
  have hexc : NonnegKernel.IsExcessive (G.tangentMap γ m x) x :=
    NonnegKernel.isExcessive_of_eq (hx.tangentConst_add_tangentMap_smul hm)
  have hb : ∀ n, (G.tangentMap γ m x ^ n • x) R ≤ x R := fun n ↦ by
    simpa using hexc.antitone_pow_smul (Nat.zero_le n) R
  have hJ0 := tendsto_tangentMap_gfp_pow_smul_gfp hγ hm hT R
  have hJ : Tendsto (fun n ↦ (G.tangentMap γ m Γ ^ n • x) R) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ0 (fun _ ↦ bot_le)
      fun n ↦ NonnegKernel.smul_mono_right _ hle R
  rw [ENNReal.tendsto_nhds_zero] at hJ ⊢
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun n ↦ hεt ▸ le_top
  have X0 : x R ≠ 0 := (hx.pos R).ne'
  have Xt : x R ≠ ⊤ := hx.ne_top R
  set t := x R * ε⁻¹ with ht
  have t0 : t ≠ 0 := mul_ne_zero X0 (ENNReal.inv_ne_zero.mpr hεt)
  have tt : t ≠ ⊤ := ENNReal.mul_ne_top Xt (ENNReal.inv_ne_top.mpr hε.ne')
  have htX : t⁻¹ * x R = ε := by
    rw [ht, ENNReal.mul_inv (Or.inl X0) (Or.inl Xt), inv_inv]
    calc (x R)⁻¹ * ε * x R = ε * ((x R)⁻¹ * x R) := by ring
      _ = ε := by rw [ENNReal.inv_mul_cancel X0 Xt, mul_one]
  have hε' : 0 < ε * t⁻¹ := ENNReal.mul_pos hε.ne' (ENNReal.inv_ne_zero.mpr tt)
  filter_upwards [hJ (ε * t⁻¹) hε'] with n hn
  have h2 := two_mul_meanMatrix_pow_smul_le _ _ (G.secantRow γ m Γ x) hQ x n t0 tt R
  have h3 : t * (G.meanMatrix (fun R p ↦ G.chargedPhiAtShares γ m Γ R ^ 2 *
      (m R p / G.prodCharge γ Γ p ^ 2)) ^ n • x) R ≤ ε := by
    have : G.meanMatrix (fun R p ↦ G.chargedPhiAtShares γ m Γ R ^ 2 *
      (m R p / G.prodCharge γ Γ p ^ 2)) = G.tangentMap γ m Γ := by
      ext R S; simp [meanMatrix, tangentMap_apply]
    rw [this]
    calc t * (G.tangentMap γ m Γ ^ n • x) R ≤ t * (ε * t⁻¹) := by gcongr
      _ = ε * (t * t⁻¹) := by ring
      _ = ε := by rw [ENNReal.mul_inv_cancel t0 tt, mul_one]
  have h4 : t⁻¹ * (G.meanMatrix (fun R p ↦ G.chargedPhiAtShares γ m x R ^ 2 *
      (m R p / G.prodCharge γ x p ^ 2)) ^ n • x) R ≤ ε := by
    have : G.meanMatrix (fun R p ↦ G.chargedPhiAtShares γ m x R ^ 2 *
      (m R p / G.prodCharge γ x p ^ 2)) = G.tangentMap γ m x := by
      ext R S; simp [meanMatrix, tangentMap_apply]
    rw [this]
    calc t⁻¹ * (G.tangentMap γ m x ^ n • x) R ≤ t⁻¹ * x R := by gcongr; exact hb n
      _ = ε := htX
  have h5 : 2 * (G.secantMap γ m Γ x ^ n • x) R ≤ 2 * ε := by
    calc 2 * (G.secantMap γ m Γ x ^ n • x) R ≤ ε + ε := h2.trans (add_le_add h3 h4)
      _ = 2 * ε := (two_mul ε).symm
  have h6 : (2 : ℝ≥0∞)⁻¹ * (2 * (G.secantMap γ m Γ x ^ n • x) R) ≤ 2⁻¹ * (2 * ε) := by
    gcongr
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
    one_mul] at h6

/-! ### The greatest is alone -/

/-- **The greatest is alone**: positive charge, unnormalised shares, the greatest fixed point `Γ̂`
a solved charge; a solved charge `x` with `Γ̂ ≤ c·x` for a finite `c` is `Γ̂`. -/
theorem eq_gfp_of_gfp_le_smul (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hT : G.IsSolvedCharge γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)))
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : OrderHom.gfp (G.chargedPhiAtShares γ m) ≤ c • x) :
    x = OrderHom.gfp (G.chargedPhiAtShares γ m) := by
  set Γ := OrderHom.gfp (G.chargedPhiAtShares γ m)
  set M := G.secantMap γ m Γ x
  obtain ⟨h1, h2⟩ := potential_add_harmonicPart_secantMap_pair hγ hT hx
  have hhΓ : M.harmonicPart Γ = 0 := by
    have hexc : M.IsExcessive Γ := by
      have e := secantConst_add_secantMap_smul (m := m) hγ hx hT
      rw [secantConst_comm, secantMap_comm] at e
      exact NonnegKernel.isExcessive_of_eq e.symm
    refine (NonnegKernel.harmonicPart_eq_zero_iff_tendsto hexc).mpr fun R ↦ ?_
    have hc' := ENNReal.Tendsto.const_mul (tendsto_secantMap_gfp_pow_smul hγ hm hT hx R)
      (a := c) (Or.inr hc)
    rw [mul_zero] at hc'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc' (fun _ ↦ bot_le)
      fun n ↦ ?_
    calc (M ^ n • Γ) R ≤ (M ^ n • (c • x)) R := NonnegKernel.smul_mono_right _ h R
      _ = c * (M ^ n • x) R := by rw [smul_comm, Pi.smul_apply, smul_eq_mul]
  have hle : x ≤ Γ := OrderHom.le_gfp _ (le_of_eq hx.fixed.symm)
  have h1' := h1
  change M.potential _ + M.harmonicPart Γ = Γ at h1'
  rw [hhΓ, add_zero] at h1'
  refine le_antisymm hle ?_
  calc Γ = M.potential (G.secantConst γ m Γ x) := h1'.symm
    _ ≤ M.potential (G.secantConst γ m Γ x) + M.harmonicPart x := le_self_add
    _ = x := h2

/-- **The greatest is alone, read at infinity**: positive charge, unnormalised shares, the greatest
fixed point `Γ̂` a solved charge; a solved charge `x` with `Γ̂(R) ≤ c·x(R)` for a finite `c` at
every rule outside a finite set is `Γ̂`. By comparison at infinity. -/
theorem eq_gfp_of_eventually_gfp_le_mul (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m)
    (hT : G.IsSolvedCharge γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)))
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ᶠ R in cofinite, OrderHom.gfp (G.chargedPhiAtShares γ m) R ≤ c * x R) :
    x = OrderHom.gfp (G.chargedPhiAtShares γ m) := by
  set c' := max c 1 with hc'
  have hc'0 : c' ≠ 0 := (zero_lt_one.trans_le (le_max_right c 1)).ne'
  have hc't : c' ≠ ⊤ := max_ne_top hc ENNReal.one_ne_top
  have ha : c'⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (le_max_right c 1)
  have hev : ∀ᶠ R in cofinite, c'⁻¹ * OrderHom.gfp (G.chargedPhiAtShares γ m) R ≤ x R :=
    h.mono fun R hR ↦ by
      rw [mul_comm, ← div_eq_mul_inv]
      exact ENNReal.div_le_of_le_mul
        (hR.trans (by rw [mul_comm]; gcongr; exact le_max_left c 1))
  have hall := mul_le_of_eventually_mul_le (exists_pos_of_isPositiveCharge hγ) hm hT.fixed.ge
    hT.ne_top hx.fixed.le (fun R ↦ (hx.pos R).ne') ha hev
  refine eq_gfp_of_gfp_le_smul hγ hm hT hx hc't fun R ↦ ?_
  have h1 := hall R
  rw [mul_comm, ← div_eq_mul_inv] at h1
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact (ENNReal.div_le_iff hc'0 hc't).mp h1

/-- **A solved charge other than the greatest falls unboundedly below it**: positive charge,
unnormalised shares, the greatest fixed point `Γ̂` a solved charge, `x` a solved charge; either
`x = Γ̂`, or for every finite `c` the rules where `c·x < Γ̂` form an infinite set. -/
theorem eq_gfp_or_frequently_mul_lt_gfp (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m)
    (hT : G.IsSolvedCharge γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)))
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) :
    x = OrderHom.gfp (G.chargedPhiAtShares γ m) ∨
      ∀ c : ℝ≥0∞, c ≠ ⊤ →
        ∃ᶠ R in cofinite, c * x R < OrderHom.gfp (G.chargedPhiAtShares γ m) R := by
  by_cases h : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      ∀ᶠ R in cofinite, OrderHom.gfp (G.chargedPhiAtShares γ m) R ≤ c * x R
  · obtain ⟨c, hc, hev⟩ := h
    exact Or.inl (eq_gfp_of_eventually_gfp_le_mul hγ hm hT hx hc hev)
  · refine Or.inr fun c hc ↦ ?_
    rw [Filter.Frequently]
    intro hev
    exact h ⟨c, hc, hev.mono fun R hR ↦ not_lt.mp hR⟩

/-! ### The gap measured from the greatest -/

/-- **The secant walk from the greatest stops almost surely**: `[Countable V]`, positive charge,
unnormalised shares, the greatest fixed point `Γ̂` a solved charge, `x` any solved charge; from
every rule `s` the secant walk of `(Γ̂, x)` never stops with probability zero. -/
theorem secantWalkLaw_gfp_neverStops_eq_zero [Countable V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m)
    (hT : G.IsSolvedCharge γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)))
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (s : V) :
    G.secantWalkLaw γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)) x s
      {ω | ∀ n, ω n ≠ none} = 0 := by
  set Γ := OrderHom.gfp (G.chargedPhiAtShares γ m)
  obtain ⟨-, hB, -, -⟩ := secantWalkLaw_pair hγ hx hT s
  have hharm : (G.secantMap γ m x Γ).harmonicPart x = 0 := by
    have hexc : (G.secantMap γ m x Γ).IsExcessive x := by
      have e := secantConst_add_secantMap_smul (m := m) hγ hT hx
      rw [secantConst_comm, secantMap_comm] at e
      exact NonnegKernel.isExcessive_of_eq e.symm
    refine (NonnegKernel.harmonicPart_eq_zero_iff_tendsto hexc).mpr fun R ↦ ?_
    rw [secantMap_comm]
    exact tendsto_secantMap_gfp_pow_smul hγ hm hT hx R
  have hpot := (potential_add_harmonicPart_secantMap_pair (m := m) hγ hx hT).1
  rw [hharm, add_zero] at hpot
  rw [hpot, ENNReal.div_self (hx.pos s).ne' (hx.ne_top s)] at hB
  have : (1 : ℝ≥0∞) + G.secantWalkLaw γ m Γ x s {ω | ∀ n, ω n ≠ none} = 1 + 0 := by
    rw [hB, add_zero]
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp this

/-- **The gap measured from the greatest**: `[Countable V]`, positive charge, unnormalised shares,
the greatest fixed point `Γ̂` a solved charge, `x` any solved charge; at every rule `s`,
`x(s)/Γ̂(s)` plus the probability that the secant walk of `(x, Γ̂)` from `s` never stops is one. -/
theorem div_gfp_add_secantWalkLaw_neverStops [Countable V] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m)
    (hT : G.IsSolvedCharge γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)))
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (s : V) :
    x s / OrderHom.gfp (G.chargedPhiAtShares γ m) s +
      G.secantWalkLaw γ m x (OrderHom.gfp (G.chargedPhiAtShares γ m)) s
        {ω | ∀ n, ω n ≠ none} = 1 := by
  obtain ⟨-, -, -, hD⟩ := secantWalkLaw_pair hγ hx hT s
  rw [hD, secantWalkLaw_gfp_neverStops_eq_zero hγ hm hT hx s, mul_zero, add_zero]

/-! ### At a charge positive on the active productions -/

/-- **The greatest dies out under its own tangent map, at a charge positive on the active
productions**: shares unnormalised on the reach of `s`, the greatest fixed point `Γ̂` a solved
charge on the reach; on the preconditioned skeleton the powers of the tangent map at `Γ̂` applied
to `Γ̂` tend to zero at every reachable rule. -/
theorem tendsto_tangentMap_gfp_pow_smul_gfp_of_isActiveCharge {s : V}
    (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hT : G.IsSolvedChargeOnReach s γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)))
    {R : V} (hR : G.Reach s R) :
    Tendsto (fun n ↦ ((G.precondition s).tangentMap (fun R p ↦ γ R.1 p) (fun R p ↦ m R.1 p)
      (OrderHom.gfp (G.chargedPhiAtShares γ m) ∘ Subtype.val) ^ n •
        (OrderHom.gfp (G.chargedPhiAtShares γ m) ∘ Subtype.val)) ⟨R, hR⟩) atTop (𝓝 0) := by
  have hT' := isSolvedCharge_precondition_iff.2 hT
  rw [← gfp_precondition] at hT' ⊢
  exact tendsto_tangentMap_gfp_pow_smul_gfp (isPositiveCharge_precondition_iff.2 hγ)
    (isUnnormalizedShares_precondition_iff.2 hm) hT' ⟨R, hR⟩

/-- **The greatest is alone on the reach, at a charge positive on the active productions**: shares
unnormalised on the reach of `s`, the greatest fixed point `Γ̂` and `x` solved charges on the
reach; if `Γ̂(R) ≤ c·x(R)` at every reachable rule for a finite `c`, then `x = Γ̂` at every
reachable rule. -/
theorem eq_gfp_of_gfp_le_mul_of_isActiveCharge {s : V} (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hT : G.IsSolvedChargeOnReach s γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)))
    {x : V → ℝ≥0∞} (hx : G.IsSolvedChargeOnReach s γ m x) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ R, G.Reach s R → OrderHom.gfp (G.chargedPhiAtShares γ m) R ≤ c * x R) :
    ∀ R, G.Reach s R → x R = OrderHom.gfp (G.chargedPhiAtShares γ m) R := by
  have hT' := isSolvedCharge_precondition_iff.2 hT
  rw [← gfp_precondition] at hT'
  have heq := eq_gfp_of_gfp_le_smul (isPositiveCharge_precondition_iff.2 hγ)
    (isUnnormalizedShares_precondition_iff.2 hm) hT' (isSolvedCharge_precondition_iff.2 hx) hc
    (by rw [gfp_precondition]; exact fun R ↦ h R.1 R.2)
  rw [gfp_precondition] at heq
  exact fun R hR ↦ congrFun heq ⟨R, hR⟩

/-- **The greatest is alone on the reach, read at infinity, at a charge positive on the active
productions**: shares unnormalised on the reach of `s`, the greatest fixed point `Γ̂` and `x` solved
charges on the reach; if `Γ̂(R) ≤ c·x(R)` for a finite `c` at every reachable rule outside a finite
set, then `x = Γ̂` at every reachable rule. -/
theorem eq_gfp_of_eventually_gfp_le_mul_of_isActiveCharge {s : V} (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hT : G.IsSolvedChargeOnReach s γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)))
    {x : V → ℝ≥0∞} (hx : G.IsSolvedChargeOnReach s γ m x) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ᶠ R in cofinite, G.Reach s R → OrderHom.gfp (G.chargedPhiAtShares γ m) R ≤ c * x R) :
    ∀ R, G.Reach s R → x R = OrderHom.gfp (G.chargedPhiAtShares γ m) R := by
  have hT' := isSolvedCharge_precondition_iff.2 hT
  rw [← gfp_precondition] at hT'
  have hev : ∀ᶠ R : {R : V // G.Reach s R} in cofinite,
      OrderHom.gfp ((G.precondition s).chargedPhiAtShares (fun R p ↦ γ R.1 p)
        (fun R p ↦ m R.1 p)) R ≤ c * (x ∘ Subtype.val) R := by
    rw [gfp_precondition]
    exact (Subtype.val_injective.tendsto_cofinite.eventually h).mono fun R hR ↦ hR R.2
  have heq := eq_gfp_of_eventually_gfp_le_mul (isPositiveCharge_precondition_iff.2 hγ)
    (isUnnormalizedShares_precondition_iff.2 hm) hT' (isSolvedCharge_precondition_iff.2 hx) hc
    hev
  rw [gfp_precondition] at heq
  exact fun R hR ↦ congrFun heq ⟨R, hR⟩

/-- **The gap measured from the greatest, at a charge positive on the active productions**: shares
unnormalised on the reach of `s`, the greatest fixed point `Γ̂` and `x` solved charges on the
reach; at every reachable rule `R`, `x(R)/Γ̂(R)` plus the probability that the secant walk of
`(x, Γ̂)` on the preconditioned skeleton never stops from `R` is one. -/
theorem div_gfp_add_secantWalkLaw_neverStops_of_isActiveCharge {s : V}
    (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hT : G.IsSolvedChargeOnReach s γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)))
    {x : V → ℝ≥0∞} (hx : G.IsSolvedChargeOnReach s γ m x) {R : V} (hR : G.Reach s R) :
    x R / OrderHom.gfp (G.chargedPhiAtShares γ m) R +
      (G.precondition s).secantWalkLaw (fun R p ↦ γ R.1 p) (fun R p ↦ m R.1 p)
        (x ∘ Subtype.val) (OrderHom.gfp (G.chargedPhiAtShares γ m) ∘ Subtype.val) ⟨R, hR⟩
        {ω | ∀ n, ω n ≠ none} = 1 := by
  have hT' := isSolvedCharge_precondition_iff.2 hT
  rw [← gfp_precondition] at hT'
  have h := div_gfp_add_secantWalkLaw_neverStops (isPositiveCharge_precondition_iff.2 hγ)
    (isUnnormalizedShares_precondition_iff.2 hm) hT' (isSolvedCharge_precondition_iff.2 hx)
    ⟨R, hR⟩
  rw [gfp_precondition] at h
  exact h

end CountableSkeleton

end PricedGrammars
