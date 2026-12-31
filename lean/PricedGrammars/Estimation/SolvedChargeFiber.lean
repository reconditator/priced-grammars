/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.Calculus.LogExpansion
import PricedGrammars.Estimation.MomentMapDerivative

/-!
# The fiber of the solved charges, rule by rule

On a productive skeleton, at a positive charge, fix a positive state `E`. The logits `η` whose
solved charges are `E` (the solution fiber of the moment map over `E`) are cut out rule by rule:
`Γ̄(η) = E` exactly when `E` is the fixed point of the charged operator at the softmax shares of
`η`, and at a rule `R` that fixed point equation reads

  `Σ_p (γ_E(p)⁻¹ − E(R)⁻¹)·exp(η_p) = 0`,

with `γ_E(p)` the production charges at `E`. The coefficients `γ_E(p)⁻¹ − E(R)⁻¹` depend on `E`
only; they all vanish at a rule whose production charges at `E` are equal (when `E` is itself a
fixed point), and the equation of that rule is then empty. At a rule with unequal production charges
the equation is solved for one chosen production (the pivot) by a logarithm, which gives a
projection of the logits onto the fiber that moves one coordinate per rule.

## Main definitions

* `Skeleton.fiberCoeff` — `γ_E(p)⁻¹ − E(R)⁻¹`.
* `Skeleton.fiberDefect` — `Σ_p (γ_E(p)⁻¹ − E(R)⁻¹)·exp(η_p)`, one number per rule.
* `Skeleton.fiberRatio` — `1 − (defect of R)·exp(−η_piv)/(coefficient of the pivot)`.
* `Skeleton.fiberProjection` — the logits with the pivot coordinate of every rule moved by
  the logarithm of the ratio.

## Main results

* `Skeleton.momentMap_eq_iff_fiberDefect_eq_zero` — `Γ̄(η) = E` iff every defect vanishes.
* `Skeleton.fiberDefect_gaugeShift` — gauge equivariance of the defect.
* `Skeleton.fiberDefect_fiberProjection` — the projection makes the defect of a rule vanish where
  its ratio is positive and its pivot coefficient is nonzero or its coefficients all vanish.
* `Skeleton.fiberCoeff_eq_zero_iff` — the coefficients of a rule all vanish iff its production
  charges at a nonnegative fixed point `E`, at share-normalized shares, are equal.
* `Skeleton.exists_norm_fiberProjection_sub_le` — on a productive skeleton, at a positive charge
  with continuous solved charges, near a fiber point the projection moves the logits by at most a
  constant times the solved-charge residual (a local error bound).
* `Skeleton.exists_fiber_not_isGaugeShift` — on a productive skeleton at a positive charge, where
  some rule has a free direction, fiber points that are not gauge shifts of a given one lie
  arbitrarily near it.

## Modeling decisions

* **The pivot is an argument** (`piv : ∀ R, H.Production R`); the useful choice, a production with a
  nonzero coefficient wherever there is one, exists on a skeleton
  (`exists_fiberPivot`).
* **No division by a vanishing coefficient.** The ratio multiplies by the inverse of the pivot's
  coefficient; at a rule whose coefficients all vanish the defect is `0` and the ratio is `1`, so
  the projection does not move that rule.
* **Pricing coordinates.** Logits are read through the softmax, and the moment map
  is the from-zero solve at the softmax shares; nothing here edits a probability row.

## Scope

The fiber over a state, its rule-by-rule equations, the pivot projection and its
local error bound. Gauge equivariance is stated for the defect only, not for the ratio or the
projection. No statement about the rank of the Jacobian or about an iteration is made here.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (H : Skeleton V)

/-! ### The rule equations of the fiber -/

/-- **The fiber coefficient** of a production `p` of a rule `R` at a state `E`: `γ_E(p)⁻¹ − E(R)⁻¹`,
with `γ_E(p)` the production charge of `p` at a charge `γ` and the state `E`. JUNK VALUE: an inverse
at `γ_E(p) = 0` or `E(R) = 0` enters as `0`. -/
noncomputable def fiberCoeff (γ : H.ProdFun) (E : V → ℝ) : H.ProdFun :=
  fun R p => (H.prodChargeFun γ E R p)⁻¹ - (E R)⁻¹

/-- **The fiber defect** of logits `η` at a state `E`: at every rule,
`Σ_p (γ_E(p)⁻¹ − E(R)⁻¹)·exp(η_p)`, with `γ_E(p)` the production charge of `p` at `E`. -/
noncomputable def fiberDefect (γ : H.ProdFun) (E : V → ℝ) (η : H.ProdFun) : V → ℝ :=
  fun R => ∑ p : H.Production R, H.fiberCoeff γ E R p * Real.exp (η R p)

variable {H}

/-- **The fixed-point equation at one rule, in the logits.** At a rule, a positive state `E`
satisfies the fixed-point equation of the charged operator at the softmax shares of `η` exactly when
the fiber defect of the rule vanishes. Here `γ` is a positive charge. -/
theorem chargedPhiAtShares_softmaxShare_eq_iff {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ)
    {E : V → ℝ} (hE : ∀ R, 0 < E R) (η : H.ProdFun) {R : V} :
    H.chargedPhiAtShares γ (H.softmaxShare η) E R = E R ↔ H.fiberDefect γ E η R = 0 := by
  have hnR : H.n R ≠ 0 := (H.n_ne_zero R)
  have hne : Nonempty (H.Production R) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hnR)
  have hn : (0 : ℝ) < H.n R := by exact_mod_cast Nat.pos_of_ne_zero hnR
  set Z := ∑ q : H.Production R, Real.exp (η R q) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
  set T := ∑ p : H.Production R, Real.exp (η R p) * (H.prodChargeFun γ E R p)⁻¹ with hT
  have hw : ∀ p : H.Production R, 0 < H.prodChargeFun γ E R p :=
    fun p => H.prodChargeFun_pos_of_nonneg hγ (fun S => (hE S).le) R p
  have hTpos : 0 < T := Finset.sum_pos (fun p _ => mul_pos (Real.exp_pos _) (inv_pos.mpr (hw p)))
    Finset.univ_nonempty
  have hsum : ∑ p : H.Production R, H.softmaxShare η R p * (H.prodCharge γ E p)⁻¹ = H.n R / Z * T
      := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [softmaxShare, prodChargeFun]
    ring
  have hdef : H.fiberDefect γ E η R = T - (E R)⁻¹ * Z := by
    rw [fiberDefect, hT, hZ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [fiberCoeff]
    ring
  rw [chargedPhiAtShares, hsum, hdef]
  have hER := hE R
  constructor
  · intro h
    have h' : (H.n R : ℝ) = E R * (H.n R / Z * T) := by
      rw [← h, div_mul_cancel₀]
      positivity
    field_simp at h' ⊢
    nlinarith [h']
  · intro h
    have h' : T = (E R)⁻¹ * Z := sub_eq_zero.mp h
    rw [h']
    field_simp

/-- **The fiber of the solved charges, rule by rule.** On a productive skeleton, at a
positive charge and a positive state `E`, the solved charges of the
logits `η` equal `E` exactly when every fiber defect vanishes. -/
theorem momentMap_eq_iff_fiberDefect_eq_zero (hprod : H.Productive)
    {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) {E : V → ℝ} (hE : ∀ R, 0 < E R)
    (η : H.ProdFun) : H.momentMap γ η = E ↔ H.fiberDefect γ E η = 0 := by
  rw [momentMap_eq,
      ← ChargedLfp.isNonnegFixedPoint_iff_chargedLfp_eq hγ
    (H.softmaxShare_pos η) hprod, funext_iff]
  constructor
  · intro h R
    exact (chargedPhiAtShares_softmaxShare_eq_iff hγ hE η).mp (h.2 R)
  · intro h
    exact ⟨fun R => (hE R).le, fun R => (chargedPhiAtShares_softmaxShare_eq_iff hγ hE η).mpr
      (h R)⟩

/-- The fiber defect of the logits at their own solved charges vanishes. Here `H` is productive and
`γ` a positive charge. -/
theorem fiberDefect_momentMap (hprod : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) : H.fiberDefect γ (H.momentMap γ η) η = 0 := by
  refine (momentMap_eq_iff_fiberDefect_eq_zero hprod hγ ?_ η).mp rfl
  intro R
  obtain ⟨p⟩ : Nonempty (H.Production R) :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (H.n_ne_zero R))
  exact chargedLfp_softmaxShare_pos hprod hγ η p

/-- A gauge shift multiplies the fiber defect of a rule by `exp` of the shift. -/
theorem fiberDefect_gaugeShift (γ : H.ProdFun) (E : V → ℝ) (η : H.ProdFun) (c : V → ℝ)
    (R : V) : H.fiberDefect γ E (H.gaugeShift η c) R =
      Real.exp (c R) * H.fiberDefect γ E η R := by
  rw [fiberDefect, fiberDefect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [gaugeShift_apply, Real.exp_add]
  ring

/-- **The coefficients of a rule vanish iff its production charges are equal.** If `E` is a
nonnegative fixed point of the charged operator at share-normalized shares, then all fiber
coefficients of a rule vanish exactly when all its production charges at `E` are equal. -/
theorem fiberCoeff_eq_zero_iff {γ m : H.ProdFun}
    (hmn : H.IsShareNormalized m) {E : V → ℝ}
    (hfix : H.IsNonnegFixedPoint γ m E) {R : V} :
    (∀ p, H.fiberCoeff γ E R p = 0) ↔
      ∀ p q : H.Production R, H.prodChargeFun γ E R p = H.prodChargeFun γ E R q := by
  constructor
  · intro h p q
    have hp := h p
    have hq := h q
    simp only [fiberCoeff, sub_eq_zero] at hp hq
    have := hp.trans hq.symm
    exact inv_injective this
  · intro h p
    have hnR : H.n R ≠ 0 := (H.n_ne_zero R)
    obtain ⟨q₀⟩ : Nonempty (H.Production R) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hnR)
    have hfixR := hfix.2 R
    rw [chargedPhiAtShares] at hfixR
    have hsum : ∑ p : H.Production R, m R p * (H.prodCharge γ E p)⁻¹ =
        (H.n R : ℝ) * (H.prodChargeFun γ E R q₀)⁻¹ := by
      have : ∀ p : H.Production R, m R p * (H.prodCharge γ E p)⁻¹ =
          m R p * (H.prodChargeFun γ E R q₀)⁻¹ := fun p => by
        rw [← h p q₀]
        rfl
      rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.sum_mul, hmn R]
    rw [hsum] at hfixR
    have hn : (H.n R : ℝ) ≠ 0 := by exact_mod_cast hnR
    have hER : E R = H.prodChargeFun γ E R q₀ := by
      rw [← hfixR]
      field_simp
    simp only [fiberCoeff, h p q₀, hER, sub_self]

/-- **A useful pivot exists** on a skeleton: a production at every rule, with a
nonzero fiber coefficient wherever the rule has one. -/
theorem exists_fiberPivot (γ : H.ProdFun) (E : V → ℝ) :
    ∃ piv : ∀ R, H.Production R, ∀ R, (∃ p, H.fiberCoeff γ E R p ≠ 0) →
      H.fiberCoeff γ E R (piv R) ≠ 0 := by
  classical
  have hne : ∀ R, Nonempty (H.Production R) := fun R =>
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (H.n_ne_zero R))
  refine ⟨fun R => if h : ∃ p, H.fiberCoeff γ E R p ≠ 0 then h.choose else (hne R).some,
    fun R h => ?_⟩
  simp only [dif_pos h]
  exact h.choose_spec

/-! ### The pivot projection -/

variable (H)

/-- **The fiber ratio** of a rule at logits `η`, pivot `piv`:
`1 − (defect of R)·exp(−η_{piv R})·(coefficient of the pivot)⁻¹`. It is `1` at a rule whose
defect vanishes, and at a rule whose pivot coefficient vanishes (Lean's `0⁻¹ = 0`). -/
noncomputable def fiberRatio (γ : H.ProdFun) (E : V → ℝ) (piv : ∀ R, H.Production R) (η : H.ProdFun)
    (R : V) : ℝ :=
  1 - H.fiberDefect γ E η R * Real.exp (-η R (piv R)) * (H.fiberCoeff γ E R (piv R))⁻¹

open Classical in
/-- **The pivot projection** of logits `η`: the pivot coordinate of every rule is moved by the
logarithm of the fiber ratio of the rule; every other coordinate is kept. At a rule with a positive
ratio, whose pivot coefficient is nonzero or whose coefficients all vanish, the defect of the result
vanishes (`fiberDefect_fiberProjection`). JUNK VALUE: at a ratio that is not positive the logarithm
is Lean's `Real.log`, `ln |x|` with `0` at `0`. -/
noncomputable def fiberProjection (γ : H.ProdFun) (E : V → ℝ) (piv : ∀ R, H.Production R)
    (η : H.ProdFun) : H.ProdFun :=
  fun R p => η R p + if p = piv R then Real.log (H.fiberRatio γ E piv η R) else 0

variable {H}

/-- Off the pivot the projection keeps the coordinate. -/
theorem fiberProjection_of_ne {γ : H.ProdFun} {E : V → ℝ} {piv : ∀ R, H.Production R}
    (η : H.ProdFun) {R : V} {p : H.Production R} (hp : p ≠ piv R) :
    H.fiberProjection γ E piv η R p = η R p := by
  simp [fiberProjection, hp]

/-- At the pivot the projection adds the logarithm of the ratio. -/
theorem fiberProjection_piv {γ : H.ProdFun} {E : V → ℝ} {piv : ∀ R, H.Production R}
    (η : H.ProdFun) (R : V) :
    H.fiberProjection γ E piv η R (piv R) = η R (piv R) + Real.log (H.fiberRatio γ E piv η R) := by
  simp [fiberProjection]

/-- Where every defect vanishes the projection does not move the logits. -/
theorem fiberProjection_eq_self {γ : H.ProdFun} {E : V → ℝ} {piv : ∀ R, H.Production R}
    {η : H.ProdFun} (h : H.fiberDefect γ E η = 0) : H.fiberProjection γ E piv η = η := by
  funext R p
  have hr : H.fiberRatio γ E piv η R = 1 := by
    rw [fiberRatio, show H.fiberDefect γ E η R = 0 from congrFun h R]
    ring
  simp [fiberProjection, hr]

/-- **The projection lands on the fiber**: at a rule whose pivot coefficient is nonzero, or whose
coefficients all vanish, a positive ratio makes the defect of the projected logits vanish. -/
theorem fiberDefect_fiberProjection {γ : H.ProdFun} {E : V → ℝ} {piv : ∀ R, H.Production R}
    (η : H.ProdFun) {R : V} (hpiv : H.fiberCoeff γ E R (piv R) ≠ 0 ∨
      ∀ p, H.fiberCoeff γ E R p = 0) (hpos : 0 < H.fiberRatio γ E piv η R) :
    H.fiberDefect γ E (H.fiberProjection γ E piv η) R = 0 := by
  classical
  rcases hpiv with ha | ha
  · have hdiff : H.fiberDefect γ E (H.fiberProjection γ E piv η) R - H.fiberDefect γ E η R =
        H.fiberCoeff γ E R (piv R) * Real.exp (η R (piv R)) *
          (H.fiberRatio γ E piv η R - 1) := by
      rw [fiberDefect, fiberDefect, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single (piv R)]
      · rw [fiberProjection_piv, Real.exp_add, Real.exp_log hpos]
        ring
      · intro p _ hp
        rw [fiberProjection_of_ne η hp, sub_self]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hratio : H.fiberRatio γ E piv η R - 1 =
        -(H.fiberDefect γ E η R * Real.exp (-η R (piv R)) *
          (H.fiberCoeff γ E R (piv R))⁻¹) := by
      rw [fiberRatio]
      ring
    rw [hratio] at hdiff
    have he : Real.exp (η R (piv R)) * Real.exp (-η R (piv R)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have : H.fiberDefect γ E (H.fiberProjection γ E piv η) R =
        H.fiberDefect γ E η R - H.fiberDefect γ E η R *
          (H.fiberCoeff γ E R (piv R) * (H.fiberCoeff γ E R (piv R))⁻¹) *
          (Real.exp (η R (piv R)) * Real.exp (-η R (piv R))) := by
      linear_combination hdiff
    rw [this, mul_inv_cancel₀ ha, he]
    ring
  · rw [fiberDefect]
    exact Finset.sum_eq_zero fun p _ => by rw [ha p, zero_mul]

/-! ### Smoothness -/

variable (H) in
/-- The fiber defect is smooth in the logits. -/
theorem contDiff_fiberDefect (γ : H.ProdFun) (E : V → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (H.fiberDefect γ E) := by
  refine contDiff_pi.mpr fun R => ?_
  simp only [fiberDefect]
  exact ContDiff.sum fun p _ => contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_pi.1 (contDiff_pi.1 contDiff_id R) p))

variable (H) in
/-- The fiber ratio of a rule is smooth in the logits. -/
theorem contDiff_fiberRatio (γ : H.ProdFun) (E : V → ℝ) (piv : ∀ R, H.Production R) (R : V)
    {n : WithTop ℕ∞} : ContDiff ℝ n (fun η => H.fiberRatio γ E piv η R) := by
  simp only [fiberRatio]
  exact contDiff_const.sub (((contDiff_pi.1 (contDiff_fiberDefect H γ E) R).mul
    (Real.contDiff_exp.comp (contDiff_pi.1 (contDiff_pi.1 contDiff_id R) (piv R)).neg)).mul
      contDiff_const)

/-- **The pivot projection is smooth at logits whose fiber ratios are all positive.** -/
theorem contDiffAt_fiberProjection {γ : H.ProdFun} {E : V → ℝ} {piv : ∀ R, H.Production R}
    {η : H.ProdFun} (hpos : ∀ R, 0 < H.fiberRatio γ E piv η R) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (H.fiberProjection γ E piv) η := by
  classical
  refine contDiffAt_pi.mpr fun R => contDiffAt_pi.mpr fun p => ?_
  simp only [fiberProjection]
  refine (contDiff_pi.1 (contDiff_pi.1 contDiff_id R) p).contDiffAt.add ?_
  by_cases hp : p = piv R
  · simp only [hp, if_true]
    exact ((contDiff_fiberRatio H γ E piv R).contDiffAt).log (hpos R).ne'
  · simp only [hp, if_false]
    exact contDiffAt_const

/-- The pivot projection is continuous at logits whose fiber ratios are all positive. -/
theorem continuousAt_fiberProjection {γ : H.ProdFun} {E : V → ℝ} {piv : ∀ R, H.Production R}
    {η : H.ProdFun} (hpos : ∀ R, 0 < H.fiberRatio γ E piv η R) :
    ContinuousAt (H.fiberProjection γ E piv) η :=
  (contDiffAt_fiberProjection (n := 0) hpos).continuousAt

/-- At a positive charge the fiber defect is smooth jointly in the logits and the state, at all
logits and every positive state. -/
theorem contDiffAt_fiberDefect_prod {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) (η : H.ProdFun)
    {E : V → ℝ} (hE : ∀ R, 0 < E R) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun z : H.ProdFun × (V → ℝ) => H.fiberDefect γ z.2 z.1) (η, E) := by
  have hw : ∀ R p, 0 < H.prodChargeFun γ E R p :=
    fun R p => H.prodChargeFun_pos_of_nonneg hγ (fun S => (hE S).le) R p
  refine contDiffAt_pi.mpr fun R => ?_
  simp only [fiberDefect, fiberCoeff]
  refine ContDiffAt.sum fun p _ => ?_
  have h2 : ContDiff ℝ n (fun z : H.ProdFun × (V → ℝ) => z.2) := contDiff_snd
  have hpw : ContDiff ℝ n (fun z : H.ProdFun × (V → ℝ) => H.prodChargeFun γ z.2 R p) := by
    have : (fun z : H.ProdFun × (V → ℝ) => H.prodChargeFun γ z.2 R p) =
        fun z => γ R p + ∑ S, (H.mult R p S : ℝ) * z.2 S := by
      funext z
      rw [prodChargeFun_apply]
    rw [this]
    exact contDiff_const.add (ContDiff.sum fun S _ => contDiff_const.mul (contDiff_pi.1 h2 S))
  refine ((hpw.contDiffAt.inv (hw R p).ne').sub
    ((contDiff_pi.1 h2 R).contDiffAt.inv (hE R).ne')).mul ?_
  exact (Real.contDiff_exp.comp
    (contDiff_pi.1 (contDiff_pi.1 (contDiff_fst (E := H.ProdFun) (F := V → ℝ)) R) p)).contDiffAt

/-- **A local error bound for the fiber.** On a productive skeleton, at a positive
charge with continuous solved charges, near logits `ηtrue` the pivot projection onto the fiber
over `E = Γ̄(ηtrue)` has ratios at least `1/2` and moves the logits by at most a constant times the
solved-charge residual `‖Γ̄(η) − E‖`. -/
theorem exists_norm_fiberProjection_sub_le (hprod : H.Productive)
    {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hW : Continuous (H.momentMap γ))
    (ηtrue : H.ProdFun) (piv : ∀ R, H.Production R) :
    ∃ r > 0, ∃ K ≥ 0, ∀ η, dist η ηtrue < r →
      (∀ R, 1 / 2 ≤ H.fiberRatio γ (H.momentMap γ ηtrue) piv η R) ∧
      ‖H.fiberProjection γ (H.momentMap γ ηtrue) piv η - η‖ ≤
        K * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ := by
  set E := H.momentMap γ ηtrue with hEdef
  have hpos : ∀ η : H.ProdFun, ∀ R, 0 < H.momentMap γ η R := fun η R => by
    obtain ⟨p⟩ : Nonempty (H.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (H.n_ne_zero R))
    exact chargedLfp_softmaxShare_pos hprod hγ η p
  have hE : ∀ R, 0 < E R := hpos ηtrue
  obtain ⟨K₁, t, ht, hlip⟩ :=
    (contDiffAt_fiberDefect_prod hγ ηtrue hE (n := 1)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  set A : ℝ := ∑ R, Real.exp (-ηtrue R (piv R) + 1) * |(H.fiberCoeff γ E R (piv R))⁻¹| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun R _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hAR : ∀ R, Real.exp (-ηtrue R (piv R) + 1) * |(H.fiberCoeff γ E R (piv R))⁻¹| ≤ A :=
    fun R => Finset.single_le_sum (f := fun R => Real.exp (-ηtrue R (piv R) + 1) *
      |(H.fiberCoeff γ E R (piv R))⁻¹|) (fun R _ => mul_nonneg (Real.exp_pos _).le
        (abs_nonneg _)) (Finset.mem_univ R)
  set ε₂ : ℝ := min ε (1 / (2 * ((K₁ : ℝ) * A + 1))) with hε₂
  have hε₂pos : 0 < ε₂ := lt_min hε (by positivity)
  obtain ⟨δ, hδ, hδW⟩ := Metric.continuousAt_iff.mp hW.continuousAt ε₂ hε₂pos
  refine ⟨min (min ε δ) 1, lt_min (lt_min hε hδ) one_pos, 2 * (K₁ * A), by positivity,
    fun η hη => ?_⟩
  have hηε : dist η ηtrue < ε := lt_of_lt_of_le hη ((min_le_left _ _).trans (min_le_left _ _))
  have hηδ : dist η ηtrue < δ := lt_of_lt_of_le hη ((min_le_left _ _).trans (min_le_right _ _))
  have hη1 : dist η ηtrue < 1 := lt_of_lt_of_le hη (min_le_right _ _)
  have hWd : dist (H.momentMap γ η) E < ε₂ := hδW hηδ
  have he : ‖H.solvedChargeResidual γ E η‖ = dist (H.momentMap γ η) E := by
    rw [dist_eq_norm]
    congr 1
  -- the defect is Lipschitz in the solved charges
  have hG : ‖H.fiberDefect γ E η‖ ≤ K₁ * ‖H.solvedChargeResidual γ E η‖ := by
    have h1 : (η, E) ∈ t := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hηε)
    have h2 : (η, H.momentMap γ η) ∈ t := hball (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hηε (lt_of_lt_of_le hWd (min_le_left _ _)))
    have h := hlip.norm_sub_le h1 h2
    simp only at h
    rw [fiberDefect_momentMap hprod hγ, sub_zero] at h
    refine h.trans (le_of_eq ?_)
    rw [he, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    rw [max_eq_right (norm_nonneg _), dist_eq_norm, norm_sub_rev]
  have hsmall : (K₁ : ℝ) * A * ‖H.solvedChargeResidual γ E η‖ ≤ 1 / 2 := by
    rw [he]
    have h1 : dist (H.momentMap γ η) E ≤ 1 / (2 * ((K₁ : ℝ) * A + 1)) :=
      hWd.le.trans (min_le_right _ _)
    have hKA : 0 ≤ (K₁ : ℝ) * A := mul_nonneg K₁.coe_nonneg hA0
    calc (K₁ : ℝ) * A * dist (H.momentMap γ η) E
        ≤ ((K₁ : ℝ) * A + 1) * (1 / (2 * ((K₁ : ℝ) * A + 1))) :=
          mul_le_mul (by linarith) h1 dist_nonneg (by linarith)
      _ = 1 / 2 := by field_simp
  -- the ratio is near one
  have hratio : ∀ R, |H.fiberRatio γ E piv η R - 1| ≤ K₁ * A
      * ‖H.solvedChargeResidual γ E η‖ := by
    intro R
    have hexp : Real.exp (-η R (piv R)) ≤ Real.exp (-ηtrue R (piv R) + 1) := by
      refine Real.exp_le_exp.mpr ?_
      have h := (norm_le_pi_norm (η - ηtrue) R).trans (le_of_eq (dist_eq_norm η ηtrue).symm)
      have h' := (norm_le_pi_norm ((η - ηtrue) R) (piv R)).trans h
      rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply] at h'
      have := neg_abs_le (η R (piv R) - ηtrue R (piv R))
      linarith
    have hGR : |H.fiberDefect γ E η R| ≤ K₁ * ‖H.solvedChargeResidual γ E η‖ :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (H.fiberDefect γ E η) R).trans hG
    rw [fiberRatio, sub_sub_cancel_left, abs_neg, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc |H.fiberDefect γ E η R| * Real.exp (-η R (piv R)) *
          |(H.fiberCoeff γ E R (piv R))⁻¹|
        ≤ (K₁ * ‖H.solvedChargeResidual γ E η‖) *
            (Real.exp (-ηtrue R (piv R) + 1) * |(H.fiberCoeff γ E R (piv R))⁻¹|) := by
          rw [mul_assoc]
          exact mul_le_mul hGR (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
            (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
            (mul_nonneg K₁.coe_nonneg (norm_nonneg _))
      _ ≤ (K₁ * ‖H.solvedChargeResidual γ E η‖) * A :=
          mul_le_mul_of_nonneg_left (hAR R) (mul_nonneg K₁.coe_nonneg (norm_nonneg _))
      _ = K₁ * A * ‖H.solvedChargeResidual γ E η‖ := by ring
  have hhalf : ∀ R, 1 / 2 ≤ H.fiberRatio γ E piv η R := fun R => by
    have := hratio R
    have := (abs_le.mp (this.trans hsmall)).1
    linarith
  refine ⟨hhalf, ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun R => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
  classical
  by_cases hp : p = piv R
  · subst hp
    rw [fiberProjection_piv, add_sub_cancel_left]
    refine (Real.abs_log_le_two_mul_abs_sub_one (hhalf R)).trans ?_
    have := hratio R
    nlinarith
  · rw [fiberProjection_of_ne η hp, sub_self, abs_zero]
    positivity

/-! ### Fibre points that are not gauge shifts -/

/-- For a pivot whose coefficient is nonzero wherever its rule has a nonzero one
(`exists_fiberPivot` gives one), the fiber coefficients of a rule are nonzero at the pivot, or zero
throughout the rule. -/
theorem fiberCoeff_piv_ne_zero_or {γ : H.ProdFun} {E : V → ℝ} {piv : ∀ R, H.Production R}
    (hpiv : ∀ R, (∃ p, H.fiberCoeff γ E R p ≠ 0) → H.fiberCoeff γ E R (piv R) ≠ 0) (R : V) :
    H.fiberCoeff γ E R (piv R) ≠ 0 ∨ ∀ p, H.fiberCoeff γ E R p = 0 := by
  by_cases h : ∃ p, H.fiberCoeff γ E R p ≠ 0
  · exact Or.inl (hpiv R h)
  · push Not at h
    exact Or.inr h

/-- **Fibre points that are not gauge shifts lie arbitrarily near.** On a productive skeleton, at a
positive charge with `E = Γ̄(ηtrue)`, let some rule `R₀` have a free direction in the fiber: at
least two productions with all fiber coefficients zero (equal production charges), or at least three
productions. Then every neighbourhood of `ηtrue` contains logits with solved charges `E` that are
not a gauge shift of `ηtrue`. -/
theorem exists_fiber_not_isGaugeShift (hprod : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (ηtrue : H.ProdFun) {R₀ : V}
    (hR₀ : (2 ≤ H.n R₀ ∧ ∀ p, H.fiberCoeff γ (H.momentMap γ ηtrue) R₀ p = 0) ∨ 3 ≤ H.n R₀) :
    ∀ N ∈ 𝓝 ηtrue, ∃ η ∈ N, H.momentMap γ η = H.momentMap γ ηtrue ∧
      ¬ H.IsGaugeShift ηtrue η := by
  classical
  intro N hN
  set E := H.momentMap γ ηtrue with hEdef
  have hE : ∀ R, 0 < E R := fun R => by
    obtain ⟨p⟩ : Nonempty (H.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (H.n_ne_zero R))
    exact chargedLfp_softmaxShare_pos hprod hγ ηtrue p
  obtain ⟨piv, hpiv⟩ := exists_fiberPivot γ E
  -- two distinct productions of `R₀` that the projection keeps
  obtain ⟨q, r', hqr, hq, hr'⟩ : ∃ q r' : H.Production R₀, q ≠ r' ∧
      (∀ η, H.fiberProjection γ E piv η R₀ q = η R₀ q) ∧
      (∀ η, H.fiberProjection γ E piv η R₀ r' = η R₀ r') := by
    rcases hR₀ with ⟨h2, hzero⟩ | h3
    · obtain ⟨q, r', hqr⟩ := Fintype.exists_pair_of_one_lt_card (α := H.Production R₀)
        (by change 1 < H.n R₀; omega)
      have hkeep : ∀ (η : H.ProdFun) (p : H.Production R₀),
          H.fiberProjection γ E piv η R₀ p = η R₀ p := fun η p => by
        have hX : H.fiberRatio γ E piv η R₀ = 1 := by
          rw [fiberRatio, hzero (piv R₀), inv_zero, mul_zero, sub_zero]
        simp [fiberProjection, hX]
      exact ⟨q, r', hqr, fun η => hkeep η q, fun η => hkeep η r'⟩
    · have hcard : 1 < (Finset.univ.erase (piv R₀)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        change 1 < H.n R₀ - 1
        omega
      obtain ⟨q, hq, r', hr', hqr⟩ := Finset.one_lt_card.mp hcard
      exact ⟨q, r', hqr, fun η => fiberProjection_of_ne η (Finset.ne_of_mem_erase hq),
        fun η => fiberProjection_of_ne η (Finset.ne_of_mem_erase hr')⟩
  -- the perturbation along `q`
  set u : H.ProdFun := Sigma.curry (Pi.single (⟨R₀, q⟩ : Σ R, H.Production R) (1 : ℝ)) with hudef
  have hu_q : u R₀ q = 1 := by simp [hudef, Sigma.curry]
  have hu_r : u R₀ r' = 0 := by
    have : (⟨R₀, r'⟩ : Σ R, H.Production R) ≠ ⟨R₀, q⟩ := fun h => hqr (sigma_mk_injective h).symm
    simp [hudef, Sigma.curry, this]
  have hdef0 : H.fiberDefect γ E ηtrue = 0 := fiberDefect_momentMap hprod hγ ηtrue
  have hX1 : ∀ R, H.fiberRatio γ E piv ηtrue R = 1 := fun R => by
    rw [fiberRatio, show H.fiberDefect γ E ηtrue R = 0 from congrFun hdef0 R]
    ring
  have hline : Continuous fun t : ℝ => ηtrue + t • u := by fun_prop
  set f : ℝ → H.ProdFun := fun t => H.fiberProjection γ E piv (ηtrue + t • u) with hfdef
  have hf0 : f 0 = ηtrue := by
    simp only [hfdef, zero_smul, add_zero]
    exact fiberProjection_eq_self hdef0
  have hcont : ContinuousAt f 0 := by
    refine ContinuousAt.comp (g := H.fiberProjection γ E piv) ?_ hline.continuousAt
    simp only [zero_smul, add_zero]
    exact continuousAt_fiberProjection fun R => by rw [hX1 R]; exact one_pos
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ R, 0 < H.fiberRatio γ E piv (ηtrue + t • u) R) ∧ f t ∈ N := by
    refine (eventually_all.mpr fun R => ?_).and ?_
    · have hc : ContinuousAt (fun t : ℝ => H.fiberRatio γ E piv (ηtrue + t • u) R) 0 :=
        ((contDiff_fiberRatio H γ E piv R (n := 0)).continuous.comp hline).continuousAt
      have h0 : (fun t : ℝ => H.fiberRatio γ E piv (ηtrue + t • u) R) 0 = 1 := by
        simp only [zero_smul, add_zero]
        exact hX1 R
      exact hc.eventually (lt_mem_nhds (by rw [h0]; exact one_pos))
    · exact hcont (by rw [hf0]; exact hN)
  obtain ⟨t, ⟨hpos, hN'⟩, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℝ))
  refine ⟨f t, hN', ?_, ?_⟩
  · refine (momentMap_eq_iff_fiberDefect_eq_zero hprod hγ hE (f t)).mpr (funext fun R => ?_)
    exact fiberDefect_fiberProjection _ (fiberCoeff_piv_ne_zero_or hpiv R) (hpos R)
  · rintro ⟨c, hc⟩
    have h1 := congrFun (congrFun hc R₀) q
    have h2 := congrFun (congrFun hc R₀) r'
    simp only [hfdef, hq, hr', gaugeShift_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu_q,
      hu_r] at h1 h2
    exact ht0 (Set.mem_singleton_iff.mpr (by linarith))

end Skeleton

end PricedGrammars
