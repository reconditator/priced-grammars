/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.SolvedChargeFiber
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.LogitChartAnalytic
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Estimation.ResidualJacobianRank

/-!
# A smooth chart of the solution fiber on the gauge quotient

At an admissible grammar, on either arm, fix logits `ηtrue` and the target solved charges
`E = Γ̄(ηtrue)`. Suppose every rule reachable from the start with at least two productions is of
one of two kinds: its productions carry one charge and one multiset of references (then the
values through its productions are equal at every state), or two of its productions carry
different values at `E`. Then on a gauge-invariant neighbourhood `U` of `ηtrue` the residual
Jacobian has constant rank `r`, the number of rules of the second kind, and the gauge-fixed slice of
the solution fiber `{η : Γ̄(η) = E}` inside `U` is the image of a smooth embedding of `ℝ^d`,
`d = Σ_R (n_R − 1) − r`.

The fiber is cut out rule by rule (`SolvedChargeFiber`): the equation of a rule of the first kind
is empty, and the equation of a rule of the second kind is solved for its pivot coordinate by a
logarithm. The chart moves the free coordinates — every production except an anchor of each rule
and, at a rule of the second kind, its pivot — in a box around the gauge-fixed representative of
`ηtrue`, reparametrised onto the whole line by the arctangent; it solves each rule's pivot and
fixes the gauge. The differences of logits to the anchors are a continuous left inverse, which
gives injectivity of the derivative and the embedding.

## Main definitions

* `Skeleton.gaugeCenter` — the gauge-fixed representative of logits: every rule shifted to
  zero sum.

## Main results

* `Skeleton.exists_fiber_chart` — the chart, on a productive skeleton at a
  positive charge.
* `Skeleton.cutIf_fiber_chart` — at an admissible grammar, on either arm, with the
  constant rank of the residual Jacobian.

## Modeling decisions

* **The gauge quotient is the gauge-fixed slice** (logits summing to zero at every rule), one
  representative per gauge orbit, a linear copy of the quotient.
* **A submanifold of dimension `d`** is read as the image of a smooth map of
  `EuclideanSpace ℝ (Fin d)` with injective derivative everywhere that is a topological
  embedding; the neighbourhood is chosen together with the map.

## Scope

Local statements near `ηtrue`; the box and the neighbourhood are small and not described beyond
what the statements say.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ContDiff

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-! ### The gauge-fixed representative -/

variable (H) in
/-- **The gauge-fixed representative** of logits `η`: every rule shifted by minus its mean, so that
its entries sum to zero. -/
noncomputable def gaugeCenter (η : H.ProdFun) : H.ProdFun :=
  H.gaugeShift η fun R => -(∑ q : H.Production R, η R q) / H.n R

/-- The gauge-fixed representative of logits is gauge-fixed: its entries sum to zero at every rule.
-/
theorem isGaugeFixed_gaugeCenter (η : H.ProdFun) : H.IsGaugeFixed (H.gaugeCenter η) := by
  intro R
  simp only [gaugeCenter, gaugeShift_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  change ∑ q : H.Production R, η R q + (H.n R : ℝ) * (-(∑ q : H.Production R, η R q) / H.n R) = 0
  have h : (H.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (H.n_ne_zero R)
  field_simp
  ring

/-- The gauge-fixed representative does not see the gauge: logits and their gauge shifts have the
same one. -/
theorem gaugeCenter_gaugeShift (η : H.ProdFun) (c : V → ℝ) :
    H.gaugeCenter (H.gaugeShift η c) = H.gaugeCenter η := by
  funext R p
  simp only [gaugeCenter, gaugeShift_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  change η R p + c R + -(∑ q : H.Production R, η R q + (H.n R : ℝ) * c R) / H.n R =
    η R p + -(∑ q : H.Production R, η R q) / H.n R
  have hp : (H.n R : ℝ) ≠ 0 := by
    have : 0 < H.n R := Fintype.card_pos_iff.mpr ⟨p⟩
    exact_mod_cast this.ne'
  field_simp
  ring

/-- The from-zero solve does not see the passage from logits to their gauge-fixed representative. -/
theorem momentMap_gaugeCenter (γ η : H.ProdFun) :
    H.momentMap γ (H.gaugeCenter η) = H.momentMap γ η :=
  momentMap_gaugeShift _ γ η _

/-- A gauge-fixed vector is its own representative. -/
theorem gaugeCenter_of_isGaugeFixed {η : H.ProdFun} (h : H.IsGaugeFixed η) :
    H.gaugeCenter η = η := by
  funext R p
  simp [gaugeCenter, h R]

/-- The gauge-fixed representative is a continuous linear image of the logits, hence smooth. -/
theorem contDiff_gaugeCenter {n : WithTop ℕ∞} : ContDiff ℝ n (H.gaugeCenter) := by
  refine contDiff_pi.mpr fun R => contDiff_pi.mpr fun p => ?_
  simp only [gaugeCenter, gaugeShift_apply]
  have hc : ∀ q : H.Production R, ContDiff ℝ n (fun η : H.ProdFun => η R q) :=
    fun q => contDiff_pi.1 (contDiff_pi.1 contDiff_id R) q
  exact (hc p).add ((ContDiff.sum fun q _ => hc q).neg.div_const _)

/-! ### The pivot equation -/

/-- The projection keeps every coordinate other than a pivot with a nonzero coefficient. -/
theorem fiberProjection_eq_of_imp {γ : H.ProdFun} {E : V → ℝ} {piv : ∀ R, H.Production R}
    (η : H.ProdFun) {R : V} {p : H.Production R}
    (hp : H.fiberCoeff γ E R (piv R) ≠ 0 → p ≠ piv R) :
    H.fiberProjection γ E piv η R p = η R p := by
  by_cases ha : H.fiberCoeff γ E R (piv R) = 0
  · have hX : H.fiberRatio γ E piv η R = 1 := by
      rw [fiberRatio, ha, inv_zero, mul_zero, sub_zero]
    classical
    simp [fiberProjection, hX]
  · exact fiberProjection_of_ne η (hp ha)

/-- **The pivot equation has at most one solution.** Two logit vectors with vanishing defect at a
rule whose pivot coefficient is nonzero, agreeing off the pivot, agree at the pivot. -/
theorem eq_piv_of_fiberDefect_eq_zero {γ : H.ProdFun} {E : V → ℝ} {piv : ∀ R, H.Production R}
    {R : V} (ha : H.fiberCoeff γ E R (piv R) ≠ 0) {y y' : H.ProdFun}
    (hy : H.fiberDefect γ E y R = 0) (hy' : H.fiberDefect γ E y' R = 0)
    (hoff : ∀ p, p ≠ piv R → y R p = y' R p) : y R (piv R) = y' R (piv R) := by
  have hdiff : H.fiberDefect γ E y R - H.fiberDefect γ E y' R =
      H.fiberCoeff γ E R (piv R) * (Real.exp (y R (piv R)) - Real.exp (y' R (piv R))) := by
    rw [fiberDefect, fiberDefect, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single (piv R)]
    · ring
    · intro p _ hp
      rw [hoff p hp, sub_self]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hy, hy', sub_zero] at hdiff
  have := (mul_eq_zero.mp hdiff.symm).resolve_left ha
  exact Real.exp_injective (sub_eq_zero.mp this)

/-- **An anchor off the pivot.** At logits whose fiber defects all vanish, one can choose a
production at every rule, the anchor, that differs from the pivot at every rule whose pivot
coefficient is nonzero. -/
theorem exists_anchor {γ : H.ProdFun} {E : V → ℝ} (piv : ∀ R, H.Production R)
    {η : H.ProdFun} (hη : H.fiberDefect γ E η = 0) :
    ∃ qs : ∀ R, H.Production R, ∀ R, H.fiberCoeff γ E R (piv R) ≠ 0 → qs R ≠ piv R := by
  classical
  have hne : ∀ R, Nonempty (H.Production R) := fun R =>
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (H.n_ne_zero R))
  have hex : ∀ R, H.fiberCoeff γ E R (piv R) ≠ 0 → ∃ q, q ≠ piv R := by
    intro R ha
    by_contra hall
    push Not at hall
    have h0 := congrFun hη R
    rw [Pi.zero_apply, fiberDefect, Finset.sum_eq_single (piv R)] at h0
    · exact (mul_ne_zero ha (Real.exp_pos _).ne') h0
    · intro p _ hp
      exact absurd (hall p) hp
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨fun R => if h : H.fiberCoeff γ E R (piv R) ≠ 0 then (hex R h).choose
    else (hne R).some, fun R h => ?_⟩
  simp only [dif_pos h]
  exact (hex R h).choose_spec

/-! ### The chart -/

open Classical in
/-- **A smooth chart of the gauge-fixed fiber.** On a productive skeleton, at a
positive charge, with target `E = Γ̄(ηtrue)`, a pivot `piv` (nonzero coefficient wherever a rule
has one) and anchors `qs` off the pivots with nonzero coefficient: there are an open,
gauge-invariant `U ∋ ηtrue` and a smooth map `ψ` of the Euclidean space of the free coordinates
(every production except the anchor, and except the pivot where its coefficient is nonzero), with
injective derivative everywhere, a topological embedding, whose image is the gauge-fixed slice of
the fiber inside `U`. -/
theorem exists_fiber_chart (hprod : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (ηtrue : H.ProdFun) (piv : ∀ R, H.Production R)
    (hpiv : ∀ R, (∃ p, H.fiberCoeff γ (H.momentMap γ ηtrue) R p ≠ 0) →
      H.fiberCoeff γ (H.momentMap γ ηtrue) R (piv R) ≠ 0)
    (qs : ∀ R, H.Production R)
    (hqs : ∀ R, H.fiberCoeff γ (H.momentMap γ ηtrue) R (piv R) ≠ 0 → qs R ≠ piv R) :
    ∃ U : Set H.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧ (∀ η c, η ∈ U → H.gaugeShift η c ∈ U) ∧
      ∃ ψ : EuclideanSpace ℝ (Σ R, {p : H.Production R // p ≠ qs R ∧
          (H.fiberCoeff γ (H.momentMap γ ηtrue) R (piv R) ≠ 0 → p ≠ piv R)}) → H.ProdFun,
        ContDiff ℝ ∞ ψ ∧ (∀ x, Function.Injective (fderiv ℝ ψ x)) ∧ IsEmbedding ψ ∧
        Set.range ψ = {η | η ∈ U ∧ H.IsGaugeFixed η ∧
          H.momentMap γ η = H.momentMap γ ηtrue} := by
  classical
  set E := H.momentMap γ ηtrue with hEdef
  set a := H.fiberCoeff γ E with hadef
  set Free : ∀ R, H.Production R → Prop := fun R p => p ≠ qs R ∧ (a R (piv R) ≠ 0 → p ≠ piv R)
    with hFree
  have hE : ∀ R, 0 < E R := fun R => by
    obtain ⟨p⟩ : Nonempty (H.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (H.n_ne_zero R))
    exact chargedLfp_softmaxShare_pos hprod hγ ηtrue p
  have hfib : ∀ η, H.momentMap γ η = E ↔ H.fiberDefect γ E η = 0 :=
    momentMap_eq_iff_fiberDefect_eq_zero hprod hγ hE
  -- the base point
  set b := H.gaugeCenter ηtrue with hbdef
  have hbW : H.momentMap γ b = E := momentMap_gaugeCenter γ ηtrue
  have hb0 : H.fiberDefect γ E b = 0 := (hfib b).mp hbW
  have hX1 : ∀ R, H.fiberRatio γ E piv b R = 1 := fun R => by
    rw [fiberRatio, show H.fiberDefect γ E b R = 0 from congrFun hb0 R]
    ring
  -- positive ratios on a ball around the base point
  obtain ⟨δ, hδ, hδX⟩ : ∃ δ > 0, ∀ η, dist η b < δ → ∀ R, 0 < H.fiberRatio γ E piv η R := by
    have hev : ∀ᶠ η in 𝓝 b, ∀ R, 0 < H.fiberRatio γ E piv η R := by
      refine eventually_all.mpr fun R => ?_
      exact ((contDiff_fiberRatio H γ E piv R (n := 0)).continuous.continuousAt).eventually
        (lt_mem_nhds (by simp only [hX1 R, zero_lt_one]))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨δ, hδ, fun η hη => h hη⟩
  set ε : ℝ := δ / Real.pi with hεdef
  have hε : 0 < ε := div_pos hδ Real.pi_pos
  have hεπ : ε * (Real.pi / 2) < δ := by
    rw [hεdef]
    field_simp
    linarith
  -- the free coordinates, the lift and the chart
  set ζ : EuclideanSpace ℝ (Σ R, {p : H.Production R // Free R p}) → H.ProdFun := fun x R p =>
    b R p + if h : Free R p then ε * Real.arctan (x ⟨R, ⟨p, h⟩⟩) else 0 with hζdef
  set ψ : EuclideanSpace ℝ (Σ R, {p : H.Production R // Free R p}) → H.ProdFun :=
    fun x => H.gaugeCenter (H.fiberProjection γ E piv (ζ x)) with hψdef
  -- the difference coordinates
  set D : H.ProdFun → (Σ R, {p : H.Production R // Free R p}) → ℝ := fun η i =>
    (η i.1 i.2.1 - η i.1 (qs i.1)) - (b i.1 i.2.1 - b i.1 (qs i.1)) with hDdef
  set Ubox : Set H.ProdFun := {η | ∀ i, |D η i| < ε * (Real.pi / 2)} with hUbox
  set lam : H.ProdFun → EuclideanSpace ℝ (Σ R, {p : H.Production R // Free R p}) :=
    fun η => WithLp.toLp 2 fun i => Real.tan (D η i / ε) with hlamdef
  -- basic facts about the lift
  have hζb : ∀ x, dist (ζ x) b < δ := by
    intro x
    refine (dist_pi_lt_iff hδ).mpr fun R => (dist_pi_lt_iff hδ).mpr fun p => ?_
    rw [Real.dist_eq]
    simp only [hζdef, add_sub_cancel_left]
    split_ifs with h
    · rw [abs_mul, abs_of_pos hε]
      refine lt_of_le_of_lt ?_ hεπ
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
    · rw [abs_zero]
      exact hδ
  have hpos : ∀ x R, 0 < H.fiberRatio γ E piv (ζ x) R := fun x => hδX _ (hζb x)
  have hqsfree : ∀ R, ¬ Free R (qs R) := fun R h => h.1 rfl
  have hkeep_qs : ∀ (η : H.ProdFun) R, H.fiberProjection γ E piv η R (qs R) = η R (qs R) :=
    fun η R => fiberProjection_eq_of_imp η (hqs R)
  have hkeep_free : ∀ (η : H.ProdFun) R p, Free R p →
      H.fiberProjection γ E piv η R p = η R p :=
    fun η R p h => fiberProjection_eq_of_imp η h.2
  have hζ_qs : ∀ x R, ζ x R (qs R) = b R (qs R) := fun x R => by
    simp only [hζdef, dif_neg (hqsfree R), add_zero]
  have hζ_free : ∀ x (i : Σ R, {p : H.Production R // Free R p}),
      ζ x i.1 i.2.1 = b i.1 i.2.1 + ε * Real.arctan (x i) := fun x i => by
    simp only [hζdef, dif_pos i.2.2]
  have hDψ : ∀ x i, D (ψ x) i = ε * Real.arctan (x i) := by
    intro x i
    simp only [hDdef, hψdef, gaugeCenter, gaugeShift_apply, hkeep_qs, hkeep_free _ _ _ i.2.2,
      hζ_qs, hζ_free]
    ring
  have hDgauge : ∀ η c i, D (H.gaugeShift η c) i = D η i := fun η c i => by
    simp only [hDdef, gaugeShift_apply]
    ring
  -- the chart lies in the fiber
  have hψfib : ∀ x, H.momentMap γ (ψ x) = E := by
    intro x
    change H.momentMap γ (H.gaugeCenter (H.fiberProjection γ E piv (ζ x))) = E
    rw [momentMap_gaugeCenter, hfib]
    exact funext fun R => fiberDefect_fiberProjection _ (fiberCoeff_piv_ne_zero_or hpiv R)
      (hpos x R)
  have hψbox : ∀ x, ψ x ∈ Ubox := by
    intro x i
    rw [hDψ, abs_mul, abs_of_pos hε]
    exact mul_lt_mul_of_pos_left (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _,
      Real.arctan_lt_pi_div_two _⟩) hε
  -- the left inverse
  have hlamψ : ∀ x, lam (ψ x) = x := by
    intro x
    ext i
    simp only [hlamdef, PiLp.toLp_apply, hDψ]
    rw [mul_div_cancel_left₀ _ hε.ne', Real.tan_arctan]
  have hbox_arg : ∀ η ∈ Ubox, ∀ i, D η i / ε ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro η hη i
    have h := abs_lt.mp (hη i)
    constructor
    · rw [lt_div_iff₀ hε]
      linarith
    · rw [div_lt_iff₀ hε]
      linarith
  -- the box
  have hUopen : IsOpen Ubox := by
    have : Ubox = ⋂ i, {η : H.ProdFun | |D η i| < ε * (Real.pi / 2)} := by
      ext η
      simp [hUbox]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
    simp only [hDdef]
    fun_prop
  have hUgauge : ∀ η c, η ∈ Ubox → H.gaugeShift η c ∈ Ubox := fun η c hη i => by
    rw [hDgauge]
    exact hη i
  have hηtrue : ηtrue ∈ Ubox := by
    intro i
    have : D ηtrue i = 0 := by
      have h := hDgauge ηtrue (fun R => -(∑ q : H.Production R, ηtrue R q) / H.n R) i
      have hb : H.gaugeShift ηtrue (fun R => -(∑ q : H.Production R, ηtrue R q) / H.n R) = b := rfl
      rw [hb] at h
      simp only [hDdef] at h ⊢
      linarith
    rw [this, abs_zero]
    positivity
  -- smoothness
  have hζsmooth : ContDiff ℝ ∞ ζ := by
    refine contDiff_pi.mpr fun R => contDiff_pi.mpr fun p => ?_
    simp only [hζdef]
    refine contDiff_const.add ?_
    by_cases h : Free R p
    · simp only [dif_pos h]
      exact contDiff_const.mul (Real.contDiff_arctan.comp (by fun_prop))
    · simp only [dif_neg h]
      exact contDiff_const
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    exact contDiff_gaugeCenter.contDiffAt.comp x
      ((contDiffAt_fiberProjection (hpos x)).comp x hζsmooth.contDiffAt)
  -- the left inverse is differentiable along the chart and continuous on the box
  have hlamdiff : ∀ η ∈ Ubox, DifferentiableAt ℝ lam η := by
    intro η hη
    have h0 : DifferentiableAt ℝ (fun η : H.ProdFun => fun i => Real.tan (D η i / ε)) η := by
      refine differentiableAt_pi.mpr fun i => ?_
      have hcos : Real.cos (D η i / ε) ≠ 0 := (Real.cos_pos_of_mem_Ioo (hbox_arg η hη i)).ne'
      have h1 : DifferentiableAt ℝ Real.tan (D η i / ε) := Real.differentiableAt_tan.mpr hcos
      have h2 : DifferentiableAt ℝ (fun η : H.ProdFun => D η i / ε) η := by
        simp only [hDdef]
        fun_prop
      have h3 : DifferentiableAt ℝ (Real.tan ∘ fun η : H.ProdFun => D η i / ε) η :=
        h1.comp η h2
      exact h3
    exact (EuclideanSpace.equiv (Σ R, {p : H.Production R // Free R p})
        ℝ).symm.differentiableAt.comp
      η h0
  have hlamcont : ContinuousOn lam Ubox := fun η hη =>
    (hlamdiff η hη).continuousAt.continuousWithinAt
  refine ⟨Ubox, hUopen, hηtrue, hUgauge, ψ, hψsmooth, ?_, ?_, ?_⟩
  · -- injective derivative
    intro x v w hvw
    have hd := fderiv_comp x (hlamdiff (ψ x) (hψbox x)) (hψsmooth.differentiable (by simp) x)
    have hid : lam ∘ ψ = id := funext hlamψ
    rw [hid, fderiv_id] at hd
    have hv := congrArg (fun L : _ →L[ℝ] _ => L v) hd
    have hw := congrArg (fun L : _ →L[ℝ] _ => L w) hd
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply] at hv hw
    rw [hv, hw, hvw]
  · -- embedding
    set ψ' : EuclideanSpace ℝ (Σ R, {p : H.Production R // Free R p}) → Ubox :=
      fun x => ⟨ψ x, hψbox x⟩ with hψ'
    have hψ'cont : Continuous ψ' := hψsmooth.continuous.subtype_mk _
    have hlam'cont : Continuous (Ubox.domRestrict lam) := hlamcont.domRestrict
    have hleft : Function.LeftInverse (Ubox.domRestrict lam) ψ' := fun x => hlamψ x
    have hemb := hleft.isEmbedding hlam'cont hψ'cont
    exact IsEmbedding.subtypeVal.comp hemb
  · -- the image
    ext η
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨hψbox x, isGaugeFixed_gaugeCenter _, hψfib x⟩
    · rintro ⟨hηU, hηfix, hηW⟩
      refine ⟨lam η, ?_⟩
      set x := lam η with hx
      have harc : ∀ i, ε * Real.arctan (x i) = D η i := by
        intro i
        simp only [hx, hlamdef, PiLp.toLp_apply]
        rw [Real.arctan_tan (hbox_arg η hηU i).1 (hbox_arg η hηU i).2]
        field_simp
      set c : V → ℝ := fun R => η R (qs R) - b R (qs R) with hc
      have hoff : ∀ R p, p ≠ piv R ∨ H.fiberCoeff γ E R (piv R) = 0 →
          η R p = H.gaugeShift (H.fiberProjection γ E piv (ζ x)) c R p := by
        intro R p hp
        by_cases hq : p = qs R
        · subst hq
          rw [gaugeShift_apply, hkeep_qs, hζ_qs, hc]
          ring
        · have hfree : Free R p := ⟨hq, fun ha => hp.resolve_right ha⟩
          have h1 := hζ_free x ⟨R, ⟨p, hfree⟩⟩
          have h2 := harc ⟨R, ⟨p, hfree⟩⟩
          simp only at h1 h2
          rw [gaugeShift_apply, hkeep_free _ _ _ hfree, h1, h2, hc]
          simp only [hDdef]
          ring
      have heq : η = H.gaugeShift (H.fiberProjection γ E piv (ζ x)) c := by
        funext R p
        by_cases hp : p ≠ piv R ∨ H.fiberCoeff γ E R (piv R) = 0
        · exact hoff R p hp
        · push Not at hp
          obtain ⟨rfl, ha⟩ := hp
          refine eq_piv_of_fiberDefect_eq_zero ha (congrFun ((hfib η).mp hηW) R) ?_ ?_
          · rw [fiberDefect_gaugeShift, fiberDefect_fiberProjection _
              (fiberCoeff_piv_ne_zero_or hpiv R) (hpos x R), mul_zero]
          · exact fun p hp => hoff R p (Or.inl hp)
      rw [hψdef]
      simp only
      rw [← gaugeCenter_gaugeShift _ c, ← heq, gaugeCenter_of_isGaugeFixed hηfix]

/-! ### The admissible grammar, on either arm -/

/-- The number of free coordinates of a rule: all productions but the anchor, and but the pivot when
the pivot is marked. Here a marked pivot differs from the anchor. -/
theorem card_chartFree {E : Type*} [Fintype E] [DecidableEq E] (q piv : E) (A : Prop)
    [Decidable A] (hq : A → q ≠ piv) :
    Fintype.card {p : E // p ≠ q ∧ (A → p ≠ piv)} =
      Fintype.card E - 1 - if A then 1 else 0 := by
  rw [Fintype.card_subtype]
  by_cases hA : A
  · have h : (Finset.univ.filter fun p : E => p ≠ q ∧ (A → p ≠ piv)) =
        (Finset.univ.erase q).erase piv := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      tauto
    rw [h, Finset.card_erase_of_mem (by simpa using (hq hA).symm),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, if_pos hA]
  · have h : (Finset.univ.filter fun p : E => p ≠ q ∧ (A → p ≠ piv)) = Finset.univ.erase q := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      tauto
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, if_neg hA]
    rfl

/-- For a continuous family `Γ` of charge vectors over the rules and a predicate `A` on the rules,
the parameters at which every rule satisfying `A` has two productions of different production
charge form an open set. -/
private theorem isOpen_setOf_exists_prodChargeFun_ne {X : Type*} [TopologicalSpace X]
    (γ : H.ProdFun) {Γ : X → V → ℝ} (hΓ : Continuous Γ) (A : V → Prop) :
    IsOpen {x : X | ∀ R, A R →
      ∃ p q : H.Production R, H.prodChargeFun γ (Γ x) R p ≠ H.prodChargeFun γ (Γ x) R q} := by
  have hpwc : ∀ R (p : H.Production R), Continuous fun x => H.prodChargeFun γ (Γ x) R p := by
    intro R p
    have : (fun x => H.prodChargeFun γ (Γ x) R p) =
        fun x => γ R p + ∑ S, (H.mult R p S : ℝ) * Γ x S := by
      funext x
      rw [prodChargeFun_apply]
    rw [this]
    exact continuous_const.add (continuous_finsetSum _ fun S _ =>
      continuous_const.mul ((continuous_apply S).comp hΓ))
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun R => ?_
  by_cases ha : A R
  · have : {x : X | A R → ∃ p q : H.Production R,
          H.prodChargeFun γ (Γ x) R p ≠ H.prodChargeFun γ (Γ x) R q} =
        ⋃ p, ⋃ q, {x : X | H.prodChargeFun γ (Γ x) R p ≠ H.prodChargeFun γ (Γ x) R q} := by
      ext x
      simp [ha]
    rw [this]
    exact isOpen_iUnion fun p => isOpen_iUnion fun q => isOpen_ne_fun (hpwc R p) (hpwc R q)
  · have : {x : X | A R → ∃ p q : H.Production R,
          H.prodChargeFun γ (Γ x) R p ≠ H.prodChargeFun γ (Γ x) R q} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun h => absurd h ha
    rw [this]
    exact isOpen_univ

open Classical in
/-- **The solution fiber is a smooth submanifold of the gauge quotient, and the Jacobian has
constant rank**, on a productive skeleton at a positive charge with continuous
solved charges, target `E = Γ̄(ηtrue)`. Let a predicate `Rch` hold at every rule, and let every
rule satisfying it with at least two productions either carry one charge and one multiset of
references on all its productions or have two productions carrying different values at `E`. With
`r` the number of rules of the second kind and `d = Σ_R (n_R − 1) − r`, there are an open,
gauge-invariant `U ∋ ηtrue` on which the residual Jacobian has rank `r`, and a smooth map of
`ℝ^d` with injective derivative everywhere, a topological embedding, whose image is the
gauge-fixed slice of the solution fiber inside `U`. -/
theorem exists_fiber_chart_of_kind [DecidableEq (Σ R : V, H.Production R)]
    (hprod : H.Productive) {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ)
    (hΓc : Continuous (H.momentMap γ)) (ηtrue : H.ProdFun)
    (Rch : V → Prop) (hRch : ∀ R, Rch R)
    (hkind : ∀ R : V, Rch R → 2 ≤ H.n R →
      (∀ p q : H.Production R, γ R p = γ R q ∧ ∀ S : V, H.mult R p S = H.mult R q S) ∨
      ∃ p q : H.Production R,
        H.prodChargeFun γ (H.momentMap γ ηtrue) R p ≠ H.prodChargeFun γ (H.momentMap
            γ ηtrue) R q)
    (r d : ℕ)
    (hr : r = (Finset.univ.filter fun R : V => Rch R ∧ 2 ≤ H.n R ∧ ∃ p q : H.Production R,
      H.prodChargeFun γ (H.momentMap γ ηtrue) R p ≠ H.prodChargeFun γ (H.momentMap γ
          ηtrue) R q).card)
    (hd : d = (∑ R : V, (H.n R - 1)) - r) :
    ∃ U : Set H.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧ (∀ η c, η ∈ U → H.gaugeShift η c ∈ U) ∧
      (∀ η ∈ U, (H.residualJacobian γ η).rank = r) ∧
      ∃ ψ : EuclideanSpace ℝ (Fin d) → H.ProdFun,
        ContDiff ℝ ∞ ψ ∧ (∀ x, Function.Injective (fderiv ℝ ψ x)) ∧ IsEmbedding ψ ∧
        Set.range ψ = {η | η ∈ U ∧ H.IsGaugeFixed η ∧
          H.momentMap γ η = H.momentMap γ ηtrue} := by
  set E := H.momentMap γ ηtrue with hEdef
  have hE : ∀ R, 0 < E R := fun R => by
    obtain ⟨p⟩ : Nonempty (H.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (H.n_ne_zero R))
    exact chargedLfp_softmaxShare_pos hprod hγ ηtrue p
  have hfix : H.IsNonnegFixedPoint γ (H.softmaxShare ηtrue) E :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
        (H.softmaxShare_pos ηtrue) hprod
  obtain ⟨piv, hpiv⟩ := exists_fiberPivot γ E
  obtain ⟨qs, hqs⟩ := exists_anchor piv (fiberDefect_momentMap hprod hγ ηtrue)
  -- the rules of the second kind
  have hS2 : ∀ R, H.fiberCoeff γ E R (piv R) ≠ 0 ↔
      (∃ p q : H.Production R, H.prodChargeFun γ E R p ≠ H.prodChargeFun γ E R q) := by
    intro R
    have h := fiberCoeff_eq_zero_iff (H.softmaxShare_isShareNormalized ηtrue) hfix (R := R)
    constructor
    · intro ha
      by_contra hall
      push Not at hall
      exact ha (h.mpr hall (piv R))
    · intro hex
      refine hpiv R ?_
      by_contra hall
      push Not at hall
      obtain ⟨p, q, hpq⟩ := hex
      exact hpq (h.mp hall p q)
  have hS2' : ∀ R, H.fiberCoeff γ E R (piv R) ≠ 0 ↔
      (Rch R ∧ 2 ≤ H.n R ∧ ∃ p q : H.Production R,
          H.prodChargeFun γ E R p ≠ H.prodChargeFun γ E R q) := by
    intro R
    rw [hS2]
    constructor
    · intro hex
      refine ⟨hRch R, ?_, hex⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨p, q, hpq⟩ := hex
      exact hpq (by rw [Fintype.card_le_one_iff.mp (Nat.lt_succ_iff.mp hlt) p q])
    · exact fun h => h.2.2
  -- rules of the first kind carry equal values through their productions at every state
  have hfirst : ∀ R, H.fiberCoeff γ E R (piv R) = 0 →
      ∀ (Γ : V → ℝ) (p q : H.Production R),
          H.prodChargeFun γ Γ R p = H.prodChargeFun γ Γ R q := by
    intro R ha Γ p q
    by_cases hn : 2 ≤ H.n R
    · rcases hkind R (hRch R) hn with h | h
      · rw [prodChargeFun_apply, prodChargeFun_apply, (h p q).1]
        congr 1
        exact Finset.sum_congr rfl fun S _ => by rw [(h p q).2 S]
      · exact absurd ((hS2 R).mpr h) (not_not.mpr ha)
    · push Not at hn
      rw [Fintype.card_le_one_iff.mp (Nat.lt_succ_iff.mp hn) p q]
  -- the chart on the free coordinates
  obtain ⟨U₀, hU₀, hηU₀, hU₀g, ψ₀, hψ₀, hψ₀inj, hψ₀emb, hψ₀range⟩ :=
    exists_fiber_chart hprod hγ ηtrue piv hpiv qs hqs
  -- the count of free coordinates
  have hcard : Fintype.card (Σ R, {p : H.Production R // p ≠ qs R ∧
      (H.fiberCoeff γ E R (piv R) ≠ 0 → p ≠ piv R)}) = d := by
    rw [Fintype.card_sigma]
    have h1 : ∀ R, Fintype.card {p : H.Production R // p ≠ qs R ∧
        (H.fiberCoeff γ E R (piv R) ≠ 0 → p ≠ piv R)} =
        H.n R - 1 - if H.fiberCoeff γ E R (piv R) ≠ 0 then 1 else 0 :=
      fun R => card_chartFree (qs R) (piv R) _ (hqs R)
    rw [Finset.sum_congr rfl fun R _ => h1 R, Finset.sum_tsub_distrib]
    · rw [hd, hr, ← Finset.card_filter]
      congr 2
      exact Finset.filter_congr fun R _ => hS2' R
    · intro R _
      split_ifs with ha
      · have h2 := (hS2' R).mp ha
        omega
      · exact Nat.zero_le _
  -- the rank set
  set Orank : Set H.ProdFun := {η | ∀ R, H.fiberCoeff γ E R (piv R) ≠ 0 →
      ∃ p q : H.Production R,
        H.prodChargeFun γ (H.momentMap γ η) R p ≠ H.prodChargeFun γ (H.momentMap γ η) R q}
    with hOrank
  have hOopen : IsOpen Orank :=
    isOpen_setOf_exists_prodChargeFun_ne γ hΓc fun R => H.fiberCoeff γ E R (piv R) ≠ 0
  have hfibO : ∀ η : H.ProdFun, H.momentMap γ η = E → η ∈ Orank := by
    intro η hη R ha
    rw [hη]
    exact (hS2 R).mp ha
  -- the transport to `Fin d`
  set e := Fintype.equivFinOfCardEq hcard with he
  set L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm with hL
  refine ⟨U₀ ∩ Orank, hU₀.inter hOopen, ⟨hηU₀, hfibO ηtrue rfl⟩, fun η c hη => ⟨hU₀g η c hη.1,
    fun R ha => by simpa only [momentMap_gaugeShift] using hη.2 R ha⟩, ?_, ψ₀ ∘ L,
    hψ₀.comp L.contDiff, ?_, hψ₀emb.comp L.toHomeomorph.isEmbedding, ?_⟩
  · -- the rank
    intro η hη
    rw [rank_residualJacobian hprod hγ η, hr]
    congr 1
    refine Finset.filter_congr fun R _ => ?_
    rw [← hS2']
    constructor
    · intro hex ha
      obtain ⟨p, q, hpq⟩ := hex
      exact hpq (hfirst R ha _ p q)
    · exact fun ha => hη.2 R ha
  · -- injective derivative
    intro x
    have hfd : fderiv ℝ (ψ₀ ∘ L) x = (fderiv ℝ ψ₀ (L x)).comp
        (L.toContinuousLinearEquiv : _ →L[ℝ] _) :=
      ContinuousLinearEquiv.comp_right_fderiv L.toContinuousLinearEquiv
    rw [hfd, ContinuousLinearMap.coe_comp]
    exact (hψ₀inj _).comp L.injective
  · -- the image
    rw [L.surjective.range_comp, hψ₀range]
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hU, hfx, hΓ⟩
      exact ⟨⟨hU, hfibO η hΓ⟩, hfx, hΓ⟩
    · rintro ⟨⟨hU, -⟩, hfx, hΓ⟩
      exact ⟨hU, hfx, hΓ⟩

variable [DecidableEq V]

open Classical in
/-- **The solution fiber is a smooth submanifold of the gauge quotient, and the Jacobian has
constant rank**, at an admissible grammar, on either arm (the priced skeleton
`G.cutIf cut`), target `E = Γ̄(ηtrue)`: if every rule reachable from the start with at
least two productions either carries one charge and one multiset of references on all its
productions or has two productions carrying different values at `E`, then with `r` the number of
rules of the second kind and `d = Σ_R (n_R − 1) − r` there are an open, gauge-invariant `U ∋ ηtrue`
on which the residual Jacobian has rank `r`, and a smooth map of `ℝ^d` with injective derivative
everywhere, a topological embedding, whose image is the gauge-fixed slice of the solution fiber
inside `U`. -/
theorem cutIf_fiber_chart (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun)
    (hkind : ∀ R : V, G.Reach s R → 2 ≤ G.n R →
      (∀ p q : G.Production R, γ R p = γ R q ∧
        ∀ S : V, (G.cutIf cut).mult R p S = (G.cutIf cut).mult R q S) ∨
      ∃ p q : G.Production R,
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
          (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R q)
    (r d : ℕ)
    (hr : r = (Finset.univ.filter fun R : V => G.Reach s R ∧ 2 ≤ G.n R ∧ ∃ p q : G.Production R,
      (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ ηtrue) R p ≠
        (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ
            ηtrue) R q).card)
    (hd : d = (∑ R : V, (G.n R - 1)) - r) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      (∀ η c, η ∈ U → (G.cutIf cut).gaugeShift η c ∈ U) ∧
      (∀ η ∈ U, ((G.cutIf cut).residualJacobian γ η).rank = r) ∧
      ∃ ψ : EuclideanSpace ℝ (Fin d) → G.ProdFun,
        ContDiff ℝ ∞ ψ ∧ (∀ x, Function.Injective (fderiv ℝ ψ x)) ∧ IsEmbedding ψ ∧
        Set.range ψ = {η | η ∈ U ∧ G.IsGaugeFixed η ∧
          (G.cutIf cut).momentMap γ η = (G.cutIf cut).momentMap γ ηtrue} :=
  exists_fiber_chart_of_kind (H := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive) hadm.charge_pos
    (contDiff_momentMap_cutIf hadm cut (n := 0)).continuous ηtrue (G.Reach s)
    hadm.preconditioned hkind r d hr hd

end Skeleton

end PricedGrammars
