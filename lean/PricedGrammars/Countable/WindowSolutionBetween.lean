/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Topology.ClusterPoint
import PricedGrammars.Countable.FrozenWindowScheme

/-!
# Window solutions between two solved charges, and the values they take at a rule

On a countable skeleton, between two solved charges `x ≤ x'`, this module studies the solutions of
the pricing equation on a finite window of rules whose other rules are frozen at values between `x`
and `x'`. The charged operator at a rule is continuous in the product topology on the vectors above
`x`; a window solution between `x` and `x'` exists for every such frozen value, is unique, and is
monotone in the frozen values; and when the frozen values run along the segment from `x` to `x'`,
the window solution's value at any one rule takes every value between `x(R₀)` and `x'(R₀)`.
Existence asks nothing of the charge or the shares; continuity, uniqueness, monotonicity and the
intermediate value ask for unnormalised shares, and the last three for a production of positive
charge at every rule.

## Main results

* `CountableSkeleton.continuousOn_chargedPhiAtShares_apply` — at unnormalised shares, if the
  charged operator does not send `x` to zero at `R`, then `y ↦ Φ(y)(R)` is continuous on
  `{y | x ≤ y}` in the product topology; `IsSolvedCharge.continuousOn_chargedPhiAtShares_apply`
  reads it at a solved charge, every rule.
* `CountableSkeleton.isClosed_setOf_chargedPhiAtShares_apply_eq` — the vectors of a closed set
  above such an `x` that the charged operator fixes at `R` form a closed set.
* `CountableSkeleton.exists_layerPhiAtShares_eq_self_mem_Icc` — a subsolution `x` below a
  supersolution `x'`, frozen values between them: the layer operator has a fixed point between
  them (no hypothesis on the charge, the shares or the frozen set).
* `CountableSkeleton.existsUnique_layerPhiAtShares_eq_self_mem_Icc` — on a finite window, with a
  production of positive charge at every rule and unnormalised shares, `x` nonzero and `x'`
  finite at every rule: that fixed point is unique between `x` and `x'`.
* `CountableSkeleton.le_of_layerPhiAtShares_eq_self_of_le` — on a finite window, with a production
  of positive charge at every rule and unnormalised shares, window solutions are monotone in the
  frozen values (the smaller one finite at every rule, the larger nonzero on the window).
* `CountableSkeleton.exists_layerPhiAtShares_segment_eq_self_apply_eq` — on a finite window, with
  a production of positive charge at every rule and unnormalised shares, two solved charges
  `x ≤ x'`, frozen values `(1 - s)·x + s·x'`: for every rule `R₀` and every `t` between `x(R₀)`
  and `x'(R₀)` some `s ∈ [0, 1]` has a window solution between `x` and `x'` equal to `t` at `R₀`.

## Modeling decisions

* A window is the complement of the frozen set `Z`; a window solution with frozen values `g` is a
  fixed point of `CountableSkeleton.layerPhiAtShares γ m Z g`, equal to `g` on `Z` and fixed by
  the charged operator off `Z`, as in `PricedGrammars.Countable.FrozenWindowScheme`.
* Vectors live in `[0, ∞]^V` with the product topology. Continuity of the charged operator is
  claimed only above a vector that it does not send to zero: there every term `m_p/γ_y(p)` is
  dominated by `m_p/γ_x(p)`, whose series is finite. Without such a floor the operator need not be
  continuous along increasing sequences
  (`PricedGrammars.Witness.CountableChargedOperatorContinuityWitness`).
* The segment of frozen values is `(1 - s)·x + s·x'` with `s ∈ [0, 1]` real, the weights entering
  `[0, ∞]` through `ENNReal.ofReal`; it lies between `x` and `x'` at every rule.
* The charge enters through one production of positive charge at every rule (a positive charge gives
  it), and only in uniqueness, monotonicity and the intermediate value; the existence statement asks
  nothing of the shares. No countability of the set of rules is used.

## Scope

* Uniqueness, monotonicity and the intermediate value are on one finite window. Passing to all rules
  at once (a solved charge between `x` and `x'` with a prescribed value at a rule) is not done here.
* The intermediate value is per rule: at several rules at once the values are tied together, and
  nothing is claimed about them jointly.
* Which `s` gives the value `t` is not computed, and the dependence of the window solution on `s`
  is shown continuous on `[0, 1]` only inside the proof; no rate or modulus is given.
* The two ends `x`, `x'` are solved charges in the intermediate value; a subsolution and a
  supersolution suffice for existence, uniqueness and monotonicity only.

## Tags

countable skeleton, solved charge, charged operator, window, intermediate value
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology Set

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- At unnormalised shares, the term `m_p / γ_y(p)` of one production is continuous in the
vector `y`, in the product topology on `[0, ∞]^V` (a production has finitely many references). -/
theorem continuous_share_div_prodCharge (hm : G.IsUnnormalizedShares m) {R : V}
    (p : G.Production R) : Continuous fun y : V → ℝ≥0∞ ↦ m R p / G.prodCharge γ y p := by
  classical
  have hc : Continuous fun y : V → ℝ≥0∞ ↦ G.prodCharge γ y p := by
    simp only [CountableSkeleton.prodCharge]
    exact continuous_const.add (continuous_finsetSum _ fun S _ ↦
      (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top _)).comp (continuous_apply S))
  simp only [div_eq_mul_inv]
  exact (ENNReal.continuous_const_mul (hm R p).2).comp (continuous_inv.comp hc)

/-- **The charged operator at a rule is continuous above a vector it does not send to zero.**
At unnormalised shares, if `Φ(x)(R) ≠ 0` then `y ↦ Φ(y)(R)` is continuous on `{y | x ≤ y}` in the
product topology: the terms `m_p/γ_y(p)` are dominated by `m_p/γ_x(p)`, whose series is
`1/Φ(x)(R) < ∞`. -/
theorem continuousOn_chargedPhiAtShares_apply (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    {R : V} (hx : G.chargedPhiAtShares γ m x R ≠ 0) :
    ContinuousOn (fun y ↦ G.chargedPhiAtShares γ m y R) (Ici x) := by
  intro y _
  have hsum : ∑' p, m R p / G.prodCharge γ x p ≠ ∞ := by
    intro h
    apply hx
    change (∑' p, m R p / G.prodCharge γ x p)⁻¹ = 0
    rw [h, ENNReal.inv_top]
  have hT : Tendsto (fun z ↦ ∑' p, m R p / G.prodCharge γ z p) (𝓝[Ici x] y)
      (𝓝 (∑' p, m R p / G.prodCharge γ y p)) :=
    ENNReal.tendsto_tsum_of_dominated_convergence hsum
      (eventually_nhdsWithin_of_forall fun z hz p ↦
        ENNReal.div_le_div_left (prodCharge_mono γ hz p) _)
      fun p ↦ ((continuous_share_div_prodCharge hm p).tendsto y).mono_left nhdsWithin_le_nhds
  exact (continuous_inv.tendsto _).comp hT

/-- At a solved charge `x` and unnormalised shares, the charged operator at every rule is
continuous on `{y | x ≤ y}` in the product topology. -/
theorem IsSolvedCharge.continuousOn_chargedPhiAtShares_apply (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (R : V) :
    ContinuousOn (fun y ↦ G.chargedPhiAtShares γ m y R) (Ici x) :=
  CountableSkeleton.continuousOn_chargedPhiAtShares_apply hm
    (by rw [hx.fixed]; exact (hx.pos R).ne')

/-- At unnormalised shares, for a vector `x` with `Φ(x)(R) ≠ 0` and a closed set `s` of vectors
above `x`, the vectors of `s` that the charged operator fixes at `R` form a closed set. -/
theorem isClosed_setOf_chargedPhiAtShares_apply_eq (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} {R : V} (hx : G.chargedPhiAtShares γ m x R ≠ 0) {s : Set (V → ℝ≥0∞)}
    (hs : IsClosed s) (hsx : s ⊆ Ici x) :
    IsClosed {y | y ∈ s ∧ G.chargedPhiAtShares γ m y R = y R} := by
  have hc : ContinuousOn (fun y ↦ (G.chargedPhiAtShares γ m y R, y R)) s :=
    ((continuousOn_chargedPhiAtShares_apply hm hx).mono hsx).prodMk
      (continuous_apply R).continuousOn
  exact hc.preimage_isClosed_of_isClosed hs isClosed_diagonal

/-- **A window solution exists between a subsolution and a supersolution.** If `x ≤ x'`, `x` is a
subsolution and `x'` a supersolution, and the frozen values `g` lie between them on the frozen set
`Z`, the layer operator frozen on `Z` at `g` has a fixed point between `x` and `x'`; no hypothesis
on the charge, the shares or `Z`. -/
theorem exists_layerPhiAtShares_eq_self_mem_Icc {x x' : V → ℝ≥0∞}
    (hx : G.IsSubsolution γ m x) (hx' : G.IsSupersolution γ m x') (hxx : x ≤ x') {Z : Set V}
    {g : V → ℝ≥0∞} (hg : ∀ R, R ∈ Z → g R ∈ Icc (x R) (x' R)) :
    ∃ y, G.layerPhiAtShares γ m Z g y = y ∧ x ≤ y ∧ y ≤ x' := by
  classical
  set T := G.layerPhiAtShares γ m Z g
  have hsub : x ≤ T x := by
    intro R
    rw [layerPhiAtShares_apply]
    by_cases hR : R ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hR]; exact (hg R hR).1
    · rw [Set.piecewise_eq_of_notMem _ _ _ hR]
      refine (hx R).trans ((G.chargedPhiAtShares γ m).monotone (fun S ↦ ?_) R)
      by_cases hS : S ∈ Z
      · rw [Set.piecewise_eq_of_mem _ _ _ hS]; exact (hg S hS).1
      · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  have hsup : T x' ≤ x' := by
    intro R
    rw [layerPhiAtShares_apply]
    by_cases hR : R ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hR]; exact (hg R hR).2
    · rw [Set.piecewise_eq_of_notMem _ _ _ hR]
      refine ((G.chargedPhiAtShares γ m).monotone (fun S ↦ ?_) R).trans (hx' R)
      by_cases hS : S ∈ Z
      · rw [Set.piecewise_eq_of_mem _ _ _ hS]; exact (hg S hS).2
      · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  refine ⟨T.nextFixed x hsub, (T.nextFixed x hsub).2, T.le_nextFixed hsub, ?_⟩
  change (OrderHom.const _ x ⊔ T).lfp ≤ x'
  exact OrderHom.lfp_le _ (sup_le hxx hsup)

/-- **Window solutions are monotone in the frozen values.** On a finite window `Zᶜ`, with a
production of positive charge at every rule and unnormalised shares: if `y`, `y'` solve the window
with frozen values `g ≤ g'` on `Z`, `y` finite at every rule and `y'` nonzero on the window, then
`y ≤ y'`. -/
theorem le_of_layerPhiAtShares_eq_self_of_le (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {Z : Set V} (hZ : Zᶜ.Finite) {g g' y y' : V → ℝ≥0∞}
    (hy : G.layerPhiAtShares γ m Z g y = y) (hy' : G.layerPhiAtShares γ m Z g' y' = y')
    (hyt : ∀ R, y R ≠ ⊤) (hy'0 : ∀ R, R ∉ Z → y' R ≠ 0) (hg : ∀ R, R ∈ Z → g R ≤ g' R) :
    y ≤ y' := fun R ↦ by
  simpa only [one_mul] using mul_le_of_layerPhiAtShares_eq_self hγ hm hZ hy hy' hyt hy'0 le_rfl
    (fun S hS ↦ by rw [one_mul]; exact hg S hS) R

/-- **The window solution between two vectors is unique.** On a finite window `Zᶜ`, with a
production of positive charge at every rule and unnormalised shares, let `x ≤ x'` with `x` a
subsolution nonzero at every rule and `x'` a supersolution finite at every rule. For frozen values
between them on `Z`, the layer operator frozen on `Z` has exactly one fixed point between `x` and
`x'`. -/
theorem existsUnique_layerPhiAtShares_eq_self_mem_Icc
    (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q) (hm : G.IsUnnormalizedShares m)
    {x x' : V → ℝ≥0∞} (hx : G.IsSubsolution γ m x) (hx0 : ∀ R, x R ≠ 0)
    (hx' : G.IsSupersolution γ m x') (hx't : ∀ R, x' R ≠ ⊤) (hxx : x ≤ x') {Z : Set V}
    (hZ : Zᶜ.Finite) {g : V → ℝ≥0∞} (hg : ∀ R, R ∈ Z → g R ∈ Icc (x R) (x' R)) :
    ∃! y, G.layerPhiAtShares γ m Z g y = y ∧ x ≤ y ∧ y ≤ x' := by
  obtain ⟨y, hy⟩ := exists_layerPhiAtShares_eq_self_mem_Icc hx hx' hxx hg
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  exact (eq_of_layerPhiAtShares_eq_self hγ hm hZ hy.1 hy'.1
    (fun R ↦ ne_top_of_le_ne_top (hx't R) (hy.2.2 R))
    (fun R _ ↦ (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hx0 R)) (hy.2.1 R)).ne')
    (fun R ↦ ne_top_of_le_ne_top (hx't R) (hy'.2.2 R))
    (fun R _ ↦ (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hx0 R)) (hy'.2.1 R)).ne')).symm

/-- **Along the segment of frozen values, the window solution takes every value at a rule.** On a
finite window `Zᶜ`, with a production of positive charge at every rule and unnormalised shares, let
`x ≤ x'` be two solved charges. Freeze the rules of `Z` at `(1 - s)·x + s·x'`. For every rule `R₀`
and every `t` between `x(R₀)` and `x'(R₀)` there is `s ∈ [0, 1]` whose window solution between `x`
and `x'` takes the value `t` at `R₀`. -/
theorem exists_layerPhiAtShares_segment_eq_self_apply_eq
    (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q) (hm : G.IsUnnormalizedShares m)
    {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x')
    (hxx : x ≤ x') {Z : Set V} (hZ : Zᶜ.Finite) (R₀ : V) {t : ℝ≥0∞}
    (ht : t ∈ Icc (x R₀) (x' R₀)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ y,
      G.layerPhiAtShares γ m Z (fun R ↦ ENNReal.ofReal (1 - s) * x R + ENNReal.ofReal s * x' R)
        y = y ∧ x ≤ y ∧ y ≤ x' ∧ y R₀ = t := by
  classical
  set b : ℝ → V → ℝ≥0∞ := fun s R ↦ ENNReal.ofReal (1 - s) * x R + ENNReal.ofReal s * x' R
    with hbdef
  set I : Set ℝ := Icc 0 1
  have hsum : ∀ s ∈ I, ENNReal.ofReal (1 - s) + ENNReal.ofReal s = 1 := fun s hs ↦ by
    rw [← ENNReal.ofReal_add (by linarith [hs.2]) hs.1, sub_add_cancel, ENNReal.ofReal_one]
  have hbI : ∀ s ∈ I, ∀ R, b s R ∈ Icc (x R) (x' R) := fun s hs R ↦ by
    constructor
    · calc x R = ENNReal.ofReal (1 - s) * x R + ENNReal.ofReal s * x R := by
            rw [← add_mul, hsum s hs, one_mul]
        _ ≤ b s R := add_le_add le_rfl (mul_le_mul' le_rfl (hxx R))
    · calc b s R ≤ ENNReal.ofReal (1 - s) * x' R + ENNReal.ofReal s * x' R :=
            add_le_add (mul_le_mul' le_rfl (hxx R)) le_rfl
        _ = x' R := by rw [← add_mul, hsum s hs, one_mul]
  have hbc : ∀ R, Continuous fun s ↦ b s R := fun R ↦ by
    simp only [hbdef]
    refine Continuous.add ?_ ?_
    · exact ((ENNReal.continuous_const_mul (hx.ne_top R)).comp
        (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id))).congr
        fun s ↦ mul_comm _ _
    · exact ((ENNReal.continuous_const_mul (hx'.ne_top R)).comp
        ENNReal.continuous_ofReal).congr fun s ↦ mul_comm _ _
  have hsub : G.IsSubsolution γ m x := hx.fixed.ge
  have hsup : G.IsSupersolution γ m x' := hx'.fixed.le
  have hex : ∀ s, ∃ y, s ∈ I →
      G.layerPhiAtShares γ m Z (b s) y = y ∧ x ≤ y ∧ y ≤ x' := fun s ↦ by
    by_cases hs : s ∈ I
    · obtain ⟨y, hy⟩ := exists_layerPhiAtShares_eq_self_mem_Icc hsub hsup hxx
        (fun R _ ↦ hbI s hs R)
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨x, fun h ↦ absurd h hs⟩
  choose W hW using hex
  have hU : ∀ s ∈ I, ∀ y, G.layerPhiAtShares γ m Z (b s) y = y → x ≤ y → y ≤ x' →
      y = W s := fun s hs y hy hxy hyx' ↦
    (existsUnique_layerPhiAtShares_eq_self_mem_Icc hγ hm hsub (fun R ↦ (hx.pos R).ne') hsup
      hx'.ne_top hxx hZ (fun R _ ↦ hbI s hs R)).unique ⟨hy, hxy, hyx'⟩ (hW s hs)
  have hfix : ∀ s ∈ I, ∀ y, (∀ R, R ∈ Z → y R = b s R) →
      (∀ R, R ∉ Z → G.chargedPhiAtShares γ m y R = y R) →
      G.layerPhiAtShares γ m Z (b s) y = y := fun s _ y hZy hy ↦ by
    have hpw : Z.piecewise (b s) y = y := funext fun S ↦ by
      by_cases hS : S ∈ Z
      · rw [Set.piecewise_eq_of_mem _ _ _ hS, hZy S hS]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
    funext R
    rw [layerPhiAtShares_apply, hpw]
    by_cases hR : R ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hR, hZy R hR]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hR, hy R hR]
  have hb0 : b 0 = x := funext fun R ↦ by simp [hbdef]
  have hb1 : b 1 = x' := funext fun R ↦ by simp [hbdef]
  have hW0 : W 0 = x := (hU 0 ⟨le_rfl, zero_le_one⟩ x
    (hfix 0 ⟨le_rfl, zero_le_one⟩ x (fun R _ ↦ by rw [hb0]) fun R _ ↦ by rw [hx.fixed])
    le_rfl hxx).symm
  have hW1 : W 1 = x' := (hU 1 ⟨zero_le_one, le_rfl⟩ x'
    (hfix 1 ⟨zero_le_one, le_rfl⟩ x' (fun R _ ↦ by rw [hb1]) fun R _ ↦ by rw [hx'.fixed])
    hxx le_rfl).symm
  have hWc : ContinuousOn W I := by
    intro s hs
    refine tendsto_nhds_of_unique_mapClusterPt fun y hy ↦ ?_
    have hev : ∀ᶠ s' in 𝓝[I] s, s' ∈ I := self_mem_nhdsWithin
    have hbox : y ∈ Icc x x' := isClosed_Icc.mem_of_mapClusterPt hy
      (hev.mono fun s' hs' ↦ ⟨(hW s' hs').2.1, (hW s' hs').2.2⟩)
    have hZy : ∀ R, R ∈ Z → y R = b s R := fun R hR ↦ by
      refine (MapClusterPt.continuousAt_comp (continuous_apply R).continuousAt hy).eq_of_tendsto ?_
      refine (((hbc R).tendsto s).mono_left nhdsWithin_le_nhds).congr' ?_
      exact hev.mono fun s' hs' ↦ (layerPhiAtShares_eq_self_apply_of_mem (hW s' hs').1 hR).symm
    have hy : ∀ R, R ∉ Z → G.chargedPhiAtShares γ m y R = y R := fun R hR ↦ by
      have hK := isClosed_setOf_chargedPhiAtShares_apply_eq (R := R) hm
        (by rw [hx.fixed]; exact (hx.pos R).ne') (isClosed_Icc (a := x) (b := x'))
        fun z hz ↦ hz.1
      refine (hK.mem_of_mapClusterPt hy (hev.mono fun s' hs' ↦ ?_)).2
      exact ⟨⟨(hW s' hs').2.1, (hW s' hs').2.2⟩,
        layerPhiAtShares_eq_self_apply_of_notMem (hW s' hs').1 hR⟩
    exact hU s hs y (hfix s hs y hZy hy) hbox.1 hbox.2
  have hF : ContinuousOn (fun s ↦ W s R₀) I := (continuous_apply R₀).comp_continuousOn hWc
  have hIVT := intermediate_value_Icc (zero_le_one' ℝ) hF
  rw [hW0, hW1] at hIVT
  obtain ⟨s, hs, hst⟩ := hIVT ht
  exact ⟨s, hs, W s, (hW s hs).1, (hW s hs).2.1, (hW s hs).2.2, hst⟩

end CountableSkeleton

end PricedGrammars
