/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComparisonAtInfinity
public import PricedGrammars.Countable.SolverObjects
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ShareTransferMonotonicity

/-!
# Which solved charge a solving scheme on finite windows reads

A solving scheme on a countable skeleton works on a finite window of rules at a time: it freezes
every rule outside the window at an assumed value `g` and solves the pricing equation exactly on
the window. In the library's terms the window's solution is a fixed point of the layer operator
`CountableSkeleton.layerPhiAtShares γ m Z g`, frozen on the set `Z` of rules outside the window
(`Zᶜ` finite). This module shows that the solutions on one window differ by at most the ratio of
their frozen values, and that a scheme whose windows exhaust the rules reads the solved charge that
agrees with its assumed values at infinity; in general it stays within the largest ratio, read at
infinity, between the assumed values and any solved charge.

## Main results

* `CountableSkeleton.mul_le_of_mul_le_of_finite_compl` — comparison on a finite window: `u` finite
  at every rule and a subsolution on the window, `v` a supersolution on the window and nonzero
  there, `a ≤ 1`; `a·u ≤ v` outside the window gives `a·u ≤ v` at every rule. Every rule needs one
  production of positive charge; unnormalised shares.
* `CountableSkeleton.mul_le_of_layerPhiAtShares_eq_self` — two solutions on one finite window
  with frozen values `g`, `g'`: `a·g ≤ g'` outside the window (`a ≤ 1`) gives `a·y ≤ y'` at every
  rule, for `y` finite at every rule and `y'` nonzero on the window. Read both ways it bounds
  `y'/y` by the largest ratio of the frozen values, capped below by one.
* `CountableSkeleton.eq_of_layerPhiAtShares_eq_self` — the solution on a finite window is unique
  among those finite at every rule and nonzero on the window.
* `CountableSkeleton.exists_layerPhiAtShares_eq_self_between` — if `a·x ≤ g` and `a·g ≤ x`
  outside the window for a solved charge `x` and `0 < a ≤ 1`, a solution on the window exists
  between `a·x` and `a⁻¹·x`.
* `CountableSkeleton.limsup_div_le_max_one_limsup_div` — a scheme on windows that exhaust the
  rules, with frozen values `g`, stays within the largest ratio at infinity of `g` and a solved
  charge `x`: at every rule the lim sup of `y_k/x` is at most `max 1 (limsup_∞ g/x)` and the lim
  sup of `x/y_k` at most `max 1 (limsup_∞ x/g)`.
* `CountableSkeleton.tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity` — what a scheme
  reads: if `g` agrees at infinity with a solved charge `x`, the scheme's solutions tend to `x` at
  every rule.

## Modeling decisions

* A window is the complement of the frozen set `Z`; the scheme's solution on it is a fixed point
  of `CountableSkeleton.layerPhiAtShares γ m Z g`, which equals `g` on `Z` and the charged operator
  `chargedPhiAtShares` on the window. The scheme is a family of frozen sets `Z k` with finite
  complements over an index filter `l`, exhausting the rules (every rule lies outside `Z k`
  eventually along `l`), and a family of solutions `y k`. Finite at every rule and nonzero on its
  window are hypotheses on each solution: the layer operator also has fixed points infinite on
  the window, which a scheme does not read.
* "At infinity" is the cofinite filter on the rules; agreement at infinity is `AgreeAtInfinity`.
  Ratios live in `ℝ≥0∞`; the bounds are capped below by one because the comparison only moves
  factors `a ≤ 1`.
* The charge enters through one production of positive charge at every rule (a positive charge
  gives it); the shares are unnormalised.

## Scope

* The frozen values are arbitrary in the comparisons; the convergence needs a solved charge that
  agrees with them at infinity, and two solved charges agreeing with the same `g` at infinity are
  equal (`CountableSkeleton.IsSolvedCharge.eq_of_agreeAtInfinity`). Which solved charge exists for
  a given `g` is not decided here.
* A scheme that freezes rules at `0` or `∞` (a window solution not finite, or zero on the window)
  is outside the hypotheses.
* Iterating the charged operator from a start vector, and the grow grammars, are other schemes:
  nothing here identifies them with solutions on windows.
* The bounds are one lim sup at a time; no rate of convergence is given.

## Tags

countable skeleton, solved charge, layer operator, frozen rules, window, comparison at infinity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

/-- A family in `[0, ∞]` that, for every factor `a < 1`, eventually satisfies `a·z ≤ x` and
`a·x ≤ z`, tends to `x` when `x` is finite. -/
theorem ENNReal.tendsto_of_forall_lt_one_eventually {ι : Type*} {l : Filter ι} {z : ι → ℝ≥0∞}
    {x : ℝ≥0∞} (hx : x ≠ ⊤) (h : ∀ a : ℝ≥0∞, a < 1 → ∀ᶠ k in l, a * z k ≤ x ∧ a * x ≤ z k) :
    Tendsto z l (𝓝 x) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hx0 : x ≠ 0 := (pos_of_gt hb).ne'
    have hbx : b / x < 1 := (ENNReal.div_lt_iff (Or.inl hx0) (Or.inl hx)).mpr (by rwa [one_mul])
    obtain ⟨a, hba, ha1⟩ := exists_between hbx
    refine (h a ha1).mono fun k hk ↦ lt_of_lt_of_le ?_ hk.2
    exact (ENNReal.div_lt_iff (Or.inl hx0) (Or.inl hx)).mp hba
  · have hb0 : b ≠ 0 := (pos_of_gt hb).ne'
    have hxb : x / b < 1 := by
      rcases eq_or_ne b ⊤ with rfl | hbt
      · rw [ENNReal.div_top]; exact zero_lt_one
      · exact (ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hbt)).mpr (by rwa [one_mul])
    obtain ⟨a, hxa, ha1⟩ := exists_between hxb
    have ha0 : a ≠ 0 := (pos_of_gt hxa).ne'
    have hat : a ≠ ⊤ := (ha1.trans ENNReal.one_lt_top).ne
    have hxab : x < a * b := (ENNReal.div_lt_iff (Or.inl hb0) (Or.inr hx)).mp hxa
    refine (h a ha1).mono fun k hk ↦ ?_
    have hz : z k ≤ x / a := (ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl hat)).mpr
      (by rw [mul_comm]; exact hk.1)
    exact hz.trans_lt ((ENNReal.div_lt_iff (Or.inl ha0) (Or.inl hat)).mpr (by rwa [mul_comm]))

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Comparison on a finite window.** Let `Z` be a set of rules with finite complement (the
window). Let `u` be finite at every rule and a subsolution on the window, and `v` a supersolution
on the window, nonzero there, at unnormalised shares and a charge with a production of positive
charge at every rule. If `a·u ≤ v` (with `a ≤ 1`) at every rule of `Z`, then at every rule. -/
theorem mul_le_of_mul_le_of_finite_compl (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {Z : Set V} (hZ : Zᶜ.Finite) {u v : V → ℝ≥0∞}
    (hu : ∀ R, R ∉ Z → u R ≤ G.chargedPhiAtShares γ m u R) (hut : ∀ R, u R ≠ ⊤)
    (hv : ∀ R, R ∉ Z → G.chargedPhiAtShares γ m v R ≤ v R) (hv0 : ∀ R, R ∉ Z → v R ≠ 0)
    {a : ℝ≥0∞} (ha : a ≤ 1) (h : ∀ R, R ∈ Z → a * u R ≤ v R) : ∀ R, a * u R ≤ v R := by
  classical
  set F : Finset V := hZ.toFinset
  have hmemF : ∀ R, R ∈ F ↔ R ∉ Z := fun R ↦ by simp [F]
  set I : ℝ≥0∞ := F.inf fun R ↦ v R / u R with hI
  set b : ℝ≥0∞ := min a I with hb
  have hbv : b • u ≤ v := by
    intro R
    by_cases hR : R ∈ F
    · exact ENNReal.mul_le_of_le_div ((min_le_right _ _).trans (Finset.inf_le hR))
    · exact (mul_le_mul' (min_le_left a I) le_rfl).trans (h R (by simpa [hmemF] using hR))
  rcases eq_or_lt_of_le (min_le_left a I) with hba | hba
  · intro R
    have h7 : b * u R ≤ v R := hbv R
    rwa [hb, hba] at h7
  exfalso
  have hIa : I < a := by
    rcases min_lt_iff.mp hba with h' | h'
    · exact absurd h' (lt_irrefl _)
    · exact h'
  have hbI : b = I := min_eq_right hIa.le
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · rw [hI, hFe, Finset.inf_empty] at hIa
    exact not_top_lt hIa
  obtain ⟨R, hRF, hR⟩ := Finset.exists_mem_eq_inf F hFne fun R ↦ v R / u R
  have hRZ : R ∉ Z := (hmemF R).mp hRF
  have hb1 : b < 1 := hbI ▸ hIa.trans_le ha
  have hbR : b = v R / u R := hbI.trans hR
  have huR0 : u R ≠ 0 := by
    intro h0
    rw [h0, ENNReal.div_zero (hv0 R hRZ)] at hbR
    exact (hbR ▸ hb1).not_ge le_top
  have hb0 : b ≠ 0 := by
    rw [hbR]
    exact (ENNReal.div_pos (hv0 R hRZ) (hut R)).ne'
  have hbuR : b * u R = v R := by
    rw [hbR]
    exact ENNReal.div_mul_cancel huR0 (hut R)
  have hlow : b * u R ≤ G.chargedPhiAtShares γ m (b • u) R := by
    calc b * u R ≤ b * G.chargedPhiAtShares γ m u R := mul_le_mul' le_rfl (hu R hRZ)
      _ ≤ _ := by
        have := chargedPhiAtShares_smul_concave γ hm hb1.le u R
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        exact le_trans le_self_add this
  have hpos : 0 < G.chargedPhiAtShares γ m (b • u) R :=
    lt_of_lt_of_le (by rw [hbuR]; exact pos_iff_ne_zero.mpr (hv0 R hRZ)) hlow
  obtain ⟨q, hq⟩ := hγ R
  have hstrict := mul_chargedPhiAtShares_lt_smul hm hut hb0 hb1 hq hpos
  have : v R < v R :=
    calc v R = b * u R := hbuR.symm
      _ ≤ b * G.chargedPhiAtShares γ m u R := mul_le_mul' le_rfl (hu R hRZ)
      _ < G.chargedPhiAtShares γ m (b • u) R := hstrict
      _ ≤ G.chargedPhiAtShares γ m v R := (G.chargedPhiAtShares γ m).monotone hbv R
      _ ≤ v R := hv R hRZ
  exact lt_irrefl _ this

/-- A fixed point of the layer operator frozen on `Z` at `g` equals `g` on `Z`. -/
theorem layerPhiAtShares_eq_self_apply_of_mem {Z : Set V} {g y : V → ℝ≥0∞}
    (hy : G.layerPhiAtShares γ m Z g y = y) {R : V} (hR : R ∈ Z) : y R = g R := by
  classical
  rw [← hy, layerPhiAtShares_apply, Set.piecewise_eq_of_mem _ _ _ hR]

/-- A fixed point of the layer operator frozen on `Z` is fixed by the charged operator off `Z`. -/
theorem layerPhiAtShares_eq_self_apply_of_notMem {Z : Set V} {g y : V → ℝ≥0∞}
    (hy : G.layerPhiAtShares γ m Z g y = y) {R : V} (hR : R ∉ Z) :
    G.chargedPhiAtShares γ m y R = y R := by
  classical
  have hpw : Z.piecewise g y = y := by
    funext S
    by_cases hS : S ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hS, layerPhiAtShares_eq_self_apply_of_mem hy hS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  conv_rhs => rw [← hy, layerPhiAtShares_apply, Set.piecewise_eq_of_notMem _ _ _ hR, hpw]

/-- **Two solutions on one finite window differ by at most the ratio of their frozen values.**
Let `y`, `y'` be solutions on the window `Zᶜ` (finite) with frozen values `g`, `g'`, with `y`
finite at every rule and `y'` nonzero on the window, at unnormalised shares and a charge with a
production of positive charge at every rule. If `a·g ≤ g'` on `Z` (with `a ≤ 1`), then
`a·y ≤ y'` at every rule. -/
theorem mul_le_of_layerPhiAtShares_eq_self (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {Z : Set V} (hZ : Zᶜ.Finite) {g g' y y' : V → ℝ≥0∞}
    (hy : G.layerPhiAtShares γ m Z g y = y) (hy' : G.layerPhiAtShares γ m Z g' y' = y')
    (hyt : ∀ R, y R ≠ ⊤) (hy'0 : ∀ R, R ∉ Z → y' R ≠ 0) {a : ℝ≥0∞} (ha : a ≤ 1)
    (hg : ∀ R, R ∈ Z → a * g R ≤ g' R) : ∀ R, a * y R ≤ y' R :=
  mul_le_of_mul_le_of_finite_compl hγ hm hZ
    (fun R hR ↦ (layerPhiAtShares_eq_self_apply_of_notMem hy hR).ge) hyt
    (fun R hR ↦ (layerPhiAtShares_eq_self_apply_of_notMem hy' hR).le) hy'0 ha
    fun R hR ↦ by
      rw [layerPhiAtShares_eq_self_apply_of_mem hy hR, layerPhiAtShares_eq_self_apply_of_mem hy' hR]
      exact hg R hR

/-- **The solution on a finite window is unique** among those finite at every rule and nonzero
on the window, at unnormalised shares and a charge with a production of positive charge at every
rule. -/
theorem eq_of_layerPhiAtShares_eq_self (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {Z : Set V} (hZ : Zᶜ.Finite) {g y y' : V → ℝ≥0∞}
    (hy : G.layerPhiAtShares γ m Z g y = y) (hy' : G.layerPhiAtShares γ m Z g y' = y')
    (hyt : ∀ R, y R ≠ ⊤) (hy0 : ∀ R, R ∉ Z → y R ≠ 0) (hy't : ∀ R, y' R ≠ ⊤)
    (hy'0 : ∀ R, R ∉ Z → y' R ≠ 0) : y = y' := by
  funext R
  have h1 := mul_le_of_layerPhiAtShares_eq_self hγ hm hZ hy hy' hyt hy'0 le_rfl
    (fun S _ ↦ by rw [one_mul]) R
  have h2 := mul_le_of_layerPhiAtShares_eq_self hγ hm hZ hy' hy hy't hy0 le_rfl
    (fun S _ ↦ by rw [one_mul]) R
  rw [one_mul] at h1 h2
  exact le_antisymm h1 h2

/-- **A solution on a window exists near a solved charge.** If `x` is a solved charge, `0 < a ≤ 1`,
and the frozen values satisfy `a·x ≤ g` and `a·g ≤ x` on `Z`, the layer operator frozen on `Z` at
`g` has a fixed point `y` with `a·x ≤ y ≤ a⁻¹·x`; unnormalised shares, no hypothesis on the charge
or on `Z`. -/
theorem exists_layerPhiAtShares_eq_self_between (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) {Z : Set V} {g : V → ℝ≥0∞} {a : ℝ≥0∞}
    (ha0 : a ≠ 0) (ha : a ≤ 1) (hlow : ∀ R, R ∈ Z → a * x R ≤ g R)
    (hup : ∀ R, R ∈ Z → a * g R ≤ x R) :
    ∃ y, G.layerPhiAtShares γ m Z g y = y ∧ a • x ≤ y ∧ y ≤ a⁻¹ • x := by
  classical
  set T := G.layerPhiAtShares γ m Z g
  have hat : a ≠ ⊤ := (ha.trans_lt ENNReal.one_lt_top).ne
  set K : ℝ≥0 := a⁻¹.toNNReal with hK
  have hKe : (K : ℝ≥0∞) = a⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr ha0)
  have hK1 : 1 ≤ K := by
    rw [← ENNReal.coe_le_coe, hKe, ENNReal.coe_one]
    exact ENNReal.one_le_inv.mpr ha
  have hsub : a • x ≤ T (a • x) := by
    intro R
    rw [layerPhiAtShares_apply]
    by_cases hR : R ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hR]; exact hlow R hR
    · rw [Set.piecewise_eq_of_notMem _ _ _ hR]
      have hpw : a • x ≤ Z.piecewise g (a • x) := fun S ↦ by
        by_cases hS : S ∈ Z
        · rw [Set.piecewise_eq_of_mem _ _ _ hS]; exact hlow S hS
        · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
      have hc := chargedPhiAtShares_smul_concave γ hm ha x R
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.fixed] at hc
      calc (a • x) R = a * x R := rfl
        _ ≤ G.chargedPhiAtShares γ m (a • x) R := le_trans le_self_add hc
        _ ≤ _ := (G.chargedPhiAtShares γ m).monotone hpw R
  have hupx : ∀ R, R ∈ Z → g R ≤ a⁻¹ * x R := fun R hR ↦ by
    rw [← ENNReal.div_eq_inv_mul]
    exact (ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl hat)).mpr
      (by rw [mul_comm]; exact hup R hR)
  have hsup : T (a⁻¹ • x) ≤ a⁻¹ • x := by
    intro R
    rw [layerPhiAtShares_apply]
    by_cases hR : R ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hR]; exact hupx R hR
    · rw [Set.piecewise_eq_of_notMem _ _ _ hR]
      have hpw : Z.piecewise g (a⁻¹ • x) ≤ a⁻¹ • x := fun S ↦ by
        by_cases hS : S ∈ Z
        · rw [Set.piecewise_eq_of_mem _ _ _ hS]; exact hupx S hS
        · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
      have hsm := chargedPhiAtShares_smul_le γ m hK1 x
      rw [hKe, hx.fixed] at hsm
      exact ((G.chargedPhiAtShares γ m).monotone hpw R).trans (hsm R)
  have hxx : a • x ≤ a⁻¹ • x := fun R ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ha.trans (ENNReal.one_le_inv.mpr ha)) le_rfl
  refine ⟨T.nextFixed (a • x) hsub, (T.nextFixed (a • x) hsub).2, T.le_nextFixed hsub, ?_⟩
  change (OrderHom.const _ (a • x) ⊔ T).lfp ≤ a⁻¹ • x
  exact OrderHom.lfp_le _ (sup_le hxx hsup)

variable {ι : Type*} {l : Filter ι}

/-- Along finite windows that exhaust the rules, a comparison `a·g ≤ x` (with `a ≤ 1`) of the frozen
values with a solved charge outside a finite set of rules carries over to the solutions at every
rule, eventually. Here every solution is finite at every rule, the shares are unnormalised and every
rule has a production of positive charge. -/
theorem eventually_mul_le_solvedCharge_of_layerPhiAtShares_eq_self
    (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) {Z : ι → Set V} (hZ : ∀ k, (Z k)ᶜ.Finite)
    (hex : ∀ R, ∀ᶠ k in l, R ∉ Z k) {g : V → ℝ≥0∞} {y : ι → V → ℝ≥0∞}
    (hy : ∀ k, G.layerPhiAtShares γ m (Z k) g (y k) = y k) (hyt : ∀ k R, y k R ≠ ⊤)
    {a : ℝ≥0∞} (ha : a ≤ 1) (hg : ∀ᶠ R in Filter.cofinite, a * g R ≤ x R) (R : V) :
    ∀ᶠ k in l, a * y k R ≤ x R := by
  have hB : {S | ¬ a * g S ≤ x S}.Finite := Filter.eventually_cofinite.mp hg
  have hall : ∀ᶠ k in l, ∀ S ∈ {S | ¬ a * g S ≤ x S}, S ∉ Z k :=
    (Filter.eventually_all_finite hB).mpr fun S _ ↦ hex S
  refine hall.mono fun k hk ↦ ?_
  have hZx : ∀ S, S ∈ Z k → a * y k S ≤ x S := fun S hS ↦ by
    rw [layerPhiAtShares_eq_self_apply_of_mem (hy k) hS]
    by_contra hc
    exact hk S hc hS
  exact mul_le_of_mul_le_of_finite_compl hγ hm (hZ k)
    (fun S hS ↦ (layerPhiAtShares_eq_self_apply_of_notMem (hy k) hS).ge) (hyt k)
    (fun S _ ↦ hx.fixed.le S) (fun S _ ↦ (hx.pos S).ne') ha hZx R

/-- Along finite windows that exhaust the rules, a comparison `a·x ≤ g` (with `a ≤ 1`) of a solved
charge with the frozen values outside a finite set of rules carries over to the solutions at every
rule, eventually. Here every solution is nonzero on its window, the shares are unnormalised and
every rule has a production of positive charge. -/
theorem eventually_mul_solvedCharge_le_of_layerPhiAtShares_eq_self
    (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) {Z : ι → Set V} (hZ : ∀ k, (Z k)ᶜ.Finite)
    (hex : ∀ R, ∀ᶠ k in l, R ∉ Z k) {g : V → ℝ≥0∞} {y : ι → V → ℝ≥0∞}
    (hy : ∀ k, G.layerPhiAtShares γ m (Z k) g (y k) = y k)
    (hy0 : ∀ k R, R ∉ Z k → y k R ≠ 0)
    {a : ℝ≥0∞} (ha : a ≤ 1) (hg : ∀ᶠ R in Filter.cofinite, a * x R ≤ g R) (R : V) :
    ∀ᶠ k in l, a * x R ≤ y k R := by
  have hB : {S | ¬ a * x S ≤ g S}.Finite := Filter.eventually_cofinite.mp hg
  have hall : ∀ᶠ k in l, ∀ S ∈ {S | ¬ a * x S ≤ g S}, S ∉ Z k :=
    (Filter.eventually_all_finite hB).mpr fun S _ ↦ hex S
  refine hall.mono fun k hk ↦ ?_
  have hZx : ∀ S, S ∈ Z k → a * x S ≤ y k S := fun S hS ↦ by
    rw [layerPhiAtShares_eq_self_apply_of_mem (hy k) hS]
    by_contra hc
    exact hk S hc hS
  exact mul_le_of_mul_le_of_finite_compl hγ hm (hZ k) (fun S _ ↦ hx.fixed.ge S) hx.ne_top
    (fun S hS ↦ (layerPhiAtShares_eq_self_apply_of_notMem (hy k) hS).le) (hy0 k) ha hZx R

/-- **A scheme stays within the largest ratio at infinity.** On finite windows that exhaust the
rules, with frozen values `g` and solutions `y_k` finite at every rule and nonzero on their windows,
at unnormalised shares and a charge with a production of positive charge at every rule: for every
solved charge `x` and every rule `R`, the lim sup of `y_k(R)/x(R)` is at most
`max 1 (limsup_∞ g/x)`, and the lim sup of `x(R)/y_k(R)` at most `max 1 (limsup_∞ x/g)`. -/
theorem limsup_div_le_max_one_limsup_div (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    {Z : ι → Set V} (hZ : ∀ k, (Z k)ᶜ.Finite) (hex : ∀ R, ∀ᶠ k in l, R ∉ Z k)
    {g : V → ℝ≥0∞} {y : ι → V → ℝ≥0∞} (hy : ∀ k, G.layerPhiAtShares γ m (Z k) g (y k) = y k)
    (hyt : ∀ k R, y k R ≠ ⊤) (hy0 : ∀ k R, R ∉ Z k → y k R ≠ 0) (R : V) :
    limsup (fun k ↦ y k R / x R) l ≤ max 1 (limsup (fun S ↦ g S / x S) Filter.cofinite) ∧
      limsup (fun k ↦ x R / y k R) l ≤ max 1 (limsup (fun S ↦ x S / g S) Filter.cofinite) := by
  constructor
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hct
    · exact le_top
    have hc1 : 1 < c := (le_max_left _ _).trans_lt hc
    have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
    have hev : ∀ᶠ S in Filter.cofinite, c⁻¹ * g S ≤ x S :=
      (eventually_lt_of_limsup_lt ((le_max_right _ _).trans_lt hc)).mono fun S hS ↦
        (ENNReal.inv_mul_le_iff hc0 hct).mpr
          ((ENNReal.div_le_iff_le_mul (Or.inr hct) (Or.inr hc0)).mp hS.le)
    refine limsup_le_of_le (h := ?_)
    refine (eventually_mul_le_solvedCharge_of_layerPhiAtShares_eq_self hγ hm hx hZ hex hy hyt
      (ENNReal.inv_le_one.mpr hc1.le) hev R).mono fun k hk ↦ ?_
    exact (ENNReal.div_le_iff_le_mul (Or.inr hct) (Or.inr hc0)).mpr
      ((ENNReal.inv_mul_le_iff hc0 hct).mp hk)
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hct
    · exact le_top
    have hc1 : 1 < c := (le_max_left _ _).trans_lt hc
    have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
    have hev : ∀ᶠ S in Filter.cofinite, c⁻¹ * x S ≤ g S :=
      (eventually_lt_of_limsup_lt ((le_max_right _ _).trans_lt hc)).mono fun S hS ↦
        (ENNReal.inv_mul_le_iff hc0 hct).mpr
          ((ENNReal.div_le_iff_le_mul (Or.inr hct) (Or.inr hc0)).mp hS.le)
    refine limsup_le_of_le (h := ?_)
    refine (eventually_mul_solvedCharge_le_of_layerPhiAtShares_eq_self hγ hm hx hZ hex hy hy0
      (ENNReal.inv_le_one.mpr hc1.le) hev R).mono fun k hk ↦ ?_
    exact (ENNReal.div_le_iff_le_mul (Or.inr hct) (Or.inr hc0)).mpr
      ((ENNReal.inv_mul_le_iff hc0 hct).mp hk)

/-- **What a scheme reads.** On finite windows that exhaust the rules, with frozen values `g` and
solutions `y_k` finite at every rule and nonzero on their windows, at unnormalised shares and a
charge with a production of positive charge at every rule: if `g` agrees at infinity with a solved
charge `x`, then `y_k(R)` tends to `x(R)` at every rule `R`. -/
theorem tendsto_of_layerPhiAtShares_eq_self_of_agreeAtInfinity
    (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) {Z : ι → Set V} (hZ : ∀ k, (Z k)ᶜ.Finite)
    (hex : ∀ R, ∀ᶠ k in l, R ∉ Z k) {g : V → ℝ≥0∞} {y : ι → V → ℝ≥0∞}
    (hy : ∀ k, G.layerPhiAtShares γ m (Z k) g (y k) = y k) (hyt : ∀ k R, y k R ≠ ⊤)
    (hy0 : ∀ k R, R ∉ Z k → y k R ≠ 0) (hgx : AgreeAtInfinity g x) (R : V) :
    Tendsto (fun k ↦ y k R) l (𝓝 (x R)) :=
  ENNReal.tendsto_of_forall_lt_one_eventually (hx.ne_top R) fun a ha ↦
    (eventually_mul_le_solvedCharge_of_layerPhiAtShares_eq_self hγ hm hx hZ hex hy hyt ha.le
      ((hgx a ha).mono fun _ hS ↦ hS.1) R).and
    (eventually_mul_solvedCharge_le_of_layerPhiAtShares_eq_self hγ hm hx hZ hex hy hy0 ha.le
      ((hgx a ha).mono fun _ hS ↦ hS.2) R)

end CountableSkeleton

end PricedGrammars
