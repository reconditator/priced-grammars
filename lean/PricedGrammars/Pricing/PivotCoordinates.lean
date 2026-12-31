/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Skeleton.DepthDecreasingProduction

/-!
# Pivot coordinates at an arbitrary choice of pivots

A *choice of pivots* picks one production `piv R` of every rule `R`. Taking `piv R` as the pivot
of its rule, a share vector, a row
assignment and a vector of expected uses are written by their entries at the other productions:

* a share vector `m` by the ratios `m_p / n_R`, `n_R` the number of productions of `R`;
* rows `Q` by the entries `Q(p|R)`;
* expected uses `t` by the entries `t(p)`.

A rule with a single production contributes no coordinate (its production is the pivot). The
pivot entry of a share vector is `n_R·(1 − Σ_{others} m_q/n_R)` and the pivot entry of a row is
`1 − Σ_{others} Q(q|R)`. In these coordinates the chart (shares to rows), the expected uses of
rows from a start `s`, and their composite (shares to expected uses) are
maps of the coordinate space to itself, and their Jacobian determinants are defined. At the
choice `Skeleton.witnessPivotChoice` (the witness production of every rule) the objects have names
of their own, in `PricedGrammars.Pricing.WitnessPivotCoordinates`.

## Main definitions

* `Skeleton.PivotChoice` — a choice of one production per rule.
* `Skeleton.witnessPivotChoice` — the choice of the witness production of every rule.
* `Skeleton.IsPivotOf`, `Skeleton.PivotCoordIdx` — the chosen production of its rule as pivot,
  and the index type of the coordinates (the productions that are not pivots).
* `Skeleton.pivotCoords` — the coordinates of rows or of expected uses: the entries at the
  non-pivot productions.
* `Skeleton.pivotShareCoords` — the coordinates of shares: the ratios `m_p / n_R` at the
  non-pivot productions.
* `Skeleton.pivotCoordShares`, `Skeleton.pivotCoordRows` — the shares and the rows of
  coordinates (the pivot entries restored).
* `Skeleton.pivotChartMap`, `Skeleton.pivotUsesMap`, `Skeleton.pivotSharesUsesMap` — the chart,
  the expected uses and their composite, read in pivot coordinates.
* `Skeleton.pivotChartJacDet`, `Skeleton.pivotUsesJacDet`, `Skeleton.pivotSharesUsesJacDet` —
  their Jacobian determinants.

## Main results

* `Skeleton.isPivotOf_iff` — a production is the pivot exactly when it is the chosen production
  of its rule.
* `Skeleton.pivotShareCoords_pivotCoordShares`, `Skeleton.pivotCoords_pivotCoordRows` —
  coordinates of the shares (rows) of coordinates are the coordinates, at every choice of pivots.
* `Skeleton.pivotCoordShares_pivotShareCoords` — shares normalised to `Σ_p m_p = n_R` are
  recovered from their coordinates; `Skeleton.pivotCoordRows_pivotCoords` — rows summing to one
  are recovered from theirs; both at every choice of pivots.
* `Skeleton.sum_not_isPivotOf` — the sum over the non-pivot productions is the total minus the
  pivot entry.
* `Skeleton.finrank_pivotCoordIdx` — the space of pivot coordinates has dimension
  `Σ_R (n_R − 1)`, at every choice of pivots.
* `Skeleton.isOpenEmbedding_pivotCoords` — at every choice of pivots, reading a proper strictly
  positive law at the non-pivot productions is an open embedding into the coordinate space: the
  pivot coordinates are a chart of the proper strictly positive rows.

## Modeling decisions

* **A choice of pivots** is a dependent function `piv : ∀ R, G.Production R`: one
  production for every rule, on every skeleton.
  `Skeleton.witnessProduction hG` yields such a choice, which makes the witness-pivot coordinates an
  instance.
* **One choice for both sides.** The same pivot is dropped in the domain (shares) and in the
  codomain (rows or expected uses) of each map.
* **Share coordinates are ratios.** The share coordinate at `p` is `m_p / n_R`; the row and
  expected-use coordinates are the entries themselves.
* **The three maps.** The chart is `Skeleton.chart γ`; the expected uses of rows `Q` from `s`
  are `Gr_Q(s, R)·Q(p|R)` with `Gr_Q(s, ·) = Skeleton.treeLawVisitation Q s`, the Neumann
  visitation. All three maps are total and inherit those objects' junk values (`0` where the Neumann
  series does not sum, the chart's junk values off share vectors).
* **Determinants.** A Jacobian determinant is `LinearMap.det` of the Fréchet derivative `fderiv`
  of the map at the coordinates of the point; JUNK VALUE `0` where the map is not
  differentiable (on a nonempty coordinate space). The quantities of interest are their
  absolute values.

## Scope

Definitions, their round-trip lemmas, and the
chart of the proper strictly positive rows (`Skeleton.isOpenEmbedding_pivotCoords`) only. That
the absolute values of the Jacobian determinants do not depend on the choice of pivots, that the
share coordinates are a chart of the open share simplex, that the three maps are differentiable
there, and every formula for the Jacobian determinants are not proved here.

## Tags

pivot, local coordinates, share simplex, Jacobian determinant
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Choices of pivots -/

/-- **A choice of pivots**: one production of every rule. -/
abbrev PivotChoice : Type _ := ∀ R : V, G.Production R

/-- **The witness choice of pivots** on a productive skeleton: the witness production
`Skeleton.witnessProduction` of every rule. -/
noncomputable def witnessPivotChoice (hG : G.Productive) : G.PivotChoice :=
  fun _ => G.witnessProduction hG _

variable (piv : G.PivotChoice)

/-- A production `p` of `R` is **the pivot** of its rule under the choice `piv` when it is the
chosen production `piv R`. -/
def IsPivotOf {R : V} (p : G.Production R) : Prop :=
  p = piv R

/-- A production is the pivot exactly when it is the chosen production of its rule. -/
lemma isPivotOf_iff {R : V} (p : G.Production R) :
    G.IsPivotOf piv p ↔ p = piv R := Iff.rfl

/-- **The index type of the pivot coordinates** under the choice `piv`: the productions
`⟨R, p⟩` that are not the pivot of their rule. -/
def PivotCoordIdx : Type _ := {a : Σ R : V, G.Production R // ¬ G.IsPivotOf piv a.2}

open Classical in
/-- The pivot coordinates are finitely many (classical decidability of the pivot). -/
noncomputable instance : Fintype (G.PivotCoordIdx piv) :=
  inferInstanceAs (Fintype {a : Σ R : V, G.Production R // ¬ G.IsPivotOf piv a.2})

/-- Equality of pivot coordinates is decided classically. -/
noncomputable instance : DecidableEq (G.PivotCoordIdx piv) := Classical.decEq _

/-! ### The coordinate maps -/

/-- **The pivot coordinates of rows or of expected uses** `f`: the entries of `f` at the
productions that are not pivots. -/
def pivotCoords (f : G.ProdFun) : G.PivotCoordIdx piv → ℝ := fun a => f a.1.1 a.1.2

/-- **The pivot coordinates of shares** `m`: the ratios `m_p / n_R` at the productions that are not
pivots, `n_R` the number of productions of `R`. -/
noncomputable def pivotShareCoords (m : G.ProdFun) : G.PivotCoordIdx piv → ℝ :=
  fun a => m a.1.1 a.1.2 / G.n a.1.1

open Classical in
/-- **The shares of pivot coordinates** `ϑ`: `n_R·ϑ_p` off the pivot, and
`n_R·(1 − Σ_{q not the pivot} ϑ_q)` at the pivot of `R`, `n_R` the number of productions of `R`. -/
noncomputable def pivotCoordShares (ϑ : G.PivotCoordIdx piv → ℝ) : G.ProdFun :=
  fun R p =>
    if h : G.IsPivotOf piv p then
      (G.n R : ℝ) * (1 - ∑ q : {q : G.Production R // ¬ G.IsPivotOf piv q},
        ϑ ⟨⟨R, q.1⟩, q.2⟩)
    else (G.n R : ℝ) * ϑ ⟨⟨R, p⟩, h⟩

open Classical in
/-- **The rows of pivot coordinates** `ϑ`: `ϑ_p` off the pivot, and
`1 − Σ_{q not the pivot} ϑ_q` at the pivot of `R`. -/
noncomputable def pivotCoordRows (ϑ : G.PivotCoordIdx piv → ℝ) : G.ProdFun :=
  fun R p =>
    if h : G.IsPivotOf piv p then
      1 - ∑ q : {q : G.Production R // ¬ G.IsPivotOf piv q}, ϑ ⟨⟨R, q.1⟩, q.2⟩
    else ϑ ⟨⟨R, p⟩, h⟩

/-- **Coordinates of the shares of coordinates are the coordinates.** -/
theorem pivotShareCoords_pivotCoordShares (ϑ : G.PivotCoordIdx piv → ℝ) :
    G.pivotShareCoords piv (G.pivotCoordShares piv ϑ) = ϑ := by
  funext a
  simp only [pivotShareCoords, pivotCoordShares, dif_neg a.2]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (G.n_ne_zero _))

/-- **Coordinates of the rows of coordinates are the coordinates.** -/
theorem pivotCoords_pivotCoordRows (ϑ : G.PivotCoordIdx piv → ℝ) :
    G.pivotCoords piv (G.pivotCoordRows piv ϑ) = ϑ := by
  funext a
  simp only [pivotCoords, pivotCoordRows, dif_neg a.2]
  rfl

open Classical in
/-- The sum of a function over the productions that are not the pivot is its total minus its
value at the pivot. -/
lemma sum_not_isPivotOf {R : V} {p : G.Production R} (hp : G.IsPivotOf piv p)
    (f : G.Production R → ℝ) :
    ∑ q : {q : G.Production R // ¬ G.IsPivotOf piv q}, f q.1 = ∑ q, f q - f p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  congr 1
  refine (Finset.sum_subtype _ (fun q => ?_) f).symm
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, IsPivotOf] at hp ⊢
  rw [hp]

/-- **Normalised shares are recovered from their pivot coordinates**: if at every rule `R` the
shares sum to the number `n_R` of its productions, the shares of their coordinates are themselves.
-/
theorem pivotCoordShares_pivotShareCoords {m : G.ProdFun} (hm : G.IsShareNormalized m) :
    G.pivotCoordShares piv (G.pivotShareCoords piv m) = m := by
  funext R p
  by_cases h : G.IsPivotOf piv p
  · have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    simp only [pivotCoordShares, dif_pos h, pivotShareCoords]
    rw [← Finset.sum_div, G.sum_not_isPivotOf piv h (m R), hm R]
    field_simp
    ring
  · simp only [pivotCoordShares, dif_neg h, pivotShareCoords]
    exact mul_div_cancel₀ _
      (Nat.cast_ne_zero.2 (G.n_ne_zero _))

/-- **Rows summing to one are recovered from their pivot coordinates.** -/
theorem pivotCoordRows_pivotCoords {Q : G.ProdFun}
    (hQ : ∀ R, ∑ p : G.Production R, Q R p = 1) :
    G.pivotCoordRows piv (G.pivotCoords piv Q) = Q := by
  funext R p
  by_cases h : G.IsPivotOf piv p
  · simp only [pivotCoordRows, dif_pos h, pivotCoords]
    rw [G.sum_not_isPivotOf piv h (Q R), hQ R]
    ring
  · simp only [pivotCoordRows, dif_neg h, pivotCoords]

/-! ### The three maps and their Jacobian determinants -/

variable [DecidableEq V]

/-- **The chart in pivot coordinates** at a charge `γ`: coordinates of shares to coordinates of
the pricing output `Skeleton.chart γ m` at the shares of the coordinates. -/
noncomputable def pivotChartMap (γ : G.ProdFun) :
    (G.PivotCoordIdx piv → ℝ) → (G.PivotCoordIdx piv → ℝ) :=
  fun ϑ => G.pivotCoords piv (G.chart γ (G.pivotCoordShares piv ϑ))

/-- **The expected uses in pivot coordinates** from a start `s`: coordinates of rows `Q` to
coordinates of the expected uses `t^Q_s(p) = Gr_Q(s, R)·Q(p|R)` (`Gr_Q(s, ·)` the tree-law
visitation `Skeleton.treeLawVisitation`) at the rows of the coordinates. -/
noncomputable def pivotUsesMap (s : V) :
    (G.PivotCoordIdx piv → ℝ) → (G.PivotCoordIdx piv → ℝ) :=
  fun ϑ => G.pivotCoords piv fun R p =>
    G.treeLawVisitation (G.pivotCoordRows piv ϑ) s R * G.pivotCoordRows piv ϑ R p

/-- **Shares to expected uses in pivot coordinates** at a charge `γ` and a start `s`:
coordinates of shares to coordinates of the expected uses from `s` of the pricing output at the
shares of the coordinates. -/
noncomputable def pivotSharesUsesMap (γ : G.ProdFun) (s : V) :
    (G.PivotCoordIdx piv → ℝ) → (G.PivotCoordIdx piv → ℝ) :=
  fun ϑ => G.pivotCoords piv fun R p =>
    G.treeLawVisitation (G.chart γ (G.pivotCoordShares piv ϑ)) s R *
      G.chart γ (G.pivotCoordShares piv ϑ) R p

/-- **The Jacobian determinant of the chart** `det Dχ_γ` at shares `m`, in the pivot
coordinates of `piv`. JUNK VALUE: `0` where the map is not differentiable. -/
noncomputable def pivotChartJacDet (γ m : G.ProdFun) : ℝ :=
  LinearMap.det (fderiv ℝ (G.pivotChartMap piv γ) (G.pivotShareCoords piv m) :
    (G.PivotCoordIdx piv → ℝ) →ₗ[ℝ] (G.PivotCoordIdx piv → ℝ))

/-- **The Jacobian determinant of the expected uses** `det Dt` at rows `Q` from a start `s`, in
the pivot coordinates of `piv`. JUNK VALUE: `0` where the map is not differentiable. -/
noncomputable def pivotUsesJacDet (s : V) (Q : G.ProdFun) : ℝ :=
  LinearMap.det (fderiv ℝ (G.pivotUsesMap piv s) (G.pivotCoords piv Q) :
    (G.PivotCoordIdx piv → ℝ) →ₗ[ℝ] (G.PivotCoordIdx piv → ℝ))

/-- **The Jacobian determinant of shares to expected uses** `det D(t ∘ χ_γ)` at shares `m` from
a start `s`, in the pivot coordinates of `piv`. JUNK VALUE: `0` where the map is not
differentiable. -/
noncomputable def pivotSharesUsesJacDet (γ : G.ProdFun) (s : V) (m : G.ProdFun) : ℝ :=
  LinearMap.det (fderiv ℝ (G.pivotSharesUsesMap piv γ s) (G.pivotShareCoords piv m) :
    (G.PivotCoordIdx piv → ℝ) →ₗ[ℝ] (G.PivotCoordIdx piv → ℝ))

end Skeleton

namespace Skeleton

section PivotChart

open Set Topology Module

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The pivot coordinates have dimension `Σ_R (n_R − 1)`, `n_R` the number of productions of `R`: a
rule contributes all but its pivot. -/
theorem finrank_pivotCoordIdx (piv : G.PivotChoice) :
    finrank ℝ (G.PivotCoordIdx piv → ℝ) = ∑ R, (G.n R - 1) := by
  classical
  let e : G.PivotCoordIdx piv ≃ Σ R, {q : G.Production R // ¬ G.IsPivotOf piv q} :=
    { toFun := fun a ↦ ⟨a.1.1, a.1.2, a.2⟩
      invFun := fun b ↦ ⟨⟨b.1, b.2.1⟩, b.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [Fintype.card_subtype_compl]
  have h1 : Fintype.card {q : G.Production R // G.IsPivotOf piv q} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨piv R, (G.isPivotOf_iff piv _).mpr rfl⟩, fun q ↦
      Subtype.ext ((G.isPivotOf_iff piv _).mp q.2)⟩
  rw [h1]
  rfl

/-- **The pivot coordinates are a chart of the strictly positive laws**: at every choice of
pivots, reading a proper strictly positive law at the productions that are not pivots is an
open embedding into `G.PivotCoordIdx piv → ℝ`. -/
theorem isOpenEmbedding_pivotCoords (piv : G.PivotChoice) :
    IsOpenEmbedding fun Q : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} ↦
      G.pivotCoords piv Q.1 := by
  classical
  set φ : {Q : G.ProdFun // G.IsProperLaw Q ∧ G.IsPositiveLaw Q} → (G.PivotCoordIdx piv → ℝ) :=
    fun Q ↦ G.pivotCoords piv Q.1 with hφ
  have hLc : Continuous (G.pivotCoordRows piv) := by
    refine continuous_pi fun R ↦ continuous_pi fun p ↦ ?_
    by_cases h : G.IsPivotOf piv p
    · simp only [pivotCoordRows, dif_pos h]
      exact continuous_const.sub (continuous_finsetSum _ fun q _ ↦ continuous_apply _)
    · simp only [pivotCoordRows, dif_neg h]
      exact continuous_apply _
  have hLd : G.pivotCoordRows piv ∘ φ = Subtype.val := by
    funext Q
    exact G.pivotCoordRows_pivotCoords piv Q.2.1.2
  have hφc : Continuous φ :=
    continuous_pi fun a ↦ (continuous_apply a.1.2).comp
      ((continuous_apply a.1.1).comp continuous_subtype_val)
  have hind : IsInducing φ := IsInducing.of_comp hφc hLc (hLd ▸ IsInducing.subtypeVal)
  have hinj : Function.Injective φ := fun Q Q' h ↦ Subtype.ext <| by
    rw [← congrFun hLd Q, ← congrFun hLd Q', Function.comp_apply, Function.comp_apply, h]
  have hrange : range φ = {ϑ | (∀ a, 0 < ϑ a) ∧ ∀ R,
      ∑ q : {q : G.Production R // ¬ G.IsPivotOf piv q}, ϑ ⟨⟨R, q.1⟩, q.2⟩ < 1} := by
    ext ϑ
    constructor
    · rintro ⟨Q, rfl⟩
      refine ⟨fun a ↦ Q.2.2 _ _, fun R ↦ ?_⟩
      have hp : G.IsPivotOf piv (piv R) := rfl
      have := G.sum_not_isPivotOf piv hp (Q.1 R)
      simp only [hφ, pivotCoords]
      rw [this, Q.2.1.2 R]
      linarith [Q.2.2 R (piv R)]
    · rintro ⟨hpos, hlt⟩
      set Q := G.pivotCoordRows piv ϑ with hQ
      have hoff : ∀ R (q : {q : G.Production R // ¬ G.IsPivotOf piv q}),
          Q R q.1 = ϑ ⟨⟨R, q.1⟩, q.2⟩ := fun R q ↦ by
        simp only [hQ, pivotCoordRows, dif_neg q.2]
      have hon : ∀ R {p : G.Production R}, G.IsPivotOf piv p →
          Q R p = 1 - ∑ q : {q : G.Production R // ¬ G.IsPivotOf piv q}, ϑ ⟨⟨R, q.1⟩, q.2⟩ :=
        fun R p hp ↦ by simp only [hQ, pivotCoordRows, dif_pos hp]
      have hQpos : ∀ R p, 0 < Q R p := by
        intro R p
        by_cases h : G.IsPivotOf piv p
        · rw [hon R h]
          linarith [hlt R]
        · simpa only [hQ, pivotCoordRows, dif_neg h] using hpos ⟨⟨R, p⟩, h⟩
      have hQsum : ∀ R, ∑ p, Q R p = 1 := by
        intro R
        have hp : G.IsPivotOf piv (piv R) := rfl
        have h := G.sum_not_isPivotOf piv hp (Q R)
        rw [Finset.sum_congr rfl fun q _ ↦ hoff R q, hon R hp] at h
        linarith
      exact ⟨⟨Q, ⟨fun R p ↦ (hQpos R p).le, hQsum⟩, hQpos⟩, G.pivotCoords_pivotCoordRows piv ϑ⟩
  have hopen : IsOpen {ϑ : G.PivotCoordIdx piv → ℝ | (∀ a, 0 < ϑ a) ∧ ∀ R,
      ∑ q : {q : G.Production R // ¬ G.IsPivotOf piv q}, ϑ ⟨⟨R, q.1⟩, q.2⟩ < 1} := by
    rw [ofPred_and, ofPred_forall, ofPred_forall]
    refine (isOpen_iInter_of_finite fun a ↦ isOpen_lt continuous_const (continuous_apply a)).inter
      (isOpen_iInter_of_finite fun R ↦ ?_)
    exact isOpen_lt (continuous_finsetSum _ fun q _ ↦ continuous_apply _) continuous_const
  exact ⟨⟨hind, hinj⟩, hrange ▸ hopen⟩

end PivotChart

end Skeleton

end PricedGrammars
