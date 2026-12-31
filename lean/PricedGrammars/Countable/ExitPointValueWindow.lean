/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
import PricedGrammars.Countable.ConductanceSeriesBracket
import PricedGrammars.Countable.FrozenWindowScheme
import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
import PricedGrammars.Countable.RuleTruncationCertificates

/-!
# Finite windows under the positive rule floor; a value held at an exit point

On a countable skeleton, a finite window is the complement of a set `Z` of rules held at boundary
values `u`; its solutions are the fixed points of the layer operator
`CountableSkeleton.layerPhiAtShares γ m Z u`. Under the positive rule floor alone (any charge, any
shares, any share scale) this module compares a subsolution on the window with every fixed point
of the window map by the largest ratio over the window's rules. Three consequences follow: a
finite window has at most one solution finite on the window; every solved charge lies below every
rule truncation with finitely many rules kept, hence below the rule-truncation limit; and the least
fixed point of the window map scales with its boundary values, so that, with a value held at one
exit point and `⊤` beyond, it is monotone and continuous in that value.

## Main results

* `CountableSkeleton.chargedPhiAtShares_apply_le_of_le_on_refs` — the charged operator at a rule
  reads a vector only at the rules referenced by the rule's productions of nonzero share; no
  hypothesis.
* `CountableSkeleton.le_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor` — the comparison:
  under the positive rule floor, on a finite window, a vector finite on the window, a subsolution
  there and below the boundary values lies below every fixed point of the window map.
* `CountableSkeleton.eq_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor` — under the positive
  rule floor, two fixed points of the window map finite on a finite window are equal.
* `CountableSkeleton.le_lfp_layerPhiAtShares_top_of_isSubsolution`,
  `CountableSkeleton.IsSolvedCharge.le_iInf_lfp_layerPhiAtShares_top` — under the positive rule
  floor, every subsolution finite on a finite window lies below the least fixed point of the
  window map with `⊤` held outside the window; every solved charge lies below the rule-truncation
  limit, for every indexing of the rules with finitely many rules at each level. No reach, no
  exit-point and no share-scale hypothesis.
* `CountableSkeleton.lfp_layerPhiAtShares_smul_le`, `CountableSkeleton.smul_lfp_layerPhiAtShares_le`
  — the least fixed point of the window map with boundary `c • u` is at most `c` times the one with
  boundary `u` for `1 ≤ c < ⊤` (no hypothesis), and at least `a` times it for `a ≤ 1` under the
  positive rule floor where the latter is finite on a finite window.
* `CountableSkeleton.lfp_layerPhiAtShares_le_piecewise_smul` — a supersolution `x` on the window
  and boundary values at most `c • x` at the rules the window's productions of nonzero share
  reference bound the least fixed point of the window map by `c • x` on the window.
* `CountableSkeleton.monotone_lfp_layerPhiAtShares_smul`,
  `CountableSkeleton.continuousOn_lfp_layerPhiAtShares_smul_apply` — along the boundaries `b • u`
  the least fixed point is monotone in `b`, and under the positive rule floor, on a finite window,
  where it is finite on the window for every finite `b`, continuous in `b ∈ (0, ⊤)` at every rule.
* `CountableSkeleton.smul_update_top_one` — for `b ≠ 0` the boundary holding `b` at the exit point
  `g` and `⊤` elsewhere is `b` times the one holding `1`.
* `CountableSkeleton.lfp_layerPhiAtShares_update_top_apply_ne_top`,
  `CountableSkeleton.continuousOn_lfp_layerPhiAtShares_update_top_apply` — the single-exit form:
  when the window's productions of nonzero share reference the rules of `Z` only at one exit point
  `g`, with a supersolution on the window finite on the window and finite and nonzero at `g`, the
  window map holding `b` at `g` and `⊤` elsewhere on `Z` has its least fixed point finite on the
  window for every finite `b`, and, on a finite window under the positive rule floor, continuous in
  `b ∈ (0, ⊤)` at every rule.

## Modeling decisions

* A window is the complement of `Z`; boundary values are a vector `u` read on `Z`; the window
  map is `CountableSkeleton.layerPhiAtShares γ m Z u`, which equals `u` on `Z` and the charged
  operator on the window. The value at `⊤` beyond the exit point is the rule truncation's
  convention: a production referencing such a rule leaves the harmonic sum.
* The window solution at a boundary is read as the least fixed point of the window map. Where a
  fixed point finite on the window exists, the least one is finite on the window and, under the
  positive rule floor, it is the only such fixed point
  (`CountableSkeleton.eq_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor`).
* The positive rule floor `CountableSkeleton.HasPositiveRuleFloor` is the one hypothesis on the
  charge and the shares wherever a comparison is made; it makes every fixed point positive and
  makes scaling by `a > 1` strict where a vector is finite and fixed
  (`CountableSkeleton.chargedPhiAtShares_smul_apply_lt`). No share-scale condition is used.
* The value `b` held at the exit point enters as the boundary `Function.update (fun _ ↦ ⊤) g b`,
  which for `b ≠ 0` is `b` times the boundary at `b = 1`; the continuity is stated on `b ∈ (0, ⊤)`
  in `[0, ∞]`.

## Scope

* Everything here is on one window. Gluing window solutions along an exhaustion into a solved
  charge, the strict growth of a window solution in the value held at the exit point, and the limit
  of the window solutions as that value grows are not treated here.
* The bound of a solved charge by the rule-truncation limit is one-sided; whether the limit is
  itself a solved charge, or equals the greatest fixed point, is not decided here.
* Finiteness of the window solution is proved here only from a supersolution on the window that
  bounds the referenced boundary values; at other boundaries it is not treated here.

## Tags

countable skeleton, window, exit point, layer operator, positive rule floor, comparison, rule
truncation, solved charge
-/

@[expose] public section

noncomputable section

open Filter Topology Set

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The charged operator reads only referenced rules of nonzero share**: if `x ≤ y` at every
rule referenced by a production of nonzero share of `R`, then `Φ_m(x)(R) ≤ Φ_m(y)(R)`; no
hypothesis. -/
theorem chargedPhiAtShares_apply_le_of_le_on_refs (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x y : V → ℝ≥0∞} {R : V}
    (h : ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support, x S ≤ y S) :
    G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ m y R := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p ↦ ?_)
  by_cases hp : m R p = 0
  · simp [hp]
  · refine ENNReal.div_le_div_left ?_ _
    exact add_le_add le_rfl (Finset.sum_le_sum fun S hS ↦ mul_le_mul' le_rfl (h p hp S hS))

/-- **Comparison on a finite window under the positive rule floor**: on a window `Zᶜ` with
finitely many rules, a vector `y` finite on the window, a subsolution there and below the boundary
values `u` on `Z`, lies below every fixed point of the window map; by the largest ratio over the
window's rules. -/
theorem le_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor (hRF : G.HasPositiveRuleFloor γ m)
    {Z : Set V} (hZ : Zᶜ.Finite) {u y L : V → ℝ≥0∞}
    (hy : ∀ R, R ∉ Z → y R ≤ G.chargedPhiAtShares γ m y R) (hyt : ∀ R, R ∉ Z → y R ≠ ⊤)
    (hyu : ∀ R, R ∈ Z → y R ≤ u R) (hL : G.layerPhiAtShares γ m Z u L = L) : y ≤ L := by
  classical
  have hLZ : ∀ R, R ∈ Z → L R = u R := fun R hR ↦ layerPhiAtShares_eq_self_apply_of_mem hL hR
  have hLfix : ∀ R, R ∉ Z → G.chargedPhiAtShares γ m L R = L R := fun R hR ↦
    layerPhiAtShares_eq_self_apply_of_notMem hL hR
  have hL0 : ∀ R, R ∉ Z → L R ≠ 0 := fun R hR ↦
    (hLfix R hR ▸ chargedPhiAtShares_pos_of_hasPositiveRuleFloor hRF L R).ne'
  set J : Finset V := hZ.toFinset.filter fun R ↦ L R ≠ ⊤ with hJ
  have hmemJ : ∀ R, R ∈ J ↔ R ∉ Z ∧ L R ≠ ⊤ := fun R ↦ by simp [J]
  have key : ∀ R ∈ J, y R / L R ≤ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨R₁, hR₁, h₁⟩ := hcon
    obtain ⟨R, hRJ, hmax⟩ := J.exists_max_image (fun R ↦ y R / L R) ⟨R₁, hR₁⟩
    obtain ⟨hRZ, hRt⟩ := (hmemJ R).1 hRJ
    have ht1 : 1 < y R / L R := h₁.trans_le (hmax R₁ hR₁)
    have htt : y R / L R ≠ ⊤ := ENNReal.div_ne_top (hyt R hRZ) (hL0 R hRZ)
    have hle : y ≤ (y R / L R) • L := by
      intro S
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hSZ : S ∈ Z
      · rw [hLZ S hSZ]
        exact (hyu S hSZ).trans (le_mul_of_one_le_left zero_le ht1.le)
      by_cases hSt : L S = ⊤
      · rw [hSt, ENNReal.mul_top (zero_lt_one.trans ht1).ne']
        exact le_top
      calc y S = y S / L S * L S := (ENNReal.div_mul_cancel (hL0 S hSZ) hSt).symm
        _ ≤ y R / L R * L S := mul_le_mul' (hmax S ((hmemJ S).2 ⟨hSZ, hSt⟩)) le_rfl
    have hlt := chargedPhiAtShares_smul_apply_lt hRF (hLfix R hRZ) hRt ht1 htt
    have hyR : y R / L R * L R = y R := ENNReal.div_mul_cancel (hL0 R hRZ) hRt
    exact absurd ((hy R hRZ).trans ((G.chargedPhiAtShares γ m).monotone hle R))
      (not_le.mpr (hlt.trans_eq hyR))
  intro R
  by_cases hRZ : R ∈ Z
  · rw [hLZ R hRZ]
    exact hyu R hRZ
  by_cases hRt : L R = ⊤
  · rw [hRt]
    exact le_top
  have h := key R ((hmemJ R).2 ⟨hRZ, hRt⟩)
  calc y R = y R / L R * L R := (ENNReal.div_mul_cancel (hL0 R hRZ) hRt).symm
    _ ≤ 1 * L R := mul_le_mul' h le_rfl
    _ = L R := one_mul _

/-- **At most one solution on a finite window under the positive rule floor**: two fixed points
of the window map with the same boundary values, both finite on the window, are equal. -/
theorem eq_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor (hRF : G.HasPositiveRuleFloor γ m)
    {Z : Set V} (hZ : Zᶜ.Finite) {u L L' : V → ℝ≥0∞} (hL : G.layerPhiAtShares γ m Z u L = L)
    (hL' : G.layerPhiAtShares γ m Z u L' = L') (hLt : ∀ R, R ∉ Z → L R ≠ ⊤)
    (hL't : ∀ R, R ∉ Z → L' R ≠ ⊤) : L = L' :=
  le_antisymm
    (le_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor hRF hZ
      (fun _ hR ↦ (layerPhiAtShares_eq_self_apply_of_notMem hL hR).ge) hLt
      (fun _ hR ↦ (layerPhiAtShares_eq_self_apply_of_mem hL hR).le) hL')
    (le_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor hRF hZ
      (fun _ hR ↦ (layerPhiAtShares_eq_self_apply_of_notMem hL' hR).ge) hL't
      (fun _ hR ↦ (layerPhiAtShares_eq_self_apply_of_mem hL' hR).le) hL)

/-- **A subsolution lies below the truncation at a finite window**: under the positive rule floor,
a subsolution finite at every rule outside `F`, where `Fᶜ` is finite, lies below the least fixed
point of the layer operator holding `F` at `⊤`. -/
theorem le_lfp_layerPhiAtShares_top_of_isSubsolution (hRF : G.HasPositiveRuleFloor γ m)
    {F : Set V} (hF : Fᶜ.Finite) {y : V → ℝ≥0∞} (hy : G.IsSubsolution γ m y)
    (hyt : ∀ R, R ∉ F → y R ≠ ⊤) :
    y ≤ OrderHom.lfp (G.layerPhiAtShares γ m F fun _ ↦ ⊤) :=
  le_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor hRF hF (fun R _ ↦ hy R) hyt
    (fun _ _ ↦ le_top) (OrderHom.map_lfp _)

/-- **Every solved charge lies below the rule-truncation limit**: under the positive rule floor,
for an indexing `e` of the rules with finitely many rules at each level, a solved charge lies below
the infimum over `N` of the least fixed points of the truncations holding the rules of index above
`N` at `⊤`. No reach, exit-point or share-scale hypothesis. -/
theorem IsSolvedCharge.le_iInf_lfp_layerPhiAtShares_top (hRF : G.HasPositiveRuleFloor γ m)
    {y : V → ℝ≥0∞} (hy : G.IsSolvedCharge γ m y) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) :
    y ≤ ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ ↦ ⊤) :=
  le_iInf fun N ↦ le_lfp_layerPhiAtShares_top_of_isSubsolution hRF
    (by simpa [Set.compl_ofPred, not_lt] using he N) hy.fixed.ge fun R _ ↦ hy.ne_top R

/-- **Scaling the boundary up**: for `1 ≤ c < ⊤`, the least fixed point of the window map with
boundary values `c • u` is at most `c` times the one with boundary values `u`; no hypothesis. -/
theorem lfp_layerPhiAtShares_smul_le (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (Z : Set V) (u : V → ℝ≥0∞) {c : ℝ≥0∞} (hc : 1 ≤ c)
    (hct : c ≠ ⊤) :
    OrderHom.lfp (G.layerPhiAtShares γ m Z (c • u)) ≤
      c • OrderHom.lfp (G.layerPhiAtShares γ m Z u) := by
  classical
  set L := OrderHom.lfp (G.layerPhiAtShares γ m Z u)
  have hL : G.layerPhiAtShares γ m Z u L = L := OrderHom.map_lfp _
  have hpw : Z.piecewise (c • u) (c • L) = c • L := by
    funext S
    by_cases hS : S ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hS]
      simp only [Pi.smul_apply, layerPhiAtShares_eq_self_apply_of_mem hL hS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  refine OrderHom.lfp_le _ fun R ↦ ?_
  rw [layerPhiAtShares_apply, hpw]
  by_cases hR : R ∈ Z
  · rw [Set.piecewise_eq_of_mem _ _ _ hR]
    simp only [Pi.smul_apply, layerPhiAtShares_eq_self_apply_of_mem hL hR, le_refl]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hR]
    calc G.chargedPhiAtShares γ m (c • L) R ≤ (c • G.chargedPhiAtShares γ m L) R :=
          chargedPhiAtShares_smul_le_smul γ m hc hct L R
      _ = (c • L) R := by
          simp only [Pi.smul_apply, layerPhiAtShares_eq_self_apply_of_notMem hL hR]

/-- **Scaling the boundary down**: under the positive rule floor, on a finite window, for `a ≤ 1`,
`a` times the least fixed point of the window map with boundary values `u` lies below the one with
boundary values `a • u`, where the former is finite on the window. -/
theorem smul_lfp_layerPhiAtShares_le (hRF : G.HasPositiveRuleFloor γ m) {Z : Set V}
    (hZ : Zᶜ.Finite) (u : V → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≤ 1)
    (ht : ∀ R, R ∉ Z → OrderHom.lfp (G.layerPhiAtShares γ m Z u) R ≠ ⊤) :
    a • OrderHom.lfp (G.layerPhiAtShares γ m Z u) ≤
      OrderHom.lfp (G.layerPhiAtShares γ m Z (a • u)) := by
  set L := OrderHom.lfp (G.layerPhiAtShares γ m Z u)
  have hL : G.layerPhiAtShares γ m Z u L = L := OrderHom.map_lfp _
  refine le_of_layerPhiAtShares_eq_self_of_hasPositiveRuleFloor hRF hZ (fun R hR ↦ ?_)
    (fun R hR ↦ ?_) (fun R hR ↦ ?_) (OrderHom.map_lfp _)
  · calc (a • L) R = a * G.chargedPhiAtShares γ m L R := by
          rw [Pi.smul_apply, smul_eq_mul, layerPhiAtShares_eq_self_apply_of_notMem hL hR]
      _ ≤ G.chargedPhiAtShares γ m (a • L) R := mul_chargedPhiAtShares_le_smul γ m ha L R
  · exact ENNReal.mul_ne_top (ha.trans_lt ENNReal.one_lt_top).ne (ht R hR)
  · simp only [Pi.smul_apply, layerPhiAtShares_eq_self_apply_of_mem hL hR, le_refl]

open Classical in
/-- **A supersolution bounds the window solution**: if `x` is a supersolution at every rule of the
window and the boundary values at the rules of `Z` that the window's productions of nonzero share
reference are at most `c • x` (`1 ≤ c < ⊤`), the least fixed point of the window map lies below
`u` on `Z` and `c • x` on the window; no hypothesis on the charge or the shares. -/
theorem lfp_layerPhiAtShares_le_piecewise_smul {Z : Set V} {u x : V → ℝ≥0∞}
    (hx : ∀ R, R ∉ Z → G.chargedPhiAtShares γ m x R ≤ x R) {c : ℝ≥0∞} (hc : 1 ≤ c)
    (hct : c ≠ ⊤)
    (hu : ∀ R, R ∉ Z → ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support, S ∈ Z → u S ≤ c * x S) :
    OrderHom.lfp (G.layerPhiAtShares γ m Z u) ≤ Z.piecewise u (c • x) := by
  classical
  refine OrderHom.lfp_le _ fun R ↦ ?_
  have hpw : Z.piecewise u (Z.piecewise u (c • x)) = Z.piecewise u (c • x) := by
    funext S
    by_cases hS : S ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hS, Set.piecewise_eq_of_mem _ _ _ hS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  rw [layerPhiAtShares_apply, hpw]
  by_cases hR : R ∈ Z
  · rw [Set.piecewise_eq_of_mem _ _ _ hR, Set.piecewise_eq_of_mem _ _ _ hR]
  rw [Set.piecewise_eq_of_notMem _ _ _ hR, Set.piecewise_eq_of_notMem _ _ _ hR]
  calc G.chargedPhiAtShares γ m (Z.piecewise u (c • x)) R
        ≤ G.chargedPhiAtShares γ m (c • x) R :=
          chargedPhiAtShares_apply_le_of_le_on_refs γ m fun p hp S hS ↦ by
            by_cases hSZ : S ∈ Z
            · rw [Set.piecewise_eq_of_mem _ _ _ hSZ]
              exact hu R hR p hp S hS hSZ
            · rw [Set.piecewise_eq_of_notMem _ _ _ hSZ]
    _ ≤ c * G.chargedPhiAtShares γ m x R := chargedPhiAtShares_smul_le_smul γ m hc hct x R
    _ ≤ (c • x) R := mul_le_mul' le_rfl (hx R hR)

/-- **The window solution is monotone along a ray of boundaries**: `b ↦ lfp(layer(Z, b • u))` is
monotone; no hypothesis. -/
theorem monotone_lfp_layerPhiAtShares_smul (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (Z : Set V) (u : V → ℝ≥0∞) :
    Monotone fun b : ℝ≥0∞ ↦ OrderHom.lfp (G.layerPhiAtShares γ m Z (b • u)) := by
  classical
  intro b b' hbb'
  refine OrderHom.lfp.monotone fun x R ↦ ?_
  rw [layerPhiAtShares_apply, layerPhiAtShares_apply]
  have hle : ∀ S, Z.piecewise (b • u) x S ≤ Z.piecewise (b' • u) x S := fun S ↦ by
    by_cases hS : S ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hS, Set.piecewise_eq_of_mem _ _ _ hS]
      exact mul_le_mul' hbb' le_rfl
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS, Set.piecewise_eq_of_notMem _ _ _ hS]
  by_cases hR : R ∈ Z
  · rw [Set.piecewise_eq_of_mem _ _ _ hR, Set.piecewise_eq_of_mem _ _ _ hR]
    exact mul_le_mul' hbb' le_rfl
  · rw [Set.piecewise_eq_of_notMem _ _ _ hR, Set.piecewise_eq_of_notMem _ _ _ hR]
    exact (G.chargedPhiAtShares γ m).monotone hle R

/-- **Continuity along a ray of boundaries**: under the positive rule floor, on a finite window,
if the least fixed point of the window map with boundary values `b • u` is finite on the window
for every finite `b`, then at every rule it is continuous in `b ∈ (0, ⊤)`. -/
theorem continuousOn_lfp_layerPhiAtShares_smul_apply (hRF : G.HasPositiveRuleFloor γ m)
    {Z : Set V} (hZ : Zᶜ.Finite) (u : V → ℝ≥0∞)
    (ht : ∀ b : ℝ≥0∞, b ≠ ⊤ → ∀ R, R ∉ Z →
      OrderHom.lfp (G.layerPhiAtShares γ m Z (b • u)) R ≠ ⊤) (R : V) :
    ContinuousOn (fun b : ℝ≥0∞ ↦ OrderHom.lfp (G.layerPhiAtShares γ m Z (b • u)) R)
      (Ioo 0 ⊤) := by
  intro b₀ hb₀
  set f := fun b : ℝ≥0∞ ↦ OrderHom.lfp (G.layerPhiAtShares γ m Z (b • u))
  have hb0 : b₀ ≠ 0 := hb₀.1.ne'
  have hbt : b₀ ≠ ⊤ := hb₀.2.ne
  have hmono := monotone_lfp_layerPhiAtShares_smul γ m Z u
  have hre : ∀ b, b / b₀ * b₀ = b := fun b ↦ ENNReal.div_mul_cancel hb0 hbt
  have hlow : ∀ b, min (b / b₀) 1 * f b₀ R ≤ f b R := fun b ↦ by
    rcases le_total b b₀ with hb | hb
    · have ha : b / b₀ ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
      have h := smul_lfp_layerPhiAtShares_le hRF hZ (b₀ • u) ha (ht b₀ hbt) R
      rw [smul_smul, hre] at h
      exact (mul_le_mul' (min_le_left _ _) le_rfl).trans h
    · exact (mul_le_mul' (min_le_right _ _) le_rfl).trans ((one_mul _).trans_le (hmono hb R))
  have hupp : ∀ b, b ≠ ⊤ → f b R ≤ max (b / b₀) 1 * f b₀ R := fun b hb' ↦ by
    rcases le_total b b₀ with hb | hb
    · exact (hmono hb R).trans
        ((one_mul _).symm.trans_le (mul_le_mul' (le_max_right _ _) le_rfl))
    · have hc : 1 ≤ b / b₀ :=
        (ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl hbt)).mpr (by rwa [one_mul])
      have h := lfp_layerPhiAtShares_smul_le γ m Z (b₀ • u) hc (ENNReal.div_ne_top hb' hb0) R
      rw [smul_smul, hre] at h
      exact h.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  by_cases hRZ : R ∈ Z
  · have hf : (fun b ↦ f b R) = fun b ↦ b * u R := funext fun b ↦ by
      simp only [f, layerPhiAtShares_eq_self_apply_of_mem (OrderHom.map_lfp _) hRZ,
        Pi.smul_apply, smul_eq_mul]
    change ContinuousWithinAt (fun b ↦ f b R) _ _
    rw [hf]
    exact ContinuousAt.continuousWithinAt
      (ENNReal.Tendsto.mul_const tendsto_id (Or.inl hb0))
  have hfin : f b₀ R ≠ ⊤ := ht b₀ hbt R hRZ
  have h1 : Tendsto (fun b ↦ b / b₀) (𝓝 b₀) (𝓝 1) := by
    have h : Tendsto (fun b : ℝ≥0∞ ↦ b / b₀) (𝓝 b₀) (𝓝 (b₀ / b₀)) :=
      ENNReal.Tendsto.div_const tendsto_id (Or.inr hb0)
    rwa [ENNReal.div_self hb0 hbt] at h
  have hc1 : Tendsto (fun _ : ℝ≥0∞ ↦ (1 : ℝ≥0∞)) (𝓝 b₀) (𝓝 1) := tendsto_const_nhds
  have hL : Tendsto (fun b ↦ min (b / b₀) 1 * f b₀ R) (𝓝 b₀) (𝓝 (f b₀ R)) := by
    simpa using ENNReal.Tendsto.mul_const (h1.min hc1) (Or.inr hfin)
  have hU : Tendsto (fun b ↦ max (b / b₀) 1 * f b₀ R) (𝓝 b₀) (𝓝 (f b₀ R)) := by
    simpa using ENNReal.Tendsto.mul_const (h1.max hc1) (Or.inr hfin)
  exact ContinuousAt.continuousWithinAt (tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    (Eventually.of_forall hlow) ((eventually_ne_nhds hbt).mono hupp))

/-- **The boundary held at the exit point scales**: for `b ≠ 0`, `b` times the boundary holding `1`
at the exit point `g` and `⊤` at every other rule is the boundary holding `b` at `g` and `⊤`
elsewhere. -/
theorem smul_update_top_one [DecidableEq V] (g : V) {b : ℝ≥0∞} (hb : b ≠ 0) :
    b • Function.update (fun _ ↦ (⊤ : ℝ≥0∞)) g 1 = Function.update (fun _ ↦ ⊤) g b := by
  funext S
  by_cases hS : S = g
  · subst hS
    simp
  · simp [Function.update_of_ne hS, ENNReal.mul_top hb]

/-- **A window with one exit point has a finite solution at every value held there**: if the
productions of nonzero share of the window's rules reference the rules of `Z` only at the exit point
`g`, and `x` is a supersolution on the window, finite there and finite and nonzero at `g`, then for
every finite `b` the least fixed point of the window map holding `b` at `g` and `⊤` elsewhere on `Z`
is finite on the window; no hypothesis on the charge or the shares. -/
theorem lfp_layerPhiAtShares_update_top_apply_ne_top [DecidableEq V] {Z : Set V} {g : V}
    (hexitPoint : ∀ R, R ∉ Z → ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support, S ∈ Z → S = g)
    {x : V → ℝ≥0∞} (hx : ∀ R, R ∉ Z → G.chargedPhiAtShares γ m x R ≤ x R)
    (hxt : ∀ R, R ∉ Z → x R ≠ ⊤) (hxg : x g ≠ 0) (hxgt : x g ≠ ⊤) {b : ℝ≥0∞} (hb : b ≠ ⊤)
    (R : V) (hR : R ∉ Z) :
    OrderHom.lfp (G.layerPhiAtShares γ m Z (Function.update (fun _ ↦ ⊤) g b)) R ≠ ⊤ := by
  classical
  have hct : max 1 (b / x g) ≠ ⊤ := max_ne_top ENNReal.one_ne_top (ENNReal.div_ne_top hb hxg)
  have h := lfp_layerPhiAtShares_le_piecewise_smul (u := Function.update (fun _ ↦ ⊤) g b) hx
    (le_max_left 1 (b / x g)) hct fun R' hR' p hp S hS hSZ ↦ by
      obtain rfl := hexitPoint R' hR' p hp S hS hSZ
      rw [Function.update_self]
      calc b = b / x S * x S := (ENNReal.div_mul_cancel hxg hxgt).symm
        _ ≤ max 1 (b / x S) * x S := mul_le_mul' (le_max_right _ _) le_rfl
  refine ne_top_of_le_ne_top ?_ (h R)
  rw [Set.piecewise_eq_of_notMem _ _ _ hR]
  exact ENNReal.mul_ne_top hct (hxt R hR)

/-- **The window solution is continuous in the value held at the exit point**: under the positive
rule floor, on a finite window whose productions of nonzero share reference the rules of `Z` only at
the exit point `g`, with a supersolution `x` on the window, finite there and finite and nonzero at
`g`, the least fixed point of the window map holding `b` at `g` and `⊤` elsewhere on `Z` is, at
every rule, continuous in `b ∈ (0, ⊤)` (and monotone in `b`, by
`CountableSkeleton.monotone_lfp_layerPhiAtShares_smul`). -/
theorem continuousOn_lfp_layerPhiAtShares_update_top_apply [DecidableEq V]
    (hRF : G.HasPositiveRuleFloor γ m) {Z : Set V} (hZ : Zᶜ.Finite) {g : V}
    (hexitPoint : ∀ R, R ∉ Z → ∀ p, m R p ≠ 0 → ∀ S ∈ (G.mult R p).support, S ∈ Z → S = g)
    {x : V → ℝ≥0∞} (hx : ∀ R, R ∉ Z → G.chargedPhiAtShares γ m x R ≤ x R)
    (hxt : ∀ R, R ∉ Z → x R ≠ ⊤) (hxg : x g ≠ 0) (hxgt : x g ≠ ⊤) (R : V) :
    ContinuousOn (fun b : ℝ≥0∞ ↦
      OrderHom.lfp (G.layerPhiAtShares γ m Z (Function.update (fun _ ↦ ⊤) g b)) R)
      (Ioo 0 ⊤) := by
  have hfin : ∀ b : ℝ≥0∞, b ≠ ⊤ → ∀ R, R ∉ Z →
      OrderHom.lfp (G.layerPhiAtShares γ m Z (b • Function.update (fun _ ↦ ⊤) g 1)) R ≠ ⊤ := by
    intro b hb R hR
    rcases eq_or_ne b 0 with rfl | hb0
    · have h1 := lfp_layerPhiAtShares_update_top_apply_ne_top hexitPoint hx hxt hxg hxgt
        ENNReal.one_ne_top R hR
      rw [← smul_update_top_one g one_ne_zero] at h1
      exact ne_top_of_le_ne_top h1
        (monotone_lfp_layerPhiAtShares_smul γ m Z _ zero_le_one R)
    · rw [smul_update_top_one g hb0]
      exact lfp_layerPhiAtShares_update_top_apply_ne_top hexitPoint hx hxt hxg hxgt hb R hR
  refine (continuousOn_lfp_layerPhiAtShares_smul_apply hRF hZ _ hfin R).congr fun b hb ↦ ?_
  simp only [smul_update_top_one g hb.1.ne']

end CountableSkeleton

end PricedGrammars
