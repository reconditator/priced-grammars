/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# Freezing rules at a held value, and the rule truncation as the held value grows

Freezing a set `F` of rules at a value `u` holds every rule of `F` at `u` and prices the other rules
by the charged operator read at that value: the layer operator `CountableSkeleton.layerPhiAtShares`
at `F` and `u`, whose least fixed point is the pricing of the rules outside `F` with every
production referencing `F` surcharged by `u` per reference. At a positive rule floor, as the held
value grows through the naturals the least fixed points increase to the least fixed point of the
rule truncation, which holds `F` at `+∞`: a production referencing a frozen rule drops out of the
harmonic sums in the limit.

## Main results

* `CountableSkeleton.layerPhiAtShares_mono_heldValue` — the layer operator is monotone in the held
  value; no hypothesis.
* `CountableSkeleton.lfp_layerPhiAtShares_const_apply_of_mem` — at a frozen rule the least fixed
  point is the held value.
* `CountableSkeleton.iSup_lfp_layerPhiAtShares_natCast` — the supremum over the held values
  `u = 0, 1, 2, …` of the least fixed points is the least fixed point of the rule truncation, at a
  positive rule floor (`Σ_p m_p/γ(p) < ∞` at every rule).
* `CountableSkeleton.tendsto_lfp_layerPhiAtShares_natCast` — the same as a limit at every rule.
* `CountableSkeleton.layerPhiAtShares_le_layerPhiAtShares` — a larger charged operator gives a
  larger layer at the same rules and held value; no other hypothesis.
* `CountableSkeleton.le_lfp_layerPhiAtShares`,
  `CountableSkeleton.lfp_layerPhiAtShares_le_chargedLfp`,
  `CountableSkeleton.lfp_layerPhiAtShares_anti_set` — for a held value below the charged operator
  at every vector: the least fixed point of the layer lies above the held value and below `Γ̄_m`,
  and releasing rules from the layer raises it.

## Modeling decisions

* **In the limit theorems the held values are constant over the frozen set** and grow through the
  naturals; the limit value `⊤` is the rule truncation of `CountableSkeleton.layerPhiAtShares` at
  the value `⊤`.

## Scope

The positive rule floor is a hypothesis of the limits in the held value (it makes the harmonic
sums finite, which the downward limit of the sums needs). Nothing is said about the limit of the
rule truncations as `F` shrinks (that is the rule-truncation limit
`CountableSkeleton.tendsto_lfp_layerPhiAtShares_top_of_hasChargeFloor`).

## Tags

countable skeleton, held value, context law, rule truncation, least fixed point, monotone limit
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The layer operator is monotone in the held value.** -/
theorem layerPhiAtShares_mono_heldValue (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (F : Set V) {u u' : V → ℝ≥0∞} (hu : u ≤ u')
    (x : V → ℝ≥0∞) : G.layerPhiAtShares γ m F u x ≤ G.layerPhiAtShares γ m F u' x := by
  classical
  intro R
  have hw : F.piecewise u x ≤ F.piecewise u' x := fun S => by
    by_cases hS : S ∈ F
    · rw [Set.piecewise_eq_of_mem _ _ _ hS, Set.piecewise_eq_of_mem _ _ _ hS]
      exact hu S
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS, Set.piecewise_eq_of_notMem _ _ _ hS]
  change F.piecewise u (G.chargedPhiAtShares γ m (F.piecewise u x)) R ≤
    F.piecewise u' (G.chargedPhiAtShares γ m (F.piecewise u' x)) R
  by_cases hR : R ∈ F
  · rw [Set.piecewise_eq_of_mem _ _ _ hR, Set.piecewise_eq_of_mem _ _ _ hR]
    exact hu R
  · rw [Set.piecewise_eq_of_notMem _ _ _ hR, Set.piecewise_eq_of_notMem _ _ _ hR]
    exact (G.chargedPhiAtShares γ m).monotone hw R

/-- At a frozen rule the least fixed point of the layer operator is the held value. -/
theorem lfp_layerPhiAtShares_const_apply_of_mem (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {F : Set V} (u : V → ℝ≥0∞) {R : V} (hR : R ∈ F) :
    OrderHom.lfp (G.layerPhiAtShares γ m F u) R = u R := by
  classical
  rw [← OrderHom.map_lfp]
  exact Set.piecewise_eq_of_mem _ _ _ hR

/-- **The rule truncation is the limit of the held values**: at a positive rule floor, the
supremum over the held values `u = 0, 1, 2, …` of the least fixed points of the layer operator at
`F` is the least fixed point of the layer operator at `F` with the value `⊤`. -/
theorem iSup_lfp_layerPhiAtShares_natCast {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hpos : G.HasPositiveRuleFloor γ m) (F : Set V) :
    ⨆ n : ℕ, OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => (n : ℝ≥0∞)) =
      OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => ⊤) := by
  classical
  set T : ℕ → V → ℝ≥0∞ := fun n => OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => (n : ℝ≥0∞))
  have hTmono : Monotone T := fun a b hab => OrderHom.lfp.monotone fun x =>
    layerPhiAtShares_mono_heldValue γ m F (fun _ => Nat.cast_le.mpr hab) x
  refine le_antisymm (iSup_le fun n => OrderHom.lfp.monotone (fun x =>
    layerPhiAtShares_mono_heldValue γ m F (fun _ => le_top) x)) ?_
  refine OrderHom.lfp_le _ fun R => ?_
  set L := ⨆ n, T n
  set w : ℕ → V → ℝ≥0∞ := fun n => F.piecewise (fun _ => (n : ℝ≥0∞)) (T n)
  have hwmono : Monotone w := fun a b hab S => by
    by_cases hS : S ∈ F
    · simp only [w, Set.piecewise_eq_of_mem _ _ _ hS]
      exact_mod_cast hab
    · simp only [w, Set.piecewise_eq_of_notMem _ _ _ hS]
      exact hTmono hab S
  have hwsup : F.piecewise (fun _ => ⊤) L = ⨆ n, w n := funext fun S => by
    rw [iSup_apply]
    by_cases hS : S ∈ F
    · simp only [w, Set.piecewise_eq_of_mem _ _ _ hS]
      exact (ENNReal.iSup_natCast).symm
    · simp only [w, Set.piecewise_eq_of_notMem _ _ _ hS, L, iSup_apply]
  change F.piecewise (fun _ => ⊤) (G.chargedPhiAtShares γ m (F.piecewise (fun _ => ⊤) L)) R ≤ L R
  by_cases hR : R ∈ F
  · rw [Set.piecewise_eq_of_mem _ _ _ hR]
    simp only [L, iSup_apply, T, lfp_layerPhiAtShares_const_apply_of_mem _ _ _ hR]
    exact ENNReal.iSup_natCast.ge
  rw [Set.piecewise_eq_of_notMem _ _ _ hR, chargedPhiAtShares_apply, hwsup]
  -- `T n R` is the charged operator at `w n`
  have hTR : ∀ n, T n R = (∑' p, m R p / G.prodCharge γ (w n) p)⁻¹ := fun n => by
    have h : T n = G.layerPhiAtShares γ m F (fun _ => (n : ℝ≥0∞)) (T n) :=
      (OrderHom.map_lfp _).symm
    have h2 := congrFun h R
    change T n R = F.piecewise (fun _ => (n : ℝ≥0∞))
      (G.chargedPhiAtShares γ m (F.piecewise (fun _ => (n : ℝ≥0∞)) (T n))) R at h2
    rw [Set.piecewise_eq_of_notMem _ _ _ hR, chargedPhiAtShares_apply] at h2
    exact h2
  -- the production charges increase to that at the supremum
  have hpc : ∀ p : G.Production R, G.prodCharge γ (⨆ n, w n) p = ⨆ n, G.prodCharge γ (w n) p :=
    fun p => by
      simp only [prodCharge, iSup_apply, ENNReal.mul_iSup]
      rw [← ENNReal.add_iSup, ENNReal.finsetSum_iSup_of_monotone fun S a b hab => by
        gcongr
        exact hwmono hab S]
  have hmT : ∀ p : G.Production R, m R p ≠ ⊤ := fun p hp => hpos R (top_unique (by
    refine le_trans ?_ (ENNReal.le_tsum p)
    rw [hp, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top]))
  have hle0 : ∑' p, m R p / G.prodCharge γ (w 0) p ≠ ⊤ :=
    ne_top_of_le_ne_top (hpos R) (ENNReal.tsum_le_tsum fun p =>
      ENNReal.div_le_div_left (le_prodCharge γ _ p) _)
  have hinf : ⨅ n, ∑' p, m R p / G.prodCharge γ (w n) p =
      ∑' p, m R p / G.prodCharge γ (⨆ n, w n) p := by
    rw [← ENNReal.tsum_iInf_of_antitone (f := fun p n => m R p / G.prodCharge γ (w n) p)
      (fun p a b hab => ENNReal.div_le_div_left (prodCharge_mono γ (hwmono hab) p) _) hle0]
    refine tsum_congr fun p => ?_
    rw [hpc, div_eq_mul_inv, ENNReal.inv_iSup]
    rcases eq_or_ne (m R p) 0 with h0 | h0
    · simp [h0]
    · rw [ENNReal.mul_iInf_of_ne h0 (hmT p)]
      rfl
  calc (∑' p, m R p / G.prodCharge γ (⨆ n, w n) p)⁻¹
      = (⨅ n, ∑' p, m R p / G.prodCharge γ (w n) p)⁻¹ := by rw [hinf]
    _ = ⨆ n, T n R := by rw [ENNReal.inv_iInf]; simp only [hTR]
    _ = L R := (iSup_apply).symm
    _ ≤ L R := le_rfl

/-- **The rule truncation is the limit of the held values**, at every rule: at a positive rule
floor the least fixed points at the held values `u = n` tend to the least fixed point at `⊤`. -/
theorem tendsto_lfp_layerPhiAtShares_natCast {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hpos : G.HasPositiveRuleFloor γ m) (F : Set V) (R : V) :
    Tendsto (fun n : ℕ => OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => (n : ℝ≥0∞)) R) atTop
      (𝓝 (OrderHom.lfp (G.layerPhiAtShares γ m F fun _ => ⊤) R)) := by
  rw [← iSup_lfp_layerPhiAtShares_natCast hpos F, iSup_apply]
  exact tendsto_atTop_iSup fun a b hab => OrderHom.lfp.monotone (fun x =>
    layerPhiAtShares_mono_heldValue γ m F (fun _ => Nat.cast_le.mpr hab) x) R

/-- **A larger operator gives a larger layer**: if `Φ_{γ,m} ≤ Φ_{γ',m'}` at every vector, the
layers at the same rules and held value compare the same way; no other hypothesis. -/
theorem layerPhiAtShares_le_layerPhiAtShares {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m m' : ∀ R, G.Production R → ℝ≥0∞}
    (h : ∀ x, G.chargedPhiAtShares γ m x ≤ G.chargedPhiAtShares γ' m' x) (F : Set V)
    (u x : V → ℝ≥0∞) :
    G.layerPhiAtShares γ m F u x ≤ G.layerPhiAtShares γ' m' F u x := by
  classical
  intro R
  rw [layerPhiAtShares_apply, layerPhiAtShares_apply]
  by_cases hR : R ∈ F
  · rw [Set.piecewise_eq_of_mem _ _ _ hR, Set.piecewise_eq_of_mem _ _ _ hR]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hR, Set.piecewise_eq_of_notMem _ _ _ hR]
    exact h _ R

/-- Every fixed point of a layer whose held value lies below the charged operator lies above the
held value. -/
theorem le_lfp_layerPhiAtShares {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {u : V → ℝ≥0∞}
    (hu : ∀ x, u ≤ G.chargedPhiAtShares γ m x) (F : Set V) :
    u ≤ OrderHom.lfp (G.layerPhiAtShares γ m F u) := by
  classical
  intro S
  rw [← OrderHom.map_lfp, layerPhiAtShares_apply]
  by_cases hS : S ∈ F
  · rw [Set.piecewise_eq_of_mem _ _ _ hS]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
    exact hu _ S

/-- **A layer held below the operator lies below the least fixed point**: if the held value `u`
lies below `Φ_m(x)` at every vector, the least fixed point of the layer at any set of rules
lies below `Γ̄_m`. -/
theorem lfp_layerPhiAtShares_le_chargedLfp {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {u : V → ℝ≥0∞}
    (hu : ∀ x, u ≤ G.chargedPhiAtShares γ m x) (F : Set V) :
    OrderHom.lfp (G.layerPhiAtShares γ m F u) ≤ G.chargedLfp γ m := by
  classical
  have hfix := chargedPhiAtShares_chargedLfp γ m
  have hle : F.piecewise u (G.chargedLfp γ m) ≤ G.chargedLfp γ m := fun S => by
    by_cases hS : S ∈ F
    · rw [Set.piecewise_eq_of_mem _ _ _ hS]
      exact (hu _ S).trans_eq (congrFun hfix S)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
  refine OrderHom.lfp_le _ fun R => ?_
  rw [layerPhiAtShares_apply]
  by_cases hR : R ∈ F
  · rw [Set.piecewise_eq_of_mem _ _ _ hR]
    exact (hu _ R).trans_eq (congrFun hfix R)
  · rw [Set.piecewise_eq_of_notMem _ _ _ hR]
    exact ((G.chargedPhiAtShares γ m).monotone hle R).trans_eq (congrFun hfix R)

/-- **Releasing rules from a layer held below the operator raises its least fixed point**: if
the held value `u` lies below `Φ_m(x)` at every vector, `F' ⊆ F` gives
`lfp(layer(F, u)) ≤ lfp(layer(F', u))`. -/
theorem lfp_layerPhiAtShares_anti_set {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {u : V → ℝ≥0∞}
    (hu : ∀ x, u ≤ G.chargedPhiAtShares γ m x) {F F' : Set V} (h : F' ⊆ F) :
    OrderHom.lfp (G.layerPhiAtShares γ m F u) ≤ OrderHom.lfp (G.layerPhiAtShares γ m F' u) := by
  classical
  set y := OrderHom.lfp (G.layerPhiAtShares γ m F' u) with hydef
  have hy : G.layerPhiAtShares γ m F' u y = y := OrderHom.map_lfp _
  have hyu : u ≤ y := le_lfp_layerPhiAtShares hu F'
  refine OrderHom.lfp_le _ fun R => ?_
  rw [layerPhiAtShares_apply]
  by_cases hR : R ∈ F
  · rw [Set.piecewise_eq_of_mem _ _ _ hR]
    exact hyu R
  · have hR' : R ∉ F' := fun h' => hR (h h')
    have hyR := congrFun hy R
    rw [layerPhiAtShares_apply, Set.piecewise_eq_of_notMem _ _ _ hR'] at hyR
    rw [Set.piecewise_eq_of_notMem _ _ _ hR]
    refine le_trans ((G.chargedPhiAtShares γ m).monotone (fun S => ?_) R) hyR.le
    by_cases hS : S ∈ F
    · rw [Set.piecewise_eq_of_mem _ _ _ hS]
      by_cases hS' : S ∈ F'
      · rw [Set.piecewise_eq_of_mem _ _ _ hS']
      · rw [Set.piecewise_eq_of_notMem _ _ _ hS']
        exact hyu S
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS,
        Set.piecewise_eq_of_notMem _ _ _ fun h' => hS (h h')]

end CountableSkeleton

end PricedGrammars

end
