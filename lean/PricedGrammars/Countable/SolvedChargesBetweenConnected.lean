/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Classical.Topology.ClusterPoint
import PricedGrammars.Classical.Topology.DirectedConnectedIntersection
import PricedGrammars.Countable.FrozenWindowScheme
import PricedGrammars.Countable.WindowSolutionBetween

/-!
# Connectedness of the set of solved charges between two solved charges, at a positive charge

On a countable skeleton, with a production of positive charge at every rule and unnormalised
shares, let `x ≤ x'` be two solved charges. The solved charges `y` with `x ≤ y ≤ x'` form a
connected set in the product topology on `[0, ∞]^V`. On each finite window the vectors between
`x` and `x'` that solve the pricing equation on the window form a compact connected set: they are
the image of the box between `x` and `x'` under the map sending frozen values to their window
solution, which is continuous. The solved charges between `x` and `x'` are the intersection of
these sets over all finite windows, a family directed downwards, and such an intersection of
compact connected sets is connected (`IsConnected.iInter_of_directed`).

## Main results

* `CountableSkeleton.isCompact_window_solutions_mem_Icc` — unnormalised shares, `x` a subsolution
  nonzero at every rule: for any frozen set, the vectors between `x` and `x'` fixed by the charged
  operator at every rule off the frozen set form a compact set.
* `CountableSkeleton.isConnected_window_solutions_mem_Icc` — on a finite window, with a production
  of positive charge at every rule and unnormalised shares, `x ≤ x'` with `x` a subsolution
  nonzero at every rule and `x'` a supersolution finite at every rule: that set is connected.
* `CountableSkeleton.isConnected_setOf_isSolvedCharge_mem_Icc` — with a production of positive
  charge at every rule and unnormalised shares, two solved charges `x ≤ x'`: the solved charges
  between them form a connected set in the product topology.

## Modeling decisions

* Vectors live in `[0, ∞]^V` with the product topology, the topology of convergence at every rule;
  the box between `x` and `x'` is compact there.
* A window is the complement of a frozen set `Z`; a vector solves the window when the charged
  operator fixes it at every rule off `Z`, as in
  `PricedGrammars.Countable.WindowSolutionBetween`. The finite windows are indexed by the finite
  sets of rules, directed by inclusion; no countability of the set of rules is used.
* The charge enters through one production of positive charge at every rule (a positive charge
  gives it), and only through the uniqueness of the window solution.

## Scope

* Connectedness only: no path, arc or chain of solved charges from `x` to `x'` is claimed.
* Compactness of the set of solved charges between `x` and `x'` is not stated here; only that of
  each window's set is.
* The two ends are solved charges in the main result; nothing is claimed when the least fixed
  point is not finite at some rule.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology Set

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Each window's solutions between two vectors form a compact set.** At unnormalised shares,
let `x` be a subsolution nonzero at every rule. For any frozen set `Z`, the vectors between `x`
and `x'` that the charged operator fixes at every rule off `Z` form a compact set in the product
topology. -/
theorem isCompact_window_solutions_mem_Icc (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞}
    (hx : G.IsSubsolution γ m x) (hx0 : ∀ R, x R ≠ 0) (Z : Set V) :
    IsCompact {y | x ≤ y ∧ y ≤ x' ∧ ∀ R, R ∉ Z → G.chargedPhiAtShares γ m y R = y R} := by
  have hC : ∀ R, IsClosed {y | y ∈ Icc x x' ∧ G.chargedPhiAtShares γ m y R = y R} := fun R ↦ by
    have hR : G.chargedPhiAtShares γ m x R ≠ 0 :=
      fun h ↦ hx0 R (le_antisymm ((hx R).trans h.le) bot_le)
    exact isClosed_setOf_chargedPhiAtShares_apply_eq hm hR isClosed_Icc fun z hz ↦ hz.1
  have heq : {y | x ≤ y ∧ y ≤ x' ∧ ∀ R, R ∉ Z → G.chargedPhiAtShares γ m y R = y R} =
      Icc x x' ∩ ⋂ R, ⋂ (_ : R ∉ Z),
        {y | y ∈ Icc x x' ∧ G.chargedPhiAtShares γ m y R = y R} := by
    ext y
    simp only [mem_inter_iff, mem_Icc, mem_iInter]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, fun R hR ↦ ⟨⟨h.1, h.2.1⟩, h.2.2 R hR⟩⟩,
      fun h ↦ ⟨h.1.1, h.1.2, fun R hR ↦ (h.2 R hR).2⟩⟩
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_iInter fun R ↦ isClosed_iInter fun _ ↦ hC R)

/-- **Each finite window's solutions between two vectors form a connected set.** On a
finite window `Zᶜ`, with a production of positive charge at every rule and unnormalised shares,
let `x ≤ x'` with `x` a subsolution nonzero at every rule and `x'` a supersolution finite at every
rule. The vectors between `x` and `x'` that the charged operator fixes at every rule of the window
form a connected set in the product topology: the image of the box between `x` and `x'` under the
continuous map sending frozen values to their window solution. -/
theorem isConnected_window_solutions_mem_Icc (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞} (hx : G.IsSubsolution γ m x)
    (hx0 : ∀ R, x R ≠ 0) (hx' : G.IsSupersolution γ m x') (hx't : ∀ R, x' R ≠ ⊤) (hxx : x ≤ x')
    {Z : Set V} (hZ : Zᶜ.Finite) :
    IsConnected {y | x ≤ y ∧ y ≤ x' ∧ ∀ R, R ∉ Z → G.chargedPhiAtShares γ m y R = y R} := by
  classical
  set B : Set (V → ℝ≥0∞) := Icc x x'
  have hgB : ∀ g ∈ B, ∀ R, R ∈ Z → g R ∈ Icc (x R) (x' R) := fun g hg R _ ↦ ⟨hg.1 R, hg.2 R⟩
  have hex : ∀ g, ∃ y, g ∈ B → G.layerPhiAtShares γ m Z g y = y ∧ x ≤ y ∧ y ≤ x' := fun g ↦ by
    by_cases hg : g ∈ B
    · obtain ⟨y, hy⟩ := exists_layerPhiAtShares_eq_self_mem_Icc hx hx' hxx (hgB g hg)
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨x, fun h ↦ absurd h hg⟩
  choose W hW using hex
  have hU : ∀ g ∈ B, ∀ y, G.layerPhiAtShares γ m Z g y = y → x ≤ y → y ≤ x' → y = W g :=
    fun g hg y hy hxy hyx' ↦ (existsUnique_layerPhiAtShares_eq_self_mem_Icc hγ hm hx hx0 hx'
      hx't hxx hZ (hgB g hg)).unique ⟨hy, hxy, hyx'⟩ (hW g hg)
  have hfix : ∀ g y, (∀ R, R ∈ Z → y R = g R) →
      (∀ R, R ∉ Z → G.chargedPhiAtShares γ m y R = y R) →
      G.layerPhiAtShares γ m Z g y = y := fun g y hZy hy ↦ by
    have hpw : Z.piecewise g y = y := funext fun S ↦ by
      by_cases hS : S ∈ Z
      · rw [Set.piecewise_eq_of_mem _ _ _ hS, hZy S hS]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hS]
    funext R
    rw [layerPhiAtShares_apply, hpw]
    by_cases hR : R ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hR, hZy R hR]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hR, hy R hR]
  have hWc : ContinuousOn W B := by
    intro g hg
    refine tendsto_nhds_of_unique_mapClusterPt fun y hy ↦ ?_
    have hev : ∀ᶠ g' in 𝓝[B] g, g' ∈ B := self_mem_nhdsWithin
    have hbox : y ∈ Icc x x' := isClosed_Icc.mem_of_mapClusterPt hy
      (hev.mono fun g' hg' ↦ ⟨(hW g' hg').2.1, (hW g' hg').2.2⟩)
    have hZy : ∀ R, R ∈ Z → y R = g R := fun R hR ↦ by
      refine (MapClusterPt.continuousAt_comp (continuous_apply R).continuousAt hy).eq_of_tendsto ?_
      refine (((continuous_apply R).tendsto g).mono_left nhdsWithin_le_nhds).congr' ?_
      exact hev.mono fun g' hg' ↦ (layerPhiAtShares_eq_self_apply_of_mem (hW g' hg').1 hR).symm
    have hy : ∀ R, R ∉ Z → G.chargedPhiAtShares γ m y R = y R := fun R hR ↦ by
      have hR0 : G.chargedPhiAtShares γ m x R ≠ 0 :=
        fun h ↦ hx0 R (le_antisymm ((hx R).trans h.le) bot_le)
      have hK := isClosed_setOf_chargedPhiAtShares_apply_eq (R := R) hm hR0
        (isClosed_Icc (a := x) (b := x')) fun z hz ↦ hz.1
      refine (hK.mem_of_mapClusterPt hy (hev.mono fun g' hg' ↦ ?_)).2
      exact ⟨⟨(hW g' hg').2.1, (hW g' hg').2.2⟩,
        layerPhiAtShares_eq_self_apply_of_notMem (hW g' hg').1 hR⟩
    exact hU g hg y (hfix g y hZy hy) hbox.1 hbox.2
  have himage : W '' B =
      {y | x ≤ y ∧ y ≤ x' ∧ ∀ R, R ∉ Z → G.chargedPhiAtShares γ m y R = y R} := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨(hW g hg).2.1, (hW g hg).2.2,
        fun R hR ↦ layerPhiAtShares_eq_self_apply_of_notMem (hW g hg).1 hR⟩
    · rintro ⟨hxy, hyx', hy⟩
      exact ⟨y, ⟨hxy, hyx'⟩, (hU y ⟨hxy, hyx'⟩ y (hfix y y (fun _ _ ↦ rfl) hy) hxy hyx').symm⟩
  have hB : IsConnected B := by
    refine ⟨⟨x, le_rfl, hxx⟩, ?_⟩
    change IsPreconnected (Icc x x')
    rw [← pi_univ_Icc]
    exact isPreconnected_univ_pi fun R ↦ isPreconnected_Icc
  rw [← himage]
  exact hB.image W hWc

/-- **The solved charges between two solved charges form a connected set.** With a production of
positive charge at every rule and unnormalised shares, let `x ≤ x'` be two solved charges. The
solved charges `y` with `x ≤ y ≤ x'` form a connected set in the product topology on
`[0, ∞]^V`: the intersection, directed over the finite windows, of the compact connected sets of
window solutions between `x` and `x'`. -/
theorem isConnected_setOf_isSolvedCharge_mem_Icc (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hx' : G.IsSolvedCharge γ m x') (hxx : x ≤ x') :
    IsConnected {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'} := by
  classical
  set K : Finset V → Set (V → ℝ≥0∞) := fun F ↦
    {y | x ≤ y ∧ y ≤ x' ∧ ∀ R, R ∉ (↑F : Set V)ᶜ → G.chargedPhiAtShares γ m y R = y R}
  have hsub : G.IsSubsolution γ m x := hx.fixed.ge
  have hx0 : ∀ R, x R ≠ 0 := fun R ↦ (hx.pos R).ne'
  have hfin : ∀ F : Finset V, ((↑F : Set V)ᶜ)ᶜ.Finite := fun F ↦ by
    rw [compl_compl]; exact F.finite_toSet
  have hd : Directed (· ⊇ ·) K := fun F F' ↦ ⟨F ∪ F',
    fun y hy ↦ ⟨hy.1, hy.2.1, fun R hR ↦ hy.2.2 R (by simp_all)⟩,
    fun y hy ↦ ⟨hy.1, hy.2.1, fun R hR ↦ hy.2.2 R (by simp_all)⟩⟩
  have heq : (⋂ F, K F) = {y | G.IsSolvedCharge γ m y ∧ x ≤ y ∧ y ≤ x'} := by
    ext y
    simp only [mem_iInter, K]
    constructor
    · intro hy
      obtain ⟨hxy, hyx', -⟩ := hy ∅
      refine ⟨⟨fun R ↦ (hx.pos R).trans_le (hxy R),
        fun R ↦ ne_top_of_le_ne_top (hx'.ne_top R) (hyx' R), funext fun R ↦ ?_⟩, hxy, hyx'⟩
      exact (hy {R}).2.2 R (by simp)
    · rintro ⟨hy, hxy, hyx'⟩ F
      exact ⟨hxy, hyx', fun R _ ↦ by rw [hy.fixed]⟩
  rw [← heq]
  exact IsConnected.iInter_of_directed hd
    (fun F ↦ isCompact_window_solutions_mem_Icc hm hsub hx0 _)
    fun F ↦ isConnected_window_solutions_mem_Icc hγ hm hsub hx0 hx'.fixed.le hx'.ne_top hxx
      (hfin F)

end CountableSkeleton

end PricedGrammars
