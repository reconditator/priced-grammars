/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ChargeFibre
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# A nonempty charge fibre has one dimension per rule

The fibre `{γ > 0 : P_{γ,m} = Q}` of the chart over a strictly positive proper law is the image
of an open cone in `ℝ^V` under an injective linear map, so, when it is nonempty, its affine span has
dimension `|V|`.

## Main results

* `Skeleton.finrank_direction_affineSpan_chargeFibre` — when the fibre is nonempty, the direction
  of its affine span has dimension `|V|`, one per rule.
* `Skeleton.ker_shareCandidateChargeMap_eq_bot` — the linear map `y ↦ γ_y` has trivial kernel
  when the cone is nonempty and the map is injective on the cone.

## Modeling decisions

* The dimension is the dimension of the affine span of the fibre inside the space of charges
  (`G.ProdFun`); the fibre is not claimed to be a submanifold.

## Scope

* Productive skeleton, positive shares, strictly positive proper
  law; the fibre is assumed nonempty (equivalently, the cone is).

## Tags

charge inference, fibre of the chart, dimension
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The linear map `y ↦ γ_y` to the share candidate charge has trivial kernel when the charge-fibre
cone is nonempty and the map is injective on the cone. -/
theorem ker_shareCandidateChargeMap_eq_bot {Q m : G.ProdFun}
    (hne : (G.chargeFibreCone Q m).Nonempty)
    (hinj : Set.InjOn (G.shareCandidateCharge Q m) (G.chargeFibreCone Q m)) :
    LinearMap.ker (G.shareCandidateChargeMap Q m) = ⊥ := by
  obtain ⟨y, hy⟩ := hne
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hc : Continuous fun t : ℝ => y + t • v := by fun_prop
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, y + t • v ∈ G.chargeFibreCone Q m := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact hc.continuousAt.eventually_mem (by
      simpa using (isOpen_chargeFibreCone Q m).mem_nhds hy)
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hv' : G.shareCandidateCharge Q m v = 0 := hv
  have h : y + t • v = y := hinj ht hy (by
    have := map_add (G.shareCandidateChargeMap Q m) y (t • v)
    have h2 := map_smul (G.shareCandidateChargeMap Q m) t v
    change G.shareCandidateCharge Q m (y + t • v) =
      G.shareCandidateCharge Q m y + G.shareCandidateCharge Q m (t • v) at this
    change G.shareCandidateCharge Q m (t • v) = t • G.shareCandidateCharge Q m v at h2
    rw [this, h2, hv', smul_zero, add_zero])
  have : t • v = 0 := by simpa using h
  exact (smul_eq_zero.1 this).resolve_left ht0

/-- **One dimension per rule.** When the charge fibre over `Q` at the shares `m` is nonempty, its
affine span has dimension `|V|`. Here `G` is productive, `Q` is proper and strictly positive, and
`m` is a vector of unnormalised shares. -/
theorem finrank_direction_affineSpan_chargeFibre (hpr : G.Productive) {m Q : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (hQp : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hne : {γ | G.IsPositiveCharge γ ∧ G.chart γ m = Q}.Nonempty) :
    Module.finrank ℝ
      (affineSpan ℝ {γ | G.IsPositiveCharge γ ∧ G.chart γ m = Q}).direction =
        Fintype.card V := by
  obtain ⟨_, himg, hinj⟩ := chargeFibre_eq_image hpr hm hQp hQpos
  rw [himg] at hne ⊢
  have hne' : (G.chargeFibreCone Q m).Nonempty := by
    obtain ⟨_, y, hy, _⟩ := hne
    exact ⟨y, hy⟩
  have hker := ker_shareCandidateChargeMap_eq_bot hne' hinj
  have hspan : affineSpan ℝ (G.shareCandidateCharge Q m '' G.chargeFibreCone Q m) =
      (affineSpan ℝ (G.chargeFibreCone Q m)).map
        (G.shareCandidateChargeMap Q m).toAffineMap := by
    rw [AffineSubspace.map_span]; rfl
  have hdir : (affineSpan ℝ (G.chargeFibreCone Q m)).direction = ⊤ :=
    by rw [IsOpen.affineSpan_eq_top (isOpen_chargeFibreCone Q m) hne', AffineSubspace.direction_top]
  rw [hspan, AffineSubspace.map_direction, hdir, Submodule.map_top]
  change Module.finrank ℝ (LinearMap.range (G.shareCandidateChargeMap Q m)) = _
  rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hker)]
  simp

end Skeleton

end PricedGrammars
