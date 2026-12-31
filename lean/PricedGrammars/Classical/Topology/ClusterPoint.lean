/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Order.Compact

/-!
# Cluster points along a filter: perturbation, pairing, limits, iterations

Three facts on the cluster points of a function `u : α → X` along a filter `F`
(`MapClusterPt x F u`), one on the convergence of an iteration with an isolated cluster point, and
one on the limit of a bounded real function along an ultrafilter.

## Main results

* `mapClusterPt_iff_of_tendsto_sub` — in a seminormed group, if `u - v → 0` along `F` then `u`
  and `v` have the same cluster points along `F`.
* `MapClusterPt.prodMk_of_tendsto` — if `x` is a cluster point of `u` and `v → y`, then `(x, y)`
  is a cluster point of `(u, v)`.
* `MapClusterPt.eq_of_tendsto` — in a Hausdorff space, a cluster point of a function that
  converges to `y` is `y`.
* `tendsto_iterate_of_isolated_mapClusterPt` — an iteration lying in a compact set converges to a
  fixed cluster point, at which the map is continuous, that is isolated among the cluster points.
* `Ultrafilter.exists_tendsto_of_mem_Icc` — along an ultrafilter a real function that lies
  eventually in `[0, K]` has a limit, and the limit is nonnegative.

## Modeling decisions

* Cluster points are Mathlib's `MapClusterPt`; the perturbation statement is for a seminormed
  additive group, the pairing and Hausdorff statements for topological spaces, and the iteration
  statement for a pseudo-metric space.
* The bounded function of `Ultrafilter.exists_tendsto_of_mem_Icc` is real, with the lower bound `0`.

## Scope

* No statement on the set of cluster points as a whole (closedness, connectedness) is made.

## Tags

cluster point, filter, limit, perturbation, ultrafilter
-/

@[expose] public section

open Set Filter Topology

/-- **Cluster points survive a vanishing perturbation**: if `u - v → 0` along `F`, then `u` and
`v` have the same cluster points along `F`. -/
theorem mapClusterPt_iff_of_tendsto_sub {α E : Type*} [SeminormedAddCommGroup E] {F : Filter α}
    {u v : α → E} (h : Tendsto (u - v) F (𝓝 0)) (x : E) :
    MapClusterPt x F u ↔ MapClusterPt x F v := by
  have key : ∀ u v : α → E, Tendsto (u - v) F (𝓝 0) → MapClusterPt x F v →
      MapClusterPt x F u := by
    intro u v h hv
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently] at hv ⊢
    intro δ hδ
    have he : ∀ᶠ a in F, ‖u a - v a‖ < δ / 2 := by
      have := h.eventually (Metric.ball_mem_nhds 0 (half_pos hδ))
      filter_upwards [this] with a ha
      simpa using ha
    refine (hv (δ / 2) (half_pos hδ)).mp (he.mono fun a ha hva => ?_)
    rw [Metric.mem_ball] at hva ⊢
    calc dist (u a) x ≤ dist (u a) (v a) + dist (v a) x := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by rw [dist_eq_norm]; exact add_lt_add ha hva
      _ = δ := add_halves δ
  refine ⟨key v u ?_, key u v h⟩
  have := h.neg
  rw [neg_zero] at this
  refine this.congr fun a => ?_
  simp

/-- **A cluster point paired with a limit**: if `x` is a cluster point of `u` along `F` and
`v → y` along `F`, then `(x, y)` is a cluster point of `(u, v)` along `F`. -/
theorem MapClusterPt.prodMk_of_tendsto {α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Filter α} {u : α → X} {v : α → Y} {x : X} {y : Y} (hu : MapClusterPt x F u)
    (hv : Tendsto v F (𝓝 y)) : MapClusterPt (x, y) F fun a => (u a, v a) := by
  rw [mapClusterPt_iff_frequently] at hu ⊢
  intro s hs
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 hs
  exact (hu U hU).mp ((hv.eventually hW).mono
    fun a hva hua => hUW (mk_mem_prod hua hva))

/-- **A cluster point of a convergent function is its limit** (Hausdorff target). -/
theorem MapClusterPt.eq_of_tendsto {α X : Type*} [TopologicalSpace X] [T2Space X]
    {F : Filter α} {u : α → X} {x y : X} (hu : MapClusterPt x F u) (hv : Tendsto u F (𝓝 y)) :
    x = y := by
  by_contra hne
  have h := (ClusterPt.mono hu hv).neBot
  exact h.ne ((disjoint_nhds_nhds.2 hne).eq_bot)

/-- **An iteration with an isolated limit point converges.** Let `u (k + 1) = f (u k)` eventually,
let `u` lie eventually in a compact set `K`, and let `x` be a cluster point of `u` fixed by `f`, at
which `f` is continuous within `K`. If some neighbourhood of `x` holds no other point of `K` that is
a cluster point of `u`, then `u` tends to `x`. -/
theorem tendsto_iterate_of_isolated_mapClusterPt {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {u : ℕ → X} (hsucc : ∀ᶠ k in atTop, u (k + 1) = f (u k)) {K : Set X}
    (hK : IsCompact K) (huK : ∀ᶠ k in atTop, u k ∈ K) {x : X} (hx : MapClusterPt x atTop u)
    (hfix : f x = x) (hcont : ContinuousWithinAt f K x) {U : Set X} (hU : U ∈ 𝓝 x)
    (hiso : ∀ y ∈ U, y ∈ K → MapClusterPt y atTop u → y = x) : Tendsto u atTop (𝓝 x) := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨ρ, hρ, hρstep⟩ := Metric.continuousWithinAt_iff.1 hcont (r / 2) (half_pos hr)
  by_contra hnot
  obtain ⟨ε, hε, hfreq⟩ : ∃ ε > 0, ∃ᶠ k in atTop, ε ≤ dist (u k) x := by
    rw [Metric.tendsto_nhds] at hnot
    push Not at hnot
    exact hnot
  set δ := min ε (min ρ (r / 2)) with hδdef
  have hδ : 0 < δ := lt_min hε (lt_min hρ (half_pos hr))
  have hδρ : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hin : ∃ᶠ k in atTop, dist (u k) x < δ := hx.frequently (Metric.ball_mem_nhds x hδ)
  have hout : ∃ᶠ k in atTop, δ ≤ dist (u k) x :=
    hfreq.mono fun k hk => (min_le_left _ _).trans hk
  have hexit : ∃ᶠ k in atTop, dist (u k) x < δ ∧ δ ≤ dist (u (k + 1)) x := by
    rw [frequently_atTop] at hin hout ⊢
    intro N
    obtain ⟨k0, hk0, hk0'⟩ := hin N
    obtain ⟨k1, hk1, hk1'⟩ := hout k0
    by_contra hno
    push Not at hno
    have hstay : ∀ k, k0 ≤ k → dist (u k) x < δ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hk0'
      | succ k hk ih => exact hno k (hk0.trans hk) ih
    exact absurd (hstay k1 hk1) (not_lt.2 hk1')
  set K' := K ∩ {y | δ ≤ dist y x ∧ dist y x ≤ r / 2} with hK'def
  have hK' : IsCompact K' :=
    hK.inter_right ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const))
  have hKfreq : ∃ᶠ j in atTop, u j ∈ K' := by
    have h2 : ∃ᶠ k in atTop, u (k + 1) ∈ K' := by
      refine (hexit.and_eventually
        (huK.and (((tendsto_add_atTop_nat 1).eventually huK).and hsucc))).mono fun k hk => ?_
      obtain ⟨⟨hk1, hk2⟩, hkK, hkK', hks⟩ := hk
      have h3 : dist (f (u k)) (f x) < r / 2 := hρstep hkK (hk1.trans_le hδρ)
      rw [hfix, ← hks] at h3
      exact ⟨hkK', hk2, h3.le⟩
    exact (tendsto_add_atTop_nat 1).frequently h2
  obtain ⟨y, hyK, hy⟩ := hK'.exists_mapClusterPt_of_frequently hKfreq
  have hym := hiso y (hrU (Metric.mem_closedBall.2 (hyK.2.2.trans (half_le_self hr.le))))
    hyK.1 hy
  have hd := hyK.2.1
  rw [hym, dist_self] at hd
  exact absurd hd (not_le.2 hδ)

/-- Along an ultrafilter a real function that lies eventually in `[0, K]` has a limit, and the limit
is nonnegative. -/
theorem Ultrafilter.exists_tendsto_of_mem_Icc {α : Type*} {g : Ultrafilter α} {f : α → ℝ} {K : ℝ}
    (h : ∀ᶠ x in (g : Filter α), 0 ≤ f x ∧ f x ≤ K) :
    ∃ L, 0 ≤ L ∧ Tendsto f g (𝓝 L) := by
  obtain ⟨L, hL, hle⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := K)).ultrafilter_le_nhds (g.map f)
    (le_principal_iff.2 h)
  exact ⟨L, hL.1, hle⟩

end
