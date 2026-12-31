/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import PricedGrammars.Classical.Topology.BrouwerConvex

/-!
# Invariance of domain

Brouwer's invariance of domain: between finite-dimensional real normed spaces of the same
dimension, a map that is continuous and injective on an open set carries it onto an open set.
The proof rests on Brouwer's fixed-point theorem for a closed ball
(`ContinuousOn.exists_fixedPoint_closedBall`), together with the Tietze extension theorem, the
uniform approximation of a continuous map by a smooth one on a compact set, and the fact that a
differentiable map sends a sphere to a null set.

## Main results

* `image_mem_nhds_of_continuousOn_injOn_of_finrank_eq` — pointwise form: for `E`, `F`
  finite-dimensional real normed spaces with `finrank ℝ E = finrank ℝ F`, a map `f : E → F`
  continuous and injective on a neighbourhood `s` of `x` has `f '' s` a neighbourhood of `f x`.
* `IsOpen.image_of_continuousOn_injOn_of_finrank_eq` — the image of an open set on which `f` is
  continuous and injective is open (same hypotheses on `E` and `F`).
* `IsOpen.isOpenMap_domRestrict_of_continuousOn_injOn`,
  `IsOpen.isOpenEmbedding_domRestrict_of_continuousOn_injOn` — the restriction of such a map to
  the open set is an open map and an open embedding of the subspace.
* `Continuous.isOpenMap_of_injective_of_finrank_eq` — a continuous injective map between such
  spaces is an open map.
* `image_closedBall_mem_nhds_of_continuousOn_injOn` — the key case: a self-map of a nontrivial
  finite-dimensional real normed space, continuous and injective on a closed ball of positive
  radius, carries the ball onto a neighbourhood of the image of the centre.
* The steps: `exists_continuous_leftInvOn_of_isCompact` (a continuous left inverse on a compact
  set, by Tietze), `exists_eq_of_dist_le_of_leftInvOn` (stability of the value at the centre, by
  Brouwer), `exists_differentiable_near_on_compact` (smooth approximation on a compact set),
  `exists_small_notMem_image_sphere` (a small value missed on a sphere).

## Modeling decisions

* The spaces are finite-dimensional real normed spaces of equal `Module.finrank`, so
  `EuclideanSpace ℝ (Fin n)` and `Fin n → ℝ` with any norm are covered; equal dimension is the
  only link between source and target, through `ContinuousLinearEquiv.ofFinrankEq`.
* Injectivity and continuity are asked only on the set in question (`Set.InjOn`,
  `ContinuousOn`); the restriction to a subset is `Set.domRestrict`.
* The key case is proved by contradiction along Tao's route: if a value `y` near `f c` is
  missed, the inverse of `f` on the ball is perturbed into a map that never takes the value `c`
  yet stays within the radius of the inverse, against the stability of the value. The
  perturbation is a smooth approximation that misses `c` on a small sphere around `y`, composed
  with the radial push of the ball around `y` onto that sphere.

## Scope

* Equal finite dimension is assumed throughout; nothing is claimed for spaces of different
  dimension or for infinite-dimensional spaces.
* Only the open-map statements are proved; the invariance of the boundary for manifolds with
  boundary, the topological invariance of dimension and degree theory are not treated here.

## References

* T. Tao, *Brouwer's fixed point and invariance of domain theorems, and Hilbert's fifth
  problem*, blog post, 2011.
* L. E. J. Brouwer, *Beweis der Invarianz des n-dimensionalen Gebiets*, Math. Ann. 71 (1912),
  305–313.

## Tags

invariance of domain, Brouwer, open map, injective, finite-dimensional
-/

@[expose] public section

noncomputable section

open Set Metric Topology Filter MeasureTheory Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map that is continuous and injective on a compact subset `s` of a finite-dimensional real
normed space, with values in a normal Hausdorff space, has a continuous left inverse on `s`
defined on the whole target space. -/
theorem exists_continuous_leftInvOn_of_isCompact {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [T2Space X] {f : E → X} {s : Set E} (hs : IsCompact s)
    (hf : ContinuousOn f s) (hinj : InjOn f s) :
    ∃ G : X → E, Continuous G ∧ ∀ x ∈ s, G (f x) = x := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hemb : IsClosedEmbedding (s.domRestrict f) :=
    hf.domRestrict.isClosedEmbedding hinj.injective
  let e : s ≃ₜ range (s.domRestrict f) := hemb.isEmbedding.toHomeomorph
  let g : C(range (s.domRestrict f), E) := ⟨fun z ↦ ((e.symm z : s) : E),
    continuous_subtype_val.comp e.symm.continuous⟩
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hemb.isClosed_range g
  refine ⟨G, G.continuous, fun x hx ↦ ?_⟩
  have h1 : G (f x) = g ⟨f x, ⟨x, hx⟩, rfl⟩ := by
    rw [← hG]; rfl
  rw [h1]
  change ((e.symm ⟨s.domRestrict f ⟨x, hx⟩, _⟩ : s) : E) = x
  rw [show e.symm ⟨s.domRestrict f ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩ = ⟨x, hx⟩ from
    e.symm_apply_eq.mpr rfl]

/-- **Stability of the value at the centre.** In a finite-dimensional real normed space, let `f` be
continuous on the closed ball `B` of centre `c` and radius `r ≥ 0`, with left inverse `G` on `B`.
Every map `H` continuous on `f '' B` and within `r` of `G` there takes the value `c` somewhere on
`f '' B`. -/
theorem exists_eq_of_dist_le_of_leftInvOn {f G H : E → E} {c : E} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (closedBall c r)) (hG : ∀ x ∈ closedBall c r, G (f x) = x)
    (hH : ContinuousOn H (f '' closedBall c r))
    (hHG : ∀ z ∈ f '' closedBall c r, dist (H z) (G z) ≤ r) :
    ∃ z ∈ f '' closedBall c r, H z = c := by
  set φ : E → E := fun x ↦ x - H (f x) + c
  have hφc : ContinuousOn φ (closedBall c r) :=
    ((continuousOn_id.sub (hH.comp hf (mapsTo_image _ _))).add continuousOn_const)
  have hφm : MapsTo φ (closedBall c r) (closedBall c r) := by
    intro x hx
    have := hHG (f x) (mem_image_of_mem _ hx)
    rw [hG x hx] at this
    simp only [φ, mem_closedBall, dist_eq_norm] at this ⊢
    rw [show x - H (f x) + c - c = x - H (f x) by abel, norm_sub_rev]
    exact this
  obtain ⟨x, hx, hfix⟩ := ContinuousOn.exists_fixedPoint_closedBall c hr hφc hφm
  refine ⟨f x, mem_image_of_mem _ hx, ?_⟩
  have h : x - H (f x) + c = x := hfix
  have : c - H (f x) = 0 := by
    rw [← sub_self x]; nth_rewrite 2 [← h]; abel
  exact (sub_eq_zero.mp this).symm

/-- A continuous map from a finite-dimensional real normed space to a real Banach space is
approximated within any
`η > 0`, uniformly on a compact set, by a differentiable map. -/
theorem exists_differentiable_near_on_compact {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {G : E → Y} (hG : Continuous G) {S : Set E}
    (hS : IsCompact S) {η : ℝ} (hη : 0 < η) :
    ∃ P : E → Y, Differentiable ℝ P ∧ ∀ z ∈ S, dist (P z) (G z) < η := by
  have hu : UniformContinuousOn G (cthickening 1 S) :=
    hS.cthickening.uniformContinuousOn_of_continuous hG.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp hu (η / 2) (half_pos hη) with ⟨δ, hδ, hGδ⟩
  rcases hG.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ) with
    ⟨g, hgc, hg⟩
  refine ⟨g, hgc.differentiable (by simp), fun x hx ↦ (hg _ _ fun y hy ↦ ?_).trans_lt
    (half_lt_self hη)⟩
  rw [mem_ball, lt_min_iff] at hy
  exact hGδ _ (mem_cthickening_of_dist_le _ x _ _ hx hy.1.le) _
    (self_subset_cthickening _ hx) hy.2 |>.le

/-- A differentiable self-map of a nontrivial finite-dimensional real normed space misses, on
any sphere, some value of norm below any given `η > 0`: the image of the sphere is a null set. -/
theorem exists_small_notMem_image_sphere [Nontrivial E] {P : E → E} (hP : Differentiable ℝ P)
    (y : E) (ε : ℝ) {η : ℝ} (hη : 0 < η) : ∃ c : E, ‖c‖ < η ∧ ∀ z ∈ sphere y ε, P z ≠ c := by
  borelize E
  have h0 : (Measure.addHaar : Measure E) (P '' sphere y ε) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ hP.differentiableOn
      (Measure.addHaar_sphere _ y ε)
  have hint : interior (P '' sphere y ε) = ∅ := Measure.interior_eq_empty_of_null h0
  have hdense : Dense (P '' sphere y ε)ᶜ := by
    rw [dense_iff_closure_eq, closure_compl, hint, compl_empty]
  obtain ⟨c, hcS, hc⟩ := hdense.exists_mem_open isOpen_ball ⟨0, mem_ball_self hη⟩
  exact ⟨c, by simpa using hc, fun z hz hPz ↦ hcS ⟨z, hz, hPz⟩⟩

/-- **Invariance of domain at the centre of a ball.** In a nontrivial finite-dimensional real
normed space, a self-map continuous and injective on a closed ball of positive radius carries
the ball onto a neighbourhood of the image of its centre. -/
theorem image_closedBall_mem_nhds_of_continuousOn_injOn [Nontrivial E] {f : E → E} {c : E}
    {r : ℝ} (hr : 0 < r) (hf : ContinuousOn f (closedBall c r))
    (hinj : InjOn f (closedBall c r)) : f '' closedBall c r ∈ 𝓝 (f c) := by
  set K := f '' closedBall c r with hK
  have hKc : IsCompact K := (isCompact_closedBall c r).image_of_continuousOn hf
  obtain ⟨G, hGc, hGf⟩ :=
    exists_continuous_leftInvOn_of_isCompact (isCompact_closedBall c r) hf hinj
  have hGfc : G (f c) = c := hGf c (mem_closedBall_self hr.le)
  obtain ⟨ε, hε, hεG⟩ : ∃ ε > 0, ∀ z, dist z (f c) < 2 * ε → dist (G z) c < r / 4 := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hGc (f c) (r / 4) (by positivity)
    exact ⟨δ / 2, by positivity, fun z hz ↦ hGfc ▸ h z (by linarith)⟩
  by_contra hnot
  obtain ⟨y, hyK, hy⟩ : ∃ y, y ∉ K ∧ dist y (f c) < ε := by
    by_contra h
    push Not at h
    exact hnot (Metric.mem_nhds_iff.mpr ⟨ε, hε, fun y hy ↦ by
      by_contra hyK
      exact (h y hyK).not_gt hy⟩)
  set S₁ := K ∩ {z | ε ≤ dist z y} with hS₁
  have hS₁c : IsCompact S₁ :=
    hKc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hGS₁ : ∀ z ∈ S₁, G z ≠ c := by
    rintro z ⟨⟨x, hx, rfl⟩, hzy⟩ hz
    rw [hGf x hx] at hz
    subst hz
    exact (not_le.mpr (dist_comm y (f x) ▸ hy)) hzy
  obtain ⟨δ, hδ, hδr, hδS₁⟩ : ∃ δ > 0, δ ≤ r / 4 ∧ ∀ z ∈ S₁, δ ≤ dist (G z) c := by
    rcases S₁.eq_empty_or_nonempty with h | h
    · exact ⟨r / 4, by positivity, le_rfl, by simp [h]⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hS₁c.exists_isMinOn h
        ((hGc.dist continuous_const).continuousOn)
      refine ⟨min (r / 4) (dist (G z₀) c), lt_min (by positivity)
        (dist_pos.mpr (hGS₁ z₀ hz₀)), min_le_left _ _, fun z hz ↦ ?_⟩
      exact (min_le_right _ _).trans (hmin hz)
  obtain ⟨P, hPd, hPG⟩ := exists_differentiable_near_on_compact hGc
    (hS₁c.union (isCompact_sphere y ε)) (half_pos hδ)
  obtain ⟨c', hc', hc'S⟩ := exists_small_notMem_image_sphere
    (hPd.sub (differentiable_const c)) y ε (half_pos hδ)
  set Q : E → E := fun z ↦ P z - c' with hQ
  have hQc : Continuous Q := hPd.continuous.sub continuous_const
  have hQG : ∀ z ∈ S₁ ∪ sphere y ε, dist (Q z) (G z) < δ := by
    intro z hz
    have h1 := hPG z hz
    calc dist (Q z) (G z) = ‖(P z - G z) - c'‖ := by
          rw [dist_eq_norm]; congr 1; simp only [hQ]; abel
      _ ≤ ‖P z - G z‖ + ‖c'‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := by rw [← dist_eq_norm]; exact add_lt_add h1 hc'
      _ = δ := add_halves δ
  have hQsph : ∀ z ∈ sphere y ε, Q z ≠ c := fun z hz h ↦ by
    have h' : P z - c' = c := h
    exact hc'S z hz (by rw [Pi.sub_apply, ← h']; abel)
  have hQS₁ : ∀ z ∈ S₁, Q z ≠ c := fun z hz h ↦ by
    have := hQG z (Or.inl hz)
    rw [h, dist_comm] at this
    exact (hδS₁ z hz).not_gt this
  set Φ : E → E := fun z ↦ y + max (ε / ‖z - y‖) 1 • (z - y) with hΦ
  have hΦc : ContinuousOn Φ K := by
    refine continuousOn_const.add (ContinuousOn.smul ?_ (continuousOn_id.sub continuousOn_const))
    refine ContinuousOn.sup (continuousOn_const.div (continuousOn_id.sub continuousOn_const).norm
      fun z hz ↦ ?_) continuousOn_const
    rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl
    exact hyK hz
  have hΦfar : ∀ z, ε ≤ ‖z - y‖ → Φ z = z := by
    intro z hz
    have hpos : 0 < ‖z - y‖ := hε.trans_le hz
    have : ε / ‖z - y‖ ≤ 1 := (div_le_one hpos).mpr hz
    simp only [hΦ, max_eq_right this, one_smul, add_sub_cancel]
  have hΦnear : ∀ z, z ≠ y → ‖z - y‖ < ε → Φ z ∈ sphere y ε := by
    intro z hzy hz
    have hpos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
    have : 1 ≤ ε / ‖z - y‖ := (one_le_div hpos).mpr hz.le
    simp only [hΦ, mem_sphere, dist_eq_norm, add_sub_cancel_left, max_eq_left this,
      norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hε, abs_of_pos hpos]
    field_simp
  set H : E → E := Q ∘ Φ with hH
  have hHc : ContinuousOn H K := hQc.comp_continuousOn hΦc
  have hHG : ∀ z ∈ K, dist (H z) (G z) ≤ r := by
    intro z hz
    rcases le_or_gt ε ‖z - y‖ with hzy | hzy
    · have hS : z ∈ S₁ := ⟨hz, show ε ≤ dist z y by rwa [dist_eq_norm]⟩
      simp only [hH, Function.comp_apply, hΦfar z hzy]
      linarith [hQG z (Or.inl hS)]
    · have hne : z ≠ y := by rintro rfl; exact hyK hz
      have hsph := hΦnear z hne hzy
      have h1 := hQG (Φ z) (Or.inr hsph)
      have hzc : dist z (f c) < 2 * ε := by
        calc dist z (f c) ≤ dist z y + dist y (f c) := dist_triangle _ _ _
          _ < ε + ε := add_lt_add (by rwa [dist_eq_norm]) hy
          _ = 2 * ε := by ring
      have hΦc' : dist (Φ z) (f c) < 2 * ε := by
        calc dist (Φ z) (f c) ≤ dist (Φ z) y + dist y (f c) := dist_triangle _ _ _
          _ < ε + ε := add_lt_add_of_le_of_lt (mem_sphere.mp hsph).le hy
          _ = 2 * ε := by ring
      have h2 := hεG _ hΦc'
      have h3 := hεG _ hzc
      calc dist (H z) (G z) ≤ dist (Q (Φ z)) (G (Φ z)) + dist (G (Φ z)) c + dist c (G z) :=
            dist_triangle4 _ _ _ _
        _ ≤ r := by rw [dist_comm c]; linarith
  obtain ⟨z, hz, hHz⟩ := exists_eq_of_dist_le_of_leftInvOn hr.le hf hGf hHc hHG
  rcases le_or_gt ε ‖z - y‖ with hzy | hzy
  · exact hQS₁ z ⟨hz, show ε ≤ dist z y by rwa [dist_eq_norm]⟩
      (by simpa [hH, hΦfar z hzy] using hHz)
  · have hne : z ≠ y := by rintro rfl; exact hyK hz
    exact hQsph _ (hΦnear z hne hzy) hHz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Invariance of domain, pointwise form.** Between finite-dimensional real normed spaces of
equal dimension, a map continuous and injective on a neighbourhood `s` of `x` carries `s` onto a
neighbourhood of `f x`. -/
theorem image_mem_nhds_of_continuousOn_injOn_of_finrank_eq (hdim : finrank ℝ E = finrank ℝ F)
    {s : Set E} {f : E → F} {x : E} (hs : s ∈ 𝓝 x) (hf : ContinuousOn f s) (hinj : InjOn f s) :
    f '' s ∈ 𝓝 (f x) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton F :=
      Module.finrank_zero_iff.mp (hdim ▸ Module.finrank_zero_of_subsingleton)
    have hne : (f '' s).Nonempty := ⟨f x, x, mem_of_mem_nhds hs, rfl⟩
    rw [Subsingleton.eq_univ_of_nonempty hne]
    exact univ_mem
  · let e : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hdim.symm
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
    have hcb : closedBall x (r / 2) ⊆ s :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrs
    have key := image_closedBall_mem_nhds_of_continuousOn_injOn (f := e ∘ f) (half_pos hr)
      (e.continuous.comp_continuousOn (hf.mono hcb)) (e.injective.comp_injOn (hinj.mono hcb))
    rw [image_comp] at key
    have h := e.continuous.continuousAt.preimage_mem_nhds key
    rw [e.injective.preimage_image] at h
    exact mem_of_superset h (image_mono hcb)

/-- **Invariance of domain.** Between finite-dimensional real normed spaces of equal dimension,
a map continuous and injective on an open set carries it onto an open set. -/
theorem IsOpen.image_of_continuousOn_injOn_of_finrank_eq (hdim : finrank ℝ E = finrank ℝ F)
    {U : Set E} {f : E → F} (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  exact image_mem_nhds_of_continuousOn_injOn_of_finrank_eq hdim (hU.mem_nhds hx) hf hinj

/-- **Invariance of domain, open-map form.** Between finite-dimensional real normed spaces of
equal dimension, the restriction to an open set `U` of a map continuous and injective on `U` is
an open map on the subspace `U`. -/
theorem IsOpen.isOpenMap_domRestrict_of_continuousOn_injOn (hdim : finrank ℝ E = finrank ℝ F)
    {U : Set E} {f : E → F} (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpenMap (U.domRestrict f) := by
  intro V hV
  have hV' : IsOpen (Subtype.val '' V) := hU.isOpenMap_subtype_val V hV
  have hsub : Subtype.val '' V ⊆ U := Subtype.coe_image_subset U V
  rw [show U.domRestrict f '' V = f '' (Subtype.val '' V) by rw [← image_comp]; rfl]
  exact hV'.image_of_continuousOn_injOn_of_finrank_eq hdim (hf.mono hsub) (hinj.mono hsub)

/-- **Invariance of domain, embedding form.** Between finite-dimensional real normed spaces of
equal dimension, the restriction to an open set `U` of a map continuous and injective on `U` is
an open embedding of the subspace `U`. -/
theorem IsOpen.isOpenEmbedding_domRestrict_of_continuousOn_injOn
    (hdim : finrank ℝ E = finrank ℝ F) {U : Set E} {f : E → F} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpenEmbedding (U.domRestrict f) :=
  .of_continuous_injective_isOpenMap hf.domRestrict hinj.injective
    (hU.isOpenMap_domRestrict_of_continuousOn_injOn hdim hf hinj)

/-- **Invariance of domain, global form.** A continuous injective map between finite-dimensional
real normed spaces of equal dimension is an open map. -/
theorem Continuous.isOpenMap_of_injective_of_finrank_eq (hdim : finrank ℝ E = finrank ℝ F)
    {f : E → F} (hf : Continuous f) (hinj : Function.Injective f) : IsOpenMap f := fun _ hU ↦
  hU.image_of_continuousOn_injOn_of_finrank_eq hdim hf.continuousOn hinj.injOn

end
