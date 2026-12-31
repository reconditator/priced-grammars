/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import PricedGrammars.Classical.Topology.BrouwerCube

/-!
# Brouwer's fixed-point theorem for compact convex sets

A space has the fixed-point property when every continuous self-map of it has a fixed point.
This property is invariant under homeomorphism, and every nonempty compact convex subset of a
finite-dimensional real normed space has it (Brouwer's fixed-point theorem). The closed ball and
the standard simplex are the usual instances, and the no-retraction theorem for the ball onto its
boundary sphere follows. Everything rests on the cube case
`ContinuousOn.exists_fixedPoint_unitCube`.

## Main definitions

* `FixedPointProperty` — every continuous self-map of the space has a fixed point.

## Main results

* `Homeomorph.fixedPointProperty_iff` — homeomorphic spaces have the fixed-point property
  together; `FixedPointProperty.of_homeomorph` is the one-directional form.
* `fixedPointProperty_iff_forall_mapsTo` — for a subset `s`, the property of the subspace `s` is
  the statement that every map continuous on `s` and mapping `s` into itself has a fixed point
  in `s`.
* `Topology.IsEmbedding.fixedPointProperty_image_iff` — the property of a subset is carried along
  a topological embedding.
* `fixedPointProperty_Icc` — a box `Set.Icc a b` of `ι → ℝ`, `ι` finite, `a ≤ b`.
* `Convex.fixedPointProperty_of_isCompact_of_interior_nonempty` — a compact convex set with
  nonempty interior in a finite-dimensional real normed space.
* `Convex.fixedPointProperty_of_isCompact` and `Convex.exists_fixedPoint_of_isCompact` —
  Brouwer's theorem for every nonempty compact convex set of a finite-dimensional real normed
  space, with no assumption on its interior or its dimension.
* `ContinuousOn.exists_fixedPoint_closedBall` — a closed ball of radius `r ≥ 0` in such a space.
* `ContinuousOn.exists_fixedPoint_stdSimplex` — the standard simplex of `ι → ℝ`, `ι` finite and
  nonempty.
* `Metric.not_exists_retraction_closedBall_sphere` — in such a space, for radius `r > 0`, no map
  continuous on the closed ball sends it into its boundary sphere while fixing the sphere
  pointwise.

## Modeling decisions

* The fixed-point property is a predicate on topological spaces, stated with bundled
  continuous maps `C(X, X)`; a subset is treated as its subspace. The set-level form with
  `ContinuousOn` and `Set.MapsTo` (the form of the cube theorem) is equivalent by
  `fixedPointProperty_iff_forall_mapsTo`, and the headline fixed-point statements are given in
  that form.
* A compact convex set with nonempty interior is carried onto a cube by a homeomorphism of the
  ambient space that matches closures (Mathlib's gauge rescaling), after a continuous linear
  identification of the space with `Fin n → ℝ`.
* A general nonempty compact convex set `s` is read inside the direction of its affine span,
  through the chart `v ↦ v + x₀` at a point `x₀ ∈ s`; there it has nonempty interior because its
  intrinsic interior is nonempty. A singleton is covered by the same argument (its affine span
  has the zero direction).
* The no-retraction theorem is stated for every finite-dimensional space, the zero space
  included: there the sphere is empty while the ball is not, so no such map exists either.
  Radius `r > 0` cannot be dropped: for `r = 0` the identity is such a map.

## Scope

Only finite-dimensional real normed spaces are treated; compactness and convexity are both
assumed for the general theorem, and nothing is claimed for infinite-dimensional spaces or for
nonconvex sets beyond those homeomorphic to a convex one through
`Homeomorph.fixedPointProperty_iff`. The fixed point is shown to exist; it is not unique in
general, and no algorithm or rate is given.

## References

* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Dev. 4 (1960), 518–524.
* A. Granas, J. Dugundji, *Fixed Point Theory*, Springer, 2003, chapter II.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, §55.

## Tags

Brouwer fixed-point theorem, fixed-point property, compact convex set, no-retraction theorem
-/

@[expose] public section

open Set Topology

section FixedPointProperty

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A topological space has the fixed-point property when every continuous self-map of it has
a fixed point. -/
def FixedPointProperty (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : C(X, X), ∃ x, f x = x

/-- The fixed-point property passes from a space to every space homeomorphic to it. -/
theorem FixedPointProperty.of_homeomorph (h : FixedPointProperty X) (e : X ≃ₜ Y) :
    FixedPointProperty Y := fun f => by
  obtain ⟨x, hx⟩ := h ((e.symm : C(Y, X)).comp (f.comp (e : C(X, Y))))
  refine ⟨e x, ?_⟩
  simpa using congrArg e hx

/-- The fixed-point property is invariant under homeomorphism. -/
theorem Homeomorph.fixedPointProperty_iff (e : X ≃ₜ Y) :
    FixedPointProperty X ↔ FixedPointProperty Y :=
  ⟨fun h => h.of_homeomorph e, fun h => h.of_homeomorph e.symm⟩

/-- For a subset `s`, the fixed-point property of the subspace `s` says that every map continuous
on `s` and mapping `s` into itself has a fixed point in `s`. -/
theorem fixedPointProperty_iff_forall_mapsTo {s : Set X} :
    FixedPointProperty s ↔
      ∀ f : X → X, ContinuousOn f s → MapsTo f s s → ∃ x ∈ s, f x = x := by
  classical
  constructor
  · intro h f hf hmaps
    obtain ⟨x, hx⟩ := h ⟨hmaps.restrict f s s, hf.mapsToRestrict hmaps⟩
    exact ⟨x, x.2, congrArg Subtype.val hx⟩
  · intro h f
    let g : X → X := fun x => if hx : x ∈ s then f ⟨x, hx⟩ else x
    have hg : s.domRestrict g = fun x => (f x : X) := by
      funext x
      simp [g]
    have hcont : ContinuousOn g s := by
      rw [continuousOn_iff_continuous_domRestrict, hg]
      fun_prop
    have hmaps : MapsTo g s s := fun x hx => by simp [g, hx]
    obtain ⟨x, hx, hfx⟩ := h g hcont hmaps
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    simpa [g, hx] using hfx

/-- The fixed-point property of a subset is carried along a topological embedding. -/
theorem Topology.IsEmbedding.fixedPointProperty_image_iff {φ : X → Y} (hφ : IsEmbedding φ)
    (t : Set X) : FixedPointProperty (φ '' t) ↔ FixedPointProperty t := by
  have e : t ≃ₜ φ '' t :=
    ((hφ.comp IsEmbedding.subtypeVal).toHomeomorph).trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))
  exact e.fixedPointProperty_iff.symm

end FixedPointProperty

/-- A box `[a, b]` of `ι → ℝ` with `ι` finite and `a ≤ b` has the fixed-point property. -/
theorem fixedPointProperty_Icc {ι : Type*} [Finite ι] {a b : ι → ℝ} (hab : a ≤ b) :
    FixedPointProperty (Icc a b) :=
  fixedPointProperty_iff_forall_mapsTo.2 fun _ hf hmaps =>
    ContinuousOn.exists_fixedPoint_Icc hab hf hmaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, a compact convex set with nonempty interior has
the fixed-point property. -/
theorem Convex.fixedPointProperty_of_isCompact_of_interior_nonempty {s : Set E}
    (hc : Convex ℝ s) (hs : IsCompact s) (hint : (interior s).Nonempty) :
    FixedPointProperty s := by
  set n := Module.finrank ℝ E
  let L : E ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  set t : Set E := L.symm '' Icc 0 1 with ht
  have hcube : (interior (Icc (0 : Fin n → ℝ) 1)).Nonempty := by
    rw [← pi_univ_Icc, interior_pi_set finite_univ]
    simp only [interior_Icc]
    exact ⟨fun _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  have htc : Convex ℝ t := (convex_Icc _ _).linear_image (L.symm : (Fin n → ℝ) →ₗ[ℝ] E)
  have htk : IsCompact t := isCompact_Icc.image L.symm.continuous
  have htint : (interior t).Nonempty := by
    change (interior (L.symm.toHomeomorph '' Icc 0 1)).Nonempty
    rw [← L.symm.toHomeomorph.image_interior]
    exact hcube.image _
  have htfpp : FixedPointProperty t :=
    (L.symm.toHomeomorph.isEmbedding.fixedPointProperty_image_iff _).2
      (fixedPointProperty_Icc zero_le_one)
  obtain ⟨e, -, he, -⟩ := exists_homeomorph_image_eq hc hint
    (NormedSpace.isVonNBounded_of_isBounded _ hs.isBounded) htc htint
    (NormedSpace.isVonNBounded_of_isBounded _ htk.isBounded)
  rw [hs.isClosed.closure_eq, htk.isClosed.closure_eq] at he
  rw [← he] at htfpp
  exact (e.isEmbedding.fixedPointProperty_image_iff s).1 htfpp

/-- **Brouwer's fixed-point theorem**: in a finite-dimensional real normed space, a nonempty
compact convex set has the fixed-point property. -/
theorem Convex.fixedPointProperty_of_isCompact {s : Set E} (hc : Convex ℝ s) (hs : IsCompact s)
    (hne : s.Nonempty) : FixedPointProperty s := by
  obtain ⟨x₀, hx₀⟩ := hne
  set A := affineSpan ℝ s
  set V := A.direction
  have hx₀A : x₀ ∈ A := subset_affineSpan ℝ s hx₀
  -- the chart `V → E`, `v ↦ v + x₀`
  set φ : V → E := fun v => (v : E) + x₀ with hφ
  have hφemb : IsClosedEmbedding φ :=
    (Homeomorph.addRight x₀).isClosedEmbedding.comp
      (IsClosedEmbedding.subtypeVal (Submodule.closed_of_finiteDimensional V))
  set t : Set V := φ ⁻¹' s
  have himage : φ '' t = s := by
    refine image_preimage_eq_of_subset fun y hy => ⟨⟨y - x₀, ?_⟩, by simp [φ]⟩
    change y - x₀ ∈ (affineSpan ℝ s).direction
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hy hx₀
  have htc : Convex ℝ t := (hc.translate_preimage_left x₀).linear_preimage V.subtype
  have htk : IsCompact t := hφemb.isCompact_preimage hs
  -- the chart identifies `V` with the affine span
  let ψ : V ≃ₜ A :=
    { toFun := fun v => ⟨φ v, AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀A⟩
      invFun := fun p => ⟨(p : E) - x₀, AffineSubspace.vsub_mem_direction p.2 hx₀A⟩
      left_inv := fun v => by ext; simp [φ]
      right_inv := fun p => by ext; simp [φ]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have htint : (interior t).Nonempty := by
    obtain ⟨_, ⟨p, hp, rfl⟩⟩ := (intrinsicInterior_nonempty hc).2 ⟨x₀, hx₀⟩
    have : t = ψ ⁻¹' ((↑) ⁻¹' s : Set A) := rfl
    rw [this, ← ψ.preimage_interior]
    exact ⟨ψ.symm p, by simpa using hp⟩
  have := htc.fixedPointProperty_of_isCompact_of_interior_nonempty htk htint
  rw [← hφemb.isEmbedding.fixedPointProperty_image_iff, himage] at this
  exact this

/-- **Brouwer's fixed-point theorem**: in a finite-dimensional real normed space, a map that is
continuous on a nonempty compact convex set `s` and maps `s` into itself has a fixed point in
`s`. -/
theorem Convex.exists_fixedPoint_of_isCompact {s : Set E} (hc : Convex ℝ s) (hs : IsCompact s)
    (hne : s.Nonempty) {f : E → E} (hf : ContinuousOn f s) (hmaps : MapsTo f s s) :
    ∃ x ∈ s, f x = x :=
  fixedPointProperty_iff_forall_mapsTo.1 (hc.fixedPointProperty_of_isCompact hs hne) f hf hmaps

/-- **Brouwer's fixed-point theorem for balls**: in a finite-dimensional real normed space, a map
continuous on a closed ball of nonnegative radius and mapping it into itself has a fixed point
in the ball. -/
theorem ContinuousOn.exists_fixedPoint_closedBall (c : E) {r : ℝ} (hr : 0 ≤ r) {f : E → E}
    (hf : ContinuousOn f (Metric.closedBall c r))
    (hmaps : MapsTo f (Metric.closedBall c r) (Metric.closedBall c r)) :
    ∃ x ∈ Metric.closedBall c r, f x = x :=
  (convex_closedBall c r).exists_fixedPoint_of_isCompact (isCompact_closedBall c r)
    (Metric.nonempty_closedBall.2 hr) hf hmaps

/-- **Brouwer's fixed-point theorem for the standard simplex**: a map continuous on the standard
simplex of `ι → ℝ` (with `ι` finite and nonempty) and mapping it into itself has a fixed point in
it. -/
theorem ContinuousOn.exists_fixedPoint_stdSimplex {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ContinuousOn f (stdSimplex ℝ ι))
    (hmaps : MapsTo f (stdSimplex ℝ ι) (stdSimplex ℝ ι)) : ∃ x ∈ stdSimplex ℝ ι, f x = x :=
  (convex_stdSimplex ℝ ι).exists_fixedPoint_of_isCompact (isCompact_stdSimplex ℝ ι)
    (by classical exact ⟨_, ite_eq_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩) hf hmaps

/-- **No-retraction theorem**: in a finite-dimensional real normed space, there is no map that
is continuous on a closed ball of positive radius, sends the ball into its boundary sphere and
fixes the sphere pointwise. -/
theorem Metric.not_exists_retraction_closedBall_sphere (c : E) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ ρ : E → E, ContinuousOn ρ (Metric.closedBall c r) ∧
      MapsTo ρ (Metric.closedBall c r) (Metric.sphere c r) ∧ EqOn ρ id (Metric.sphere c r) := by
  rintro ⟨ρ, hρ, hmaps, hfix⟩
  -- the reflection of the retraction through the centre has no fixed point
  have hsph : ∀ x ∈ Metric.closedBall c r, (2 : ℝ) • c - ρ x ∈ Metric.sphere c r := fun x hx => by
    have h := hmaps hx
    rw [Metric.mem_sphere, dist_eq_norm] at h ⊢
    rw [← h, ← norm_neg, two_smul]
    congr 1
    abel
  obtain ⟨x, hx, hgx⟩ := ContinuousOn.exists_fixedPoint_closedBall c hr.le (f := fun x => (2 : ℝ) •
      c - ρ x)
    (continuousOn_const.sub hρ) fun x hx => Metric.sphere_subset_closedBall (hsph x hx)
  have hxs : x ∈ Metric.sphere c r := hgx ▸ hsph x hx
  have hρx : ρ x = x := hfix hxs
  rw [hρx] at hgx
  have h2 : (2 : ℝ) • x = (2 : ℝ) • c := by rw [two_smul, ← sub_eq_iff_eq_add.1 hgx]
  rw [Metric.mem_sphere, smul_right_injective E two_ne_zero h2, dist_self] at hxs
  exact hr.ne hxs
