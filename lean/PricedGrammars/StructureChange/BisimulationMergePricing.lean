/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.StructureChange.Merge
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.Classical.NonnegMatrix.Lumping
import PricedGrammars.Pricing.UnnormalizedSharePricing
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.CoarseningPricing

/-!
# The pricing across a bisimulation merge, and the lumping equation it rests on

A bisimulation merge `μ : Merge G s H` relabels the rules of a fine grammar `G` onto the
rules of a coarse grammar `H`, and at every fine rule its production map is a bijection onto the
productions of the image rule. Price `H` at a positive charge `γ'` and a share vector `m'`, and
price `G` at their pullbacks (every fine production reads the charge and the share of its image).
Then the two pricings are one pricing read at two resolutions:

* the pullback of a nonnegative fixed point of `H` is a nonnegative fixed point of `G`, and every
  nonnegative fixed point of `G` is such a pullback (they are unique at a positive charge and a
  share vector);
* the production charge of a fine production at a fixed point and its pricing output are those of
  its image;
* the mean matrix of `H` is the column lumping of the mean matrix of `G` along the rule map, so
  the radius of `H` on a component is the largest radius of `G` on a component over it: every fine
  component over it has a radius at most the coarse one, and one of them attains it;
* the derivation set is preserved rule by rule and node for node.

The lumping is the predicate `Merge.IsLumpingOf`: a coarse matrix `M'` is the lumping of a
fine matrix `M` along an index map `ψ` when the row of `M'` at the image of every fine index is
that index's row of `M` with its columns summed over the fibres of `ψ` (an equitable partition,
read on rows). The module identifies this predicate with the matrix equation `M * P = P * M'` of
`PricedGrammars.Classical.NonnegMatrix.Lumping`, `P` the fiber-indicator matrix of `ψ`,
so that the facts proved there for the equation apply to the predicate.

## Main results

### The lumping equation

* `Merge.isLumpingOf_iff` — `IsLumpingOf ψ M M'` is `M * P = P * M'` with
  `P = (1 : Matrix W W ℝ).submatrix ψ id`. No hypothesis.

### The pricing across the merge

* `GrammarCoarsening.Coarsening.isNonnegFixedPoint_comp_vmap`,
  `GrammarCoarsening.Coarsening.pricingOutput_comp_vmap` — along bijective production maps the
  pulled-back fixed point is a fixed point, and the pricing output is carried.
* `GrammarCoarsening.Coarsening.isLumpingOf_meanMatrix_pullProdFun`,
  `GrammarCoarsening.Coarsening.isLumpingOf_meanMat` — the coarse assignment and mean matrices are
  the lumpings of the fine ones.
* `GrammarCoarsening.Coarsening.componentRadius_lumping` — for a nonnegative assignment and an
  onto rule map, the radius of a lumped matrix on a coarse component is the largest radius on a fine
  component over it.
* `Merge.eq_comp_vmap_of_isNonnegFixedPoint`, `Merge.prodChargeFun_pullProdFun_eq`,
  `Merge.pricingOutput_pullProdFun_eq`, `Merge.isLumpingOf_meanMat_of_isNonnegFixedPoint`,
  `Merge.componentRadius_meanMat_of_isNonnegFixedPoint`,
  `Merge.componentRadius_meanMat_eq_of_forall_mem_component` — for a bisimulation merge, a
  positive coarse charge and a coarse share vector: the fine fixed point is the pullback of the
  coarse one, and production charges at the fixed point, pricing output, lumping and component
  radii are carried (with
  `GrammarCoarsening.Coarsening.isNonnegFixedPoint_comp_vmap`, `Merge.forget_bijective`
  and `GrammarCoarsening.Coarsening.nodeCount_forget` for the fixed points and the preserved
  derivation set).

## Modeling decisions

* **Pricing coordinates only.** The fine pricing is the fine grammar's own pricing at the pulled
  charge and shares; nothing is copied from the coarse pricing, and no probability is edited. The
  correspondence of outputs is a theorem about the two pricings.
* **Lumping through the predicate** `Merge.IsLumpingOf`, never through a
  representative-dependent lumped matrix. It constrains only the rows of `M'` at images of fine
  indices, which is exactly what `M * P = P * M'` says; along an onto map that is every row. The
  radius identity on blocks is `Matrix.spectralRadius_blockOn_preimage_eq_of_lumping`, read
  through `Merge.isLumpingOf_iff`.
* **"The largest fine radius over a coarse component"** is stated as a bound and its attainment,
  over the fine components whose rules map into the coarse component.

## Scope

* Bijectivity of the production maps is used throughout the pricing statements; a merge whose
  production maps are merely onto is not covered.
* The fixed-point uniqueness used for "every fixed point of `G` is a pullback" needs the pulled
  charge positive and the pulled shares positive, which the coarse positivity gives.
* The radius identity reads the nonnegativity of the fine pricing output.
* The spectral facts of the equation (`Matrix.spectralRadius_eq_of_lumping`,
  `Matrix.spectrum_subset_of_lumping`) are reached through `Merge.isLumpingOf_iff` under
  their own hypotheses (the radius identity needs the fine matrix nonnegative and the index map
  onto); nothing is claimed about eigenvectors.

## Tags

bisimulation, merge, pricing, production charge, fixed point, lumping, equitable partition,
spectral radius

-/

@[expose] public section
section LumpingEquation

namespace PricedGrammars

namespace Merge

variable {V W : Type*} [Fintype V] [DecidableEq W]
variable {ψ : V → W}

/-- **The lumping predicate is the lumping equation**: a real matrix `M'` is the lumping of a real
matrix `M` along an index map `ψ` exactly when `M * P = P * M'`, with `P` the fiber-indicator matrix
of `ψ`. -/
theorem isLumpingOf_iff [Fintype W] {M : Matrix V V ℝ} {M' : Matrix W W ℝ} :
    IsLumpingOf ψ M M' ↔
      M * (1 : Matrix W W ℝ).submatrix ψ id = (1 : Matrix W W ℝ).submatrix ψ id * M' := by
  constructor
  · intro h
    ext R B
    rw [Matrix.mul_one_submatrix_apply, Matrix.one_submatrix_mul_apply, h R B, lumpColumns_apply]
  · intro h R B
    have := congrFun (congrFun h R) B
    rw [Matrix.mul_one_submatrix_apply, Matrix.one_submatrix_mul_apply] at this
    rw [lumpColumns_apply, this]

end Merge

end PricedGrammars

end LumpingEquation

section MergePricing

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace GrammarCoarsening

namespace Coarsening

variable {V V' : Type*} [Fintype V] [Fintype V']
variable {G : Skeleton V} {G' : Skeleton V'}

/-- **The pulled-back fixed point is a fixed point**: along bijective production maps, a nonnegative
fixed point of the coarse charged operator read at the image rules is a nonnegative fixed point of
the fine one at the pulled charge and shares. -/
theorem isNonnegFixedPoint_comp_vmap (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) {γ m : G.ProdFun} {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    G'.IsNonnegFixedPoint (c.pullProdFun γ) (c.pullProdFun m) (Γ ∘ c.vmap) := by
  have h := c.isNonnegFixedPoint_tiedState (fun R' => (hbij R').2) hΓ
  rw [c.tiedShareLift_eq_pullProdFun hbij] at h
  exact h

/-- **The pricing output is carried** along bijective production maps: at the pulled charge and
shares and the pulled-back state, a fine production receives the pricing output of its
image. -/
theorem pricingOutput_comp_vmap (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (γ m : G.ProdFun) (Γ : V → ℝ) (R' : V')
    (p' : G'.Production R') :
    G'.pricingOutput (c.pullProdFun γ) (c.pullProdFun m) (Γ ∘ c.vmap) R' p' =
      G.pricingOutput γ m Γ (c.vmap R') (c.emap R' p') := by
  rw [← c.tiedShareLift_eq_pullProdFun hbij m]
  exact c.pricingOutput_tiedState_of_injective (fun R'' => (hbij R'').1) γ m Γ R' p'

/-- **The coarse assignment matrix is the lumping of the fine one** along bijective production maps:
for every coarse assignment `P`, the row of the coarse assignment matrix of `P` at the image of a
fine rule is the row of the fine assignment matrix of the pullback of `P`, with its columns summed
over the fibres of the rule map. -/
theorem isLumpingOf_meanMatrix_pullProdFun [DecidableEq V] (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (P : G.ProdFun) :
    Merge.IsLumpingOf c.vmap (G'.meanMatrix (c.pullProdFun P)) (G.meanMatrix P) := by
  intro R' B
  rw [Merge.lumpColumns_apply, Skeleton.meanMatrix_apply]
  simp_rw [Skeleton.meanMatrix_apply, pullProdFun_apply]
  rw [Finset.sum_comm]
  have hfib : ∀ p' : G'.Production R',
      ∑ S' ∈ Finset.univ.filter (fun S' => c.vmap S' = B), (G'.mult R' p' S' : ℝ) =
        G.mult (c.vmap R') (c.emap R' p') B := by
    intro p'
    have h := c.sum_mult_comp_vmap R' p' (fun S => if S = B then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [Finset.sum_filter]
    exact h
  simp_rw [← Finset.mul_sum, hfib]
  exact ((hbij R').sum_comp
    (fun p => P (c.vmap R') p * (G.mult (c.vmap R') p B : ℝ))).symm

/-- **The coarse mean matrix is the lumping of the fine one** along bijective production maps: at
the pulled charge and shares and the pulled-back state, the row of the coarse mean
matrix at the image of a fine rule is the fine row with its columns summed over the fibres of the
rule map. -/
theorem isLumpingOf_meanMat [DecidableEq V] (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (γ m : G.ProdFun) (x : V → ℝ) :
    Merge.IsLumpingOf c.vmap
      (G'.meanMat (c.pullProdFun γ) (c.pullProdFun m) (x ∘ c.vmap)) (G.meanMat γ m x) := by
  have h : G'.pricingOutput (c.pullProdFun γ) (c.pullProdFun m) (x ∘ c.vmap) =
      c.pullProdFun (G.pricingOutput γ m x) :=
    funext fun R' => funext fun p' => c.pricingOutput_comp_vmap hbij γ m x R' p'
  unfold Skeleton.meanMat
  rw [h]
  exact c.isLumpingOf_meanMatrix_pullProdFun hbij _

/-- **The radius on a coarse component is the largest radius on a fine component over it**: for a
nonnegative assignment on the fine grammar whose mean matrix lumps to a coarse matrix along an
onto rule map, every fine component whose rules map into a coarse component has a radius at most the
radius of the lumped matrix on that component, and some fine component over it attains it. -/
theorem componentRadius_lumping [DecidableEq V] [DecidableEq V'] (c : Coarsening G' G)
    (hsurj : Function.Surjective c.vmap) {P : ∀ R' : V', G'.Production R' → ℝ}
    (hP : ∀ (R' : V') (p' : G'.Production R'), 0 ≤ P R' p') {M : Matrix V V ℝ}
    (h : Merge.IsLumpingOf c.vmap (G'.meanMatrix P) M) (A : V) :
    (∀ R' : V', c.vmap R' ∈ Condensation.component G A →
      Matrix.componentRadius (G'.meanMatrix P) (Condensation.component G' R') ≤
        Matrix.componentRadius M (Condensation.component G A)) ∧
    ∃ R' : V', c.vmap R' ∈ Condensation.component G A ∧
      Matrix.componentRadius (G'.meanMatrix P) (Condensation.component G' R') =
        Matrix.componentRadius M (Condensation.component G A) := by
  set N := G'.meanMatrix P with hNdef
  have hN : ∀ i j, 0 ≤ N i j := G'.meanMatrix_nonneg hP
  obtain ⟨R₀, hR₀⟩ := hsurj A
  have : Nonempty V' := ⟨R₀⟩
  set T : Set V' := c.vmap ⁻¹' (↑(Condensation.component G A) : Set V) with hTdef
  have hT : spectralRadius ℂ ((N.blockOn T).map Complex.ofReal) =
      spectralRadius ℂ ((M.blockOn (↑(Condensation.component G A) : Set V)).map Complex.ofReal) :=
    Matrix.spectralRadius_blockOn_preimage_eq_of_lumping hsurj hN
      (Merge.isLumpingOf_iff.1 h) _
  have hsub : ∀ R' : V', c.vmap R' ∈ Condensation.component G A →
      (↑(Condensation.component G' R') : Set V') ⊆ T := by
    intro R' hR' S hS
    have hS' := c.vmap_mem_component (Finset.mem_coe.mp hS)
    rw [Condensation.component_eq_of_mem G hR'] at hS'
    exact hS'
  have hle : ∀ R' : V', c.vmap R' ∈ Condensation.component G A →
      spectralRadius ℂ ((N.blockOn (↑(Condensation.component G' R') : Set V')).map Complex.ofReal) ≤
        spectralRadius ℂ ((N.blockOn T).map Complex.ofReal) := fun R' hR' =>
    Matrix.spectralRadius_blockOn_le_of_subset hN (hsub R' hR')
  have hMtop := Matrix.spectralRadius_map_ofReal_ne_top
    (M.blockOn (↑(Condensation.component G A) : Set V))
  refine ⟨fun R' hR' => ENNReal.toReal_mono hMtop ((hle R' hR').trans hT.le), ?_⟩
  have hA : c.vmap R₀ ∈ Condensation.component G A := by
    rw [hR₀]
    exact (Condensation.mem_component_iff G A A).mpr (Or.inl rfl)
  by_cases hz : spectralRadius ℂ ((N.blockOn T).map Complex.ofReal) = 0
  · refine ⟨R₀, hA, ?_⟩
    have h0 : spectralRadius ℂ
        ((N.blockOn (↑(Condensation.component G' R₀) : Set V')).map Complex.ofReal) = 0 :=
      le_antisymm ((hle R₀ hA).trans hz.le) zero_le
    exact congrArg ENNReal.toReal (h0.trans (hz.symm.trans hT))
  · obtain ⟨x, hx⟩ := Matrix.exists_condensationClass_spectralRadius_eq
      (Matrix.blockOn_nonneg hN T) (pos_iff_ne_zero.mpr hz)
    rw [Matrix.blockOn_blockOn] at hx
    have hcc : Matrix.condensationClass (N.blockOn T) x ⊆
        (↑(Condensation.component G' x) : Set V') :=
      PoweredDivergence.sccClass_subset_component hP (Matrix.blockOn_nonneg hN T)
        (Matrix.blockOn_le hN T) x
    obtain ⟨y, hyT, hycc⟩ : (T ∩ Matrix.condensationClass (N.blockOn T) x).Nonempty
        := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Matrix.blockOn_empty, Matrix.spectralRadius_zero_map_ofReal] at hx
      exact hz hx.symm
    have hyx : Condensation.component G' y = Condensation.component G' x :=
      Condensation.component_eq_of_mem G' (Finset.mem_coe.mp (hcc hycc))
    have hsub' : T ∩ Matrix.condensationClass (N.blockOn T) x ⊆
        (↑(Condensation.component G' y) : Set V') := by
      intro z hz'
      rw [hyx]
      exact hcc hz'.2
    have hge : spectralRadius ℂ ((N.blockOn T).map Complex.ofReal) ≤
        spectralRadius ℂ
          ((N.blockOn (↑(Condensation.component G' y) : Set V')).map Complex.ofReal) :=
      hx.symm.le.trans (Matrix.spectralRadius_blockOn_le_of_subset hN hsub')
    refine ⟨y, hyT, ?_⟩
    exact congrArg ENNReal.toReal ((le_antisymm (hle y hyT) hge).trans hT)

end Coarsening

end GrammarCoarsening

namespace Merge

open GrammarCoarsening

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

omit [DecidableEq V] [DecidableEq U] in
/-- **Across a bisimulation merge every fine fixed point is the pullback of every coarse one**:
price the coarse grammar at a positive charge `γ'` and a share vector `m'`, and the fine grammar at
their pullbacks; then a nonnegative fine fixed point `Γ` and a nonnegative coarse fixed point `Γ'`
satisfy `Γ = Γ' ∘ vmap`. -/
theorem eq_comp_vmap_of_isNonnegFixedPoint (μ : Merge G s H) (hbis : μ.IsBisimulation)
    {γ' m' : H.ProdFun} (hγ' : H.IsPositiveCharge γ') (hm' : H.IsShareVector m')
    {Γ : V → ℝ} {Γ' : U → ℝ}
    (hΓ : G.IsNonnegFixedPoint (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
    (hΓ' : H.IsNonnegFixedPoint γ' m' Γ') : Γ = Γ' ∘ μ.vmap := by
  classical
  exact ChargedSolveDynamics.isNonnegFixedPoint_unique (fun _ _ => hγ' _ _)
      (fun _ _ => hm'.1 _ _) hΓ (μ.isNonnegFixedPoint_comp_vmap hbis hΓ')

omit [DecidableEq V] [DecidableEq U] in
/-- **Across a bisimulation merge the production charges at fixed points are carried**: at a
nonnegative fine fixed point `Γ` and a nonnegative coarse fixed point `Γ'` (coarse grammar priced at
a positive charge and a share vector, fine grammar at their pullbacks), the fine production charge
of a production at `Γ` is the coarse one of its image at `Γ'`. -/
theorem prodChargeFun_pullProdFun_eq (μ : Merge G s H) (hbis : μ.IsBisimulation)
    {γ' m' : H.ProdFun} (hγ' : H.IsPositiveCharge γ') (hm' : H.IsShareVector m')
    {Γ : V → ℝ} {Γ' : U → ℝ}
    (hΓ : G.IsNonnegFixedPoint (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
    (hΓ' : H.IsNonnegFixedPoint γ' m' Γ') (R : V) (p : G.Production R) :
    G.prodChargeFun (μ.pullProdFun γ') Γ R p =
      H.prodChargeFun γ' Γ' (μ.vmap R) (μ.emap R p) := by
  classical
  obtain rfl := μ.eq_comp_vmap_of_isNonnegFixedPoint hbis hγ' hm' hΓ hΓ'
  exact μ.prodChargeFun_tiedState γ' Γ' R p

omit [DecidableEq V] [DecidableEq U] in
/-- **Across a bisimulation merge the pricing output is carried**: at a nonnegative fine fixed point
`Γ` and a nonnegative coarse fixed point `Γ'` (coarse grammar priced at a positive charge and a
share vector, fine grammar at their pullbacks), the fine pricing output at a production is the
coarse one at its image. -/
theorem pricingOutput_pullProdFun_eq (μ : Merge G s H) (hbis : μ.IsBisimulation)
    {γ' m' : H.ProdFun} (hγ' : H.IsPositiveCharge γ') (hm' : H.IsShareVector m')
    {Γ : V → ℝ} {Γ' : U → ℝ}
    (hΓ : G.IsNonnegFixedPoint (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
    (hΓ' : H.IsNonnegFixedPoint γ' m' Γ') (R : V) (p : G.Production R) :
    G.pricingOutput (μ.pullProdFun γ') (μ.pullProdFun m') Γ R p =
      H.pricingOutput γ' m' Γ' (μ.vmap R) (μ.emap R p) := by
  classical
  obtain rfl := μ.eq_comp_vmap_of_isNonnegFixedPoint hbis hγ' hm' hΓ hΓ'
  exact μ.pricingOutput_comp_vmap hbis γ' m' Γ' R p

omit [DecidableEq V] in
/-- **Across a bisimulation merge the coarse mean matrix is the lumping of the fine one** (at a
nonnegative fine fixed point `Γ` and a nonnegative coarse fixed point `Γ'`, the coarse grammar
priced at a positive charge and a share vector, the fine grammar at their pullbacks). -/
theorem isLumpingOf_meanMat_of_isNonnegFixedPoint (μ : Merge G s H)
    (hbis : μ.IsBisimulation) {γ' m' : H.ProdFun} (hγ' : H.IsPositiveCharge γ')
    (hm' : H.IsShareVector m') {Γ : V → ℝ} {Γ' : U → ℝ}
    (hΓ : G.IsNonnegFixedPoint (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
    (hΓ' : H.IsNonnegFixedPoint γ' m' Γ') :
    Merge.IsLumpingOf μ.vmap (G.meanMat (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
      (H.meanMat γ' m' Γ') := by
  classical
  obtain rfl := μ.eq_comp_vmap_of_isNonnegFixedPoint hbis hγ' hm' hΓ hΓ'
  exact μ.isLumpingOf_meanMat hbis γ' m' Γ'

/-- **Across a bisimulation merge the radius on a coarse component is the largest radius on a fine
component over it**: at a nonnegative fine fixed point `Γ` and a nonnegative coarse fixed point `Γ'`
(coarse grammar priced at a positive charge and a share vector, fine grammar at their pullbacks),
every fine component over the coarse component `A` has radius at most that of `A`, and some attains
it. -/
theorem componentRadius_meanMat_of_isNonnegFixedPoint (μ : Merge G s H)
    (hbis : μ.IsBisimulation) {γ' m' : H.ProdFun}
    (hγ' : H.IsPositiveCharge γ') (hm' : H.IsShareVector m') {Γ : V → ℝ} {Γ' : U → ℝ}
    (hΓ : G.IsNonnegFixedPoint (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
    (hΓ' : H.IsNonnegFixedPoint γ' m' Γ') (A : U) :
    (∀ R, μ.vmap R ∈ Condensation.component H A →
      Matrix.componentRadius (G.meanMat (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
          (Condensation.component G R) ≤
        Matrix.componentRadius (H.meanMat γ' m' Γ') (Condensation.component H A)) ∧
    ∃ R, μ.vmap R ∈ Condensation.component H A ∧
      Matrix.componentRadius (G.meanMat (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
          (Condensation.component G R) =
        Matrix.componentRadius (H.meanMat γ' m' Γ') (Condensation.component H A) := by
  obtain rfl := μ.eq_comp_vmap_of_isNonnegFixedPoint hbis hγ' hm' hΓ hΓ'
  have hP : ∀ (R : V) (p : G.Production R),
      0 ≤ G.pricingOutput (μ.pullProdFun γ') (μ.pullProdFun m') (Γ' ∘ μ.vmap) R p :=
    fun R p => (UnnormalizedSharePricing.pricingOutput_pos (fun R p => hγ' _ _)
      (fun R p => hm'.1 _ _) hΓ R p).le
  exact μ.componentRadius_lumping μ.vmap_surjective hP (μ.isLumpingOf_meanMat hbis γ' m' Γ') A

/-- **Across a bisimulation merge that fuses no components the component radii agree**: when two
rules whose images share a component share a component, the radius of the fine mean matrix on the
component of every rule is that of the coarse one on the component of its image. Here `γ'` is a
positive charge, `m'` a share vector, `Γ'` a nonnegative fixed point of the charged operator at `γ'`
and `m'`, and `Γ` one at the pullbacks of `γ'` and `m'` to `G`. -/
theorem componentRadius_meanMat_eq_of_forall_mem_component (μ : Merge G s H)
    (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) →
      S ∈ Condensation.component G R)
    {γ' m' : H.ProdFun} (hγ' : H.IsPositiveCharge γ') (hm' : H.IsShareVector m')
    {Γ : V → ℝ} {Γ' : U → ℝ}
    (hΓ : G.IsNonnegFixedPoint (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
    (hΓ' : H.IsNonnegFixedPoint γ' m' Γ') (R : V) :
    Matrix.componentRadius (G.meanMat (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
        (Condensation.component G R) =
      Matrix.componentRadius (H.meanMat γ' m' Γ') (Condensation.component H (μ.vmap R)) := by
  obtain ⟨-, S, hS, h⟩ :=
    μ.componentRadius_meanMat_of_isNonnegFixedPoint hbis hγ' hm' hΓ hΓ' (μ.vmap R)
  rw [← Condensation.component_eq_of_mem G (hcomp R S hS), h]

end Merge

end PricedGrammars

end MergePricing
