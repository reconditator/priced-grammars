/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Classical.NonnegMatrix.Perron

/-!
# Algebraic simplicity of the Perron root, and the rank-one spectral projection

`PricedGrammars.Classical.NonnegMatrix.Perron` proves **geometric** simplicity: the real
Perron eigenspace of an irreducible nonnegative matrix is a line. This file proves the other
half — **algebraic** simplicity, that the Perron root is a *simple root of the characteristic
polynomial* — and then identifies the spectral projection at that root as the outer product
`z ℓᵀ`. Standing assumptions for the matrix results: `Matrix.IsIrreducible A` on a nonempty
finite index type, and a strictly positive real eigenvector `z` at the root `r`.

## Main results

* `Matrix.maxGenEigenspace_eq_eigenspace` — semisimplicity at the root of a strictly positive
  eigenvector of an irreducible matrix: the maximal generalized eigenspace is the eigenspace.
* `Matrix.eigenspace_eq_span`, `Matrix.finrank_eigenspace_eq_one`,
  `Matrix.finrank_maxGenEigenspace_eq_one` — both spaces are the line through `z`.
* `Matrix.rootMultiplicity_charpoly_eq_one`, `Matrix.count_roots_charpoly_eq_one` —
  **algebraic simplicity**: `r` is a root of multiplicity one of the real characteristic
  polynomial.
* `Matrix.exists_perron_algebraically_simple` — for `Matrix.IsIrreducible A`: existence of the
  positive eigenpair, the identification of the root with `ρ(A)`, and simplicity.
* `Module.End.exists_spectralProj` — the spectral projection at an arbitrary scalar, over an
  arbitrary field and a finite-dimensional space; `Matrix.exists_matrix_spectralProj` is its
  matrix form.
* `Matrix.rank_eq_one_of_perron` — any matrix whose range is the maximal generalized
  eigenspace at the Perron root has rank one.
* `Matrix.eq_vecMulVec_of_perron` — **the Perron projection is `z ℓᵀ`**: an idempotent `E`
  commuting with `A`, with range the maximal generalized eigenspace at `r`, equals
  `Matrix.vecMulVec z l` for strictly positive right and left eigenvectors normalised by
  `Σ l i * z i = 1`.
* `Matrix.exists_perron_spectralProj` — the projection, its rank and its outer-product form at
  once, under the same normalised pair.

## Modeling decisions

* Linear algebra is done on `Matrix.toLin' A`, the endomorphism of `n → ℝ`; the eigenspaces are
  Mathlib's `Module.End.eigenspace` and `Module.End.maxGenEigenspace` over `ℝ`.
* Algebraic multiplicity is `Polynomial.rootMultiplicity r A.charpoly` for the real
  characteristic polynomial, linked to the maximal generalized eigenspace by
  `LinearMap.finrank_maxGenEigenspace_eq`.
* The spectral projection is characterised by its properties (idempotent, commuting with the
  map, prescribed range and kernel) rather than by a contour integral; its kernel is the range of
  `(φ − μ)^(finrank)`, the stable image.
* The generic splitting results (`LinearMap.exists_proj_of_isCompl`,
  `Module.End.exists_spectralProj`) carry no positivity or irreducibility hypothesis.

## Scope

* Simplicity is proved only at the root of a strictly positive eigenvector of an irreducible
  matrix; other eigenvalues, including the remaining peripheral ones, are not treated here.
* `Matrix.eq_vecMulVec_of_perron` assumes the normalised left/right pair and the projection
  properties as hypotheses; existence of such a pair is
  `Matrix.exists_perron_pair` in `PricedGrammars.Classical.NonnegMatrix.Perron`.
* No statement about convergence of `A ^ k` toward the projection is made here.
* Reducible matrices are not covered.

## Implementation notes

* Semisimplicity: no rank-two chain exists (`Matrix.not_mulVec_sub_smul_eq`), by pairing
  `A·u − r·u = z` with a strictly positive left Perron vector; a longer chain would contain one,
  by geometric simplicity. No Jordan form, triangularization or algebraic closure is used.
* The projection comes from the Fitting decomposition
  `LinearMap.eventually_isCompl_ker_pow_range_pow`, turned into an idempotent by
  `LinearMap.exists_proj_of_isCompl`.

## References

R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP 2013, §8.4.

## Tags

Perron-Frobenius, simple eigenvalue, spectral projection, characteristic polynomial

-/

@[expose] public section

open scoped BigOperators Matrix ENNReal

open Matrix

/-! ## The projection attached to an invariant splitting -/

namespace LinearMap

/-- **The projection attached to an invariant splitting.** An invariant
decomposition `p ⊕ q` of a module over any ring yields an idempotent commuting
with the endomorphism, with range `p` and kernel `q`. -/
theorem exists_proj_of_isCompl {R : Type*} [Ring R] {W : Type*} [AddCommGroup W]
    [Module R W] (φ : W →ₗ[R] W) {p q : Submodule R W} (h : IsCompl p q)
    (hp : ∀ x ∈ p, φ x ∈ p) (hq : ∀ x ∈ q, φ x ∈ q) :
    ∃ E : W →ₗ[R] W, E * E = E ∧ φ * E = E * φ ∧ range E = p ∧ ker E = q := by
  refine ⟨p.subtype ∘ₗ p.projectionOnto q h, by ext x; simp, ?_, ?_, ?_⟩
  · ext x
    obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ∈ p, ∃ b ∈ q, a + b = x :=
      Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top)
    simp [Submodule.projectionOnto_apply_left h ⟨a, ha⟩,
      Submodule.projectionOnto_apply_right h ⟨b, hb⟩,
      Submodule.projectionOnto_apply_left h ⟨φ a, hp a ha⟩,
      Submodule.projectionOnto_apply_right h ⟨φ b, hq b hb⟩]
  · rw [LinearMap.range_comp, Submodule.range_projectionOnto h, Submodule.map_top,
      Submodule.range_subtype]
  · rw [LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype p),
      Submodule.ker_projectionOnto h]

end LinearMap

namespace Module.End

/-- **The spectral projection onto a maximal generalized eigenspace.** Over an
arbitrary field and a finite-dimensional space — no algebraic closure, no
diagonalizability — the Fitting decomposition at `φ − μ` supplies an idempotent
commuting with `φ`, with range the maximal generalized eigenspace at `μ` and
kernel the stable image of `φ − μ`. -/
theorem exists_spectralProj {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (φ : Module.End K W) (μ : K) :
    ∃ E : Module.End K W, E * E = E ∧ φ * E = E * φ ∧
      LinearMap.range E = φ.maxGenEigenspace μ ∧
      LinearMap.ker E = LinearMap.range ((φ - μ • 1) ^ Module.finrank K W) := by
  set g : Module.End K W := φ - μ • 1 with hg
  have hcomm : Commute φ g := by simp [hg, Commute, SemiconjBy, sub_mul, mul_sub]
  obtain ⟨N, hN, hNfin⟩ :=
    ((LinearMap.eventually_isCompl_ker_pow_range_pow g).and
      (Filter.eventually_ge_atTop (Module.finrank K W))).exists
  have key : ∀ x, (g ^ N) (φ x) = φ ((g ^ N) x) := fun x => by
    rw [← Module.End.mul_apply, ← (hcomm.pow_right N).eq, Module.End.mul_apply]
  have hker : (g ^ N).ker = φ.maxGenEigenspace μ := by
    rw [← Module.End.genEigenspace_nat]
    refine le_antisymm ((φ.genEigenspace μ).monotone le_top) ?_
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
    exact (φ.genEigenspace μ).monotone (by exact_mod_cast hNfin)
  have hrange : (g ^ N).range = (g ^ Module.finrank K W).range := by
    have hle : (g ^ N).range ≤ (g ^ Module.finrank K W).range := by
      obtain ⟨d, rfl⟩ : ∃ d, N = Module.finrank K W + d := ⟨N - Module.finrank K W, by omega⟩
      rintro _ ⟨x, rfl⟩
      exact ⟨(g ^ d) x, by rw [← Module.End.mul_apply, ← pow_add, add_comm]⟩
    have hfin :
        Module.finrank K (g ^ N).range = Module.finrank K (g ^ Module.finrank K W).range := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (g ^ N)
      have h2 := LinearMap.finrank_range_add_finrank_ker (g ^ Module.finrank K W)
      have h3 : (g ^ Module.finrank K W).ker = (g ^ N).ker := by
        rw [hker, ← Module.End.genEigenspace_nat]
        exact (Module.End.maxGenEigenspace_eq_genEigenspace_finrank φ μ).symm
      rw [h3] at h2
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  obtain ⟨E, h1, h2, h3, h4⟩ := LinearMap.exists_proj_of_isCompl φ hN
    (fun x hx => by simpa [key x] using congrArg φ (LinearMap.mem_ker.1 hx))
    (fun x hx => by obtain ⟨y, rfl⟩ := hx; exact ⟨φ y, key y⟩)
  exact ⟨E, h1, h2, hker ▸ h3, hrange ▸ h4⟩

end Module.End

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Algebraic simplicity -/

omit [DecidableEq n] in
/-- **No rank-two generalized eigenvector at the Perron root.** A strictly positive left eigenvector
annihilates `A·u − r·u` while pairing positively with `z`, so the two can never be equal. Here `A`
is irreducible and `z` is a strictly positive eigenvector of `A` at `r`. -/
theorem not_mulVec_sub_smul_eq [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) (u : n → ℝ) :
    A *ᵥ u - r • u ≠ z := by
  classical
  intro h
  obtain ⟨l, hl, hleig⟩ := exists_left_pos_eigenvector hirr hz heig
  have hleig' : l ᵥ* A = r • l := by
    funext j
    rw [hleig j, Pi.smul_apply, smul_eq_mul]
  have hzero : l ⬝ᵥ (A *ᵥ u - r • u) = 0 := by
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, hleig']
    simp [smul_dotProduct, dotProduct_smul]
  rw [h] at hzero
  exact absurd hzero (ne_of_gt (Finset.sum_pos
    (fun i _ => mul_pos (hl i) (hz i)) Finset.univ_nonempty))

/-- **Semisimplicity at the Perron root.** The maximal generalized eigenspace coincides with the
eigenspace: there is no Jordan block. Here `A` is irreducible and `z` is a strictly positive
eigenvector of `A` at `r`. -/
theorem maxGenEigenspace_eq_eigenspace [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) :
    Module.End.maxGenEigenspace (Matrix.toLin' A) r
      = Module.End.eigenspace (Matrix.toLin' A) r := by
  classical
  set g : Module.End ℝ (n → ℝ) := Matrix.toLin' A - r • 1 with hg
  have hgapp : ∀ x : n → ℝ, g x = A *ᵥ x - r • x := by intro x; simp [hg]
  refine le_antisymm (fun x hx => ?_) Module.End.eigenspace_le_maxGenEigenspace
  rw [Module.End.mem_maxGenEigenspace] at hx
  rw [Module.End.mem_eigenspace_iff]
  by_contra hgx0
  have hgx : g x ≠ 0 := by
    rw [hgapp x]
    intro hc
    exact hgx0 (by
      have := sub_eq_zero.mp hc
      simpa [Matrix.toLin'_apply] using this)
  rw [← hg] at hx
  set N : ℕ := Nat.find hx with hN
  have hNz : (g ^ N) x = 0 := Nat.find_spec hx
  have hNmin : ∀ m, m < N → (g ^ m) x ≠ 0 := fun m hm => Nat.find_min hx hm
  have hx0 : x ≠ 0 := by
    intro hc
    exact hgx (by rw [hc, map_zero])
  have hN2 : 2 ≤ N := by
    by_contra hc
    interval_cases N
    · exact hx0 (by simpa using hNz)
    · exact hgx (by simpa using hNz)
  obtain ⟨m, hm⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  set w : n → ℝ := (g ^ m) x with hw
  have hgw2 : g (g w) = 0 := by
    have : (g ^ (m + 2)) x = 0 := by rw [← hm]; exact hNz
    simpa [hw, pow_succ', Module.End.mul_apply] using this
  have hgwne : g w ≠ 0 := by
    have : (g ^ (m + 1)) x ≠ 0 := hNmin (m + 1) (by omega)
    simpa [hw, pow_succ', Module.End.mul_apply] using this
  have heigw : ∀ i, (A *ᵥ (g w)) i = r * (g w) i := by
    intro i
    have hz2 := hgw2
    rw [hgapp (g w)] at hz2
    have h2 := congrFun hz2 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    linarith
  obtain ⟨t, ht⟩ := IsIrreducible.eq_smul hirr hz heig heigw
  have htne : t ≠ 0 := by
    intro hc
    exact hgwne (funext fun i => by rw [ht i, hc, zero_mul]; rfl)
  refine not_mulVec_sub_smul_eq hirr hz heig (t⁻¹ • w) ?_
  rw [← hgapp (t⁻¹ • w), map_smul]
  funext i
  rw [Pi.smul_apply, smul_eq_mul, ht i, ← mul_assoc, inv_mul_cancel₀ htne, one_mul]

/-- The Perron eigenspace, as a line. Here `A` is irreducible and `z` is a strictly positive
eigenvector of `A` at `r`. -/
theorem eigenspace_eq_span [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) :
    Module.End.eigenspace (Matrix.toLin' A) r = Submodule.span ℝ {z} := by
  apply le_antisymm
  · intro w hw
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw
    have hweig : ∀ i, (A *ᵥ w) i = r * w i := fun i => by
      rw [hw, Pi.smul_apply, smul_eq_mul]
    obtain ⟨t, ht⟩ := IsIrreducible.eq_smul hirr hz heig hweig
    exact Submodule.mem_span_singleton.mpr ⟨t, funext fun i => (ht i).symm⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact funext fun i => (heig i).trans rfl

/-- The Perron eigenspace has dimension one. Here `A` is irreducible and `z` is a strictly positive
eigenvector of `A` at `r`. -/
theorem finrank_eigenspace_eq_one [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) r) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hzne : z ≠ 0 := fun hc => (hz i₀).ne' (by rw [hc]; rfl)
  rw [eigenspace_eq_span hirr hz heig]
  exact finrank_span_singleton hzne

/-- The maximal generalized eigenspace at the Perron root has dimension one. Here `A` is irreducible
and `z` is a strictly positive eigenvector of `A` at `r`. -/
theorem finrank_maxGenEigenspace_eq_one [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) :
    Module.finrank ℝ (Module.End.maxGenEigenspace (Matrix.toLin' A) r) = 1 := by
  rw [maxGenEigenspace_eq_eigenspace hirr hz heig]
  exact finrank_eigenspace_eq_one hirr hz heig

/-- **Algebraic simplicity of the Perron root**: it is a simple root of the characteristic
polynomial. Here `A` is irreducible and `z` is a strictly positive eigenvector of `A` at `r`. -/
theorem rootMultiplicity_charpoly_eq_one [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) :
    Polynomial.rootMultiplicity r A.charpoly = 1 := by
  rw [← Matrix.charpoly_toLin' A, ← LinearMap.finrank_maxGenEigenspace_eq]
  exact finrank_maxGenEigenspace_eq_one hirr hz heig

/-- The eigenvalue of a strictly positive eigenvector of an irreducible matrix occurs once in the
root multiset of the characteristic polynomial. -/
theorem count_roots_charpoly_eq_one [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) :
    Multiset.count r A.charpoly.roots = 1 := by
  classical
  rw [Polynomial.count_roots]
  exact rootMultiplicity_charpoly_eq_one hirr hz heig

/-- **The Perron–Frobenius theorem, assembled.** An irreducible matrix with
nonnegative entries has a strictly positive eigenvector at a strictly positive
eigenvalue; that eigenvalue is the spectral radius; and it is a simple root of
the characteristic polynomial. -/
theorem exists_perron_algebraically_simple [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) :
    ∃ (z : n → ℝ) (r : ℝ), (∀ i, 0 < z i) ∧ 0 < r ∧ (∀ i, (A *ᵥ z) i = r * z i) ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r ∧
      Polynomial.rootMultiplicity r A.charpoly = 1 := by
  obtain ⟨z, r, hz, hr, heig, hspec⟩ := exists_perron hirr
  exact ⟨z, r, hz, hr, heig, hspec, rootMultiplicity_charpoly_eq_one hirr hz heig⟩

/-! ## The spectral projection at the Perron root -/

/-- **The spectral projection, as a matrix.** -/
theorem exists_matrix_spectralProj (A : Matrix n n ℝ) (r : ℝ) :
    ∃ E : Matrix n n ℝ, E * E = E ∧ A * E = E * A ∧
      LinearMap.range (Matrix.toLin' E) = Module.End.maxGenEigenspace (Matrix.toLin' A) r ∧
      LinearMap.ker (Matrix.toLin' E)
        = LinearMap.range ((Matrix.toLin' A - r • 1) ^ Module.finrank ℝ (n → ℝ)) := by
  obtain ⟨F, h1, h2, h3, h4⟩ := Module.End.exists_spectralProj (Matrix.toLin' A) r
  refine ⟨LinearMap.toMatrix' F, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_mul, h1]
  · have hA : LinearMap.toMatrix' (Matrix.toLin' A) = A := LinearMap.toMatrix'_toLin' A
    rw [← hA, ← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul, h2]
  · rw [Matrix.toLin'_toMatrix']; exact h3
  · rw [Matrix.toLin'_toMatrix']; exact h4

/-- **The Perron spectral projection has rank one.** Here `A` is irreducible, `z` is a strictly
positive eigenvector of `A` at `r`, and `E` is any matrix whose range is the generalized eigenspace
at `r`. -/
theorem rank_eq_one_of_perron [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) {E : Matrix n n ℝ}
    (hrange : LinearMap.range (Matrix.toLin' E)
      = Module.End.maxGenEigenspace (Matrix.toLin' A) r) :
    E.rank = 1 := by
  have hE : E.rank = Module.finrank ℝ (LinearMap.range (Matrix.toLin' E)) := by
    rw [Matrix.rank]; rfl
  rw [hE, hrange]
  exact finrank_maxGenEigenspace_eq_one hirr hz heig

/-- **The Perron spectral projection is the outer product `z ℓᵀ`.** Pairing with `ℓ` shows that
`ℓᵀE` is a left eigenvector at `r`, hence equals `ℓ` after the normalisation `ℓ·z = 1`; and then `E
x = (ℓ·x)·z` for every `x`. Here `A` is irreducible, and `z` and `ℓ` are strictly positive right and
left eigenvectors of `A` at `r`. -/
theorem eq_vecMulVec_of_perron [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z l : n → ℝ} {r : ℝ}
    (hz : ∀ i, 0 < z i) (hl : ∀ i, 0 < l i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) (hleig : ∀ j, (l ᵥ* A) j = r * l j)
    (hnorm : ∑ i, l i * z i = 1) {E : Matrix n n ℝ}
    (hEE : E * E = E) (hAE : A * E = E * A)
    (hrange : LinearMap.range (Matrix.toLin' E)
      = Module.End.maxGenEigenspace (Matrix.toLin' A) r) :
    E = Matrix.vecMulVec z l := by
  classical
  have hspan : LinearMap.range (Matrix.toLin' E) = Submodule.span ℝ {z} := by
    rw [hrange, maxGenEigenspace_eq_eigenspace hirr hz heig, eigenspace_eq_span hirr hz heig]
  have hzmem : z ∈ LinearMap.range (Matrix.toLin' E) := by
    rw [hspan]; exact Submodule.mem_span_singleton_self z
  have hEz : E *ᵥ z = z := by
    obtain ⟨y, hy⟩ := hzmem
    rw [Matrix.toLin'_apply] at hy
    rw [← hy, Matrix.mulVec_mulVec, hEE]
  have hlz : l ⬝ᵥ z = 1 := by rw [dotProduct]; exact hnorm
  have hlE : l ᵥ* E = l := by
    have hstep : (l ᵥ* E) ᵥ* A = r • (l ᵥ* E) := by
      rw [Matrix.vecMul_vecMul, ← hAE, ← Matrix.vecMul_vecMul,
        show l ᵥ* A = r • l from funext fun j => by
          rw [hleig j, Pi.smul_apply, smul_eq_mul],
        Matrix.smul_vecMul]
    have hleig' : ∀ i, (Aᵀ *ᵥ l) i = r * l i := by
      intro i
      rw [Matrix.mulVec_transpose]
      exact hleig i
    have hstep' : ∀ i, (Aᵀ *ᵥ (l ᵥ* E)) i = r * (l ᵥ* E) i := by
      intro i
      rw [Matrix.mulVec_transpose, hstep, Pi.smul_apply, smul_eq_mul]
    obtain ⟨t, ht⟩ := IsIrreducible.eq_smul hirr.transpose hl hleig' hstep'
    have hdot : (l ᵥ* E) ⬝ᵥ z = l ⬝ᵥ z := by rw [← Matrix.dotProduct_mulVec, hEz]
    have hleft : (l ᵥ* E) ⬝ᵥ z = t * (l ⬝ᵥ z) := by
      rw [dotProduct, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [ht i]; ring
    rw [hleft, hlz, mul_one] at hdot
    funext i
    rw [ht i, hdot, one_mul]
  have hmul : ∀ x : n → ℝ, E *ᵥ x = (l ⬝ᵥ x) • z := by
    intro x
    obtain ⟨c, hc⟩ : ∃ c : ℝ, E *ᵥ x = c • z := by
      have hmem : (Matrix.toLin' E) x ∈ Submodule.span ℝ {z} := by
        rw [← hspan]; exact ⟨x, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨c, by rw [← Matrix.toLin'_apply]; exact hc.symm⟩
    have hd : l ⬝ᵥ (E *ᵥ x) = l ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, hlE]
    rw [hc, dotProduct_smul, smul_eq_mul, hlz, mul_one] at hd
    rw [hc, hd]
  ext i j
  have h := congrFun (hmul (Pi.single j 1)) i
  rw [Matrix.vecMulVec_apply]
  simpa [Matrix.mulVec_single, Matrix.col, Pi.smul_apply, mul_comm] using h

/-- **The Perron spectral projection, packaged.** Here `A` is irreducible, `z` and `l` are strictly
positive right and left eigenvectors of `A` at `r`, and `l · z = 1`. -/
theorem exists_perron_spectralProj [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z l : n → ℝ} {r : ℝ}
    (hz : ∀ i, 0 < z i) (hl : ∀ i, 0 < l i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) (hleig : ∀ j, (l ᵥ* A) j = r * l j)
    (hnorm : ∑ i, l i * z i = 1) :
    ∃ E : Matrix n n ℝ, E * E = E ∧ A * E = E * A ∧
      LinearMap.range (Matrix.toLin' E) = Module.End.maxGenEigenspace (Matrix.toLin' A) r ∧
      LinearMap.ker (Matrix.toLin' E)
        = LinearMap.range ((Matrix.toLin' A - r • 1) ^ Module.finrank ℝ (n → ℝ)) ∧
      E.rank = 1 ∧ E = Matrix.vecMulVec z l := by
  obtain ⟨E, h1, h2, h3, h4⟩ := exists_matrix_spectralProj A r
  exact ⟨E, h1, h2, h3, h4, rank_eq_one_of_perron hirr hz heig h3,
    eq_vecMulVec_of_perron hirr hz hl heig hleig hnorm h1 h2 h3⟩

end Matrix
