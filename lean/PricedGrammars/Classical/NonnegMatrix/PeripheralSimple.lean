/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PricedGrammars.Classical.NonnegMatrix.Cyclic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Eigenspace.Zero
import PricedGrammars.Classical.NonnegMatrix.Peripheral

/-!
# Algebraic simplicity of every peripheral eigenvalue

`PricedGrammars.Classical.NonnegMatrix.Peripheral` identifies the peripheral spectrum of an
irreducible matrix of period `h` as `ρ` times the `h`-th roots of unity, and
shows each of those points has a one-dimensional eigenspace. This file upgrades
that to **algebraic** simplicity: each is a simple root of the characteristic
polynomial.

## Main results

The standing hypotheses are those of `PricedGrammars.Classical.NonnegMatrix.Peripheral`:
`A` irreducible on a nonempty index type, `h` its period at `i₀` with a cyclic class map `c`,
and `ρ > 0` carrying strictly positive left and right eigenvectors `l`, `z`; each theorem
takes the subset it needs.

* `Matrix.IsCyclicClassMap.transpose` — the cyclic classes of `Aᵀ` are the
  negatives of those of `A`.
* `Matrix.twist_mulVec`, `Matrix.norm_twist` — the twisted eigenvector
  `v j = ω^(c j)·z j`, an eigenvector at `ρ·ω` for every `ω` with `ω^h = 1`, with `‖v j‖ = z j`.
* `Matrix.dotProduct_twist_pos` — the overlap of the left and right twists is positive.
* `Matrix.maxGenEigenspace_eq_eigenspace_peripheral` — semisimplicity at a
  peripheral point `ρ·ω`.
* `Matrix.rootMultiplicity_charpoly_peripheral_eq_one` — **algebraic
  simplicity**: every peripheral point `ρ·ω`, `ω^h = 1`, is a simple root of the
  characteristic polynomial of `A.map Complex.ofReal`.

## Modeling decisions

* As in `PricedGrammars.Classical.NonnegMatrix.Peripheral`, `ρ` is a real parameter
  certified by strictly positive left and right eigenvectors, not `spectralRadius` itself; the
  peripheral points are written `ρ·ω` with `ω^h = 1`.
* Multiplicity is mathlib's `Polynomial.rootMultiplicity` in the characteristic polynomial of
  the entrywise complexification; semisimplicity is equality of the maximal generalized
  eigenspace with the eigenspace of `Matrix.toLin'` of that complexification.
* The left twist uses the class map `−c` of the transpose, so that the phases of the left and
  right twists cancel termwise.

## Scope

* Only the peripheral points (modulus `ρ`) are treated; nothing is said about the
  multiplicities of eigenvalues of smaller modulus.
* Irreducibility and the strictly positive Perron vectors are hypotheses; the reducible case is not
  covered.

## Implementation notes

The argument is that of `PricedGrammars.Classical.NonnegMatrix.PerronSimplicity`, moved
from `ρ` to `ρ·ω`: a positive overlap of a left and a right eigenvector excludes a generalized
eigenvector of rank two, and the eigenspace is a line by `Matrix.peripheral_eigenspace_line`.

## References

G. Frobenius, *Über Matrizen aus nicht negativen Elementen*, Sitzungsber.
Preuss. Akad. Wiss. (1912). E. Seneta, *Non-negative Matrices and Markov
Chains*, 2nd ed., Springer (1981), Theorem 1.4 and §1.4.

## Tags

peripheral spectrum, simple eigenvalue, irreducible matrix

-/

@[expose] public section

open scoped BigOperators Matrix

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The transposed class map -/

/-- **The cyclic classes of the transpose are the negatives.** A walk from `i₀` to `j` in the
reversed digraph is a walk from `j` to `i₀` in the original, and appending it to a walk `i₀ → j`
closes a cycle, whose length the period divides. Here `A` is irreducible and the classes are taken
modulo its period `h` at `i₀`. -/
theorem IsCyclicClassMap.transpose {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A)
    {i₀ : n} {h : ℕ} {c : n → ZMod h} (hper : IsPeriod A i₀ h)
    (hc : IsCyclicClassMap A i₀ h c) :
    IsCyclicClassMap Aᵀ i₀ h (fun j => -(c j)) := by
  intro j k hk
  have hA := hirr.nonneg
  have hkA : 0 < (A ^ k) j i₀ := by
    rwa [← Matrix.transpose_pow, Matrix.transpose_apply] at hk
  obtain ⟨a, -, ha⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr i₀ j
  have hclosed : 0 < (A ^ (a + k)) i₀ i₀ := pow_add_apply_pos hA ha hkA
  have hdvd : h ∣ a + k := hper.dvd_of_apply_pos _ hclosed
  have hzero : ((a + k : ℕ) : ZMod h) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hca : ((a : ℕ) : ZMod h) = c j := hc j a ha
  push_cast at hzero
  rw [hca] at hzero
  linear_combination hzero

/-! ## The twisted eigenvector -/

variable {A : Matrix n n ℝ} {z : n → ℝ} {ρ : ℝ} {i₀ : n} {h : ℕ} {c : n → ZMod h}

omit [Fintype n] [DecidableEq n] in
/-- The modulus of a twist by a root of unity is the vector twisted. Here `h > 0` and `z` is
nonnegative. -/
theorem norm_twist {ω : ℂ} (hh : 0 < h) (hω : ω ^ h = 1) (hz : ∀ i, 0 ≤ z i) (j : n) :
    ‖ω ^ ((c j).val) * (z j : ℂ)‖ = z j := by
  have hnorm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω hh.ne'
  rw [norm_mul, norm_pow, hnorm, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hz j)]

/-- **The twisted eigenvector.** Twisting a Perron vector by `ω^(class)` turns it into an
eigenvector at `ρ·ω`, because an edge raises the class by one. Here `A` is irreducible, `h` is its
period at `i₀`, `c` is a cyclic class map and `ω` is an `h`-th root of unity. -/
theorem twist_mulVec (hirr : Matrix.IsIrreducible A) (hper : IsPeriod A i₀ h)
    (hc : IsCyclicClassMap A i₀ h c) (hAz : ∀ i, (A *ᵥ z) i = ρ * z i)
    {ω : ℂ} (hω : ω ^ h = 1) :
    (A.map Complex.ofReal) *ᵥ (fun j => ω ^ ((c j).val) * (z j : ℂ))
      = ((ρ : ℂ) * ω) • (fun j => ω ^ ((c j).val) * (z j : ℂ)) := by
  have hshift : ∀ i j : n, 0 < A i j → ω ^ ((c j).val) = ω ^ ((c i).val) * ω := by
    intro i j hij
    have : NeZero h := ⟨hper.pos.ne'⟩
    have hcls : c j = c i + 1 := hc.apply_pos hirr hij
    have hcast : (((c j).val : ℕ) : ZMod h) = (((c i).val + 1 : ℕ) : ZMod h) := by
      rw [ZMod.natCast_zmod_val, hcls]
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hmod : (c j).val ≡ (c i).val + 1 [MOD h] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    rw [pow_eq_pow_of_modEq hω hmod, pow_succ]
  funext i
  rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : n, (A.map Complex.ofReal) i j * (ω ^ ((c j).val) * (z j : ℂ))
      = ω ^ ((c i).val) * ω * ((A i j : ℝ) : ℂ) * (z j : ℂ) := by
    intro j
    rw [Matrix.map_apply]
    rcases lt_or_eq_of_le (hirr.nonneg i j) with hij | hij
    · rw [hshift i j hij]; ring
    · rw [← hij]; push_cast; ring
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  have hsum : ∑ j, ω ^ ((c i).val) * ω * ((A i j : ℝ) : ℂ) * (z j : ℂ)
      = ω ^ ((c i).val) * ω * ((∑ j, A i j * z j : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hrow : (∑ j, A i j * z j) = ρ * z i := by
    rw [← Matrix.mulVec_apply_eq_sum]; exact hAz i
  rw [hrow]
  push_cast
  ring

/-! ## The overlap of the two twists -/

omit [DecidableEq n] in
/-- **The overlap is strictly positive.** Twisting the right Perron vector by `ω^(c)` and the left
one by `ω^(−c)` makes every term of the pairing a positive real: the phases cancel exactly. Here
`ω ^ h = 1` with `h > 0`, and `l` and `z` are strictly positive. -/
theorem dotProduct_twist_pos {l : n → ℝ} (hh : 0 < h) {ω : ℂ} (hω : ω ^ h = 1)
    (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i) [Nonempty n] :
    0 < ((∑ i, (ω ^ ((-(c i)).val) * (l i : ℂ)) * (ω ^ ((c i).val) * (z i : ℂ))).re) := by
  have : NeZero h := ⟨hh.ne'⟩
  have hterm : ∀ i : n, (ω ^ ((-(c i)).val) * (l i : ℂ)) * (ω ^ ((c i).val) * (z i : ℂ))
      = ((l i * z i : ℝ) : ℂ) := by
    intro i
    have hmod : (-(c i)).val + (c i).val ≡ 0 [MOD h] := by
      have hcast : ((((-(c i)).val + (c i).val : ℕ)) : ZMod h) = ((0 : ℕ) : ZMod h) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hpow : ω ^ ((-(c i)).val) * ω ^ ((c i).val) = 1 := by
      rw [← pow_add, pow_eq_pow_of_modEq hω hmod, pow_zero]
    calc (ω ^ ((-(c i)).val) * (l i : ℂ)) * (ω ^ ((c i).val) * (z i : ℂ))
        = (ω ^ ((-(c i)).val) * ω ^ ((c i).val)) * ((l i : ℂ) * (z i : ℂ)) := by ring
      _ = ((l i * z i : ℝ) : ℂ) := by rw [hpow, one_mul]; push_cast; ring
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => mul_pos (hl i) (hz i)) Finset.univ_nonempty

/-! ## No rank-two chain, and simplicity -/

variable {l : n → ℝ}

/-- **The left twist** of `l` by `ω^(−c)` is a left eigenvector at `ρ·ω`: the same construction on
the transpose. Here `A` is irreducible, `h` is its period at `i₀`, `c` is a cyclic class map from
`i₀`, `l` is a left eigenvector of `A` at `ρ` and `ω ^ h = 1`. -/
theorem twist_vecMul (hirr : Matrix.IsIrreducible A) (hper : IsPeriod A i₀ h)
    (hc : IsCyclicClassMap A i₀ h c) (hlA : ∀ j, (l ᵥ* A) j = ρ * l j)
    {ω : ℂ} (hω : ω ^ h = 1) :
    (fun i => ω ^ ((-(c i)).val) * (l i : ℂ)) ᵥ* (A.map Complex.ofReal)
      = ((ρ : ℂ) * ω) • (fun i => ω ^ ((-(c i)).val) * (l i : ℂ)) := by
  have hAtl : ∀ i, (Aᵀ *ᵥ l) i = ρ * l i := by
    intro i
    rw [Matrix.mulVec_transpose]
    exact hlA i
  have h := twist_mulVec (A := Aᵀ) (z := l) (c := fun j => -(c j)) hirr.transpose
    hper.transpose (hc.transpose hirr hper) hAtl hω
  have hmapT : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by
    ext a b
    simp [Matrix.map_apply, Matrix.transpose_apply]
  rw [hmapT, Matrix.mulVec_transpose] at h
  exact h

/-- **No rank-two generalized eigenvector at a peripheral point.** Pairing `M·x − μ·x` with the left
twist annihilates the left-hand side, while the right-hand side has strictly positive overlap. Here
`A` is irreducible, `h` is its period at `i₀`, `c` is a cyclic class map, `z` and `l` are strictly
positive, `l` is a left eigenvector of `A` at `ρ` and `ω` is an `h`-th root of unity. -/
theorem not_mulVec_sub_smul_eq_peripheral [Nonempty n] (hirr : Matrix.IsIrreducible A)
    (hper : IsPeriod A i₀ h) (hc : IsCyclicClassMap A i₀ h c) (hl : ∀ i, 0 < l i)
    (hz : ∀ i, 0 < z i) (hlA : ∀ j, (l ᵥ* A) j = ρ * l j)
    {ω : ℂ} (hω : ω ^ h = 1) (x : n → ℂ) :
    (A.map Complex.ofReal) *ᵥ x - ((ρ : ℂ) * ω) • x
      ≠ (fun j => ω ^ ((c j).val) * (z j : ℂ)) := by
  intro hx
  have hleft := twist_vecMul hirr hper hc hlA hω
  have hzero : (fun i => ω ^ ((-(c i)).val) * (l i : ℂ)) ⬝ᵥ
      (fun j => ω ^ ((c j).val) * (z j : ℂ)) = 0 := by
    rw [← hx, dotProduct_sub, Matrix.dotProduct_mulVec, hleft]
    simp [smul_dotProduct, dotProduct_smul]
  have hpos := dotProduct_twist_pos (z := z) (c := c) (l := l) hper.pos hω hl hz
  rw [dotProduct] at hzero
  rw [hzero] at hpos
  simp at hpos

/-- **Semisimplicity at a peripheral point.** Here `A` is irreducible, `h` is its period at `i₀` and
`c` is a cyclic class map. `l` and `z` are strictly positive left and right eigenvectors at `ρ > 0`,
and `ω` is an `h`-th root of unity. -/
theorem maxGenEigenspace_eq_eigenspace_peripheral [Nonempty n]
    (hirr : Matrix.IsIrreducible A) (hper : IsPeriod A i₀ h)
    (hc : IsCyclicClassMap A i₀ h c) (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i)
    (hρ : 0 < ρ) (hlA : ∀ j, (l ᵥ* A) j = ρ * l j) (hAz : ∀ i, (A *ᵥ z) i = ρ * z i)
    {ω : ℂ} (hω : ω ^ h = 1) :
    Module.End.maxGenEigenspace (Matrix.toLin' (A.map Complex.ofReal)) ((ρ : ℂ) * ω)
      = Module.End.eigenspace (Matrix.toLin' (A.map Complex.ofReal)) ((ρ : ℂ) * ω) := by
  classical
  set M : Matrix n n ℂ := A.map Complex.ofReal with hM
  set μ : ℂ := (ρ : ℂ) * ω with hμdef
  set v : n → ℂ := fun j => ω ^ ((c j).val) * (z j : ℂ) with hv
  have hvnorm : ∀ j, ‖v j‖ = z j :=
    fun j => norm_twist hper.pos hω (fun i => (hz i).le) j
  have hvne : v ≠ 0 := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    intro hc0
    have hn := hvnorm j₀
    rw [hc0] at hn
    simp only [Pi.zero_apply, norm_zero] at hn
    linarith [hz j₀]
  have hMv : M *ᵥ v = μ • v := twist_mulVec hirr hper hc hAz hω
  have hnormμ : ‖μ‖ = ρ := by
    rw [hμdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      Complex.norm_eq_one_of_pow_eq_one hω hper.pos.ne', mul_one]
  set g : Module.End ℂ (n → ℂ) := Matrix.toLin' M - μ • 1 with hg
  have hgapp : ∀ y : n → ℂ, g y = M *ᵥ y - μ • y := by intro y; simp [hg]
  refine le_antisymm (fun x hx => ?_) Module.End.eigenspace_le_maxGenEigenspace
  rw [Module.End.mem_maxGenEigenspace] at hx
  rw [Module.End.mem_eigenspace_iff]
  by_contra hgx0
  have hgx : g x ≠ 0 := by
    rw [hgapp x]
    intro hcc
    exact hgx0 (by
      have := sub_eq_zero.mp hcc
      simpa [Matrix.toLin'_apply] using this)
  rw [← hg] at hx
  set N : ℕ := Nat.find hx with hN
  have hNz : (g ^ N) x = 0 := Nat.find_spec hx
  have hNmin : ∀ m, m < N → (g ^ m) x ≠ 0 := fun m hm => Nat.find_min hx hm
  have hx0 : x ≠ 0 := fun hcc => hgx (by rw [hcc, map_zero])
  have hN2 : 2 ≤ N := by
    by_contra hcc
    interval_cases N
    · exact hx0 (by simpa using hNz)
    · exact hgx (by simpa using hNz)
  obtain ⟨m, hm⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  set w : n → ℂ := (g ^ m) x with hw
  have hgw2 : g (g w) = 0 := by
    have : (g ^ (m + 2)) x = 0 := by rw [← hm]; exact hNz
    simpa [hw, pow_succ', Module.End.mul_apply] using this
  have hgwne : g w ≠ 0 := by
    have : (g ^ (m + 1)) x ≠ 0 := hNmin (m + 1) (by omega)
    simpa [hw, pow_succ', Module.End.mul_apply] using this
  have heigw : M *ᵥ (g w) = μ • (g w) := by
    have hz2 := hgw2
    rw [hgapp (g w)] at hz2
    have := sub_eq_zero.mp hz2
    exact this
  obtain ⟨t, ht⟩ := peripheral_eigenspace_line hirr hl hρ hlA hnormμ hvne hMv heigw
  have htne : t ≠ 0 := by
    intro hcc
    exact hgwne (funext fun i => by rw [ht i, hcc, zero_mul]; rfl)
  refine not_mulVec_sub_smul_eq_peripheral hirr hper hc hl hz hlA hω (t⁻¹ • w) ?_
  rw [← hgapp (t⁻¹ • w), map_smul]
  funext i
  rw [Pi.smul_apply, smul_eq_mul, ht i, ← mul_assoc, inv_mul_cancel₀ htne, one_mul]

/-- The peripheral eigenspace, as a line. Here `A` is irreducible, `h` is its period at `i₀`, `c` is
a cyclic class map from `i₀`, `ρ > 0`, `l` and `z` are strictly positive left and right eigenvectors
of `A` at `ρ`, and `ω ^ h = 1`. -/
theorem eigenspace_eq_span_peripheral [Nonempty n] (hirr : Matrix.IsIrreducible A)
    (hper : IsPeriod A i₀ h) (hc : IsCyclicClassMap A i₀ h c) (hl : ∀ i, 0 < l i)
    (hz : ∀ i, 0 < z i) (hρ : 0 < ρ) (hlA : ∀ j, (l ᵥ* A) j = ρ * l j)
    (hAz : ∀ i, (A *ᵥ z) i = ρ * z i) {ω : ℂ} (hω : ω ^ h = 1) :
    Module.End.eigenspace (Matrix.toLin' (A.map Complex.ofReal)) ((ρ : ℂ) * ω)
      = Submodule.span ℂ {(fun j => ω ^ ((c j).val) * (z j : ℂ))} := by
  set M : Matrix n n ℂ := A.map Complex.ofReal with hM
  set μ : ℂ := (ρ : ℂ) * ω with hμdef
  set v : n → ℂ := fun j => ω ^ ((c j).val) * (z j : ℂ) with hv
  have hvnorm : ∀ j, ‖v j‖ = z j :=
    fun j => norm_twist hper.pos hω (fun i => (hz i).le) j
  have hvne : v ≠ 0 := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    intro hc0
    have hn := hvnorm j₀
    rw [hc0] at hn
    simp only [Pi.zero_apply, norm_zero] at hn
    linarith [hz j₀]
  have hMv : M *ᵥ v = μ • v := twist_mulVec hirr hper hc hAz hω
  have hnormμ : ‖μ‖ = ρ := by
    rw [hμdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      Complex.norm_eq_one_of_pow_eq_one hω hper.pos.ne', mul_one]
  apply le_antisymm
  · intro y hy
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hy
    obtain ⟨t, ht⟩ := peripheral_eigenspace_line hirr hl hρ hlA hnormμ hvne hMv hy
    exact Submodule.mem_span_singleton.mpr ⟨t, funext fun i => (ht i).symm⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hMv

/-- **Algebraic simplicity of every peripheral eigenvalue.** For an irreducible matrix of period `h`
and any `h`-th root of unity `ω`, the peripheral point `ρ·ω` is a *simple* root of the
characteristic polynomial of the complexification. Here `c` is a cyclic class map from `i₀`,
`ρ > 0`, and `l` and `z` are strictly positive left and right eigenvectors of `A` at `ρ`. -/
theorem rootMultiplicity_charpoly_peripheral_eq_one [Nonempty n]
    (hirr : Matrix.IsIrreducible A) (hper : IsPeriod A i₀ h)
    (hc : IsCyclicClassMap A i₀ h c) (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i)
    (hρ : 0 < ρ) (hlA : ∀ j, (l ᵥ* A) j = ρ * l j) (hAz : ∀ i, (A *ᵥ z) i = ρ * z i)
    {ω : ℂ} (hω : ω ^ h = 1) :
    Polynomial.rootMultiplicity ((ρ : ℂ) * ω) (A.map Complex.ofReal).charpoly = 1 := by
  set v : n → ℂ := fun j => ω ^ ((c j).val) * (z j : ℂ) with hv
  have hvnorm : ∀ j, ‖v j‖ = z j :=
    fun j => norm_twist hper.pos hω (fun i => (hz i).le) j
  have hvne : v ≠ 0 := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    intro hc0
    have hn := hvnorm j₀
    rw [hc0] at hn
    simp only [Pi.zero_apply, norm_zero] at hn
    linarith [hz j₀]
  rw [← Matrix.charpoly_toLin' (A.map Complex.ofReal), ← LinearMap.finrank_maxGenEigenspace_eq,
    maxGenEigenspace_eq_eigenspace_peripheral hirr hper hc hl hz hρ hlA hAz hω,
    eigenspace_eq_span_peripheral hirr hper hc hl hz hρ hlA hAz hω]
  exact finrank_span_singleton hvne

end Matrix
