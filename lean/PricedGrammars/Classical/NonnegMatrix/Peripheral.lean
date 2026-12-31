/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Norm
public import PricedGrammars.Classical.NonnegMatrix.Cyclic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.NonnegMatrix.Wielandt

/-!
# The peripheral spectrum of an irreducible nonnegative matrix

For an irreducible matrix of period `h` with Perron root `ρ > 0`, the points of the spectrum of
modulus `ρ` are **exactly** `ρ` times the `h`-th roots of unity. This file proves both
inclusions, and that each such point has a one-dimensional eigenspace.

## Main results

`ρ` is a real parameter certified by Perron vectors (see the modeling decisions); `ρ > 0` is a
hypothesis of every result below except the reverse inclusion, which needs only a strictly
positive right eigenvector at `ρ`. `h` is the period at a base coordinate `i₀`
(`Matrix.IsPeriod A i₀ h`).

* `Matrix.peripheral_edge`, `Matrix.peripheral_pow` — the phase relation: for `A ≥ 0`, an
  eigenvector `v` at `μ` with `‖μ‖ = ρ` whose modulus is a strictly positive eigenvector at `ρ`
  satisfies `ρ · ‖v i‖ · v j = ‖v j‖ · μ · v i` along every edge `i → j`, and its analogue
  along every walk.
* `Matrix.pow_period_eq_of_mem_spectrum` — **the forward inclusion**: for irreducible `A` with a
  strictly positive left eigenvector at `ρ`, every `μ` in the spectrum with `‖μ‖ = ρ` has
  `μ^h = ρ^h`.
* `Matrix.mem_spectrum_of_pow_eq_one` — **the reverse inclusion**: for irreducible `A` with a
  strictly positive right eigenvector at `ρ` and a cyclic class map for `h`, every `ρ·ω` with
  `ω^h = 1` is in the spectrum.
* `Matrix.peripheral_spectrum_eq` — the two together: for `μ` on the circle of
  radius `ρ`, membership in the spectrum is exactly `μ^h = ρ^h`.
* `Matrix.peripheral_eigenspace_line` — **geometric simplicity**: at each `μ` with `‖μ‖ = ρ`,
  any two eigenvectors, the first nonzero, are proportional.

## Modeling decisions

* The spectrum is that of the entrywise complexification `A.map Complex.ofReal` in `ℂ`; the
  eigenvectors are complex vectors.
* `ρ` is not computed as `spectralRadius`: it enters as a real number `ρ > 0` together with a
  strictly positive left eigenvector `l` (`l ᵥ* A = ρ • l`) and/or a strictly positive right
  eigenvector `z` (`A *ᵥ z = ρ • z`), as each theorem requires. That such a `ρ` is the spectral
  radius of an irreducible matrix is a separate theorem of the Perron theory, not restated here.
* The period and the cyclic classes are those of
  `PricedGrammars.Classical.NonnegMatrix.Cyclic`, based at a coordinate `i₀`.
* "Peripheral" means modulus `ρ`; the statements are about points of modulus exactly `ρ`, and
  points of smaller modulus are not described.

## Scope

* Algebraic simplicity of the peripheral eigenvalues is not proved here; it is
  `Matrix.rootMultiplicity_charpoly_peripheral_eq_one` in
  `PricedGrammars.Classical.NonnegMatrix.PeripheralSimple`.
* The spectral results assume irreducibility (the phase relation assumes nonnegativity together
  with a strictly positive modulus vector; `Matrix.pow_eq_pow_of_modEq` is root-of-unity
  arithmetic with no matrix); reducible matrices are not covered.
* The spectrum inside the open disc of radius `ρ` is not described.

## Implementation notes

The forward inclusion runs through the edge relation (equality in the triangle inequality along
each row, `Matrix.peripheral_edge`) read around closed walks; the reverse inclusion twists the
right Perron vector by the cyclic class map, `v j = ω^(c j) · z j`.

## References

G. Frobenius, *Über Matrizen aus nicht negativen Elementen*, Sitzungsber.
Preuss. Akad. Wiss. (1912). E. Seneta, *Non-negative Matrices and Markov
Chains*, 2nd ed., Springer (1981), Theorem 1.4.

## Tags

irreducible matrix, peripheral spectrum, period, roots of unity

-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The modulus of a peripheral eigenvector is a strictly positive Perron vector -/

omit [DecidableEq n] in
/-- **A nonnegative, nonzero eigenvector at `ρ > 0` of an irreducible matrix is strictly positive**,
such as the modulus of a peripheral eigenvector (`Matrix.mulVec_norm_eq`): the entrywise-positive
Neumann prefix of an irreducible matrix cannot send such a vector to something that vanishes. -/
theorem pos_of_mulVec_eq_of_isIrreducible [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {w : n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 ≤ w i) (hwne : ∃ j, 0 < w j)
    (hAw : ∀ i, (A *ᵥ w) i = ρ * w i) (i : n) : 0 < w i := by
  classical
  have hA := hirr.nonneg
  have hprefix : (neumannPrefix A (Fintype.card n) *ᵥ w) i
      = (∑ k ∈ Finset.range (Fintype.card n), ρ ^ k) * w i := by
    rw [neumannPrefix_mulVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => pow_mulVec_eq_of_mulVec_eq hAw k i
  have hpos : 0 < (neumannPrefix A (Fintype.card n) *ᵥ w) i :=
    mulVec_pos (fun a b => neumannPrefix_card_pos hirr a b) hw0 hwne i
  rw [hprefix] at hpos
  have hsum : 0 < ∑ k ∈ Finset.range (Fintype.card n), ρ ^ k :=
    Finset.sum_pos (fun k _ => pow_pos hρ k)
      ⟨0, Finset.mem_range.mpr Fintype.card_pos⟩
  nlinarith [hw0 i]

/-! ## The phase relation along an edge -/

omit [DecidableEq n] in
/-- **The edge relation.** Along every edge of the digraph, a peripheral eigenvector's phase
advances by exactly `μ/ρ`. This is equality in the triangle inequality on the row. Here `A` is
entrywise nonnegative, `ρ > 0`, and `v` is an eigenvector of `A` at `μ` with `‖μ‖ = ρ`, whose
modulus is strictly positive and an eigenvector of `A` at `ρ`. -/
theorem peripheral_edge {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {v : n → ℂ}
    {μ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : ∀ i, 0 < ‖v i‖)
    (hAw : ∀ i, (A *ᵥ fun j => ‖v j‖) i = ρ * ‖v i‖)
    (hAv : ∀ i, ((A.map Complex.ofReal) *ᵥ v) i = μ * v i)
    (hμ : ‖μ‖ = ρ) {i j : n} (hij : 0 < A i j) :
    (ρ : ℂ) * (‖v i‖ : ℂ) * v j = (‖v j‖ : ℂ) * μ * v i := by
  classical
  set c : n → ℂ := fun j => (A i j : ℂ) * v j * (starRingEnd ℂ) (μ * v i) with hc
  have h3 : ‖μ * v i‖ = ρ * ‖v i‖ := by rw [norm_mul, hμ]
  have hsum : ∑ j, c j = ((ρ * ‖v i‖ : ℝ) : ℂ) * ((ρ * ‖v i‖ : ℝ) : ℂ) := by
    have h1 : ∑ j, c j = (∑ j, (A i j : ℂ) * v j) * (starRingEnd ℂ) (μ * v i) := by
      rw [Finset.sum_mul]
    have h2 : ∑ j, (A i j : ℂ) * v j = μ * v i := by
      rw [← hAv i, Matrix.mulVec_apply_eq_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.map_apply]
    rw [h1, h2, Complex.mul_conj, Complex.normSq_eq_norm_sq, h3]
    push_cast
    ring
  have hnormc : ∀ j, ‖c j‖ = A i j * ‖v j‖ * (ρ * ‖v i‖) := by
    intro j
    simp only [hc, norm_mul, RCLike.norm_conj, h3, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hA i j)]
  have hsumnorm : (∑ j, ‖c j‖) = (ρ * ‖v i‖) * (ρ * ‖v i‖) := by
    have hrw : (∑ j, ‖c j‖) = (∑ j, A i j * ‖v j‖) * (ρ * ‖v i‖) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => hnormc j
    rw [hrw]
    congr 1
    rw [← hAw i, Matrix.mulVec_apply_eq_sum]
  have hkey := eq_ofReal_norm_of_sum_eq (c := c) (by rw [hsum, hsumnorm]; push_cast; ring) j
  rw [hnormc j] at hkey
  -- multiply the alignment identity through by `μ · v i` and cancel
  have hconj : (starRingEnd ℂ) (μ * v i) * (μ * v i) = (((ρ * ‖v i‖) ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h3]
  have hmul : ((A i j : ℝ) : ℂ) * v j * (((ρ * ‖v i‖) ^ 2 : ℝ) : ℂ)
      = ((A i j * ‖v j‖ * (ρ * ‖v i‖) : ℝ) : ℂ) * (μ * v i) := by
    rw [← hconj]
    simp only [hc] at hkey
    linear_combination (μ * v i) * hkey
  have hne : ((A i j : ℝ) : ℂ) * ((ρ * ‖v i‖ : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < A i j * (ρ * ‖v i‖) := mul_pos hij (mul_pos hρ (hw i))
    have h0 : ((A i j * (ρ * ‖v i‖) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rwa [Complex.ofReal_mul] at h0
  refine mul_left_cancel₀ hne ?_
  push_cast at hmul ⊢
  linear_combination hmul

/-- **The phase relation along a walk.** Here `A` is entrywise nonnegative, `ρ > 0`, and `v` is an
eigenvector of `A` at `μ` with `‖μ‖ = ρ`, whose modulus is strictly positive and an eigenvector of
`A` at `ρ`. -/
theorem peripheral_pow {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {v : n → ℂ}
    {μ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : ∀ i, 0 < ‖v i‖)
    (hAw : ∀ i, (A *ᵥ fun j => ‖v j‖) i = ρ * ‖v i‖)
    (hAv : ∀ i, ((A.map Complex.ofReal) *ᵥ v) i = μ * v i)
    (hμ : ‖μ‖ = ρ) :
    ∀ (k : ℕ) (i j : n), 0 < (A ^ k) i j →
      (ρ : ℂ) ^ k * (‖v i‖ : ℂ) * v j = (‖v j‖ : ℂ) * μ ^ k * v i := by
  intro k
  induction k with
  | zero =>
      intro i j hij
      rw [pow_zero, Matrix.one_apply] at hij
      by_cases h : i = j
      · subst h; ring
      · rw [if_neg h] at hij; exact absurd hij (lt_irrefl 0)
  | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨l, -, hl⟩ :=
        (Finset.sum_pos_iff_of_nonneg fun l _ =>
          mul_nonneg (Matrix.pow_apply_nonneg hA k i l) (hA l j)).mp hij
      have h1 : 0 < (A ^ k) i l := by
        rcases lt_or_eq_of_le (Matrix.pow_apply_nonneg hA k i l) with h' | h'
        · exact h'
        · rw [← h', zero_mul] at hl; exact absurd hl (lt_irrefl 0)
      have h2 : 0 < A l j := by
        rcases lt_or_eq_of_le (hA l j) with h' | h'
        · exact h'
        · rw [← h', mul_zero] at hl; exact absurd hl (lt_irrefl 0)
      have hIH := ih i l h1
      have hedge := peripheral_edge hA hρ hw hAw hAv hμ h2
      have hlne : ((‖v l‖ : ℝ) : ℂ) ≠ 0 := by
        have := hw l
        exact_mod_cast this.ne'
      refine mul_left_cancel₀ hlne ?_
      linear_combination ((ρ : ℂ) ^ k * (‖v i‖ : ℂ)) * hedge + ((‖v j‖ : ℂ) * μ) * hIH

/-- Around a closed walk of size `k` the phase returns, so `μ^k = ρ^k`. Here `A` is entrywise
nonnegative, `ρ > 0`, and `v` is an eigenvector of `A` at `μ` with `‖μ‖ = ρ`, whose modulus is
strictly positive and an eigenvector of `A` at `ρ`. -/
theorem pow_eq_of_pow_apply_pos_diag {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {v : n → ℂ} {μ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : ∀ i, 0 < ‖v i‖)
    (hAw : ∀ i, (A *ᵥ fun j => ‖v j‖) i = ρ * ‖v i‖)
    (hAv : ∀ i, ((A.map Complex.ofReal) *ᵥ v) i = μ * v i)
    (hμ : ‖μ‖ = ρ) {i₀ : n} {k : ℕ} (hk : 0 < (A ^ k) i₀ i₀) :
    μ ^ k = (ρ : ℂ) ^ k := by
  have h := peripheral_pow hA hρ hw hAw hAv hμ k i₀ i₀ hk
  have hvne : v i₀ ≠ 0 := by
    intro hc
    have hwi := hw i₀
    rw [hc, norm_zero] at hwi
    exact absurd hwi (lt_irrefl 0)
  have hwne : ((‖v i₀‖ : ℝ) : ℂ) ≠ 0 := by
    have := hw i₀
    exact_mod_cast this.ne'
  have hcancel : ((‖v i₀‖ : ℝ) : ℂ) * v i₀ * ((ρ : ℂ) ^ k) =
      ((‖v i₀‖ : ℝ) : ℂ) * v i₀ * (μ ^ k) := by linear_combination h
  exact (mul_left_cancel₀ (mul_ne_zero hwne hvne) hcancel).symm

/-! ## The forward inclusion -/

/-- **The forward inclusion.** Every point of the spectrum of modulus `ρ` is `ρ` times an `h`-th
root of unity, `h` the period, when `ρ > 0` carries a strictly positive left eigenvector. Here `A`
is irreducible. -/
theorem pow_period_eq_of_mem_spectrum [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {l : n → ℝ} {ρ : ℝ} {i₀ : n} {h : ℕ}
    (hper : IsPeriod A i₀ h) (hl : ∀ i, 0 < l i) (hρ : 0 < ρ)
    (hlA : ∀ j, (l ᵥ* A) j = ρ * l j)
    {μ : ℂ} (hmem : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hμ : ‖μ‖ = ρ) :
    μ ^ h = (ρ : ℂ) ^ h := by
  have hA := hirr.nonneg
  obtain ⟨v, hv, hev⟩ := exists_eigenvector_of_mem_spectrum hmem
  have hAv : ∀ i, ((A.map Complex.ofReal) *ᵥ v) i = μ * v i := fun i => by
    rw [hev, Pi.smul_apply, smul_eq_mul]
  have hAw := mulVec_norm_eq hA hl hρ hlA hev hμ
  have hwne : ∃ j, (0 : ℝ) < ‖v j‖ := by
    by_contra hcon
    exact hv (funext fun i =>
      norm_eq_zero.mp (le_antisymm (not_lt.mp fun hh => hcon ⟨i, hh⟩) (norm_nonneg _)))
  have hw : ∀ i, 0 < ‖v i‖ :=
    pos_of_mulVec_eq_of_isIrreducible hirr hρ (fun i => norm_nonneg _) hwne hAw
  -- the order of `μ/ρ` divides every closed-walk length, hence divides the period
  set ω : ℂ := μ / (ρ : ℂ) with hω
  have hρne : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hpow : ∀ k : ℕ, 0 < (A ^ k) i₀ i₀ → ω ^ k = 1 := by
    intro k hk
    rw [hω, div_pow, div_eq_one_iff_eq (pow_ne_zero k hρne)]
    exact pow_eq_of_pow_apply_pos_diag hA hρ hw hAw hAv hμ hk
  obtain ⟨k₀, hk₀pos, -, hk₀⟩ := exists_pow_apply_pos_diag_le_card hirr i₀
  have hfin : IsOfFinOrder ω := isOfFinOrder_iff_pow_eq_one.mpr ⟨k₀, hk₀pos, hpow k₀ hk₀⟩
  have hord : 0 < orderOf ω := orderOf_pos_iff.mpr hfin
  have hdvd : orderOf ω ∣ h :=
    hper.greatest (orderOf ω) hord fun k hk => orderOf_dvd_of_pow_eq_one (hpow k hk)
  have hωh : ω ^ h = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  rw [hω, div_pow, div_eq_one_iff_eq (pow_ne_zero h hρne)] at hωh
  exact hωh

/-! ## The reverse inclusion -/

omit [DecidableEq n] in
/-- Powers of a root of unity depend only on the exponent mod `h`. -/
theorem pow_eq_pow_of_modEq {ω : ℂ} {h : ℕ} (hω : ω ^ h = 1) {a b : ℕ}
    (hab : a ≡ b [MOD h]) : ω ^ a = ω ^ b := by
  have hred : ∀ t : ℕ, ω ^ t = ω ^ (t % h) := by
    intro t
    conv_lhs => rw [← Nat.div_add_mod t h]
    rw [pow_add, pow_mul, hω, one_pow, one_mul]
  rw [hred a, hred b, hab]

/-- **The reverse inclusion.** Every `ρ·ω` with `ω^h = 1` is an eigenvalue: twist the Perron vector
by the cyclic class map, `v j = ω^(c j)·z j`. An edge raises the class by one, so the twist
multiplies the Perron equation by `ω` exactly. Here `A` is irreducible, `h` is its period at `i₀`,
and the Perron vector `z` is strictly positive. -/
theorem mem_spectrum_of_pow_eq_one {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z : n → ℝ} {ρ : ℝ} {i₀ : n} {h : ℕ}
    {c : n → ZMod h} (hper : IsPeriod A i₀ h) (hc : IsCyclicClassMap A i₀ h c)
    (hz : ∀ i, 0 < z i) (hAz : ∀ i, (A *ᵥ z) i = ρ * z i)
    {ω : ℂ} (hω : ω ^ h = 1) :
    ((ρ : ℂ) * ω) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  have : NeZero h := ⟨hper.pos.ne'⟩
  have hωne : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow hper.pos.ne'] at hω
    exact zero_ne_one hω
  set v : n → ℂ := fun j => ω ^ ((c j).val) * (z j : ℂ) with hv
  -- the twist advances by one along each edge
  have hshift : ∀ i j : n, 0 < A i j → ω ^ ((c j).val) = ω ^ ((c i).val) * ω := by
    intro i j hij
    have hcls : c j = c i + 1 := hc.apply_pos hirr hij
    have hcast : (((c j).val : ℕ) : ZMod h) = (((c i).val + 1 : ℕ) : ZMod h) := by
      rw [ZMod.natCast_zmod_val, hcls]
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hmod : (c j).val ≡ (c i).val + 1 [MOD h] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    rw [pow_eq_pow_of_modEq hω hmod, pow_succ]
  have hvne : v ≠ 0 := by
    intro h0
    have := congrFun h0 i₀
    rw [hv] at this
    simp only at this
    have hzne : ((z i₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hz i₀).ne'
    exact (mul_ne_zero (pow_ne_zero _ hωne) hzne) this
  refine mem_spectrum_of_eigenvector hvne (funext fun i => ?_)
  rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : n, (A.map Complex.ofReal) i j * v j
      = ω ^ ((c i).val) * ω * ((A i j : ℝ) : ℂ) * (z j : ℂ) := by
    intro j
    rw [Matrix.map_apply, hv]
    simp only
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
  rw [hrow, hv]
  push_cast
  ring

/-! ## Geometric simplicity of each peripheral eigenvalue -/

omit [DecidableEq n] in
/-- **Every peripheral eigenvalue has a one-dimensional eigenspace.** The
modulus of a peripheral eigenvector is a Perron vector, and the Perron
eigenspace of an irreducible matrix is a line
(`Matrix.IsIrreducible.eq_smul`); the edge relation then propagates the value
at one coordinate to all of them, so the eigenvector is determined by a single
scalar.

This is the *geometric* simplicity of the peripheral spectrum. Algebraic simplicity — that each of
the `h` points is a simple root of the characteristic polynomial — is
`Matrix.rootMultiplicity_charpoly_peripheral_eq_one`. Here `A` is irreducible, `ρ > 0` has a
strictly positive left eigenvector of `A`, and the eigenvalue has modulus `ρ`. -/
theorem peripheral_eigenspace_line [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {l : n → ℝ} {ρ : ℝ} (hl : ∀ i, 0 < l i) (hρ : 0 < ρ)
    (hlA : ∀ j, (l ᵥ* A) j = ρ * l j) {μ : ℂ} (hμ : ‖μ‖ = ρ) {v v' : n → ℂ}
    (hv : v ≠ 0) (hev : (A.map Complex.ofReal) *ᵥ v = μ • v)
    (hev' : (A.map Complex.ofReal) *ᵥ v' = μ • v') :
    ∃ t : ℂ, ∀ i, v' i = t * v i := by
  classical
  have hA := hirr.nonneg
  by_cases hv'0 : v' = 0
  · exact ⟨0, fun i => by rw [hv'0]; simp⟩
  have hAv : ∀ i, ((A.map Complex.ofReal) *ᵥ v) i = μ * v i := fun i => by
    rw [hev, Pi.smul_apply, smul_eq_mul]
  have hAv' : ∀ i, ((A.map Complex.ofReal) *ᵥ v') i = μ * v' i := fun i => by
    rw [hev', Pi.smul_apply, smul_eq_mul]
  have hAw := mulVec_norm_eq hA hl hρ hlA hev hμ
  have hAw' := mulVec_norm_eq hA hl hρ hlA hev' hμ
  have hne : ∀ {u : n → ℂ}, u ≠ 0 → ∃ j, (0 : ℝ) < ‖u j‖ := by
    intro u hu
    by_contra hcon
    exact hu (funext fun i =>
      norm_eq_zero.mp (le_antisymm (not_lt.mp fun hh => hcon ⟨i, hh⟩) (norm_nonneg _)))
  have hw : ∀ i, 0 < ‖v i‖ :=
    pos_of_mulVec_eq_of_isIrreducible hirr hρ (fun i => norm_nonneg _) (hne hv) hAw
  have hw' : ∀ i, 0 < ‖v' i‖ :=
    pos_of_mulVec_eq_of_isIrreducible hirr hρ (fun i => norm_nonneg _) (hne hv'0) hAw'
  -- the two moduli are proportional: the Perron eigenspace is a line
  obtain ⟨s, hs⟩ := IsIrreducible.eq_smul hirr hw hAw hAw'
  have hspos : 0 < s := by
    obtain ⟨i₁⟩ := ‹Nonempty n›
    have h1 := hw' i₁
    rw [hs i₁] at h1
    nlinarith [hw i₁]
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hvi₀ : v i₀ ≠ 0 := by
    intro hc
    have := hw i₀
    rw [hc, norm_zero] at this
    exact absurd this (lt_irrefl 0)
  refine ⟨v' i₀ / v i₀, fun j => ?_⟩
  obtain ⟨k, -, hk⟩ := Matrix.exists_pow_apply_pos_le_card_sub_one hirr i₀ j
  have h1 := peripheral_pow hA hρ hw hAw hAv hμ k i₀ j hk
  have h2 := peripheral_pow hA hρ hw' hAw' hAv' hμ k i₀ j hk
  rw [hs i₀, hs j] at h2
  have hsne : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  have h2' : (ρ : ℂ) ^ k * (‖v i₀‖ : ℂ) * v' j = (‖v j‖ : ℂ) * μ ^ k * v' i₀ := by
    refine mul_left_cancel₀ hsne ?_
    push_cast at h2 ⊢
    linear_combination h2
  have hcoef : ((ρ : ℂ) ^ k * (‖v i₀‖ : ℂ)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero k ?_) ?_
    · exact_mod_cast hρ.ne'
    · exact_mod_cast (hw i₀).ne'
  have hcross : v' j * v i₀ = v j * v' i₀ := by
    refine mul_left_cancel₀ hcoef ?_
    linear_combination v i₀ * h2' - v' i₀ * h1
  field_simp
  linear_combination hcross

/-! ## The two inclusions together -/

/-- **The peripheral spectrum.** For an irreducible matrix of period `h` and a complex number `μ` of
modulus `ρ` (the Perron root, `ρ > 0`, certified by strictly positive left and right eigenvectors),
membership in the spectrum is exactly the condition `μ^h = ρ^h`: the peripheral spectrum is `ρ`
times the group of `h`-th roots of unity. Here `h` is the period at `i₀` and `c` is a cyclic class
map from `i₀`. -/
theorem peripheral_spectrum_eq [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {l z : n → ℝ} {ρ : ℝ} {i₀ : n} {h : ℕ}
    {c : n → ZMod h} (hper : IsPeriod A i₀ h) (hc : IsCyclicClassMap A i₀ h c)
    (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i) (hρ : 0 < ρ)
    (hlA : ∀ j, (l ᵥ* A) j = ρ * l j) (hAz : ∀ i, (A *ᵥ z) i = ρ * z i)
    {μ : ℂ} (hμ : ‖μ‖ = ρ) :
    μ ∈ spectrum ℂ (A.map Complex.ofReal) ↔ μ ^ h = (ρ : ℂ) ^ h := by
  have hρne : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  refine ⟨fun hmem => pow_period_eq_of_mem_spectrum hirr hper hl hρ hlA hmem hμ,
    fun hpow => ?_⟩
  have hωh : (μ / (ρ : ℂ)) ^ h = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero h hρne)]
    exact hpow
  have := mem_spectrum_of_pow_eq_one hirr hper hc hz hAz hωh
  rwa [mul_div_cancel₀ _ hρne] at this

end Matrix
