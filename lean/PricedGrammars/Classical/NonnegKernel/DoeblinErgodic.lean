/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# Doeblin's theorem: a minorised stochastic kernel is uniformly ergodic

Let `P` be a stochastic kernel on an arbitrary index type `ι` (entries in `[0, ∞]`, every row
summing to one) with a whole-space minorisation `(Dn)`: `P^n(i, j) ≥ c 𝔡(j)` for all `i, j`, with
`n ≥ 1`, `c > 0` and `𝔡` a probability on `ι` (`NonnegKernel.IsDoeblin`). Measures are vectors
`μ : ι → [0, ∞]` acted on by the transpose, `(transpose P • μ) j = Σ_i μ i P(i, j)`. Then:
* `P` contracts the total variation distance: after `m` steps the distance of two measures of
  equal finite mass is multiplied by at most `(1 - c)^⌊m/n⌋`;
* `P` has an invariant law, unique among invariant measures of the same finite mass;
* the rows of `P^m` converge to it geometrically, uniformly in the starting index, and so do the
  averages `P^m f` of a bounded function `f`.

## Main results

* `NonnegKernel.tsum_tsub_transpose_smul_le` — one step of a stochastic kernel `Q` with a
  minorant `d(j) ≤ Q(i, j)` multiplies the one-sided distance `Σ_j (μ j - ν j)` of two measures of
  equal finite mass by at most `1 - Σ d`.
* `NonnegKernel.IsDoeblin.tsum_tsub_transpose_pow_smul_le`,
  `NonnegKernel.IsDoeblin.tsum_abs_transpose_pow_smul_le` — the Doeblin contraction by
  `(1 - c)^(m / n)`, one-sided and in the ℓ¹ form; for `P` stochastic and `(Dn)`.
* `NonnegKernel.IsDoeblin.exists_transpose_smul_eq` — an invariant law (a `PMF`).
* `NonnegKernel.IsDoeblin.eq_of_transpose_smul_eq` — two invariant measures of equal finite mass
  are equal; `NonnegKernel.IsDoeblin.mul_le_of_transpose_smul_eq` — an invariant law is at least
  `c 𝔡`.
* `NonnegKernel.IsDoeblin.tsum_pow_apply_tsub_le`, `NonnegKernel.IsDoeblin.tsum_tsub_pow_apply_le`,
  `NonnegKernel.IsDoeblin.tsum_abs_pow_apply_le` — uniform geometric convergence of the rows
  `P^m(i, ·)` to the invariant law, at rate `(1 - c)^(m / n)` (`2 (1 - c)^(m / n)` in ℓ¹).
* `NonnegKernel.IsDoeblin.pow_smul_le_add`, `NonnegKernel.IsDoeblin.le_pow_smul_add` — for `f`
  bounded by `F`, `(P^m • f) i` and `Σ_j π j f j` differ by at most `F (1 - c)^(m / n)`.
* `NonnegKernel.exists_transpose_smul_eq_of_minorant` — a stochastic kernel with a nonzero minorant
  has an invariant law.

## Modeling decisions

* **Stochastic** is the hypothesis `∀ i, ∑' j, P i j = 1`, as in `NonnegKernel.tsum_kestenKernel`;
  no structure is introduced.
* **Total variation in `[0, ∞]`.** The one-sided form `Σ_j (μ j - ν j)` (truncated subtraction)
  is the total variation distance of two laws; the ℓ¹ form `Σ_j ((μ j - ν j) + (ν j - μ j))`,
  twice the total variation distance, is the convention of
  `ENNReal.tendsto_tsum_tsub_add_tsub_of_tendsto`. The contraction statements assume equal finite
  masses `Σ μ = Σ ν ≠ ∞`, without which neither form is a distance of laws.
* **The rate** is `(1 - c)^(m / n)` with natural division, the textbook form; `c ≤ 1` is not
  assumed (it follows from the rows summing to one), and `1 - c` is truncated.
* **Laws** are `PMF ι` where one is produced; the convergence statements take any vector `π` with
  `Σ π = 1` and `transpose P • π = π`, which by uniqueness is the invariant law.
* The index type is arbitrary; no countability is assumed (a law has countable support).

## Scope

No Markov chain, path space or coupling is constructed: the statements are about the powers of
the kernel acting on measures and on bounded functions. Only whole-space minorisations are
treated; small sets, the split chain and the converse (uniform ergodicity implies `(Dn)`) are not.
Periodicity is not discussed. The convergence of `P^m f` is stated for nonnegative bounded `f`.

## References

W. Doeblin, *Éléments d'une théorie générale des chaînes simples constantes de Markoff*, Ann. Sci.
École Norm. Sup. 57 (1940); S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic
Stability*, chapter 16; E. Nummelin, *General Irreducible Markov Chains and Non-negative
Operators*, Cambridge 1984.

## Tags

Doeblin condition, uniform ergodicity, total variation, invariant law, stochastic kernel,
regeneration
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- **Averages against two measures differ by at most the bound times their one-sided
distance**: for `f ≤ F`, `Σ p f ≤ Σ q f + F Σ (p - q)`. -/
theorem tsum_mul_le_tsum_mul_add_mul_tsum_tsub {ι : Type*} (p q f : ι → ℝ≥0∞) {F : ℝ≥0∞}
    (hf : ∀ j, f j ≤ F) :
    ∑' j, p j * f j ≤ ∑' j, q j * f j + F * ∑' j, (p j - q j) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  calc p j * f j ≤ (q j + (p j - q j)) * f j := mul_le_mul_left le_add_tsub _
    _ = q j * f j + (p j - q j) * f j := add_mul _ _ _
    _ ≤ q j * f j + F * (p j - q j) := by
        rw [mul_comm (p j - q j)]
        exact add_le_add_right (mul_le_mul_left (hf j) _) _

/-- A finite `x` with `x ≤ (1 - d) x` and `d ≠ 0` is zero. -/
theorem eq_zero_of_le_one_sub_mul {x d : ℝ≥0∞} (hx : x ≠ ⊤) (hd : d ≠ 0)
    (h : x ≤ (1 - d) * x) : x = 0 := by
  by_contra hx0
  have hlt : (1 - d) * x < 1 * x :=
    ENNReal.mul_lt_mul_left hx0 hx (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hd)
  rw [one_mul] at hlt
  exact absurd h (not_le.2 hlt)

end ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-! ## Mass preservation -/

/-- A stochastic kernel preserves the mass of a measure. -/
theorem tsum_transpose_smul_eq_tsum {P : NonnegKernel ι} (hP : ∀ i, ∑' j, P i j = 1)
    (μ : ι → ℝ≥0∞) : ∑' j, (transpose P • μ) j = ∑' i, μ i := by
  simp only [NonnegKernel.smul_apply, transpose_apply]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun i => by rw [ENNReal.tsum_mul_right, hP, one_mul]

/-- The powers of a stochastic kernel are stochastic. -/
theorem tsum_pow_apply_eq_one {P : NonnegKernel ι} (hP : ∀ i, ∑' j, P i j = 1) (n : ℕ)
    (i : ι) : ∑' j, (P ^ n) i j = 1 := by
  induction n generalizing i with
  | zero => simpa using tsum_one_mul i (fun _ => (1 : ℝ≥0∞))
  | succ n ih =>
    simp only [pow_succ, mul_apply]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left, hP, mul_one]
    exact ih i

/-- The powers of a stochastic kernel preserve the mass of a measure. -/
theorem tsum_transpose_pow_smul_eq_tsum {P : NonnegKernel ι} (hP : ∀ i, ∑' j, P i j = 1)
    (m : ℕ) (μ : ι → ℝ≥0∞) : ∑' j, ((transpose P) ^ m • μ) j = ∑' i, μ i := by
  rw [← transpose_pow]
  exact tsum_transpose_smul_eq_tsum (tsum_pow_apply_eq_one hP m) μ

/-! ## One step: contraction by a minorant -/

/-- A minorant of the rows of a stochastic kernel has mass at most one. -/
theorem tsum_le_one_of_minorant {Q : NonnegKernel ι} (hQ : ∀ i, ∑' j, Q i j = 1)
    {d : ι → ℝ≥0∞} (hd : ∀ i j, d j ≤ Q i j) : ∑' j, d j ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · simp
  · exact (ENNReal.tsum_le_tsum (hd i)).trans (hQ i).le

/-- A kernel with a minorant `d` sends a measure to at least `d` times its mass. -/
theorem mul_tsum_le_transpose_smul {Q : NonnegKernel ι} {d : ι → ℝ≥0∞}
    (hd : ∀ i j, d j ≤ Q i j) (μ : ι → ℝ≥0∞) (j : ι) :
    d j * ∑' i, μ i ≤ (transpose Q • μ) j := by
  rw [NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul_left (hd i j) _

/-- **One step of a stochastic kernel with a minorant contracts the total variation**: for a
stochastic `Q` with `d j ≤ Q i j` at every `i, j` and two measures of equal finite mass,
`Σ_j ((Qᵀμ) j - (Qᵀν) j) ≤ (1 - Σ d) Σ_i (μ i - ν i)`. -/
theorem tsum_tsub_transpose_smul_le {Q : NonnegKernel ι} (hQ : ∀ i, ∑' j, Q i j = 1)
    {d : ι → ℝ≥0∞} (hd : ∀ i j, d j ≤ Q i j) {μ ν : ι → ℝ≥0∞}
    (hsum : ∑' i, μ i = ∑' i, ν i) (hν : ∑' i, ν i ≠ ⊤) :
    ∑' j, ((transpose Q • μ) j - (transpose Q • ν) j) ≤
      (1 - ∑' j, d j) * ∑' i, (μ i - ν i) := by
  set p : ι → ℝ≥0∞ := fun i => μ i - ν i with hp
  set q : ι → ℝ≥0∞ := fun i => ν i - μ i with hq
  set w : ι → ℝ≥0∞ := fun i => min (μ i) (ν i) with hw
  have hμw : μ = w + p := funext fun i => by
    simp only [Pi.add_apply, hw, hp]
    rw [add_comm]
    exact (tsub_add_min).symm
  have hνw : ν = w + q := funext fun i => by
    simp only [Pi.add_apply, hw, hq, min_comm (μ i)]
    rw [add_comm]
    exact (tsub_add_min).symm
  have hwfin : ∑' i, w i ≠ ⊤ :=
    ne_top_of_le_ne_top hν (ENNReal.tsum_le_tsum fun i => min_le_right _ _)
  have hpq : ∑' i, p i = ∑' i, q i := by
    have h1 : ∑' i, w i + ∑' i, p i = ∑' i, w i + ∑' i, q i := by
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
      calc ∑' i, (w i + p i) = ∑' i, μ i := by rw [hμw]; rfl
        _ = ∑' i, ν i := hsum
        _ = ∑' i, (w i + q i) := by rw [hνw]; rfl
    exact (ENNReal.add_right_inj hwfin).1 h1
  set S := ∑' i, p i with hS
  have hSfin : S ≠ ⊤ := by
    rw [hpq]
    exact ne_top_of_le_ne_top hν (ENNReal.tsum_le_tsum fun i => tsub_le_self)
  have hD1 : ∑' j, d j ≤ 1 := tsum_le_one_of_minorant hQ hd
  -- the pointwise bound
  have hstep : ∀ j, (transpose Q • μ) j - (transpose Q • ν) j ≤
      (transpose Q • p) j - d j * S := fun j => by
    have hμj : (transpose Q • μ) j = (transpose Q • w) j + (transpose Q • p) j := by
      conv_lhs => rw [hμw]
      rw [smul_add, Pi.add_apply]
    have hνj : (transpose Q • ν) j = (transpose Q • w) j + (transpose Q • q) j := by
      conv_lhs => rw [hνw]
      rw [smul_add, Pi.add_apply]
    rw [hμj, hνj]
    refine add_tsub_add_le_tsub_left.trans (tsub_le_tsub_left ?_ _)
    rw [hpq]
    exact mul_tsum_le_transpose_smul hd q j
  have hle : ∀ j, d j * S ≤ (transpose Q • p) j := fun j => mul_tsum_le_transpose_smul hd p j
  have hdS : ∑' j, d j * S ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hD1) hSfin
  calc ∑' j, ((transpose Q • μ) j - (transpose Q • ν) j)
      ≤ ∑' j, ((transpose Q • p) j - d j * S) := ENNReal.tsum_le_tsum hstep
    _ = ∑' j, (transpose Q • p) j - ∑' j, d j * S := ENNReal.tsum_sub_of_le hdS hle
    _ = S - (∑' j, d j) * S := by rw [tsum_transpose_smul_eq_tsum hQ, ENNReal.tsum_mul_right]
    _ = (1 - ∑' j, d j) * S := by
        rw [ENNReal.sub_mul fun _ _ => hSfin, one_mul]

/-- **Non-expansion**: the powers of a stochastic kernel do not increase the one-sided total
variation distance of two measures of equal finite mass. -/
theorem tsum_tsub_transpose_pow_smul_le_tsum_tsub {P : NonnegKernel ι}
    (hP : ∀ i, ∑' j, P i j = 1) (m : ℕ) {μ ν : ι → ℝ≥0∞} (hsum : ∑' i, μ i = ∑' i, ν i)
    (hν : ∑' i, ν i ≠ ⊤) :
    ∑' j, (((transpose P) ^ m • μ) j - ((transpose P) ^ m • ν) j) ≤ ∑' i, (μ i - ν i) := by
  induction m generalizing μ ν with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_smul, mul_smul]
    refine (ih (μ := transpose P • μ) (ν := transpose P • ν) ?_ ?_).trans ?_
    · rw [tsum_transpose_smul_eq_tsum hP, tsum_transpose_smul_eq_tsum hP, hsum]
    · rwa [tsum_transpose_smul_eq_tsum hP]
    · have h := tsum_tsub_transpose_smul_le hP (d := 0) (fun _ _ => by simp) hsum hν
      simpa using h

/-! ## The Doeblin contraction -/

namespace IsDoeblin

variable {P : NonnegKernel ι} {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF ι}

/-- The constant of a Doeblin condition on a stochastic kernel is at most one. -/
theorem le_one (hP : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡) : c ≤ 1 := by
  have h := tsum_le_one_of_minorant (tsum_pow_apply_eq_one hP n) (d := fun j => c * 𝔡 j) hD.2.2
  rwa [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] at h

/-- The contraction along the multiples of `n`. Here `P` is stochastic with the Doeblin condition
`(Dn)`, and the two measures have equal finite mass. -/
theorem tsum_tsub_transpose_pow_mul_smul_le (hP : ∀ i, ∑' j, P i j = 1)
    (hD : P.IsDoeblin n c 𝔡) (k : ℕ) {μ ν : ι → ℝ≥0∞} (hsum : ∑' i, μ i = ∑' i, ν i)
    (hν : ∑' i, ν i ≠ ⊤) :
    ∑' j, (((transpose P) ^ (n * k) • μ) j - ((transpose P) ^ (n * k) • ν) j) ≤
      (1 - c) ^ k * ∑' i, (μ i - ν i) := by
  induction k generalizing μ ν with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, mul_smul, mul_smul]
    have hμ' : ∑' i, ((transpose P) ^ n • μ) i = ∑' i, ((transpose P) ^ n • ν) i := by
      rw [tsum_transpose_pow_smul_eq_tsum hP, tsum_transpose_pow_smul_eq_tsum hP, hsum]
    have hν' : ∑' i, ((transpose P) ^ n • ν) i ≠ ⊤ := by
      rwa [tsum_transpose_pow_smul_eq_tsum hP]
    refine (ih hμ' hν').trans ?_
    have hstep := tsum_tsub_transpose_smul_le (tsum_pow_apply_eq_one hP n)
      (d := fun j => c * 𝔡 j) hD.2.2 hsum hν
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, transpose_pow] at hstep
    calc (1 - c) ^ k * ∑' j, (((transpose P) ^ n • μ) j - ((transpose P) ^ n • ν) j)
        ≤ (1 - c) ^ k * ((1 - c) * ∑' i, (μ i - ν i)) := mul_le_mul_right hstep _
      _ = (1 - c) ^ (k + 1) * ∑' i, (μ i - ν i) := by rw [pow_succ, mul_assoc]

/-- **Doeblin's contraction**: for a stochastic kernel with `(Dn)` and two measures of equal finite
mass, `m` steps multiply the one-sided total variation distance by at most `(1 - c)^(m / n)`. -/
theorem tsum_tsub_transpose_pow_smul_le (hP : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡)
    (m : ℕ) {μ ν : ι → ℝ≥0∞} (hsum : ∑' i, μ i = ∑' i, ν i) (hν : ∑' i, ν i ≠ ⊤) :
    ∑' j, (((transpose P) ^ m • μ) j - ((transpose P) ^ m • ν) j) ≤
      (1 - c) ^ (m / n) * ∑' i, (μ i - ν i) := by
  have hm : (transpose P) ^ m = (transpose P) ^ (m % n) * (transpose P) ^ (n * (m / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  rw [hm, mul_smul, mul_smul]
  refine (tsum_tsub_transpose_pow_smul_le_tsum_tsub hP (m % n) ?_ ?_).trans
    (tsum_tsub_transpose_pow_mul_smul_le hP hD (m / n) hsum hν)
  · rw [tsum_transpose_pow_smul_eq_tsum hP, tsum_transpose_pow_smul_eq_tsum hP, hsum]
  · rwa [tsum_transpose_pow_smul_eq_tsum hP]

/-- **Doeblin's contraction, ℓ¹ form**: for a stochastic kernel with `(Dn)` and two measures of
equal finite mass, `m` steps multiply the ℓ¹ distance by at most `(1 - c)^(m / n)`. -/
theorem tsum_abs_transpose_pow_smul_le (hP : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡)
    (m : ℕ) {μ ν : ι → ℝ≥0∞} (hsum : ∑' i, μ i = ∑' i, ν i) (hν : ∑' i, ν i ≠ ⊤) :
    ∑' j, ((((transpose P) ^ m • μ) j - ((transpose P) ^ m • ν) j) +
        (((transpose P) ^ m • ν) j - ((transpose P) ^ m • μ) j)) ≤
      (1 - c) ^ (m / n) * ∑' i, ((μ i - ν i) + (ν i - μ i)) := by
  have hμ : ∑' i, μ i ≠ ⊤ := hsum ▸ hν
  rw [ENNReal.tsum_add, ENNReal.tsum_add, mul_add]
  exact add_le_add (tsum_tsub_transpose_pow_smul_le hP hD m hsum hν)
    (tsum_tsub_transpose_pow_smul_le hP hD m hsum.symm hμ)

end IsDoeblin

/-! ## The invariant law -/

/-- **Regeneration**: a stochastic kernel `Q` with a minorant `d ≤ Q(i, ·)` of nonzero mass has an
invariant law. -/
theorem exists_transpose_smul_eq_of_minorant {Q : NonnegKernel ι} (hQ : ∀ i, ∑' j, Q i j = 1)
    {d : ι → ℝ≥0∞} (hd : ∀ i j, d j ≤ Q i j) (hd0 : ∑' j, d j ≠ 0) :
    ∃ π : ι → ℝ≥0∞, ∑' j, π j = 1 ∧ transpose Q • π = π := by
  set D := ∑' j, d j with hDdef
  have hD1 : D ≤ 1 := tsum_le_one_of_minorant hQ hd
  have hDtop : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hD1
  set R : NonnegKernel ι := fun i j => Q i j - d j with hR
  set A := transpose R with hA
  -- the transposed action of `Q` splits into that of `R` and a regeneration in `d`
  have hsplit : ∀ x : ι → ℝ≥0∞, ∀ j, (transpose Q • x) j = (A • x) j + d j * ∑' i, x i := by
    intro x j
    rw [show (A • x) j = ∑' i, (Q i j - d j) * x i from rfl, NonnegKernel.smul_apply,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun i => ?_
    rw [transpose_apply, ← add_mul, tsub_add_cancel_of_le (hd i j)]
  have hrow : ∀ i, ∑' j, R i j = 1 - D := fun i => by
    rw [show ∑' j, R i j = ∑' j, (Q i j - d j) from rfl,
      ENNReal.tsum_sub_of_le hDtop (hd i), hQ i]
  have hmassA : ∀ x : ι → ℝ≥0∞, ∑' j, (A • x) j = (1 - D) * ∑' i, x i := fun x => by
    simp only [hA, NonnegKernel.smul_apply, transpose_apply]
    rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => by rw [ENNReal.tsum_mul_right, hrow, mul_comm]
  have hmassk : ∀ k : ℕ, ∑' j, (A ^ k • d) j = (1 - D) ^ k * D := fun k => by
    induction k with
    | zero => simp [hDdef]
    | succ k ih => rw [pow_succ', mul_smul, hmassA, ih, pow_succ', mul_assoc]
  refine ⟨fun j => ∑' k : ℕ, (A ^ k • d) j, ?_, ?_⟩
  · rw [ENNReal.tsum_comm]
    simp only [hmassk]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hD1, ENNReal.inv_mul_cancel hd0 hDtop]
  · have hmass : ∑' i, ∑' k : ℕ, (A ^ k • d) i = 1 := by
      rw [ENNReal.tsum_comm]
      simp only [hmassk]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top hD1, ENNReal.inv_mul_cancel hd0 hDtop]
    funext j
    rw [hsplit, hmass, mul_one, smul_tsum]
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [pow_zero, one_smul, pow_succ', mul_smul]
    rw [add_comm]

/-- Two invariant measures of equal finite mass of a stochastic kernel with a minorant of nonzero
mass are equal. -/
theorem eq_of_transpose_smul_eq_of_minorant {Q : NonnegKernel ι} (hQ : ∀ i, ∑' j, Q i j = 1)
    {d : ι → ℝ≥0∞} (hd : ∀ i j, d j ≤ Q i j) (hd0 : ∑' j, d j ≠ 0) {μ ν : ι → ℝ≥0∞}
    (hμ : transpose Q • μ = μ) (hν : transpose Q • ν = ν) (hsum : ∑' i, μ i = ∑' i, ν i)
    (hfin : ∑' i, ν i ≠ ⊤) : μ = ν := by
  have hμfin : ∑' i, μ i ≠ ⊤ := hsum ▸ hfin
  have key : ∀ x y : ι → ℝ≥0∞, transpose Q • x = x → transpose Q • y = y →
      ∑' i, x i = ∑' i, y i → ∑' i, y i ≠ ⊤ → x ≤ y := by
    intro x y hx hy hxy hyfin
    have h := tsum_tsub_transpose_smul_le hQ hd hxy hyfin
    rw [hx, hy] at h
    have hfin' : ∑' i, (x i - y i) ≠ ⊤ :=
      ne_top_of_le_ne_top (hxy ▸ hyfin) (ENNReal.tsum_le_tsum fun i => tsub_le_self)
    have h0 := ENNReal.eq_zero_of_le_one_sub_mul hfin' hd0 h
    intro i
    exact tsub_eq_zero_iff_le.1 (ENNReal.tsum_eq_zero.1 h0 i)
  exact le_antisymm (key μ ν hμ hν hsum hfin) (key ν μ hν hμ hsum.symm hμfin)

/-- A measure invariant under `P` is invariant under every power of `P`. -/
theorem transpose_pow_smul_eq_of_transpose_smul_eq {P : NonnegKernel ι} {μ : ι → ℝ≥0∞}
    (hμ : transpose P • μ = μ) (m : ℕ) : (transpose P) ^ m • μ = μ := by
  induction m with
  | zero => rw [pow_zero, one_smul]
  | succ m ih => rw [pow_succ, mul_smul, hμ, ih]

/-- The row `i` of `P^m` is the image of the point mass at `i`. -/
theorem transpose_pow_smul_pure (P : NonnegKernel ι) (m : ℕ) (i j : ι) :
    ((transpose P) ^ m • (PMF.pure i : ι → ℝ≥0∞)) j = (P ^ m) i j := by
  classical
  rw [NonnegKernel.smul_apply]
  simp only [pow_transpose_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
  exact tsum_ite_eq i _

namespace IsDoeblin

variable {P : NonnegKernel ι} {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF ι}

/-- **Uniqueness of the invariant law**: for a stochastic kernel with the Doeblin condition `(Dn)`,
two invariant measures of equal finite mass are equal. -/
theorem eq_of_transpose_smul_eq (hP : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡)
    {μ ν : ι → ℝ≥0∞} (hμ : transpose P • μ = μ) (hν : transpose P • ν = ν)
    (hsum : ∑' i, μ i = ∑' i, ν i) (hfin : ∑' i, ν i ≠ ⊤) : μ = ν := by
  refine eq_of_transpose_smul_eq_of_minorant (tsum_pow_apply_eq_one hP n)
    (d := fun j => c * 𝔡 j) hD.2.2 ?_ ?_ ?_ hsum hfin
  · rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    exact hD.2.1.ne'
  · rw [transpose_pow]
    exact transpose_pow_smul_eq_of_transpose_smul_eq hμ n
  · rw [transpose_pow]
    exact transpose_pow_smul_eq_of_transpose_smul_eq hν n

/-- **Existence of the invariant law**: a stochastic kernel with the Doeblin condition `(Dn)` has an
invariant law. -/
theorem exists_transpose_smul_eq (hP : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡) :
    ∃ π : PMF ι, transpose P • (π : ι → ℝ≥0∞) = π := by
  have hQ := tsum_pow_apply_eq_one hP n
  have hd0 : ∑' j, c * 𝔡 j ≠ 0 := by
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    exact hD.2.1.ne'
  obtain ⟨π, hπ1, hπ⟩ := exists_transpose_smul_eq_of_minorant hQ (d := fun j => c * 𝔡 j)
    hD.2.2 hd0
  rw [transpose_pow] at hπ
  have hinv : transpose P • π = π := by
    refine eq_of_transpose_smul_eq_of_minorant hQ (d := fun j => c * 𝔡 j) hD.2.2 hd0 ?_ ?_
      ?_ (by rw [hπ1]; exact ENNReal.one_ne_top)
    · rw [transpose_pow, ← mul_smul, ← pow_succ, pow_succ', mul_smul, hπ]
    · rw [transpose_pow, hπ]
    · rw [tsum_transpose_smul_eq_tsum hP]
  exact ⟨⟨π, hπ1 ▸ ENNReal.summable.hasSum⟩, hinv⟩

/-- **An invariant law dominates the minorisation**: `c 𝔡 j ≤ π j` for an invariant `π` of mass one.
Here `P` satisfies the Doeblin condition `(Dn)`. -/
theorem mul_le_of_transpose_smul_eq (hD : P.IsDoeblin n c 𝔡) {π : ι → ℝ≥0∞}
    (hπ : transpose P • π = π) (hπ1 : ∑' i, π i = 1) (j : ι) : c * 𝔡 j ≤ π j := by
  have h := mul_tsum_le_transpose_smul (Q := P ^ n) (d := fun j => c * 𝔡 j) hD.2.2 π j
  rwa [hπ1, mul_one, transpose_pow, transpose_pow_smul_eq_of_transpose_smul_eq hπ] at h

/-! ## Uniform geometric convergence -/

/-- **Uniform geometric convergence, one side**: for a stochastic kernel with the Doeblin condition
`(Dn)` and an invariant law `π`, `Σ_j (P^m(i, j) - π j) ≤ (1 - c)^(m / n)` at every `i`. -/
theorem tsum_pow_apply_tsub_le (hP : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡)
    {π : ι → ℝ≥0∞} (hπ : transpose P • π = π) (hπ1 : ∑' i, π i = 1) (m : ℕ) (i : ι) :
    ∑' j, ((P ^ m) i j - π j) ≤ (1 - c) ^ (m / n) := by
  have h := tsum_tsub_transpose_pow_smul_le hP hD m (μ := (PMF.pure i : ι → ℝ≥0∞)) (ν := π)
    (by rw [PMF.tsum_coe, hπ1]) (by rw [hπ1]; exact ENNReal.one_ne_top)
  rw [transpose_pow_smul_eq_of_transpose_smul_eq hπ] at h
  simp only [transpose_pow_smul_pure P] at h
  refine h.trans (mul_le_of_le_one_right' ?_)
  calc ∑' j, ((PMF.pure i : ι → ℝ≥0∞) j - π j) ≤ ∑' j, (PMF.pure i : ι → ℝ≥0∞) j :=
        ENNReal.tsum_le_tsum fun j => tsub_le_self
    _ = 1 := PMF.tsum_coe _

/-- **Uniform geometric convergence, the other side**: `Σ_j (π j - P^m(i, j)) ≤ (1 - c)^(m / n)` at
every `i`. Here `P` is stochastic with the Doeblin condition `(Dn)` and `π` is an invariant law. -/
theorem tsum_tsub_pow_apply_le (hP : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡)
    {π : ι → ℝ≥0∞} (hπ : transpose P • π = π) (hπ1 : ∑' i, π i = 1) (m : ℕ) (i : ι) :
    ∑' j, (π j - (P ^ m) i j) ≤ (1 - c) ^ (m / n) := by
  have h := tsum_tsub_transpose_pow_smul_le hP hD m (μ := π) (ν := (PMF.pure i : ι → ℝ≥0∞))
    (by rw [PMF.tsum_coe, hπ1]) (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  rw [transpose_pow_smul_eq_of_transpose_smul_eq hπ] at h
  simp only [transpose_pow_smul_pure P] at h
  refine h.trans (mul_le_of_le_one_right' ?_)
  calc ∑' j, (π j - (PMF.pure i : ι → ℝ≥0∞) j) ≤ ∑' j, π j :=
        ENNReal.tsum_le_tsum fun j => tsub_le_self
    _ = 1 := hπ1

/-- **Uniform geometric convergence in ℓ¹**: for a stochastic kernel with the Doeblin condition
`(Dn)` and an invariant law `π`, `Σ_j |P^m(i, j) - π j| ≤ 2 (1 - c)^(m / n)` at every `i`. -/
theorem tsum_abs_pow_apply_le (hP : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡)
    {π : ι → ℝ≥0∞} (hπ : transpose P • π = π) (hπ1 : ∑' i, π i = 1) (m : ℕ) (i : ι) :
    ∑' j, (((P ^ m) i j - π j) + (π j - (P ^ m) i j)) ≤ 2 * (1 - c) ^ (m / n) := by
  rw [ENNReal.tsum_add, two_mul]
  exact add_le_add (tsum_pow_apply_tsub_le hP hD hπ hπ1 m i)
    (tsum_tsub_pow_apply_le hP hD hπ hπ1 m i)

/-- **Convergence of averages, upper side**: for `f ≤ F`,
`(P^m • f) i ≤ Σ_j π j f j + F (1 - c)^(m / n)`, uniformly in `i`. Here `P` is stochastic with the
Doeblin condition `(Dn)` and `π` is an invariant law. -/
theorem pow_smul_le_add (hP : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡)
    {π : ι → ℝ≥0∞} (hπ : transpose P • π = π) (hπ1 : ∑' i, π i = 1) {f : ι → ℝ≥0∞}
    {F : ℝ≥0∞} (hf : ∀ j, f j ≤ F) (m : ℕ) (i : ι) :
    (P ^ m • f) i ≤ ∑' j, π j * f j + F * (1 - c) ^ (m / n) := by
  rw [NonnegKernel.smul_apply]
  exact (ENNReal.tsum_mul_le_tsum_mul_add_mul_tsum_tsub _ _ f hf).trans
    (add_le_add_right (mul_le_mul_right (tsum_pow_apply_tsub_le hP hD hπ hπ1 m i) _) _)

/-- **Convergence of averages, lower side**: for `f ≤ F`,
`Σ_j π j f j ≤ (P^m • f) i + F (1 - c)^(m / n)`, uniformly in `i`. Here `P` is stochastic with the
Doeblin condition `(Dn)` and `π` is an invariant law. -/
theorem le_pow_smul_add (hP : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡)
    {π : ι → ℝ≥0∞} (hπ : transpose P • π = π) (hπ1 : ∑' i, π i = 1) {f : ι → ℝ≥0∞}
    {F : ℝ≥0∞} (hf : ∀ j, f j ≤ F) (m : ℕ) (i : ι) :
    ∑' j, π j * f j ≤ (P ^ m • f) i + F * (1 - c) ^ (m / n) := by
  rw [NonnegKernel.smul_apply]
  exact (ENNReal.tsum_mul_le_tsum_mul_add_mul_tsum_tsub _ _ f hf).trans
    (add_le_add_right (mul_le_mul_right (tsum_tsub_pow_apply_le hP hD hπ hπ1 m i) _) _)

end IsDoeblin

end NonnegKernel

end
