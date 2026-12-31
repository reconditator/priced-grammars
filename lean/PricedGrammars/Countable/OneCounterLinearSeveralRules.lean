/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.AntitoneTsumDecay
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Classical.Convex.SubstochasticDriftAlternative
import PricedGrammars.Classical.NonnegKernel.FosterLyapunov
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Countable.ChargeTiltClasses
import PricedGrammars.Countable.FirstMomentFinishing
import PricedGrammars.Countable.HubFloorRates
import PricedGrammars.Countable.OneCounterStripKernel

/-!
# Linear one-counter laws with several rules per level: finishing and finite expected size

A linear one-counter law with finitely many rules per level finishes at every rule iff every rule
finishes with positive probability and some correction `f` of the level by the index makes the mean
shift of the interior step at most zero: `mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) ≤ f(φ)` at every index `φ`,
with `mp'_φ(1)` the interior drift and `A(φ, ψ)` the mean number of references from index `φ` to
index `ψ`. Its expected size is finite at every rule iff the same holds with strict inequalities.
The mean matrix need not be irreducible, the law need not be strictly positive, and a finite system
of linear inequalities replaces the sign of the drift at one rule per level.

If there is no such `f`, linear duality gives indices that the interior does not leave, on which
the corrected level is a submartingale; the derivation then goes on with positive probability, or
stops after an infinite expected time.

## Main definitions

* `OneCounterPattern.interiorIndexMatrix` — the mean number of references `A(φ, ψ)` of one interior
  step from index `φ` to index `ψ`, summed over the shifts.

## Main results

* `OneCounterPattern.harmonicPart_one_eq_zero_iff_exists_correction`,
  `OneCounterPattern.hasFiniteExpectedSize_iff_exists_correction` — a law-homogeneous law with
  finitely many indices and row sums of the mean matrix at most one: `lim_k M^k 𝟙 = 0`,
  respectively finite expected size, iff at every rule some `M^k 𝟙` is below one and the weak,
  respectively strict, system of inequalities has a solution.
* `OneCounterPattern.isFinishing_iff_exists_correction_of_linear`,
  `OneCounterPattern.hasFiniteExpectedSize_iff_exists_correction_of_linear` — on a linear pattern,
  at a law-homogeneous law: finishing, respectively finite expected size, iff `q(R) ≠ 0` at every
  rule and the system has a solution.
* `OneCounterPattern.isFinishing_iff_interiorDrift_of_linear_unit`,
  `OneCounterPattern.hasFiniteExpectedSize_iff_interiorDrift_of_linear_unit` — on a linear pattern
  with one rule per level, at a law-homogeneous law: iff `q ≠ 0` everywhere and some interior
  production of positive probability is terminal or the drift is at most zero, respectively
  negative.

## Modeling decisions

* **Every rule finishes with positive probability** is written `q(R) ≠ 0`, `q` the extinction
  vector. It is necessary for finishing, and it takes the place of productivity along the support of
  the law; where `q` vanishes at some rule the drift says nothing about that rule.
* The correction `f` is a real vector on the indices; no sign or size is asked of it.
* The statements with row sums at most one speak of the powers of the mean matrix; on a linear
  pattern these are the probabilities of a derivation of height at least `k`.

## Scope

* Patterns with a production of two or more references are covered only through the statements on
  the mean matrix, with a mean number of references at most one at every rule; there
  `lim_k M^k 𝟙 = 0` is sufficient for finishing (`OneCounterPattern.isFinishing_of_correction`) and
  is not claimed to be necessary.
* Finitely many indices; laws that are the same at every interior level.

## Tags

one-counter pattern, probabilistic one-counter automaton, several rules per level, drift,
finishing, expected size
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

universe u v

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ}

/-- **The interior index matrix** `A(φ, ψ) = Σ_p Q(p) Σ_j c_p(j, ψ)`: the mean number of references
of one interior step from index `φ` to index `ψ`, at any shift. An infinite entry of the row reads
`0`; a law has none. -/
def interiorIndexMatrix (O : OneCounterPattern.{u} Φ)
    (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (φ ψ : Φ) : ℝ :=
  open scoped Classical in
  ∑ p, (O.interiorRow Q φ p).toReal *
    ∑ y ∈ (O.interiorMult φ p).support with y.2 = ψ, (O.interiorMult φ p y : ℝ)

theorem interiorIndexMatrix_nonneg (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (φ ψ : Φ) :
    0 ≤ O.interiorIndexMatrix Q φ ψ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

section Finite

variable [Fintype Φ]

/-- **The interior step on a function affine in the level**: for `g(j, ψ) = a + j + f(ψ)`,
`Σ_p Q(p) Σ_{(j,ψ)} c_p(j, ψ) g(j, ψ) = a Σ_ψ A(φ, ψ) + mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ)`. -/
theorem sum_interiorRow_mul_affine (Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞) (φ : Φ)
    (a : ℝ) (f : Φ → ℝ) :
    ∑ p, (O.interiorRow Q φ p).toReal * ∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ) * (a + y.1 + f y.2) =
      a * ∑ ψ, O.interiorIndexMatrix Q φ ψ + O.interiorDrift Q φ +
        ∑ ψ, O.interiorIndexMatrix Q φ ψ * f ψ := by
  classical
  have h : ∀ g : Φ → ℝ, ∑ ψ, O.interiorIndexMatrix Q φ ψ * g ψ =
      ∑ p, (O.interiorRow Q φ p).toReal * ∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ) * g y.2 := fun g => by
    simp only [interiorIndexMatrix, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise (O.interiorMult φ p).support Prod.snd]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr (by ext; simp) fun y hy => ?_
    rw [(Finset.mem_filter.1 hy).2]
  have h1 := h fun _ => 1
  simp only [mul_one] at h1
  rw [h1, h f, interiorDrift, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, mul_comm a, mul_assoc, ← mul_add, ← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

variable {Q : (oneCounter O).ProperLaw}

omit [Fintype Φ] in
/-- The mean matrix at an interior rule on a nonnegative real function, at a law-homogeneous law. -/
theorem meanMatrix_smul_ofReal_interior (hQ : O.IsLawHomogeneous Q) {n : ℕ} (hn : O.nBd ≤ n)
    (φ : Φ) {w : ℕ × Φ → ℝ} (hw : ∀ T, 0 ≤ w T) :
    ((oneCounter O).meanMatrix Q.rows • fun T => ENNReal.ofReal (w T)) (n, φ) =
      ENNReal.ofReal (∑ p, (O.interiorRow Q.rows φ p).toReal *
        ∑ y ∈ (O.interiorMult φ p).support,
          (O.interiorMult φ p y : ℝ) * w (((n : ℤ) + y.1).toNat, y.2)) := by
  have h1 : ∀ p : O.InteriorProduction φ, 0 ≤ ∑ y ∈ (O.interiorMult φ p).support,
      (O.interiorMult φ p y : ℝ) * w (((n : ℤ) + y.1).toNat, y.2) := fun p =>
    Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (hw _)
  rw [meanMatrix_smul_interior hQ hn, ENNReal.ofReal_sum_of_nonneg fun p _ =>
    mul_nonneg ENNReal.toReal_nonneg (h1 p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (show O.interiorRow Q.rows φ p ≠ ⊤ from
      (Q.productionLaw _).apply_ne_top _),
    ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (hw _)]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The rows of the interior index matrix sum to at most one when those of the mean matrix do, at a
law-homogeneous law. -/
theorem sum_interiorIndexMatrix_le_one (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1) (φ : Φ) :
    ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ ≤ 1 := by
  have h := hM (O.nBd, φ)
  have h1 := meanMatrix_smul_ofReal_interior hQ le_rfl φ (w := fun _ => 1) fun _ => zero_le_one
  have h2 := sum_interiorRow_mul_affine (O := O) Q.rows φ 0 fun _ => 1
  have h3 := sum_interiorRow_mul_affine (O := O) Q.rows φ 0 fun _ => 0
  have e : (fun _ : ℕ × Φ => ENNReal.ofReal 1) = 1 := by funext; simp
  rw [e] at h1
  rw [h1, Pi.one_apply, ENNReal.ofReal_le_one] at h
  refine le_trans (le_of_eq ?_) h
  simp only [mul_one, zero_add, add_zero, mul_zero, zero_mul, Finset.sum_const_zero, mul_add,
    Finset.sum_add_distrib] at h2 h3 ⊢
  linarith

omit [Fintype Φ] in
/-- Some constant `C ≥ 0` dominates `|f|` on finitely many indices. -/
theorem exists_abs_le [Finite Φ] (f : Φ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, |f φ| ≤ C :=
  have : Fintype Φ := Fintype.ofFinite Φ
  ⟨∑ φ, |f φ|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun φ =>
    Finset.single_le_sum (f := fun φ => |f φ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ φ)⟩

/-- **The corrected level loses at least `ε` in mean at every interior rule** when
`mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) + ε ≤ f(φ)` and row sums are at most one: with
`W(n, φ) = n + f(φ) + C`, `C ≥ |f|`, `M W + ε ≤ W` at levels `n ≥ n_∂`. Here `M` is the mean matrix
of a law-homogeneous law and `ε ≥ 0`. -/
theorem meanMatrix_smul_correctedLevel_add_le (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1) {f : Φ → ℝ} {C ε : ℝ}
    (hC : ∀ φ, |f φ| ≤ C) (hC0 : 0 ≤ C) (hε : 0 ≤ ε)
    (hf : ∀ φ, O.interiorDrift Q.rows φ + ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ + ε ≤ f φ)
    {n : ℕ} (hn : O.nBd ≤ n) (φ : Φ) :
    ((oneCounter O).meanMatrix Q.rows • fun T : ℕ × Φ => ENNReal.ofReal (T.1 + f T.2 + C)) (n, φ) +
      ENNReal.ofReal ε ≤ ENNReal.ofReal (n + f φ + C) := by
  have hw : ∀ T : ℕ × Φ, 0 ≤ (T.1 : ℝ) + f T.2 + C := fun T => by
    have := (abs_le.1 (hC T.2)).1
    have : (0 : ℝ) ≤ T.1 := Nat.cast_nonneg _
    linarith
  rw [meanMatrix_smul_ofReal_interior hQ hn φ hw, ← ENNReal.ofReal_add _ hε]
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∑ p, (O.interiorRow Q.rows φ p).toReal * ∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ) * ((((n : ℤ) + y.1).toNat : ℝ) + f y.2 + C) =
        ∑ p, (O.interiorRow Q.rows φ p).toReal * ∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ) * ((n + C) + y.1 + f y.2) := by
      refine Finset.sum_congr rfl fun p _ => congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
      have h := O.toNat_add_shift hn (Finsupp.mem_support_iff.1 hy)
      have h' : (((n : ℤ) + y.1).toNat : ℝ) = n + y.1 := by exact_mod_cast h
      rw [h']; ring
    rw [h1, sum_interiorRow_mul_affine]
    have h2 := sum_interiorIndexMatrix_le_one hQ hM φ
    have h3 : (n + C) * ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ ≤ n + C :=
      mul_le_of_le_one_right (by positivity) h2
    have := hf φ
    linarith
  · exact Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (hw _))

/-- **A correction with nonpositive corrected drift makes the powers of the mean matrix vanish**:
law-homogeneous, row sums at most one, at every rule some `M^k 𝟙` below one, and `f` with
`mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) ≤ f(φ)`: `lim_k M^k 𝟙 = 0`. -/
theorem harmonicPart_one_eq_zero_of_correction (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1)
    (hkill : ∀ R, ∃ k, ((oneCounter O).meanMatrix Q.rows ^ k • (1 : ℕ × Φ → ℝ≥0∞)) R < 1)
    {f : Φ → ℝ}
    (hf : ∀ φ, O.interiorDrift Q.rows φ + ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ ≤ f φ) :
    ((oneCounter O).meanMatrix Q.rows).harmonicPart 1 = 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_le f
  refine NonnegKernel.harmonicPart_one_eq_zero_of_lyapunov hM
    (V := fun T : ℕ × Φ => ENNReal.ofReal (T.1 + f T.2 + C)) (fun _ => ENNReal.ofReal_ne_top)
    (fun c hc => ?_) (finite_setOf_fst_lt O.nBd) (fun R hR => ?_) hkill
  · obtain ⟨N, hN⟩ := exists_nat_gt c.toReal
    refine (finite_setOf_fst_lt N).subset fun R hR => ?_
    have h1 : (R.1 : ℝ) + f R.2 + C ≤ c.toReal := by
      rwa [Set.mem_ofPred_eq, ENNReal.ofReal_le_iff_le_toReal hc] at hR
    have h2 := (abs_le.1 (hC R.2)).1
    have : (R.1 : ℝ) < N := by linarith
    exact_mod_cast this
  · have h := meanMatrix_smul_correctedLevel_add_le hQ hM hC hC0 le_rfl (by simpa using hf)
      (not_lt.1 hR) R.2
    simpa using h

/-- **A correction with negative corrected drift bounds the expected size**: law-homogeneous, row
sums at most one, at every rule some `M^k 𝟙` below one, and `f` with
`mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) < f(φ)`: the expected size is finite at every rule. -/
theorem hasFiniteExpectedSize_of_correction (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1)
    (hkill : ∀ R, ∃ k, ((oneCounter O).meanMatrix Q.rows ^ k • (1 : ℕ × Φ → ℝ≥0∞)) R < 1)
    {f : Φ → ℝ}
    (hf : ∀ φ, O.interiorDrift Q.rows φ + ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ < f φ) :
    (oneCounter O).HasFiniteExpectedSize Q.rows := by
  classical
  set M := (oneCounter O).meanMatrix Q.rows with hMdef
  obtain ⟨C, hC0, hC⟩ := exists_abs_le f
  -- a uniform loss at the interior levels
  obtain ⟨ε, hε, hfε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ φ, O.interiorDrift Q.rows φ +
      ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ + ε ≤ f φ := by
    obtain ⟨ε, hε, h⟩ := Finite.exists_pos_le_of_forall_pos fun φ => sub_pos.2 (hf φ)
    exact ⟨ε, hε, fun φ => by linarith [h φ]⟩
  set W : ℕ × Φ → ℝ≥0∞ := fun T => ENNReal.ofReal (T.1 + f T.2 + C) with hW
  have hWint : ∀ R : ℕ × Φ, O.nBd ≤ R.1 → (M • W) R + ENNReal.ofReal ε ≤ W R := fun R hR =>
    meanMatrix_smul_correctedLevel_add_le hQ hM hC hC0 hε.le hfε hR R.2
  -- a finite bound on one step below the interior
  obtain ⟨U, hU⟩ := exists_level_le_add_of_meanMatrix_ne_zero O
  have hWle : ∀ T : ℕ × Φ, W T ≤ ENNReal.ofReal (2 * C + 1) * ((T.1 + 1 : ℕ) : ℝ≥0∞) :=
    fun T => by
      rw [hW, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (abs_le.1 (hC T.2)).2
      have h0 : (0 : ℝ) ≤ T.1 := Nat.cast_nonneg _
      push_cast
      nlinarith [mul_nonneg hC0 h0]
  set B : ℝ≥0∞ := ENNReal.ofReal (2 * C + 1) * ((O.nBd + 1 + 1 * U : ℕ) : ℝ≥0∞) with hB
  have hBT : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  have hWbd : ∀ R : ℕ × Φ, R.1 < O.nBd → (M • W) R ≤ B := fun R hR => by
    have h1 := pow_smul_level_le (hU Q.rows) 1 R
    rw [pow_one] at h1
    calc (M • W) R ≤ (M • fun T : ℕ × Φ =>
          ENNReal.ofReal (2 * C + 1) * ((T.1 + 1 : ℕ) : ℝ≥0∞)) R :=
          NonnegKernel.smul_mono_right M hWle R
      _ = ENNReal.ofReal (2 * C + 1) * (M • fun T : ℕ × Φ => ((T.1 + 1 : ℕ) : ℝ≥0∞)) R := by
          simp only [NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun T => mul_left_comm _ _ _
      _ ≤ B := by
          rw [hB]
          gcongr
          refine h1.trans ((mul_le_of_le_one_right' (hM R)).trans ?_)
          exact_mod_cast (by omega : R.1 + 1 + 1 * U ≤ O.nBd + 1 + 1 * U)
  -- a uniform number of steps with a uniform loss of mass below the interior
  have hanti : ∀ R, Antitone fun k => (M ^ k • (1 : ℕ × Φ → ℝ≥0∞)) R := fun R i j hij =>
    NonnegKernel.IsExcessive.antitone_pow_smul hM hij R
  have hle1 : ∀ k R, (M ^ k • (1 : ℕ × Φ → ℝ≥0∞)) R ≤ 1 := fun k R =>
    (hanti R (Nat.zero_le k)).trans (by simp)
  choose k hk using hkill
  set S : Finset (ℕ × Φ) := Finset.range O.nBd ×ˢ Finset.univ with hS
  set K := S.sup k with hK
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ R : ℕ × Φ, R.1 < O.nBd →
      (M ^ K • (1 : ℕ × Φ → ℝ≥0∞)) R + δ ≤ 1 := by
    have hlt : ∀ R ∈ S, (M ^ K • (1 : ℕ × Φ → ℝ≥0∞)) R < 1 := fun R hR =>
      (hanti R (Finset.le_sup hR)).trans_lt (hk R)
    have hs : S.sup (M ^ K • (1 : ℕ × Φ → ℝ≥0∞)) < 1 :=
      (Finset.sup_lt_iff (by simp)).2 hlt
    refine ⟨1 - S.sup (M ^ K • (1 : ℕ × Φ → ℝ≥0∞)), (tsub_pos_of_lt hs).ne', fun R hR => ?_⟩
    calc _ ≤ S.sup (M ^ K • (1 : ℕ × Φ → ℝ≥0∞)) +
          (1 - S.sup (M ^ K • (1 : ℕ × Φ → ℝ≥0∞))) := by
          gcongr
          exact Finset.le_sup (f := M ^ K • (1 : ℕ × Φ → ℝ≥0∞)) (by simp [hS, hR])
      _ = 1 := add_tsub_cancel_of_le hs.le
  set u : ℕ × Φ → ℝ≥0∞ := ∑ i ∈ Finset.range K, M ^ i • (1 : ℕ × Φ → ℝ≥0∞) with hu
  have huv : ∀ R, u R = ∑ i ∈ Finset.range K, (M ^ i • (1 : ℕ × Φ → ℝ≥0∞)) R := fun R => by
    rw [hu, Finset.sum_apply]
  have huT : ∀ R, u R ≠ ⊤ := fun R => by
    rw [huv]
    exact ENNReal.sum_ne_top.2 fun i _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 i R)
  have hMu : ∀ R, (M • u) R + 1 = u R + (M ^ K • (1 : ℕ × Φ → ℝ≥0∞)) R := fun R => by
    have h1 : (M • u) R = ∑ i ∈ Finset.range K, (M ^ (i + 1) • (1 : ℕ × Φ → ℝ≥0∞)) R := by
      rw [hu, Finset.smul_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [(NonnegKernel.pow_succ_smul M i _).2]
    rw [h1, huv, ← Finset.sum_range_succ, Finset.sum_range_succ']
    simp
  have hMu1 : ∀ R, (M • u) R ≤ u R := fun R => by
    refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 ?_
    rw [hMu R]
    gcongr
    exact hle1 K R
  have hMu2 : ∀ R : ℕ × Φ, R.1 < O.nBd → (M • u) R + δ ≤ u R := fun R hR => by
    have hx : (M ^ K • (1 : ℕ × Φ → ℝ≥0∞)) R ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 K R)
    refine (ENNReal.add_le_add_iff_right hx).1 ?_
    rw [← hMu R, add_assoc]
    gcongr
    rw [add_comm]
    exact hδ R hR
  -- the two together
  obtain ⟨c, hcT, hc⟩ : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ B + ENNReal.ofReal ε ≤ c * δ := by
    have hδT : δ ≠ ⊤ ∨ δ = ⊤ := (em _).symm
    rcases hδT with h | h
    · exact ⟨(B + ENNReal.ofReal ε) / δ,
        ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨hBT, ENNReal.ofReal_ne_top⟩) hδ0,
        (ENNReal.div_mul_cancel hδ0 h).ge⟩
    · exact ⟨1, ENNReal.one_ne_top, by simp [h]⟩
  have hG : ∀ R, ENNReal.ofReal ε + (M • (W + fun S => c * u S)) R ≤ W R + c * u R := fun R => by
    have h1 : (M • (W + fun S => c * u S)) R = (M • W) R + c * (M • u) R := by
      rw [smul_add, Pi.add_apply]
      congr 1
      simp only [NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun T => mul_left_comm _ _ _
    rw [h1]
    by_cases hR : R.1 < O.nBd
    · calc ENNReal.ofReal ε + ((M • W) R + c * (M • u) R)
          ≤ ENNReal.ofReal ε + (B + c * (M • u) R) := by gcongr; exact hWbd R hR
        _ = (B + ENNReal.ofReal ε) + c * (M • u) R := by ring
        _ ≤ c * δ + c * (M • u) R := by gcongr
        _ = c * ((M • u) R + δ) := by ring
        _ ≤ c * u R := by gcongr; exact hMu2 R hR
        _ ≤ _ := le_add_self
    · calc ENNReal.ofReal ε + ((M • W) R + c * (M • u) R)
          = ((M • W) R + ENNReal.ofReal ε) + c * (M • u) R := by ring
        _ ≤ _ := by
          gcongr
          · exact hWint R (not_lt.1 hR)
          · exact hMu1 R
  intro R
  have h := NonnegKernel.potential_le_of_le M (d := fun _ => ENNReal.ofReal ε)
    (y := W + fun S => c * u S) hG R
  rw [potential_const_eq_mul_expectedSize] at h
  intro htop
  rw [htop, ENNReal.mul_top (by simpa using hε)] at h
  exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hcT (huT R)⟩
    (top_le_iff.1 h)

omit [Fintype Φ] in
/-- **A submartingale on indices the interior does not leave**: at a law-homogeneous law, for a set
`C` of indices with `A(φ, ψ) = 0` from `C` to its complement and a real `h` on the rules that is at
most zero at the levels below `n_∂` over `C` and at most its mean under one step at the interior
levels over `C`, the positive part of `h` over `C`, zero elsewhere, lies below its image under the
mean matrix. -/
theorem truncation_le_meanMatrix_smul (hQ : O.IsLawHomogeneous Q) {C : Set Φ}
    [DecidablePred (· ∈ C)]
    (hC : ∀ φ ∈ C, ∀ ψ ∉ C, O.interiorIndexMatrix Q.rows φ ψ = 0) {h : ℕ × Φ → ℝ}
    (hbd : ∀ n, n < O.nBd → ∀ φ ∈ C, h (n, φ) ≤ 0)
    (hint : ∀ n, O.nBd ≤ n → ∀ φ ∈ C, h (n, φ) ≤ ∑ p, (O.interiorRow Q.rows φ p).toReal *
      ∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ) * h (((n : ℤ) + y.1).toNat, y.2)) :
    (fun T : ℕ × Φ => ENNReal.ofReal (if T.2 ∈ C then max (h T) 0 else 0)) ≤
      (oneCounter O).meanMatrix Q.rows •
        fun T : ℕ × Φ => ENNReal.ofReal (if T.2 ∈ C then max (h T) 0 else 0) := by
  classical
  rintro ⟨n, φ⟩
  by_cases hφ : φ ∈ C
  swap
  · simp [hφ]
  by_cases hn : n < O.nBd
  · simp [hφ, hbd n hn φ hφ]
  have hn' := not_lt.1 hn
  have hw : ∀ T : ℕ × Φ, 0 ≤ if T.2 ∈ C then max (h T) 0 else 0 := fun T => by
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  rw [meanMatrix_smul_ofReal_interior hQ hn' φ hw]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [if_pos hφ]
  refine max_le ((hint n hn' φ hφ).trans (Finset.sum_le_sum fun p _ => ?_))
    (Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (hw (_, y.2))))
  rcases (ENNReal.toReal_nonneg (a := O.interiorRow Q.rows φ p)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) h0.le
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hyC : y.2 ∈ C := by
    by_contra hyC
    have h1 := hC φ hφ y.2 hyC
    rw [interiorIndexMatrix, Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
      mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)] at h1
    have h2 := (mul_eq_zero.1 (h1 p (Finset.mem_univ p))).resolve_left h0.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _] at h2
    exact (Finsupp.mem_support_iff.1 hy) (by exact_mod_cast h2 y (by simpa using hy))
  simp only [if_pos hyC]
  exact le_max_left _ _

omit [Fintype Φ] in
/-- A function below its image under a kernel lies below its images under all the powers. -/
theorem le_pow_smul_of_le_smul {K : NonnegKernel (ℕ × Φ)} {w : ℕ × Φ → ℝ≥0∞} (hw : w ≤ K • w)
    (k : ℕ) : w ≤ K ^ k • w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(NonnegKernel.pow_succ_smul K k w).1]
    exact ih.trans (NonnegKernel.smul_mono_right _ hw)

/-- **No correction with nonpositive corrected drift: the powers of the mean matrix do not
vanish.** Law-homogeneous, row sums at most one: if `lim_k M^k 𝟙 = 0`, some `f` has
`mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) ≤ f(φ)` at every index. -/
theorem exists_correction_of_harmonicPart_one_eq_zero (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1)
    (hH : ((oneCounter O).meanMatrix Q.rows).harmonicPart 1 = 0) :
    ∃ f : Φ → ℝ, ∀ φ,
      O.interiorDrift Q.rows φ + ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ ≤ f φ := by
  classical
  set A := O.interiorIndexMatrix Q.rows with hA
  set D := O.interiorDrift Q.rows with hD
  refine (DriftAlternative.exists_le_or_exists_invariant A D).resolve_right ?_
  rintro ⟨z, hz, hzA, hzD⟩
  have hz0 : z ≠ 0 := fun h => by simp [h] at hzD
  have hzs : 0 < ∑ i, z i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
    exact Finset.sum_pos' (fun i _ => hz i)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hz i) (Ne.symm hi)⟩
  -- a closed set of indices with a uniform mean gain `ε`
  set ε := (∑ i, z i * D i) / ∑ i, z i with hεdef
  have hε : 0 < ε := div_pos hzD hzs
  obtain ⟨C, ⟨φ₀, hφ₀⟩, hCA, hC1, f, hf⟩ := DriftAlternative.exists_closed_subsolution
    (d := fun i => D i - ε) (interiorIndexMatrix_nonneg Q.rows)
    (sum_interiorIndexMatrix_le_one hQ hM) hz hz0 hzA (by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hεdef, mul_div_cancel₀ _ hzs.ne', sub_self])
  obtain ⟨F, hF0, hF⟩ := exists_abs_le f
  set B : ℝ := O.downShift + O.upShift + 2 * F + 1 with hB
  have hB1 : 1 ≤ B := by
    have h1 : (0 : ℝ) ≤ O.downShift := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ O.upShift := Nat.cast_nonneg _
    linarith
  set l : ℝ := min 1 ε / B ^ 2 with hl
  have hl0 : 0 < l := by positivity
  have hlB2 : l * B ^ 2 = min 1 ε := by rw [hl]; field_simp
  have hlB : l * B ≤ 1 := by
    have h1 : l * B ≤ l * B ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hl0.le
      nlinarith
    exact h1.trans (hlB2.le.trans (min_le_left _ _))
  set c : ℝ := O.nBd + F with hc
  let h : ℕ × Φ → ℝ := fun T => 1 - Real.exp (-l * (T.1 + f T.2 - c))
  have hV := truncation_le_meanMatrix_smul (h := h) hQ hCA (fun n hn φ _ => ?_)
    fun n hn φ hφ => ?_
  · -- the submartingale lies below the powers applied to the constant one
    obtain ⟨N, hN⟩ := exists_nat_gt (c + F)
    have h1 : ∀ k, (fun T : ℕ × Φ => ENNReal.ofReal (if T.2 ∈ C then max (h T) 0 else 0)) ≤
        (oneCounter O).meanMatrix Q.rows ^ k • (1 : ℕ × Φ → ℝ≥0∞) := fun k =>
      (le_pow_smul_of_le_smul hV k).trans (NonnegKernel.smul_mono_right _ fun T => by
        rw [Pi.one_apply, ENNReal.ofReal_le_one]
        split_ifs
        · exact max_le (sub_le_self _ (Real.exp_pos _).le) zero_le_one
        · exact zero_le_one)
    have h2 := le_iInf (a := ENNReal.ofReal (if φ₀ ∈ C then max (h (N, φ₀)) 0 else 0))
      fun k => h1 k (N, φ₀)
    rw [← NonnegKernel.harmonicPart_apply, hH, Pi.zero_apply, if_pos hφ₀, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at h2
    have h3 : 0 < h (N, φ₀) := by
      have h4 := (abs_le.1 (hF φ₀)).1
      have h5 : -l * ((N : ℝ) + f φ₀ - c) < 0 := by nlinarith
      exact sub_pos.2 (Real.exp_lt_one_iff.2 h5)
    exact absurd ((le_max_left _ _).trans h2) (not_le.2 h3)
  · have h4 := (abs_le.1 (hF φ)).2
    have h5 : (n : ℝ) < O.nBd := by exact_mod_cast hn
    exact sub_nonpos.2 (Real.one_le_exp (by nlinarith))
  · -- one step at an interior level
    set E := Real.exp (-l * (n + f φ - c)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    set a : ℝ := (1 - E * (1 + l ^ 2 * B ^ 2)) / (E * l) - f φ with ha
    have hstep : ∀ p, ∀ y ∈ (O.interiorMult φ p).support,
        E * l * (a + y.1 + f y.2) ≤ h (((n : ℤ) + y.1).toNat, y.2) := fun p y hy => by
      have e1 := O.toNat_add_shift hn (Finsupp.mem_support_iff.1 hy)
      have e2 : (((n : ℤ) + y.1).toNat : ℝ) = n + y.1 := by exact_mod_cast e1
      have b1 : -(O.downShift : ℝ) ≤ y.1 := by
        exact_mod_cast O.neg_downShift_le (Finsupp.mem_support_iff.1 hy)
      have b2 : (y.1 : ℝ) ≤ O.upShift := by
        exact_mod_cast O.le_upShift (Finsupp.mem_support_iff.1 hy)
      have b3 := abs_le.1 (hF φ)
      have b4 := abs_le.1 (hF y.2)
      have b5 : (0 : ℝ) ≤ O.downShift := Nat.cast_nonneg _
      have b6 : (0 : ℝ) ≤ O.upShift := Nat.cast_nonneg _
      set δ : ℝ := y.1 + f y.2 - f φ with hδ
      have hδB : |δ| ≤ B := abs_le.2 ⟨by linarith, by linarith⟩
      have hx : |-l * δ| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_pos hl0]
        exact (mul_le_mul_of_nonneg_left hδB hl0.le).trans hlB
      have hx2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
      have hδ2 : δ ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [(abs_le.1 hδB).1]) (abs_le.1 hδB).2
      have hx3 : Real.exp (-l * δ) ≤ 1 - l * δ + l ^ 2 * B ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hδ2 (sq_nonneg l)]
      have e3 : h (((n : ℤ) + y.1).toNat, y.2) = 1 - E * Real.exp (-l * δ) := by
        simp only [h]
        rw [hE, ← Real.exp_add, e2]
        congr 2
        rw [hδ]; ring
      have e4 : E * l * (a + y.1 + f y.2) = 1 - E * (1 - l * δ + l ^ 2 * B ^ 2) := by
        rw [ha, hδ]; field_simp; ring
      rw [e3, e4]
      have := mul_le_mul_of_nonneg_left hx3 hE0.le
      linarith
    have hsum := sum_interiorRow_mul_affine (O := O) Q.rows φ a f
    rw [hC1 φ hφ, mul_one] at hsum
    have hfφ := hf φ hφ
    have hle : E * l * ∑ p, (O.interiorRow Q.rows φ p).toReal *
        ∑ y ∈ (O.interiorMult φ p).support, (O.interiorMult φ p y : ℝ) * (a + y.1 + f y.2) ≤
        ∑ p, (O.interiorRow Q.rows φ p).toReal * ∑ y ∈ (O.interiorMult φ p).support,
          (O.interiorMult φ p y : ℝ) * h (((n : ℤ) + y.1).toNat, y.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hstep p y hy) (Nat.cast_nonneg _)
    refine le_trans ?_ hle
    rw [hsum]
    have h6 : a + f φ + ε ≤ a + D φ + ∑ ψ, A φ ψ * f ψ := by linarith
    have h7 : E * l * (a + f φ + ε) = 1 - E + E * l * (ε - l * B ^ 2) := by
      rw [ha]; field_simp; ring
    have h8 : 0 ≤ E * l * (ε - l * B ^ 2) := by
      rw [hlB2]
      exact mul_nonneg (by positivity) (sub_nonneg.2 (min_le_right _ _))
    have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ E * l)
    have h10 : h (n, φ) = 1 - E := rfl
    linarith

/-- **No correction with negative corrected drift: infinite expected size.** Law-homogeneous, row
sums at most one: if the expected size is finite at every rule, some `f` has
`mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) < f(φ)` at every index. -/
theorem exists_correction_of_hasFiniteExpectedSize (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1)
    (hfin : (oneCounter O).HasFiniteExpectedSize Q.rows) :
    ∃ f : Φ → ℝ, ∀ φ,
      O.interiorDrift Q.rows φ + ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ < f φ := by
  classical
  set M := (oneCounter O).meanMatrix Q.rows with hMdef
  refine (DriftAlternative.exists_lt_or_exists_invariant (O.interiorIndexMatrix Q.rows)
    (O.interiorDrift Q.rows)).resolve_right ?_
  rintro ⟨z, hz, hz0, hzA, hzD⟩
  obtain ⟨C, ⟨φ₀, hφ₀⟩, hCA, hC1, f, hf⟩ := DriftAlternative.exists_closed_subsolution
    (interiorIndexMatrix_nonneg Q.rows) (sum_interiorIndexMatrix_le_one hQ hM) hz hz0 hzA hzD
  obtain ⟨F, hF0, hF⟩ := exists_abs_le f
  set c : ℝ := O.nBd + F with hc
  let h : ℕ × Φ → ℝ := fun T => T.1 + f T.2 - c
  have hV := truncation_le_meanMatrix_smul (h := h) hQ hCA (fun n hn φ _ => ?_)
    fun n hn φ hφ => ?_
  · obtain ⟨N, hN⟩ := exists_nat_gt (c + F)
    obtain ⟨U, hU⟩ := exists_level_le_add_of_meanMatrix_ne_zero O
    obtain ⟨m, hm⟩ := exists_nat_ge (F + 1)
    set V : ℕ × Φ → ℝ≥0∞ := fun T => ENNReal.ofReal (if T.2 ∈ C then max (h T) 0 else 0)
      with hVdef
    have hVle : ∀ T, V T ≤ (m : ℝ≥0∞) * ((T.1 + 1 : ℕ) : ℝ≥0∞) := fun T => by
      rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 : (0 : ℝ) ≤ T.1 := Nat.cast_nonneg _
      split_ifs
      · refine max_le ?_ (Nat.cast_nonneg _)
        have h4 := (abs_le.1 (hF T.2)).2
        have h5 : (0 : ℝ) ≤ O.nBd := Nat.cast_nonneg _
        simp only [h]
        push_cast
        nlinarith [mul_nonneg hF0 h0, mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ (T.1:ℝ) + 1)]
      · exact Nat.cast_nonneg _
    have h1 : ∀ k, V (N, φ₀) ≤ ((m * (N + 1) + k * (m * U) : ℕ) : ℝ≥0∞) *
        (M ^ k • (1 : ℕ × Φ → ℝ≥0∞)) (N, φ₀) := fun k => by
      calc V (N, φ₀) ≤ (M ^ k • V) (N, φ₀) := le_pow_smul_of_le_smul hV k _
        _ ≤ (M ^ k • fun T : ℕ × Φ => (m : ℝ≥0∞) * ((T.1 + 1 : ℕ) : ℝ≥0∞)) (N, φ₀) :=
            NonnegKernel.smul_mono_right _ hVle _
        _ = (m : ℝ≥0∞) * (M ^ k • fun T : ℕ × Φ => ((T.1 + 1 : ℕ) : ℝ≥0∞)) (N, φ₀) :=
            NonnegKernel.pow_smul_const_mul_apply M k _ _ _
        _ ≤ (m : ℝ≥0∞) * (((N + 1 + k * U : ℕ) : ℝ≥0∞) *
            (M ^ k • (1 : ℕ × Φ → ℝ≥0∞)) (N, φ₀)) := by
            gcongr
            exact pow_smul_level_le (hU Q.rows) k (N, φ₀)
        _ = _ := by
            rw [← mul_assoc, ← Nat.cast_mul]
            congr 2
            ring
    have h2 := ENNReal.iInf_mul_eq_zero_of_antitone
      (x := fun k => (M ^ k • (1 : ℕ × Φ → ℝ≥0∞)) (N, φ₀))
      (fun i j hij => NonnegKernel.IsExcessive.antitone_pow_smul hM hij _) (hfin (N, φ₀))
      (m * (N + 1)) (m * U)
    have h3 : V (N, φ₀) ≤ 0 := h2 ▸ le_iInf fun k => h1 (2 * k)
    rw [nonpos_iff_eq_zero, hVdef] at h3
    simp only [if_pos hφ₀, ENNReal.ofReal_eq_zero] at h3
    have h4 := (abs_le.1 (hF φ₀)).1
    have h5 := (le_max_left _ _).trans h3
    simp only [h] at h5
    linarith
  · have h4 := (abs_le.1 (hF φ)).2
    have h5 : (n : ℝ) < O.nBd := by exact_mod_cast hn
    simp only [h]
    linarith
  · have h1 : ∑ p, (O.interiorRow Q.rows φ p).toReal * ∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ) * h (((n : ℤ) + y.1).toNat, y.2) =
        ∑ p, (O.interiorRow Q.rows φ p).toReal * ∑ y ∈ (O.interiorMult φ p).support,
        (O.interiorMult φ p y : ℝ) * ((n - c) + y.1 + f y.2) := by
      refine Finset.sum_congr rfl fun p _ => congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
      have e1 := O.toNat_add_shift hn (Finsupp.mem_support_iff.1 hy)
      have e2 : (((n : ℤ) + y.1).toNat : ℝ) = n + y.1 := by exact_mod_cast e1
      simp only [h]
      rw [e2]; ring
    rw [h1, sum_interiorRow_mul_affine, hC1 φ hφ, mul_one]
    have := hf φ hφ
    simp only [h]
    linarith

/-- **A correction with nonpositive corrected drift makes a law of mean number of references at most
one finish**, linear or not: law-homogeneous, row sums of the mean matrix at most one, at every rule
some `M^k 𝟙` below one, and `f` with `mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) ≤ f(φ)`. -/
theorem isFinishing_of_correction (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1)
    (hkill : ∀ R, ∃ k, ((oneCounter O).meanMatrix Q.rows ^ k • (1 : ℕ × Φ → ℝ≥0∞)) R < 1)
    {f : Φ → ℝ}
    (hf : ∀ φ, O.interiorDrift Q.rows φ + ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ ≤ f φ) :
    (oneCounter O).IsFinishing Q.rows := by
  funext R
  have h : 1 - (oneCounter O).extinctionVector Q.rows R ≤ 0 := by
    rw [← Pi.zero_apply (M := fun _ => ℝ≥0∞) R,
      ← harmonicPart_one_eq_zero_of_correction hQ hM hkill hf, NonnegKernel.harmonicPart_apply]
    exact le_iInf fun m => (one_sub_extinctionVector_le_meanMatrix_pow_smul Q m R).trans
      (NonnegKernel.smul_mono_right _ (fun _ => tsub_le_self) R)
  refine le_antisymm ?_ (tsub_eq_zero_iff_le.1 (nonpos_iff_eq_zero.1 h))
  rw [extinctionVector_apply_eq_iSup]
  exact iSup_le fun n => by
    have h1 : (1 : ℕ × Φ → ℝ≥0∞) R = (((oneCounter O).generatingMap Q.rows)^[n] 1) R := by
      rw [Function.iterate_fixed (generatingMap_one Q)]
    rw [h1]
    exact ((oneCounter O).generatingMap Q.rows).monotone.iterate n zero_le R

/-- **When the powers of the mean matrix vanish**: at a law-homogeneous law with finitely many
indices and row sums of the mean matrix at most one, `lim_k M^k 𝟙 = 0` iff at every rule some
`M^k 𝟙` is below one and some `f` has `mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) ≤ f(φ)` at every index. -/
theorem harmonicPart_one_eq_zero_iff_exists_correction (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1) :
    ((oneCounter O).meanMatrix Q.rows).harmonicPart 1 = 0 ↔
      (∀ R, ∃ k, ((oneCounter O).meanMatrix Q.rows ^ k • (1 : ℕ × Φ → ℝ≥0∞)) R < 1) ∧
      ∃ f : Φ → ℝ, ∀ φ,
        O.interiorDrift Q.rows φ + ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ ≤ f φ := by
  refine ⟨fun hH => ⟨fun R => ?_, exists_correction_of_harmonicPart_one_eq_zero hQ hM hH⟩,
    fun ⟨hk, f, hf⟩ => harmonicPart_one_eq_zero_of_correction hQ hM hk hf⟩
  rw [← iInf_lt_iff, ← NonnegKernel.harmonicPart_apply, hH]
  exact one_pos

/-- **When the expected size is finite**: at a law-homogeneous law with finitely many indices and
row sums of the mean matrix at most one, the expected size is finite at every rule iff at every
rule some `M^k 𝟙` is below one and some `f` has `mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) < f(φ)` at every
index. -/
theorem hasFiniteExpectedSize_iff_exists_correction (hQ : O.IsLawHomogeneous Q)
    (hM : (oneCounter O).meanMatrix Q.rows • (1 : ℕ × Φ → ℝ≥0∞) ≤ 1) :
    (oneCounter O).HasFiniteExpectedSize Q.rows ↔
      (∀ R, ∃ k, ((oneCounter O).meanMatrix Q.rows ^ k • (1 : ℕ × Φ → ℝ≥0∞)) R < 1) ∧
      ∃ f : Φ → ℝ, ∀ φ,
        O.interiorDrift Q.rows φ + ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ < f φ := by
  refine ⟨fun hfin => ⟨fun R => ?_, exists_correction_of_hasFiniteExpectedSize hQ hM hfin⟩,
    fun ⟨hk, f, hf⟩ => hasFiniteExpectedSize_of_correction hQ hM hk hf⟩
  by_contra hcon
  push Not at hcon
  refine hfin R (top_le_iff.1 ?_)
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, 1 := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ _ := ENNReal.tsum_le_tsum hcon

/-- **The finishing criterion of a linear one-counter law, several rules per level**: on a linear
pattern with finitely many rules per level, a law-homogeneous law finishes at every rule iff every
rule finishes with positive probability and some `f` has
`mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) ≤ f(φ)` at every index. -/
theorem isFinishing_iff_exists_correction_of_linear (hlin : (oneCounter O).RefsBoundedBy 1)
    (hQ : O.IsLawHomogeneous Q) :
    (oneCounter O).IsFinishing Q.rows ↔
      (∀ R, (oneCounter O).extinctionVector Q.rows R ≠ 0) ∧
      ∃ f : Φ → ℝ, ∀ φ,
        O.interiorDrift Q.rows φ + ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ ≤ f φ := by
  rw [isFinishing_iff_harmonicPart_one_eq_zero hlin,
    harmonicPart_one_eq_zero_iff_exists_correction hQ
      (meanMatrix_smul_one_le_of_refsBoundedBy_one hlin Q)]
  simp only [extinctionVector_ne_zero_iff_exists_pow_smul_one_lt_one hlin]

/-- **The expected-size criterion of a linear one-counter law, several rules per level**: on a
linear pattern with finitely many rules per level, a law-homogeneous law has finite expected size at
every rule iff every rule finishes with positive probability and some `f` has
`mp'_φ(1) + Σ_ψ A(φ, ψ) f(ψ) < f(φ)` at every index. -/
theorem hasFiniteExpectedSize_iff_exists_correction_of_linear
    (hlin : (oneCounter O).RefsBoundedBy 1) (hQ : O.IsLawHomogeneous Q) :
    (oneCounter O).HasFiniteExpectedSize Q.rows ↔
      (∀ R, (oneCounter O).extinctionVector Q.rows R ≠ 0) ∧
      ∃ f : Φ → ℝ, ∀ φ,
        O.interiorDrift Q.rows φ + ∑ ψ, O.interiorIndexMatrix Q.rows φ ψ * f ψ < f φ := by
  rw [hasFiniteExpectedSize_iff_exists_correction hQ
      (meanMatrix_smul_one_le_of_refsBoundedBy_one hlin Q)]
  simp only [extinctionVector_ne_zero_iff_exists_pow_smul_one_lt_one hlin]

end Finite

section OneRule

variable {O : OneCounterPattern.{u} Unit} {Q : (oneCounter O).ProperLaw}

/-- At one rule per level, on a linear pattern, the entry of the interior index matrix is at most
one, and below one iff some interior production of positive probability is terminal. -/
theorem interiorIndexMatrix_unit_lt_one_iff (hlin : (oneCounter O).RefsBoundedBy 1) :
    O.interiorIndexMatrix Q.rows () () ≤ 1 ∧ (O.interiorIndexMatrix Q.rows () () < 1 ↔
      ∃ p : O.InteriorProduction (), O.interiorRow Q.rows () p ≠ 0 ∧ O.interiorMult () p = 0) := by
  have hq : ∀ p, O.interiorRow Q.rows () p ≠ ⊤ := fun p => (Q.productionLaw _).apply_ne_top _
  have hsum : ∑ p, (O.interiorRow Q.rows () p).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun p _ => hq p, sum_interiorRow_eq_one, ENNReal.toReal_one]
  have hA : O.interiorIndexMatrix Q.rows () () =
      ∑ p, (O.interiorRow Q.rows () p).toReal * ((O.interiorMult () p).degree : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
    rw [Finsupp.degree_apply, Nat.cast_sum]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hdiff : 1 - O.interiorIndexMatrix Q.rows () () = ∑ p,
      (O.interiorRow Q.rows () p).toReal * (1 - ((O.interiorMult () p).degree : ℝ)) := by
    simp only [hA, mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  have hdeg : ∀ p : O.InteriorProduction (), (O.interiorMult () p).degree ≤ 1 := fun p => by
    have h1 := hlin (O.nBd, ()) (O.interiorProd le_rfl p)
    have h2 := O.sum_interiorMultAt le_rfl p (fun _ => 1)
    simp only [mul_one] at h2
    rw [refCount, mult_interiorProd, Finsupp.degree_apply] at h1
    rw [Finsupp.degree_apply]
    have h3 : ((∑ y ∈ (O.interiorMult () p).support, O.interiorMult () p y : ℕ) : ℝ≥0∞) ≤ 1 := by
      push_cast
      rw [← h2]
      exact_mod_cast h1
    exact_mod_cast h3
  have hterm : ∀ p : O.InteriorProduction (),
      0 ≤ (O.interiorRow Q.rows () p).toReal * (1 - ((O.interiorMult () p).degree : ℝ)) :=
    fun p => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (by exact_mod_cast hdeg p))
  refine ⟨sub_nonneg.1 (hdiff ▸ Finset.sum_nonneg fun p _ => hterm p), ?_⟩
  rw [← sub_pos, hdiff, Finset.sum_pos_iff_of_nonneg fun p _ => hterm p]
  constructor
  · rintro ⟨p, -, hp⟩
    refine ⟨p, fun h0 => by simp [h0] at hp, (Finsupp.degree_eq_zero_iff _).1 ?_⟩
    by_contra hne
    have h1 : (O.interiorMult () p).degree = 1 :=
      le_antisymm (hdeg p) (Nat.one_le_iff_ne_zero.2 hne)
    simp [h1] at hp
  · rintro ⟨p, hp, h0⟩
    refine ⟨p, Finset.mem_univ p, ?_⟩
    simp [h0, ENNReal.toReal_pos hp (hq p)]

/-- **The finishing criterion at one rule per level, with no irreducibility**: on a linear pattern
with one rule per level, a law-homogeneous law finishes at every rule iff every rule finishes with
positive probability and some interior production of positive probability is terminal or the
interior drift `mp'(1)` is at most zero. -/
theorem isFinishing_iff_interiorDrift_of_linear_unit (hlin : (oneCounter O).RefsBoundedBy 1)
    (hQ : O.IsLawHomogeneous Q) :
    (oneCounter O).IsFinishing Q.rows ↔
      (∀ R, (oneCounter O).extinctionVector Q.rows R ≠ 0) ∧
      ((∃ p : O.InteriorProduction (), O.interiorRow Q.rows () p ≠ 0 ∧ O.interiorMult () p = 0) ∨
        O.interiorDrift Q.rows () ≤ 0) := by
  obtain ⟨hA1, hA⟩ := interiorIndexMatrix_unit_lt_one_iff (Q := Q) hlin
  rw [isFinishing_iff_exists_correction_of_linear hlin hQ, ← hA]
  refine and_congr_right fun _ => ⟨fun ⟨f, hf⟩ => ?_, fun h => ?_⟩
  · refine or_iff_not_imp_left.2 fun hn => ?_
    have := hf ()
    rw [Fintype.sum_unique, le_antisymm hA1 (not_lt.1 hn)] at this
    linarith
  · rcases h with h | h
    · refine ⟨fun _ => O.interiorDrift Q.rows () / (1 - O.interiorIndexMatrix Q.rows () ()),
        fun φ => le_of_eq ?_⟩
      have h1 := (sub_pos.2 h).ne'
      rw [Fintype.sum_unique]
      change O.interiorDrift Q.rows () + O.interiorIndexMatrix Q.rows () () * _ = _
      field_simp
      ring
    · exact ⟨fun _ => 0, fun φ => by simpa using h⟩

/-- **The expected-size criterion at one rule per level, with no irreducibility**: on a linear
pattern with one rule per level, a law-homogeneous law has finite expected size at every rule iff
every rule finishes with positive probability and some interior production of positive probability
is terminal or the interior drift `mp'(1)` is negative. -/
theorem hasFiniteExpectedSize_iff_interiorDrift_of_linear_unit
    (hlin : (oneCounter O).RefsBoundedBy 1) (hQ : O.IsLawHomogeneous Q) :
    (oneCounter O).HasFiniteExpectedSize Q.rows ↔
      (∀ R, (oneCounter O).extinctionVector Q.rows R ≠ 0) ∧
      ((∃ p : O.InteriorProduction (), O.interiorRow Q.rows () p ≠ 0 ∧ O.interiorMult () p = 0) ∨
        O.interiorDrift Q.rows () < 0) := by
  obtain ⟨hA1, hA⟩ := interiorIndexMatrix_unit_lt_one_iff (Q := Q) hlin
  rw [hasFiniteExpectedSize_iff_exists_correction_of_linear hlin hQ, ← hA]
  refine and_congr_right fun _ => ⟨fun ⟨f, hf⟩ => ?_, fun h => ?_⟩
  · refine or_iff_not_imp_left.2 fun hn => ?_
    have := hf ()
    rw [Fintype.sum_unique, le_antisymm hA1 (not_lt.1 hn)] at this
    linarith
  · rcases h with h | h
    · refine ⟨fun _ => (O.interiorDrift Q.rows () + 1) /
        (1 - O.interiorIndexMatrix Q.rows () ()), fun φ => ?_⟩
      have h1 := sub_pos.2 h
      rw [Fintype.sum_unique]
      change O.interiorDrift Q.rows () + O.interiorIndexMatrix Q.rows () () * _ < _
      have h2 : (O.interiorDrift Q.rows () + 1) / (1 - O.interiorIndexMatrix Q.rows () ()) *
        (1 - O.interiorIndexMatrix Q.rows () ()) = O.interiorDrift Q.rows () + 1 :=
        div_mul_cancel₀ _ h1.ne'
      linarith
    · exact ⟨fun _ => 0, fun φ => by simpa using h⟩

end OneRule

end OneCounterPattern

end PricedGrammars

end
