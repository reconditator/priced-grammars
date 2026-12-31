/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.LeastShareScale
public import PricedGrammars.Witness.CountableBlockClimbWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealOfRealDiv
import PricedGrammars.Classical.Analysis.GeometricLimit
import PricedGrammars.Classical.Analysis.SqrtExponentBounds
import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.PointMassAction
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.GlobalRateFactorization
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.ThresholdRate

/-!
# The rates of the block climb

The block climb `CountableSkeleton.BlockClimbWitness.blockLaw` (`R_0 → ⟨G_1⟩ | a`,
`G_j → ⟨D_{j,0}⟩ | ⟨G_{j+1}⟩ | a`, the doubling blocks `D_{j,i}` of height `j²` growing by `3/2`
per level, each exit `D_{j,j²} → ⟨R_0⟩ | a` killing the block by `kp_j = (2/3)^{j²}`) finishes;
here its rates are computed. Its mean matrix is irreducible. Paths that climb to `G_j` and stay
in block `j` make the generation means grow at rate `3/2`, so the liminf rate, the global rate
and the bounded spectral radius are all `3/2`, and the global rate is attained. Each excursion
from `R_0` returns with mass `1/2`, and the returns through block `j` have mass `(3/8)·4^{1−j}` at
length about `j²`, so the local rate is one and the mean matrix is R-transient; the block growth
rate at `R_0` is `3/2`. No bounded nonzero vector `u ≥ 0` has `u ≤ M_Q u`, so the bounded
Collatz–Wielandt number is one. The block exits have row sums `kp_j → 0`, so over bounded
vectors bounded away from zero the lower brackets have supremum zero. The charge `(2/3)^i` on the
productions of `D_{j,i}` (and `1` on those of `R_0` and the `G_j`) is path-divergent and has a
dial vector at every share scale above one, so the least share scale at path-divergent charges is
one: strictly below the liminf rate.

## Main definitions

* `CountableSkeleton.BlockClimbWitness.returnBound` — the vector `1, 2/3, (2/3)^i` bounding the
  first passages to `R_0`.
* `CountableSkeleton.BlockClimbWitness.unitDial` — a dial vector of the unit charge at `3/2`.
* `CountableSkeleton.BlockClimbWitness.blockCharge` — the charge `(2/3)^i` at `D_{j,i}`, `1`
  elsewhere.
* `CountableSkeleton.BlockClimbWitness.exitDistance` — the number of steps to the next visit of
  `R_0` or the climb.

## Main results

* `CountableSkeleton.BlockClimbWitness.isIrreducible_meanMatrix` — the mean matrix is irreducible.
* `CountableSkeleton.BlockClimbWitness.localRate_eq_one`,
  `CountableSkeleton.BlockClimbWitness.firstReturnMass_root`,
  `CountableSkeleton.BlockClimbWitness.isRTransient` — the local rate is one at every rule, the
  first-return mass at `R_0` is `1/2`, and the mean matrix is R-transient at every rule.
* `CountableSkeleton.BlockClimbWitness.rates_eq_three_halves` — the liminf rate and the global
  rate at every rule, and the bounded spectral radius, are `3/2`;
  `CountableSkeleton.BlockClimbWitness.isGlobalRateAttained` — the global rate is attained at
  every rule; `CountableSkeleton.BlockClimbWitness.blockGrowthRate_root` — the block growth rate at
  `R_0` is `3/2`.
* `CountableSkeleton.BlockClimbWitness.boundedCollatzWielandt_eq_one` — the bounded
  Collatz–Wielandt number is one at every rule.
* `CountableSkeleton.BlockClimbWitness.iSup_iInf_smul_div_eq_zero`,
  `CountableSkeleton.BlockClimbWitness.iSup_iInf_shareScale_lawFamily_sub_eq_zero` — at every
  charge, the supremum of the lower brackets over bounded solved charges bounded below by a
  positive constant is zero.
* `CountableSkeleton.BlockClimbWitness.pathDivergentChargeClass_blockCharge`,
  `CountableSkeleton.BlockClimbWitness.discountedExpectedCharge_blockCharge_ne_top` — the block
  charge is path-divergent and its discounted expected charge is finite at every share scale in
  `(1, ∞)`; `CountableSkeleton.BlockClimbWitness.leastShareScale_pathDivergentChargeClass` — the
  least share scale at path-divergent charges is one;
  `CountableSkeleton.BlockClimbWitness.boundedCollatzWielandt_eq_leastShareScale_lt` —
  `ρ_1c = 𝔰*_{PD} = 1 < 3/2`, the liminf rate.
* `CountableSkeleton.BlockClimbWitness.isCell5` — the law lies in cell 5 (global rate above one at
  every rule, finishing); with `CountableSkeleton.BlockClimbWitness.isRTransient` it is an
  R-transient law of cell 5.

## Modeling decisions

* Lower bounds on the powers of the mean matrix are read along explicit paths
  (`CountableSkeleton.BlockClimbWitness.pow_smul_root_ge`); the growth rates follow because a loss
  `A^{⌊√n⌋}` is subexponential (`Real.eventually_pow_sqrt_le_pow`).
* Upper bounds come from vectors: the excessive certificate of the block climb, the return bound
  (first passages, by `NonnegKernel.evalENNReal_firstPassageSeries_mul_le`), the row sums (the
  bounded spectral radius) and dial vectors (the discounted expected charge is the least
  supersolution).
* The block growth rate is read from the global rate through
  `CountableSkeleton.globalRate_eq_max_of_pow_smul_ne_top`, the generation means being finite.
* The charges on the productions of `R_0` and the `G_j` are `1` in the block charge.

## Scope

A witness: one grammar and one law. The value of `Σ_k (2/3)^k (M_Q^k 𝟙)(R_0)` and the values of
the discounted expected charge of the block charge at particular share scales are not computed:
only their finiteness is proved. Whether the least share scale at path-divergent charges is
attained is not settled here.

## Tags

witness, countable skeleton, global rate, local rate, R-transience, Collatz–Wielandt, threshold
rate, path divergence, least share scale
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BlockClimbWitness

open BlockRule

/-! ### Powers of the mean matrix, one step at a time -/

section Steps

variable (y : BlockRule → ℝ≥0∞)

theorem pow_succ_smul_root (n : ℕ) :
    (blockSkeleton.meanMatrix blockLaw.rows ^ (n + 1) • y) root =
      ENNReal.ofReal (3 / 4) * (blockSkeleton.meanMatrix blockLaw.rows ^ n • y) (gate 0) := by
  rw [(NonnegKernel.pow_succ_smul _ n y).2, smul_apply_root]

theorem pow_succ_smul_gate (n j : ℕ) :
    (blockSkeleton.meanMatrix blockLaw.rows ^ (n + 1) • y) (gate j) =
      ENNReal.ofReal (1 / 2) * (blockSkeleton.meanMatrix blockLaw.rows ^ n • y) (block j 0) +
        ENNReal.ofReal (1 / 4) * (blockSkeleton.meanMatrix blockLaw.rows ^ n • y) (gate (j + 1))
            := by
  rw [(NonnegKernel.pow_succ_smul _ n y).2, smul_apply_gate]

/-- Inside a block the powers of the mean matrix of the block climb multiply by `3/2` per level. -/
theorem pow_smul_block (j m : ℕ) : ∀ (i : ℕ) (h : i + m ≤ (j + 1) ^ 2),
    (blockSkeleton.meanMatrix blockLaw.rows ^ m • y) (block j ⟨i, by omega⟩) =
      ENNReal.ofReal ((3 / 2) ^ m) * y (block j ⟨i + m, by omega⟩) := by
  induction m with
  | zero => intro i h; simp
  | succ m ih =>
    intro i h
    rw [(NonnegKernel.pow_succ_smul _ m y).2,
      smul_apply_block_lt _ (show ((⟨i, by omega⟩ : Fin _) : ℕ) < (j + 1) ^ 2 by
        change i < _; omega)]
    have e := ih (i + 1) (by omega)
    have hfin : (⟨i + 1 + m, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) = ⟨i + (m + 1), by omega⟩ :=
      Fin.ext (by simp only; omega)
    change ENNReal.ofReal (3 / 2) * (blockSkeleton.meanMatrix blockLaw.rows ^ m • y)
      (block j ⟨i + 1, by omega⟩) = _
    rw [e, hfin, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), pow_succ' (3 / 2 : ℝ) m]

/-- Along the climb the powers of the mean matrix of the block climb lose at most a factor `1/4` per
rule. -/
theorem pow_smul_gate_ge (m : ℕ) : ∀ (k j : ℕ),
    ENNReal.ofReal ((1 / 4) ^ k) * (blockSkeleton.meanMatrix blockLaw.rows ^ m • y) (gate (j + k)) ≤
      (blockSkeleton.meanMatrix blockLaw.rows ^ (m + k) • y) (gate j) := by
  intro k
  induction k with
  | zero => intro j; simp
  | succ k ih =>
    intro j
    rw [show m + (k + 1) = m + k + 1 from rfl, pow_succ_smul_gate]
    refine le_trans ?_ le_add_self
    calc ENNReal.ofReal ((1 / 4) ^ (k + 1)) *
          (blockSkeleton.meanMatrix blockLaw.rows ^ m • y) (gate (j + (k + 1)))
        = ENNReal.ofReal (1 / 4) * (ENNReal.ofReal ((1 / 4) ^ k) *
          (blockSkeleton.meanMatrix blockLaw.rows ^ m • y) (gate (j + 1 + k))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← pow_succ',
            show j + 1 + k = j + (k + 1) by omega]
      _ ≤ _ := mul_le_mul_right (ih (j + 1)) _

/-- **A path into a block**: from `R_0` up the climb to `G_{j+1}`, into the block and `i` steps on:
`(M^{i+j+2} y)(R_0) ≥ (3/8)·(1/4)^j·(M^i y)(D_{j+1,0})` at every vector `y`, `M` the mean matrix of
the block climb. -/
theorem pow_smul_root_ge (i j : ℕ) :
    ENNReal.ofReal (3 / 8 * (1 / 4) ^ j) * (blockSkeleton.meanMatrix blockLaw.rows ^ i • y) (block j
        0) ≤
      (blockSkeleton.meanMatrix blockLaw.rows ^ (i + 1 + j + 1) • y) root := by
  rw [pow_succ_smul_root]
  have h1 := pow_smul_gate_ge y (i + 1) j 0
  rw [zero_add, pow_succ_smul_gate] at h1
  calc ENNReal.ofReal (3 / 8 * (1 / 4) ^ j) *
        (blockSkeleton.meanMatrix blockLaw.rows ^ i • y) (block j 0)
      = ENNReal.ofReal (3 / 4) * (ENNReal.ofReal ((1 / 4) ^ j) * (ENNReal.ofReal (1 / 2) *
          (blockSkeleton.meanMatrix blockLaw.rows ^ i • y) (block j 0))) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ _ := mul_le_mul_right ((mul_le_mul_right le_self_add _).trans h1) _

end Steps

/-! ### The local rate, the first-return mass and the R-class -/

/-- **One mean matrix class**: the mean matrix of the law of the block climb is irreducible. -/
theorem isIrreducible_meanMatrix : (blockSkeleton.meanMatrix blockLaw.rows).IsIrreducible := by
  rw [isIrreducible_meanMatrix_iff isPositiveLaw_blockLaw]
  intro R S
  have hcyc : Relation.TransGen blockSkeleton.Refs root root :=
    Relation.TransGen.head' ⟨(0 : Fin 2), by rw [mult_root_zero]; simp⟩
      (mem_component root (gate 0)).2
  exact (Relation.TransGen.trans_right (mem_component root R).2 hcyc).trans_left
    (mem_component root S).1

theorem exitShare_mul (j : ℕ) : (3 / 2 : ℝ) ^ ((j + 1) ^ 2) * exitShare j = 1 := by
  unfold exitShare; rw [← mul_pow]; norm_num

/-- **A first return through block `j`**: `M^{(j+1)² + j + 3}(R_0, R_0) ≥ (3/8)·(1/4)^j`, `M` the
mean matrix of the block climb. -/
theorem pow_apply_root_root_ge (j : ℕ) :
    ENNReal.ofReal (3 / 8 * (1 / 4) ^ j) ≤
      (blockSkeleton.meanMatrix blockLaw.rows ^ ((j + 1) ^ 2 + 1 + 1 + j + 1)) root root := by
  set e : BlockRule → ℝ≥0∞ := fun T => if T = root then 1 else 0
  have hblock : (blockSkeleton.meanMatrix blockLaw.rows ^ ((j + 1) ^ 2 + 1) • e) (block j 0) = 1
      := by
    rw [(NonnegKernel.pow_succ_smul _ _ e).1]
    have h := pow_smul_block (blockSkeleton.meanMatrix blockLaw.rows • e) j ((j + 1) ^ 2) 0
      (by omega)
    have hl : (⟨0 + (j + 1) ^ 2, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) = lastLevel j :=
      Fin.ext (by simp [lastLevel])
    change (blockSkeleton.meanMatrix blockLaw.rows ^ ((j + 1) ^ 2) •
      (blockSkeleton.meanMatrix blockLaw.rows • e)) (block j ⟨0, by omega⟩) = 1
    rw [h, hl, smul_apply_block_last]
    simp only [e, if_pos rfl, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity), exitShare_mul, ENNReal.ofReal_one]
  have := pow_smul_root_ge e ((j + 1) ^ 2 + 1) j
  rwa [hblock, mul_one, NonnegKernel.smul_ite_eq_apply] at this

/-- **The local rate of the block climb at `R_0` is at least one**: the first returns through block
`j` have mass `(3/8)·4^{−j}` at length about `j²`. -/
theorem one_le_localRate_root : 1 ≤ blockSkeleton.localRate blockLaw.rows root := by
  rw [localRate_eq, NonnegKernel.convergenceNorm]
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · exact bot_le
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  set c := b.toReal with hc
  have hc0 : 0 < c := ENNReal.toReal_pos hb0 hbt
  have hc1 : c < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hb
    simpa using this
  have hcinv : 1 < c⁻¹ := one_lt_inv₀ hc0 |>.2 hc1
  obtain ⟨K0, hK0⟩ := eventually_atTop.1
    (Real.eventually_pow_sqrt_le_pow (A := 16) (by norm_num) hcinv)
  refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.2 fun N => ?_)
    (by isBoundedDefault)
  set j := N + K0 with hj
  set L := (j + 1) ^ 2 with hL
  have hjL : j ≤ L := by rw [hL]; nlinarith
  refine ⟨L + 1 + 1 + j + 1, by omega, ?_⟩
  have hreal : c ^ (L + 1 + 1 + j + 1) ≤ 3 / 8 * (1 / 4) ^ j := by
    have h16 := hK0 L (by omega)
    rw [hL, Nat.sqrt_eq'] at h16
    have h1 : c ^ (L + 1 + 1 + j + 1) ≤ c ^ L :=
      pow_le_pow_of_le_one hc0.le hc1.le (by omega)
    have h2 : c ^ L * c⁻¹ ^ L = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc0.ne', one_pow]
    have h3 : c ^ L * 16 ^ (j + 1) ≤ 1 :=
      h2 ▸ mul_le_mul_of_nonneg_left h16 (pow_nonneg hc0.le _)
    have h4 : (3 / 8 * (1 / 4) ^ j : ℝ) * 16 ^ (j + 1) = 6 * 4 ^ j := by
      rw [pow_succ, show (16 : ℝ) = 4 * 4 by norm_num, mul_pow, one_div, inv_pow]
      field_simp; ring
    have h5 : (1 : ℝ) ≤ 6 * 4 ^ j := by
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := j)]
    refine h1.trans (le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 16 ^ (j + 1) by positivity))
    rw [h4]; exact h3.trans h5
  have hpath := pow_apply_root_root_ge j
  calc b = ENNReal.ofReal c := (ENNReal.ofReal_toReal hbt).symm
    _ = (ENNReal.ofReal c ^ (L + 1 + 1 + j + 1)) ^ (1 / ((L + 1 + 1 + j + 1 : ℕ) : ℝ)) := by
        rw [one_div, ENNReal.pow_rpow_inv_natCast (by omega)]
    _ ≤ _ := ENNReal.rpow_le_rpow (by
        rw [← ENNReal.ofReal_pow hc0.le]
        exact (ENNReal.ofReal_le_ofReal hreal).trans hpath) (by positivity)

/-- **The local rate is one at every rule** of the block climb. -/
theorem localRate_eq_one (R : BlockRule) : blockSkeleton.localRate blockLaw.rows R = 1 := by
  rw [localRate_eq, isIrreducible_meanMatrix.convergenceNorm_eq R root, ← localRate_eq]
  exact le_antisymm (NonnegKernel.convergenceNorm_le_one (pow_meanMatrix_apply_self_le_one root))
    one_le_localRate_root

/-- **The return bound**: `1` at `R_0`, `2/3` on the climb, `(2/3)^i` at `D_{j,i}`; the mean
matrix does not increase it. -/
def returnBound : BlockRule → ℝ≥0∞
  | root => 1
  | gate _ => ENNReal.ofReal (2 / 3)
  | block _ i => ENNReal.ofReal ((2 / 3) ^ (i : ℕ))

theorem smul_returnBound_le (R : BlockRule) :
    1 * (blockSkeleton.meanMatrix blockLaw.rows • returnBound) R ≤ returnBound R := by
  rw [one_mul]
  cases R with
  | root =>
    rw [smul_apply_root]
    simp only [returnBound]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  | gate j =>
    rw [smul_apply_gate]
    simp only [returnBound, Fin.val_zero, pow_zero]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  | block j i =>
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · rw [smul_apply_block_lt _ h]
      simp only [returnBound]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [pow_succ]; ring))
    · have hi : i = lastLevel j := by
        ext; simp only [lastLevel, Fin.val_last]; omega
      subst hi
      rw [smul_apply_block_last]
      simp only [returnBound, mul_one, exitShare, lastLevel, Fin.val_last]
      exact le_rfl

/-- **The first-return mass of the block climb at `R_0` is `1/2`**: an excursion climbs to `G_j`
with mass `(3/4)·4^{1−j}`, enters its block with mass `1/2` and comes back with mass exactly one. -/
theorem firstReturnMass_root : blockSkeleton.firstReturnMass blockLaw.rows root = 2⁻¹ := by
  set K := blockSkeleton.meanMatrix blockLaw.rows
  obtain ⟨x, hx_def⟩ : ∃ x, x = NonnegKernel.firstPassageVector K root 1 := ⟨_, rfl⟩
  have hx : ∀ i, i ≠ root → x i = (K • x) i := fun i hi => by
    rw [hx_def, NonnegKernel.firstPassageVector_of_ne K hi,
      ← NonnegKernel.mul_smul_firstPassageVector,
      one_mul]
  have hxroot : x root = 1 := hx_def ▸ NonnegKernel.firstPassageVector_self K root 1
  -- along a block the first passages are exactly `(3/2)^k·kp_j`
  have hblock : ∀ j k (i : ℕ) (hi : i + k = (j + 1) ^ 2),
      x (block j ⟨i, by omega⟩) = ENNReal.ofReal ((3 / 2) ^ k * exitShare j) := by
    intro j k
    induction k with
    | zero =>
      intro i hi
      have : (⟨i, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) = lastLevel j := by
        ext; simp [lastLevel]; omega
      rw [this, hx _ (by simp), smul_apply_block_last, hxroot, mul_one, pow_zero, one_mul]
    | succ k ih =>
      intro i hi
      rw [hx _ (by simp), smul_apply_block_lt _ (show ((⟨i, by omega⟩ : Fin _) : ℕ) < _ by
        change i < _; omega)]
      change ENNReal.ofReal (3 / 2) * x (block j ⟨i + 1, by omega⟩) = _
      rw [ih (i + 1) (by omega), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
  have hblock0 : ∀ j, x (block j 0) = 1 := fun j => by
    have := hblock j ((j + 1) ^ 2) 0 (by omega)
    rwa [exitShare_mul, ENNReal.ofReal_one] at this
  have hgate : ∀ j,
      x (gate j) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) * x (gate (j + 1)) :=
    fun j => by rw [hx _ (by simp), smul_apply_gate, hblock0, mul_one]
  have hlow : ∀ N j, ENNReal.ofReal (2 / 3 * (1 - (1 / 4) ^ N)) ≤ x (gate j) := by
    intro N
    induction N with
    | zero => intro j; simp
    | succ N ih =>
      intro j
      rw [hgate]
      calc ENNReal.ofReal (2 / 3 * (1 - (1 / 4) ^ (N + 1)))
          = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) *
              ENNReal.ofReal (2 / 3 * (1 - (1 / 4) ^ N)) := by
            have h0 : (0 : ℝ) ≤ 2 / 3 * (1 - (1 / 4) ^ N) :=
              mul_nonneg (by norm_num) (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num)))
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num)
              (mul_nonneg (by norm_num) h0)]
            congr 1; ring
        _ ≤ _ := by gcongr; exact ih (j + 1)
  have hgate0 : x (gate 0) = ENNReal.ofReal (2 / 3) := by
    refine le_antisymm ?_ ?_
    · have h := NonnegKernel.evalENNReal_firstPassageSeries_mul_le K root
        (z := 1) smul_returnBound_le (gate 0)
      rw [hx_def, NonnegKernel.firstPassageVector_of_ne K (show gate 0 ≠ root by simp) 1]
      simpa [returnBound] using h
    · have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (2 / 3 * (1 - (1 / 4) ^ N))) atTop
          (𝓝 (ENNReal.ofReal (2 / 3))) := by
        refine ENNReal.tendsto_ofReal ?_
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num)).const_sub 1).const_mul (2 / 3)
      exact le_of_tendsto' hlim fun N => hlow N 0
  rw [firstReturnMass_eq, NonnegKernel.firstReturnSeries,
    ← NonnegKernel.mul_smul_firstPassageVector, one_mul, smul_apply_root, ← hx_def, hgate0,
    ← ENNReal.ofReal_mul (by norm_num)]
  rw [show (3 / 4 * (2 / 3) : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- **The mean matrix of the block climb is R-transient at every rule**: the local rate is one and
the first-return mass at one is `1/2 < 1`. -/
theorem isRTransient (R : BlockRule) : (blockSkeleton.meanMatrix blockLaw.rows).IsRTransient R := by
  rw [isIrreducible_meanMatrix.isRTransient_iff R root, NonnegKernel.isRTransient_iff,
    ← localRate_eq, localRate_eq_one, inv_one, ← firstReturnMass_eq, firstReturnMass_root]
  exact ENNReal.inv_lt_one.2 (by norm_num)

/-! ### The global rate, the liminf rate and the bounded spectral radius -/

theorem tsum_meanMatrix_apply_le (R : BlockRule) :
    ∑' S, blockSkeleton.meanMatrix blockLaw.rows R S ≤ ENNReal.ofReal (3 / 2) := by
  have e : ∑' S, blockSkeleton.meanMatrix blockLaw.rows R S =
      (blockSkeleton.meanMatrix blockLaw.rows • fun _ => (1 : ℝ≥0∞)) R := by
    simp [NonnegKernel.smul_apply]
  rw [e]
  cases R with
  | root => rw [smul_apply_root, mul_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  | gate j =>
    rw [smul_apply_gate, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  | block j i =>
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · rw [smul_apply_block_lt _ h, mul_one]
    · have hi : i = lastLevel j := by
        ext; simp only [lastLevel, Fin.val_last]; omega
      subst hi
      rw [smul_apply_block_last, mul_one]
      exact ENNReal.ofReal_le_ofReal ((exitShare_lt_one j).le.trans (by norm_num))

/-- **The rows of the mean matrix of the block climb sum to at most `3/2`.** -/
theorem linftyNorm_meanMatrix_le :
    (blockSkeleton.meanMatrix blockLaw.rows).linftyNorm ≤ 3 / 2 :=
  (ENNReal.ofReal_ofNat_div_ofNat 3 2) ▸ iSup_le tsum_meanMatrix_apply_le

theorem boundedSpectralRadius_le : blockSkeleton.boundedSpectralRadius blockLaw.rows ≤ 3 / 2 := by
  have hne : (blockSkeleton.meanMatrix blockLaw.rows).linftyNorm ≠ ⊤ :=
    ne_top_of_le_ne_top ((ENNReal.ofReal_ofNat_div_ofNat 3 2) ▸ ENNReal.ofReal_ne_top)
      linftyNorm_meanMatrix_le
  rw [boundedSpectralRadius_eq, NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius hne]
  exact (NonnegKernel.linftySpectralRadius_le_linftyNorm _).trans linftyNorm_meanMatrix_le

/-- **The generation means of the block climb from `R_0` grow at least at rate `3/2` on the liminf
scale**: at length `n` the paths up the climb to `G_{⌊√n⌋+1}` and into its block carry
`(3/8)·4^{−⌊√n⌋}·(3/2)^{n−⌊√n⌋−2}`. -/
theorem three_halves_le_lowerGlobalRate_root :
    3 / 2 ≤ blockSkeleton.lowerGlobalRate blockLaw.rows root := by
  rw [lowerGlobalRate_eq, NonnegKernel.lowerRowGrowthRate, ← (ENNReal.ofReal_ofNat_div_ofNat 3 2)]
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  set c := max b.toReal 1 with hc
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  have hc32 : c < 3 / 2 := max_lt (by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this) (by norm_num)
  set a := (3 / 2) / c with ha_def
  have ha : 1 < a := by rw [ha_def, one_lt_div hc0]; exact hc32
  have hca : c * a = 3 / 2 := by rw [ha_def]; field_simp
  have hbc : b ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hbt]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  refine hbc.trans (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_ge_atTop 4,
    Real.eventually_pow_sqrt_le_pow (A := 36) (by norm_num) ha] with n hn4 hA
  set s := Nat.sqrt n with hs
  have hs2 : 2 ≤ s := Nat.le_sqrt.2 (by omega)
  have hsn : s * s ≤ n := Nat.sqrt_le n
  have hns : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' n
  set i := n - s - 2 with hi
  have hn : n = i + 1 + s + 1 := by
    have : s + 2 ≤ n := by nlinarith
    omega
  have hreal : c ^ n ≤ 3 / 8 * (1 / 4) ^ s * (3 / 2) ^ i := by
    have h6 : (6 : ℝ) * 6 ^ s ≤ 36 ^ s := by
      rw [show (36 : ℝ) = 6 * 6 by norm_num, mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    have hkey : c ^ n * (6 * 6 ^ s) ≤ 3 / 8 * (1 / 4) ^ s * (3 / 2) ^ i * (6 * 6 ^ s) := by
      calc c ^ n * (6 * 6 ^ s) ≤ c ^ n * a ^ n :=
            mul_le_mul_of_nonneg_left (h6.trans hA) (pow_nonneg hc0.le _)
        _ = (3 / 2) ^ n := by rw [← mul_pow, hca]
        _ = 3 / 8 * (1 / 4) ^ s * (3 / 2) ^ i * (6 * 6 ^ s) := by
            rw [hn, pow_add, pow_add, pow_add, show (6 : ℝ) ^ s = 4 ^ s * (3 / 2) ^ s by
              rw [← mul_pow]; norm_num, one_div, inv_pow]
            field_simp; ring
    exact le_of_mul_le_mul_right hkey (by positivity)
  have hpath : ENNReal.ofReal (3 / 8 * (1 / 4) ^ s * (3 / 2) ^ i) ≤
      (blockSkeleton.meanMatrix blockLaw.rows ^ n • fun _ => (1 : ℝ≥0∞)) root := by
    have h1 := pow_smul_root_ge (fun _ => (1 : ℝ≥0∞)) i s
    have h2 : (blockSkeleton.meanMatrix blockLaw.rows ^ i • fun _ => (1 : ℝ≥0∞)) (block s 0) =
        ENNReal.ofReal ((3 / 2) ^ i) * 1 :=
      pow_smul_block (fun _ => (1 : ℝ≥0∞)) s i 0 (by nlinarith)
    rw [h2, mul_one, ← ENNReal.ofReal_mul (by positivity), ← hn] at h1
    exact h1
  calc ENNReal.ofReal c = (ENNReal.ofReal c ^ n) ^ (1 / (n : ℝ)) := by
        rw [one_div, ENNReal.pow_rpow_inv_natCast (by omega)]
    _ ≤ _ := ENNReal.rpow_le_rpow (by
        rw [← ENNReal.ofReal_pow hc0.le]
        exact (ENNReal.ofReal_le_ofReal hreal).trans hpath) (by positivity)

/-- **The liminf rate, the global rate and the bounded spectral radius are all `3/2`**, at every
rule. Here the law is that of the block climb. -/
theorem rates_eq_three_halves (R : BlockRule) :
    blockSkeleton.lowerGlobalRate blockLaw.rows R = 3 / 2 ∧ blockSkeleton.globalRate blockLaw.rows R
        = 3 / 2 ∧
      blockSkeleton.boundedSpectralRadius blockLaw.rows = 3 / 2 := by
  have h1 := three_halves_le_lowerGlobalRate_root
  have h2 : blockSkeleton.lowerGlobalRate blockLaw.rows root ≤ blockSkeleton.globalRate
      blockLaw.rows root :=
    NonnegKernel.lowerRowGrowthRate_le_rowGrowthRate _ _
  have h3 : blockSkeleton.globalRate blockLaw.rows root ≤ blockSkeleton.boundedSpectralRadius
      blockLaw.rows :=
    NonnegKernel.rowGrowthRate_le_boundedSpectralRadius _ _
  have h4 := boundedSpectralRadius_le
  refine ⟨?_, ?_, le_antisymm h4 (h1.trans (h2.trans h3))⟩
  · rw [lowerGlobalRate_eq, isIrreducible_meanMatrix.lowerRowGrowthRate_eq R root,
      ← lowerGlobalRate_eq]
    exact le_antisymm (h2.trans (h3.trans h4)) h1
  · rw [globalRate_eq, isIrreducible_meanMatrix.rowGrowthRate_eq R root, ← globalRate_eq]
    exact le_antisymm (h3.trans h4) (h1.trans h2)

/-! ### The global rate is attained -/

/-- **A dial vector of the unit charge at share scale `3/2`**: `3` at `R_0`,
`(2/3)·(j+1)² + 2` at `G_{j+1}` and `(2/3)·((j+1)² − i) + 2` at `D_{j+1,i}`. -/
def unitDial : BlockRule → ℝ≥0∞
  | root => ENNReal.ofReal 3
  | gate j => ENNReal.ofReal (2 / 3 * ((j : ℝ) + 1) ^ 2 + 2)
  | block j i => ENNReal.ofReal (2 / 3 * (((j : ℝ) + 1) ^ 2 - (i : ℕ)) + 2)

theorem isDialVector_unitDial :
    blockSkeleton.IsDialVector blockSkeleton.unitCharge blockLaw.rows (3 / 2) unitDial := by
  refine ⟨fun R => ?_, fun R => by cases R <;> exact ENNReal.ofReal_ne_top, fun R => ?_⟩
  · cases R with
    | root => simp [unitDial]
    | gate j => simp only [unitDial]; exact ENNReal.ofReal_pos.2 (by positivity)
    | block j i =>
      simp only [unitDial]
      have hi : ((i : ℕ) : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by exact_mod_cast i.is_le
      exact ENNReal.ofReal_pos.2 (by nlinarith)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chargePerNode_unitCharge, Pi.one_apply]
  rw [← (ENNReal.ofReal_ofNat_div_ofNat 3 2), ← ENNReal.ofReal_one]
  cases R with
  | root =>
    rw [smul_apply_root]
    simp only [unitDial]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  | gate j =>
    rw [smul_apply_gate]
    simp only [unitDial, Fin.val_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((j : ℝ) + 1)])
  | block j i =>
    have hi := (show ((i : ℕ) : ℝ) ≤ ((j : ℝ) + 1) ^ 2 by exact_mod_cast i.is_le)
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · rw [smul_apply_block_lt _ h]
      simp only [unitDial]
      have hi1 : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
        have : (i : ℕ) + 1 ≤ (j + 1) ^ 2 := h
        exact_mod_cast this
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by nlinarith)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast; ring
    · have hl : i = lastLevel j := by
        ext; simp only [lastLevel, Fin.val_last]; omega
      subst hl
      rw [smul_apply_block_last]
      simp only [unitDial, lastLevel, Fin.val_last]
      have hk := (exitShare_lt_one j).le
      have hk' : exitShare j ≤ 2 / 3 := by
        unfold exitShare
        exact pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
      rw [← ENNReal.ofReal_mul (exitShare_pos j).le, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by nlinarith [exitShare_pos j])]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      nlinarith

/-- **The global rate is attained at every rule**: `Σ_k (2/3)^k (M_Q^k 𝟙)(R) < ∞`, read from the
dial vector of the unit charge at `3/2`. Here the law is that of the block climb. -/
theorem isGlobalRateAttained (R : BlockRule) : blockSkeleton.IsGlobalRateAttained blockLaw.rows R
    := by
  rw [isGlobalRateAttained_iff, NonnegKernel.isRowGrowthRateAttained_iff, ← globalRate_eq,
    (rates_eq_three_halves R).2.1]
  have hle := (isLeast_discountedExpectedCharge_of_le blockSkeleton.unitCharge blockLaw.rows
    (s := 3 / 2) (by norm_num) ((ENNReal.ofReal_ofNat_div_ofNat 3 2) ▸ ENNReal.ofReal_ne_top)).2
    isDialVector_unitDial.2.2 R
  rw [discountedExpectedCharge_unitCharge_apply] at hle
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2
    ((ENNReal.ofReal_ofNat_div_ofNat 3 2) ▸ ENNReal.ofReal_ne_top))]
    at hle
  exact (show unitDial R ≠ ⊤ by cases R <;> exact ENNReal.ofReal_ne_top) (top_le_iff.1 hle)

/-- **The block growth rate of the block climb at `R_0` is `3/2`**: the global rate `3/2` is the
larger of the local rate `1` and the block growth rate. -/
theorem blockGrowthRate_root : blockSkeleton.blockGrowthRate blockLaw.rows root = 3 / 2 := by
  have hfin : ∀ n, (blockSkeleton.meanMatrix blockLaw.rows ^ n • (1 : BlockRule → ℝ≥0∞)) root ≠ ⊤ :=
    fun n => ne_top_of_le_ne_top (ENNReal.pow_ne_top (ne_top_of_le_ne_top
      ((ENNReal.ofReal_ofNat_div_ofNat 3 2) ▸ ENNReal.ofReal_ne_top) linftyNorm_meanMatrix_le))
      ((NonnegKernel.pow_smul_one_le_linftyNorm _ n root).trans
        (NonnegKernel.linftyNorm_pow_le _ n))
  have h := globalRate_eq_max_of_pow_smul_ne_top blockLaw.rows hfin
  rw [(rates_eq_three_halves root).2.1, localRate_eq_one] at h
  rcases le_total (blockSkeleton.blockGrowthRate blockLaw.rows root) 1 with hb | hb
  · rw [max_eq_left hb] at h
    exact absurd h (by
      rw [← (ENNReal.ofReal_ofNat_div_ofNat 3 2), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num) |>.ne')
  · rw [max_eq_right hb] at h; exact h.symm

/-! ### The bounded Collatz–Wielandt number is one -/

/-- **No bounded nonzero subharmonic vector**: a bounded `u` with `u ≤ M_Q u` vanishes, `Q` the law
of the block climb. -/
theorem eq_zero_of_le_smul {u : BlockRule → ℝ≥0∞} (hb : (⨆ R, u R) ≠ ⊤)
    (hsub : u ≤ blockSkeleton.meanMatrix blockLaw.rows • u) : u = 0 := by
  have hfin : ∀ R, u R ≠ ⊤ := fun R => ne_top_of_le_ne_top hb (le_iSup u R)
  set B := (⨆ R, u R).toReal
  set v : BlockRule → ℝ := fun R => (u R).toReal with hv
  have hv0 : ∀ R, 0 ≤ v R := fun R => ENNReal.toReal_nonneg
  have hvB : ∀ R, v R ≤ B := fun R => ENNReal.toReal_mono hb (le_iSup u R)
  have toR : ∀ {a : ℝ} (ha : 0 ≤ a) {R S : BlockRule}, u R ≤ ENNReal.ofReal a * u S →
      v R ≤ a * v S := fun {a} ha {R S} h => by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin S)) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at this
  have hroot : v root ≤ 3 / 4 * v (gate 0) := by
    have h := hsub root
    rw [smul_apply_root] at h
    exact toR (by norm_num) h
  have hgate : ∀ j, v (gate j) ≤ 1 / 2 * v (block j 0) + 1 / 4 * v (gate (j + 1)) := by
    intro j
    have h := hsub (gate j)
    rw [smul_apply_gate] at h
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)⟩) h
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)] at this
  have hblock : ∀ j k (i : ℕ) (hi : i + k = (j + 1) ^ 2),
      v (block j ⟨i, by omega⟩) ≤ (3 / 2) ^ k * exitShare j * v root := by
    intro j k
    induction k with
    | zero =>
      intro i hi
      have : (⟨i, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) = lastLevel j := by
        ext; simp [lastLevel]; omega
      rw [this, pow_zero, one_mul]
      have h := hsub (block j (lastLevel j))
      rw [smul_apply_block_last] at h
      exact toR (exitShare_pos j).le h
    | succ k ih =>
      intro i hi
      have h := hsub (block j ⟨i, by omega⟩)
      rw [smul_apply_block_lt _ (show ((⟨i, by omega⟩ : Fin _) : ℕ) < _ by
        change i < _; omega)] at h
      calc v (block j ⟨i, _⟩) ≤ 3 / 2 * v (block j ⟨i + 1, _⟩) := toR (by norm_num) h
        _ ≤ 3 / 2 * ((3 / 2) ^ k * exitShare j * v root) := by
          gcongr; exact ih (i + 1) (by omega)
        _ = (3 / 2) ^ (k + 1) * exitShare j * v root := by ring
  have hblock0 : ∀ j, v (block j 0) ≤ v root := by
    intro j
    have := hblock j ((j + 1) ^ 2) 0 (by omega)
    rwa [exitShare_mul, one_mul] at this
  have hclimb : ∀ N j, v (gate j) ≤ 2 / 3 * v root + B * (1 / 4) ^ N := by
    intro N
    induction N with
    | zero => intro j; simp only [pow_zero, mul_one]; linarith [hvB (gate j), hv0 root]
    | succ N ih =>
      intro j
      have := hgate j
      have := hblock0 j
      have := ih (j + 1)
      rw [pow_succ]
      nlinarith
  have hgate' : ∀ j, v (gate j) ≤ 2 / 3 * v root := fun j =>
    le_of_forall_le_add_mul_pow (B := B) (by norm_num) (by norm_num) fun N => hclimb N j
  have hroot0 : v root = 0 := le_antisymm (by linarith [hgate' 0, hv0 root]) (hv0 root)
  have hzero : ∀ R, v R = 0 := by
    intro R
    cases R with
    | root => exact hroot0
    | gate j => exact le_antisymm (by linarith [hgate' j]) (hv0 _)
    | block j i =>
      have := hblock j ((j + 1) ^ 2 - i) i (by omega)
      rw [hroot0, mul_zero] at this
      exact le_antisymm (by simpa using this) (hv0 _)
  funext R
  rw [← ENNReal.ofReal_toReal (hfin R)]
  change ENNReal.ofReal (v R) = 0
  rw [hzero R, ENNReal.ofReal_zero]

/-- **The bounded Collatz–Wielandt number is one at every rule**: at least the local rate one, and
above one only a bounded nonzero subharmonic vector could witness it. Here the law is that of the
block climb. -/
theorem boundedCollatzWielandt_eq_one (R : BlockRule) :
    blockSkeleton.boundedCollatzWielandt blockLaw.rows R = 1 := by
  refine le_antisymm (NonnegKernel.boundedCollatzWielandt_le fun ρ u hu hui h => ?_) ?_
  · by_contra hρ
    push Not at hρ
    refine hui (congrFun (eq_zero_of_le_smul hu fun S => ?_) R)
    calc u S ≤ ρ * u S := le_mul_of_one_le_left bot_le hρ.le
      _ ≤ _ := h S
  · rw [← localRate_eq_one R]
    exact NonnegKernel.convergenceNorm_le_boundedCollatzWielandt _ _

/-! ### Bounded solved charges bounded away from zero -/

/-- **Bounded away from zero, the lower bracket vanishes**: at the law `Q` of the block climb, for a
bounded `y` with `c ≤ y`, `c > 0`, `inf_R (M_Q y)(R)/y(R) = 0`, read at the block exits, whose row
sums `kp_j` tend to zero. -/
theorem iInf_smul_div_eq_zero {y : BlockRule → ℝ≥0∞} (hb : (⨆ R, y R) ≠ ⊤) {c : ℝ≥0∞}
    (hc : c ≠ 0) (hcy : ∀ R, c ≤ y R) :
    ⨅ R, (blockSkeleton.meanMatrix blockLaw.rows • y) R / y R = 0 := by
  refine le_antisymm ?_ bot_le
  have hbound : ∀ j : ℕ, ⨅ R, (blockSkeleton.meanMatrix blockLaw.rows • y) R / y R ≤
      ENNReal.ofReal ((2 / 3) ^ j) * ((⨆ R, y R) / c) := fun j => by
    refine (iInf_le _ (block j (lastLevel j))).trans ?_
    rw [smul_apply_block_last, mul_div_assoc]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.div_le_div (le_iSup y root) (hcy _))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal ((2 / 3) ^ j) * ((⨆ R, y R) / c)) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)))
      (Or.inr (ENNReal.div_ne_top hb hc))
    simpa using this
  exact ge_of_tendsto' hlim hbound

/-- **Requiring `inf y > 0` drops the supremum of the lower brackets to zero**, kernel form: over
bounded positive `y` bounded below by a positive constant, `sup_y inf_R (M_Q y)(R)/y(R) = 0`. Here
the law is that of the block climb. -/
theorem iSup_iInf_smul_div_eq_zero :
    ⨆ (y : BlockRule → ℝ≥0∞) (_ : ∀ R, 0 < y R) (_ : (⨆ R, y R) ≠ ⊤)
      (_ : ∃ c, c ≠ 0 ∧ ∀ R, c ≤ y R), ⨅ R, (blockSkeleton.meanMatrix blockLaw.rows • y) R / y R = 0
          :=
  le_antisymm (iSup_le fun _ => iSup_le fun _ => iSup_le fun hb => iSup_le fun ⟨_, hc, hcy⟩ =>
    (iInf_smul_div_eq_zero hb hc hcy).le) bot_le

/-- The rows of the block climb are finite. -/
theorem hasFiniteProductions : blockSkeleton.HasFiniteProductions := fun R => by
  cases R <;> exact inferInstanceAs (Finite (Fin _))

/-- **Requiring `inf y > 0` drops the supremum of the lower brackets to zero**, at every charge:
over bounded solved charges `y` bounded below by a positive constant, the supremum of
`inf_R (ms_R(sp^y) − d^γ_Q(R)/y(R))` is zero, while over all bounded solved charges it is the
bounded Collatz–Wielandt number, one
(`CountableSkeleton.iSup_iInf_shareScale_lawFamily_sub_eq_boundedCollatzWielandt`,
`CountableSkeleton.BlockClimbWitness.boundedCollatzWielandt_eq_one`). Here `Q` is the law of the
block climb. -/
theorem iSup_iInf_shareScale_lawFamily_sub_eq_zero (γ : ∀ R, blockSkeleton.Production R → ℝ≥0) :
    ⨆ (y : BlockRule → ℝ≥0∞) (_ : ∀ R, 0 < y R) (_ : (⨆ R, y R) ≠ ⊤)
      (_ : ∃ c, c ≠ 0 ∧ ∀ R, c ≤ y R),
        ⨅ R, (blockSkeleton.shareScale (blockSkeleton.lawFamily γ blockLaw y) R -
          blockSkeleton.chargePerNode γ blockLaw.rows R / y R) = 0 := by
  refine (iSup_congr fun y => iSup_congr fun hpos => iSup_congr fun _ => iSup_congr fun _ =>
    iInf_congr fun R => ?_).trans iSup_iInf_smul_div_eq_zero
  exact shareScale_lawFamily_sub_eq γ blockLaw y (hpos R).ne'
    (chargePerNode_ne_top_of_hasFiniteProductions hasFiniteProductions γ blockLaw R)

/-! ### The least share scale at path-divergent charges -/

/-- Every production of the block climb has at most two references. -/
theorem refsBoundedBy_two : blockSkeleton.RefsBoundedBy 2 := by
  intro R p
  have h2 : ∀ (X : BlockRule) (k : ℕ), k ≤ 2 → (Finsupp.single X k).degree ≤ 2 :=
    fun X k hk => by rw [Finsupp.degree_single]; exact hk
  have h0 : (0 : BlockRule →₀ ℕ).degree ≤ 2 := by simp
  unfold refCount
  cases R with
  | root =>
    have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    rcases hp with rfl | rfl
    · rw [mult_root_zero]; exact h2 _ _ (by norm_num)
    · rw [mult_root_one]; exact h0
  | gate j =>
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by fin_cases p <;> simp
    rcases hp with rfl | rfl | rfl
    · rw [mult_gate_zero]; exact h2 _ _ (by norm_num)
    · rw [mult_gate_one]; exact h2 _ _ (by norm_num)
    · rw [mult_gate_two]; exact h0
  | block j i =>
    have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · rcases hp with rfl | rfl
      · rw [(mult_block_lt h).1]; exact h2 _ _ le_rfl
      · rw [(mult_block_lt h).2]; exact h0
    · rcases hp with rfl | rfl
      · rw [(mult_block_last h).1]; exact h2 _ _ (by norm_num)
      · rw [(mult_block_last h).2]; exact h0

/-- **The block charge**: `(2/3)^i` on the productions of `D_{j,i}` and `1` on those of `R_0` and
the `G_j`. -/
def blockCharge : ∀ R, blockSkeleton.Production R → ℝ≥0
  | root => fun _ => 1
  | gate _ => fun _ => 1
  | block _ i => fun _ => Real.toNNReal ((2 / 3) ^ (i : ℕ))

/-- The charge per node of the block charge at the law of the block climb is the certificate. -/
theorem chargePerNode_blockCharge :
    blockSkeleton.chargePerNode blockCharge blockLaw.rows = certificate := by
  funext R
  rw [chargePerNode_apply]
  have hc : ∀ p, (blockCharge R p : ℝ≥0∞) = certificate R := by
    cases R <;> intro p <;> rfl
  simp_rw [hc]
  rw [ENNReal.tsum_mul_right, blockLaw.tsum_rows, one_mul]

/-- **A dial vector of the block charge at every finite share scale above one**:
`(𝔰 − 1)⁻¹·certificate`, the certificate being excessive. -/
theorem isDialVector_blockCharge {s : ℝ≥0∞} (hs : 1 < s) (hst : s ≠ ⊤) :
    blockSkeleton.IsDialVector blockCharge blockLaw.rows s ((s - 1)⁻¹ • certificate) := by
  have hs1 : s - 1 ≠ 0 := (tsub_pos_of_lt hs).ne'
  have hs1t : s - 1 ≠ ⊤ := ENNReal.sub_ne_top hst
  refine ⟨fun R => ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hs1t) (certificate_pos R).1.ne',
    fun R => ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hs1) (certificate_pos R).2, fun R => ?_⟩
  rw [chargePerNode_blockCharge, smul_comm]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsc : s * (s - 1)⁻¹ = 1 + (s - 1)⁻¹ := by
    nth_rewrite 1 [← tsub_add_cancel_of_le hs.le]
    rw [add_mul, ENNReal.mul_inv_cancel hs1 hs1t, one_mul, add_comm]
  calc certificate R + (s - 1)⁻¹ * (blockSkeleton.meanMatrix blockLaw.rows • certificate) R
      ≤ certificate R + (s - 1)⁻¹ * certificate R := by
        gcongr; exact isExcessive_certificate R
    _ = s * ((s - 1)⁻¹ * certificate R) := by rw [← mul_assoc, hsc, add_mul, one_mul]

/-- **The discounted expected charge of the block charge is finite at every finite share scale above
one**, at every rule. -/
theorem discountedExpectedCharge_blockCharge_ne_top {s : ℝ≥0∞} (hs : 1 < s) (hst : s ≠ ⊤)
    (R : BlockRule) : blockSkeleton.discountedExpectedCharge blockCharge blockLaw.rows s R ≠ ⊤ :=
  ne_top_of_le_ne_top ((isDialVector_blockCharge hs hst).2.1 R)
    ((isLeast_discountedExpectedCharge_of_le blockCharge blockLaw.rows
      (zero_lt_one.trans hs).ne' hst).2 (isDialVector_blockCharge hs hst).2.2 R)

/-- The number of steps from a rule to the next visit of `R_0` or the climb: `0` there,
`(j+1)² − i + 1` at `D_{j+1,i}`. -/
def exitDistance : BlockRule → ℕ
  | root => 0
  | gate _ => 0
  | block j i => (j + 1) ^ 2 - i + 1

theorem exitDistance_lt {R S : BlockRule} {p : blockSkeleton.Production R}
    (h : blockSkeleton.mult R p S ≠ 0) (h0 : 0 < exitDistance R) : exitDistance S < exitDistance R
        := by
  cases R with
  | root => simp [exitDistance] at h0
  | gate j => simp [exitDistance] at h0
  | block j i =>
    have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    by_cases hi : (i : ℕ) < (j + 1) ^ 2
    · rcases hp with rfl | rfl
      · rw [(mult_block_lt hi).1, Finsupp.single_apply_ne_zero] at h
        rw [h.1]; simp only [exitDistance]; omega
      · rw [(mult_block_lt hi).2] at h; simp at h
    · rcases hp with rfl | rfl
      · rw [(mult_block_last hi).1, Finsupp.single_apply_ne_zero] at h
        rw [h.1]; simp only [exitDistance]; omega
      · rw [(mult_block_last hi).2] at h; simp at h

/-- **The block charge is path-divergent**: positive, and every infinite production path visits
`R_0` or the climb infinitely often, where the charge is one. -/
theorem pathDivergentChargeClass_blockCharge (y : BlockRule → ℝ≥0∞) :
    blockSkeleton.pathDivergentChargeClass blockCharge y := by
  refine ⟨fun R p => ?_, fun R p hp => ?_⟩
  · cases R with
    | root => simp [blockCharge]
    | gate j => simp [blockCharge]
    | block j i => simp only [blockCharge]; exact Real.toNNReal_pos.2 (by positivity)
  have hfreq : ∀ k n, exitDistance (R n) ≤ k → ∃ m ≥ n, exitDistance (R m) = 0 := by
    intro k
    induction k with
    | zero => intro n hn; exact ⟨n, le_rfl, by omega⟩
    | succ k ih =>
      intro n hn
      rcases Nat.eq_zero_or_pos (exitDistance (R n)) with h0 | h0
      · exact ⟨n, le_rfl, h0⟩
      · obtain ⟨m, hm, hm0⟩ := ih (n + 1) (by have := exitDistance_lt (hp n) h0; omega)
        exact ⟨m, by omega, hm0⟩
  have hone : ∀ (S : BlockRule) (q : blockSkeleton.Production S), exitDistance S = 0 →
      blockCharge S q = 1 := fun S q hS => by
    cases S with
    | root => rfl
    | gate j => rfl
    | block j i => simp [exitDistance] at hS
  by_contra htop
  rw [← Ne, ENNReal.tsum_coe_ne_top_iff_summable] at htop
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((NNReal.summable_coe.2 htop).tendsto_atTop_zero.eventually
    (gt_mem_nhds one_pos))
  obtain ⟨m, hm, h0⟩ := hfreq _ N le_rfl
  have := hN m hm
  rw [hone _ _ h0] at this
  simp at this

/-- **The least share scale at path-divergent charges is one for the law of the block climb**: the
block charge has a dial vector at every share scale above one, and the bounded Collatz–Wielandt
number one bounds it below. -/
theorem leastShareScale_pathDivergentChargeClass :
    blockSkeleton.leastShareScale blockSkeleton.pathDivergentChargeClass blockLaw.rows = 1 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun s hs => ?_) ?_
  · rcases eq_or_ne s ⊤ with rfl | hst
    · exact le_top
    · exact leastShareScale_le (zero_lt_one.trans hs) hst
        (pathDivergentChargeClass_blockCharge _) (isDialVector_blockCharge hs hst)
  · rw [← boundedCollatzWielandt_eq_one root]
    exact boundedCollatzWielandt_le_leastShareScale_pathDivergentChargeClass refsBoundedBy_two
      blockLaw root

/-- **The threshold rate, the path-divergent least share scale and the liminf rate**: at every rule
`ρ_1c = 𝔰*_{PD}`, strictly below the liminf rate. The values are `1`
(`leastShareScale_pathDivergentChargeClass`) and `3/2`, which is also the global rate
(`rates_eq_three_halves`). Here the law is that of the block climb. -/
theorem boundedCollatzWielandt_eq_leastShareScale_lt (R : BlockRule) :
    blockSkeleton.boundedCollatzWielandt blockLaw.rows R =
        blockSkeleton.leastShareScale blockSkeleton.pathDivergentChargeClass blockLaw.rows ∧
      blockSkeleton.leastShareScale blockSkeleton.pathDivergentChargeClass blockLaw.rows <
        blockSkeleton.lowerGlobalRate blockLaw.rows R := by
  rw [boundedCollatzWielandt_eq_one, leastShareScale_pathDivergentChargeClass,
    (rates_eq_three_halves R).1, ← (ENNReal.ofReal_ofNat_div_ofNat 3 2), ← ENNReal.ofReal_one]
  exact ⟨rfl, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)⟩

/-- **Cell 5**: the global rate exceeds one at every rule and the law finishes, for the law of the
block climb. -/
theorem isCell5 : blockSkeleton.IsCell5 blockLaw.rows := by
  refine ⟨fun R => ?_, isFinishing_blockLaw⟩
  rw [(rates_eq_three_halves R).2.1, ← (ENNReal.ofReal_ofNat_div_ofNat 3 2)]
  exact ENNReal.one_lt_ofReal.2 (by norm_num)

end BlockClimbWitness

end CountableSkeleton

end PricedGrammars

end
