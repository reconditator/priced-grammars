/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.GeometricLimit
import PricedGrammars.Classical.NonnegKernel.Rates
import PricedGrammars.Countable.Finishing

/-!
# A climb through doubling blocks with returns: finishing while the mean grows

Rules `R_0`, `G_j` (`j ≥ 1`) and `D_{j,i}` (`0 ≤ i ≤ j²`), with the law
`R_0 → ⟨G_1⟩ | a` at `(3/4, 1/4)`, `G_j → ⟨D_{j,0}⟩ | ⟨G_{j+1}⟩ | a` at `(1/2, 1/4, 1/4)`,
`D_{j,i} → ⟨D_{j,i+1}⟩⟨D_{j,i+1}⟩ | a` at `(3/4, 1/4)` for `i < j²`, and
`D_{j,j²} → ⟨R_0⟩ | a` at `(kp_j, 1 − kp_j)`, `kp_j = (2/3)^{j²}`. Inside a block the mean grows by
`3/2` per level, and the exit kills it by exactly `(2/3)^{j²}`.

The law finishes. Its mean matrix has a positive finite excessive vector (`1` at `R_0` and the
`G_j`, `(2/3)^i` at `D_{j,i}`), so every diagonal return mean `M^n(R, R)` is at most one; but every
excessive vector finite at `G_1` decays along the block exits,
`y(D_{j,j²}) ≤ 2·(64/81)^{j−1}·y(G_1)`, so no such vector is bounded below by a positive constant.

## Main definitions

* `CountableSkeleton.BlockClimbWitness.BlockRule` — the rules: `root` is `R_0`, `gate j` is
  `G_{j+1}`, `block j i` is `D_{j+1,i}` with `i ≤ (j+1)²`.
* `CountableSkeleton.BlockClimbWitness.blockSkeleton` — the skeleton.
* `CountableSkeleton.BlockClimbWitness.exitShare` — `kp_{j+1} = (2/3)^{(j+1)²}`.
* `CountableSkeleton.BlockClimbWitness.blockLaw` — the law.
* `CountableSkeleton.BlockClimbWitness.certificate` — the excessive vector above.

## Main results

* `CountableSkeleton.BlockClimbWitness.isPositiveLaw_blockLaw` — the law is strictly positive.
* `CountableSkeleton.BlockClimbWitness.isExcessive_certificate`,
  `CountableSkeleton.BlockClimbWitness.pow_meanMatrix_apply_self_le_one` — the certificate is
  excessive, positive and finite, and every diagonal return mean is at most one.
* `CountableSkeleton.BlockClimbWitness.tendsto_exit_of_isExcessive`,
  `CountableSkeleton.BlockClimbWitness.not_exists_isExcessive_ge` — every excessive vector finite at
  `G_1` tends to `0` along the block exits; none is bounded below by a positive constant.
* `CountableSkeleton.BlockClimbWitness.isFinishing_blockLaw` — the law finishes.
* `CountableSkeleton.BlockClimbWitness.localCertificates` — the three facts on certificates
  together; `CountableSkeleton.BlockClimbWitness.finishing_without_bounded_certificate` — finishing
  together with the decay.
* `CountableSkeleton.BlockClimbWitness.mem_component` — one infinite component.
* `CountableSkeleton.BlockClimbWitness.countable_blockRule` — the rules of the block climb are
  countably many.

## Modeling decisions

* The rule type carries the block bound: `block j i` has `i : Fin ((j + 1)^2 + 1)`.
* Row values are real numbers read through `ENNReal.ofReal`; the charge plays no part.
* Finishing is read from the tree system's least fixed point: `u = 1 − q` is below one and below
  its image under the mean matrix (`CountableSkeleton.one_sub_extinctionVector_le_meanMatrix_smul`),
  and the block exits force `u = 0`.

## Scope

A witness: one grammar with infinitely many rules. Its rates (global rate `3/2`, local rate `1`,
the bounded Collatz–Wielandt number), its R-class, the first-return mass at `R_0` and the
probabilistic local-extinction event are not proved here.

## Tags

witness, countable skeleton, excessive function, local extinction, finishing, climb with returns
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BlockClimbWitness

/-- The rules of the block climb. -/
inductive BlockRule where
  /-- The bottom rule `R_0`. -/
  | root
  /-- The climb rule `G_{j+1}`. -/
  | gate (j : ℕ)
  /-- The block rule `D_{j+1,i}`, `i ≤ (j+1)²`. -/
  | block (j : ℕ) (i : Fin ((j + 1) ^ 2 + 1))
  deriving DecidableEq

open BlockRule

/-- The last level `(j+1)²` of block `j`. -/
def lastLevel (j : ℕ) : Fin ((j + 1) ^ 2 + 1) := Fin.last _

/-- **The block climb**: `R_0 → ⟨G_1⟩ | a`, `G_j → ⟨D_{j,0}⟩ | ⟨G_{j+1}⟩ | a`,
`D_{j,i} → ⟨D_{j,i+1}⟩⟨D_{j,i+1}⟩ | a` below the last level, `D_{j,j²} → ⟨R_0⟩ | a`. -/
abbrev blockSkeleton : CountableSkeleton BlockRule where
  Production R := match R with
    | root => Fin 2
    | gate _ => Fin 3
    | block _ _ => Fin 2
  countable R := by cases R <;> infer_instance
  nonempty R := by cases R <;> infer_instance
  mult R := match R with
    | root => ![Finsupp.single (gate 0) 1, 0]
    | gate j => ![Finsupp.single (block j 0) 1, Finsupp.single (gate (j + 1)) 1, 0]
    | block j i =>
      if h : (i : ℕ) < (j + 1) ^ 2 then ![Finsupp.single (block j ⟨i + 1, by omega⟩) 2, 0]
      else ![Finsupp.single root 1, 0]

section Bodies

theorem mult_root_zero : blockSkeleton.mult root 0 = Finsupp.single (gate 0) 1 := rfl
theorem mult_root_one : blockSkeleton.mult root 1 = 0 := rfl
theorem mult_gate_zero (j : ℕ) : blockSkeleton.mult (gate j) 0 = Finsupp.single (block j 0) 1 := rfl
theorem mult_gate_one (j : ℕ) : blockSkeleton.mult (gate j) 1 = Finsupp.single (gate (j + 1)) 1 :=
  rfl
theorem mult_gate_two (j : ℕ) : blockSkeleton.mult (gate j) 2 = 0 := rfl

theorem mult_block_lt {j : ℕ} {i : Fin ((j + 1) ^ 2 + 1)} (h : (i : ℕ) < (j + 1) ^ 2) :
    blockSkeleton.mult (block j i) 0 = Finsupp.single (block j ⟨i + 1, by omega⟩) 2 ∧
      blockSkeleton.mult (block j i) 1 = 0 := by
  have e : blockSkeleton.mult (block j i) = (if h : (i : ℕ) < (j + 1) ^ 2 then
      ![Finsupp.single (block j ⟨i + 1, by omega⟩) 2, 0] else ![Finsupp.single root 1, 0] :
        Fin 2 → BlockRule →₀ ℕ) := rfl
  rw [e, dif_pos h]
  exact ⟨rfl, rfl⟩

theorem mult_block_last {j : ℕ} {i : Fin ((j + 1) ^ 2 + 1)} (h : ¬ (i : ℕ) < (j + 1) ^ 2) :
    blockSkeleton.mult (block j i) 0 = Finsupp.single root 1 ∧ blockSkeleton.mult (block j i) 1 = 0
        := by
  have e : blockSkeleton.mult (block j i) = (if h : (i : ℕ) < (j + 1) ^ 2 then
      ![Finsupp.single (block j ⟨i + 1, by omega⟩) 2, 0] else ![Finsupp.single root 1, 0] :
        Fin 2 → BlockRule →₀ ℕ) := rfl
  rw [e, dif_neg h]
  exact ⟨rfl, rfl⟩

end Bodies

/-- **The exit share** `kp_{j+1} = (2/3)^{(j+1)²}` of block `j`. -/
def exitShare (j : ℕ) : ℝ := (2 / 3) ^ ((j + 1) ^ 2)

theorem exitShare_pos (j : ℕ) : 0 < exitShare j := by unfold exitShare; positivity

theorem exitShare_lt_one (j : ℕ) : exitShare j < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)

/-- The rows of the law of the block climb. -/
def blockRows : ∀ R, blockSkeleton.Production R → ℝ≥0∞
  | root => ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
  | gate _ => ![ENNReal.ofReal (1 / 2), ENNReal.ofReal (1 / 4), ENNReal.ofReal (1 / 4)]
  | block j i =>
    if (i : ℕ) < (j + 1) ^ 2 then ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
    else ![ENNReal.ofReal (exitShare j), ENNReal.ofReal (1 - exitShare j)]

theorem tsum_blockRows (R : BlockRule) : ∑' p, blockRows R p = 1 := by
  cases R with
  | root =>
    change ∑' p : Fin 2, blockRows root p = 1
    rw [tsum_fintype, Fin.sum_univ_two]
    change ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  | gate j =>
    change ∑' p : Fin 3, blockRows (gate j) p = 1
    rw [tsum_fintype, Fin.sum_univ_three]
    change ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  | block j i =>
    change ∑' p : Fin 2, blockRows (block j i) p = 1
    rw [tsum_fintype, Fin.sum_univ_two]
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · change (if (i : ℕ) < (j + 1) ^ 2 then ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
        else ![ENNReal.ofReal (exitShare j), ENNReal.ofReal (1 - exitShare j)]) 0 +
        (if (i : ℕ) < (j + 1) ^ 2 then ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
        else ![ENNReal.ofReal (exitShare j), ENNReal.ofReal (1 - exitShare j)]) 1 = 1
      rw [if_pos h]
      change ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    · change (if (i : ℕ) < (j + 1) ^ 2 then ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
        else ![ENNReal.ofReal (exitShare j), ENNReal.ofReal (1 - exitShare j)]) 0 +
        (if (i : ℕ) < (j + 1) ^ 2 then ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]
        else ![ENNReal.ofReal (exitShare j), ENNReal.ofReal (1 - exitShare j)]) 1 = 1
      rw [if_neg h]
      change ENNReal.ofReal (exitShare j) + ENNReal.ofReal (1 - exitShare j) = 1
      rw [← ENNReal.ofReal_add (exitShare_pos j).le (by linarith [exitShare_lt_one j])]
      norm_num

/-- **The law** of the block climb. -/
def blockLaw : blockSkeleton.ProperLaw where
  productionLaw R := ⟨blockRows R, ENNReal.summable.hasSum_iff.mpr (tsum_blockRows R)⟩

theorem blockLaw_rows (R : BlockRule) (p : blockSkeleton.Production R) :
    blockLaw.rows R p = blockRows R p := rfl

/-- **The law of the block climb is strictly positive.** -/
theorem isPositiveLaw_blockLaw : IsPositiveLaw blockLaw := by
  intro R p
  change 0 < blockRows R p
  cases R with
  | root => fin_cases p <;> simp [blockRows]
  | gate j => fin_cases p <;> simp [blockRows]
  | block j i =>
    have h1 := exitShare_pos j
    have h2 := exitShare_lt_one j
    by_cases h : (i : ℕ) < (j + 1) ^ 2 <;> fin_cases p <;> simp [blockRows, h] <;> linarith

/-! ### The mean matrix acting on a vector -/

theorem sum_single_support (X : BlockRule) (k : ℕ) (y : BlockRule → ℝ≥0∞) :
    ∑ S ∈ (Finsupp.single X k).support, ((Finsupp.single X k S : ℕ) : ℝ≥0∞) * y S = k * y X :=
  Finsupp.sum_single_index (h := fun S c => ((c : ℕ) : ℝ≥0∞) * y S) (by simp)

theorem smul_apply_root (y : BlockRule → ℝ≥0∞) :
    (blockSkeleton.meanMatrix blockLaw.rows • y) root = ENNReal.ofReal (3 / 4) * y (gate 0) := by
  rw [meanMatrix_smul_apply]
  change ∑' p : Fin 2, blockRows root p * _ = _
  rw [tsum_fintype, Fin.sum_univ_two, mult_root_zero, mult_root_one]
  change ENNReal.ofReal (3 / 4) * _ + ENNReal.ofReal (1 / 4) * _ = _
  rw [sum_single_support, Finsupp.support_zero, Finset.sum_empty, mul_zero, add_zero,
    Nat.cast_one, one_mul]

theorem smul_apply_gate (y : BlockRule → ℝ≥0∞) (j : ℕ) :
    (blockSkeleton.meanMatrix blockLaw.rows • y) (gate j) =
      ENNReal.ofReal (1 / 2) * y (block j 0) + ENNReal.ofReal (1 / 4) * y (gate (j + 1)) := by
  rw [meanMatrix_smul_apply]
  change ∑' p : Fin 3, blockRows (gate j) p * _ = _
  rw [tsum_fintype, Fin.sum_univ_three, mult_gate_zero, mult_gate_one, mult_gate_two]
  change ENNReal.ofReal (1 / 2) * _ + ENNReal.ofReal (1 / 4) * _ + ENNReal.ofReal (1 / 4) * _ = _
  rw [sum_single_support, sum_single_support, Finsupp.support_zero, Finset.sum_empty, mul_zero,
    add_zero, Nat.cast_one, one_mul, one_mul]

theorem smul_apply_block_lt (y : BlockRule → ℝ≥0∞) {j : ℕ} {i : Fin ((j + 1) ^ 2 + 1)}
    (h : (i : ℕ) < (j + 1) ^ 2) :
    (blockSkeleton.meanMatrix blockLaw.rows • y) (block j i) =
      ENNReal.ofReal (3 / 2) * y (block j ⟨i + 1, by omega⟩) := by
  rw [meanMatrix_smul_apply]
  change ∑' p : Fin 2, blockRows (block j i) p * ∑ S ∈ (blockSkeleton.mult (block j i) p).support,
    _ = _
  rw [tsum_fintype, Fin.sum_univ_two, (mult_block_lt h).1, (mult_block_lt h).2]
  have hr : blockRows (block j i) = ![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)] := by
    change (if (i : ℕ) < (j + 1) ^ 2 then _ else _) = _
    rw [if_pos h]
  rw [hr]
  change ENNReal.ofReal (3 / 4) * _ + ENNReal.ofReal (1 / 4) * _ = _
  rw [sum_single_support, Finsupp.support_zero, Finset.sum_empty, mul_zero, add_zero,
    ← mul_assoc, Nat.cast_ofNat, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem smul_apply_block_last (y : BlockRule → ℝ≥0∞) (j : ℕ) :
    (blockSkeleton.meanMatrix blockLaw.rows • y) (block j (lastLevel j)) =
      ENNReal.ofReal (exitShare j) * y root := by
  have h : ¬ ((lastLevel j : ℕ) < (j + 1) ^ 2) := by simp [lastLevel]
  rw [meanMatrix_smul_apply]
  change ∑' p : Fin 2, blockRows (block j (lastLevel j)) p *
    ∑ S ∈ (blockSkeleton.mult (block j (lastLevel j)) p).support, _ = _
  rw [tsum_fintype, Fin.sum_univ_two, (mult_block_last h).1, (mult_block_last h).2]
  have hr : blockRows (block j (lastLevel j)) =
      ![ENNReal.ofReal (exitShare j), ENNReal.ofReal (1 - exitShare j)] := by
    change (if ((lastLevel j : ℕ)) < (j + 1) ^ 2 then _ else _) = _
    rw [if_neg h]
  rw [hr]
  change ENNReal.ofReal (exitShare j) * _ + ENNReal.ofReal (1 - exitShare j) * _ = _
  rw [sum_single_support, Finsupp.support_zero, Finset.sum_empty, mul_zero, add_zero,
    Nat.cast_one, one_mul]

/-! ### A positive finite excessive vector -/

/-- **The certificate**: `1` at `R_0` and at every `G_j`, `(2/3)^i` at `D_{j,i}`. -/
def certificate : BlockRule → ℝ≥0∞
  | root => 1
  | gate _ => 1
  | block _ i => ENNReal.ofReal ((2 / 3) ^ (i : ℕ))

theorem certificate_pos (R : BlockRule) : 0 < certificate R ∧ certificate R ≠ ⊤ := by
  cases R <;> simp [certificate]

/-- **The certificate is excessive**: `M y ≤ y` at every rule, `M` the mean matrix of the block
climb. -/
theorem isExcessive_certificate :
    (blockSkeleton.meanMatrix blockLaw.rows).IsExcessive certificate := by
  intro R
  cases R with
  | root =>
    rw [smul_apply_root]
    simp only [certificate, mul_one]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  | gate j =>
    rw [smul_apply_gate]
    simp only [certificate, Fin.val_zero, pow_zero, ENNReal.ofReal_one, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  | block j i =>
    by_cases h : (i : ℕ) < (j + 1) ^ 2
    · rw [smul_apply_block_lt _ h]
      simp only [certificate]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [pow_succ]; ring
    · have hi : i = lastLevel j := by
        ext; simp only [lastLevel, Fin.val_last]; omega
      subst hi
      rw [smul_apply_block_last]
      simp only [certificate, mul_one, exitShare, lastLevel, Fin.val_last]
      exact le_rfl

/-- **Every diagonal return mean is at most one**: `M^n(R, R) ≤ 1` at every rule and every `n`, `M`
the mean matrix of the block climb. -/
theorem pow_meanMatrix_apply_self_le_one (R : BlockRule) (n : ℕ) :
    (blockSkeleton.meanMatrix blockLaw.rows ^ n) R R ≤ 1 :=
  NonnegKernel.pow_apply_self_le_one_of_isExcessive isExcessive_certificate
    (certificate_pos R).1.ne' (certificate_pos R).2 n

/-! ### Every excessive vector decays along the block exits -/

theorem le_of_ofReal_mul_le {a c : ℝ} (ha : 0 < a) (hc : a * c = 1) {x y : ℝ≥0∞}
    (h : ENNReal.ofReal a * x ≤ y) : x ≤ ENNReal.ofReal c * y := by
  calc x = ENNReal.ofReal c * (ENNReal.ofReal a * x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by nlinarith), mul_comm c, hc, ENNReal.ofReal_one,
          one_mul]
    _ ≤ ENNReal.ofReal c * y := mul_le_mul_right h _

/-- At level `i` of a block, a vector excessive for the mean matrix of the block climb is at most
`(2/3)^i` times its value at level `0`. -/
theorem block_le_of_isExcessive {y : BlockRule → ℝ≥0∞}
    (hy : (blockSkeleton.meanMatrix blockLaw.rows).IsExcessive y) (j : ℕ) :
    ∀ i : Fin ((j + 1) ^ 2 + 1),
      y (block j i) ≤ ENNReal.ofReal ((2 / 3) ^ (i : ℕ)) * y (block j 0) := by
  intro ⟨i, hi⟩
  induction i with
  | zero => simp
  | succ k ih =>
    have hk : k < (j + 1) ^ 2 := by omega
    have hstep := hy (block j ⟨k, by omega⟩)
    rw [smul_apply_block_lt _ (show ((⟨k, by omega⟩ : Fin _) : ℕ) < _ from hk)] at hstep
    have h1 := le_of_ofReal_mul_le (by norm_num) (show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num)
      hstep
    calc y (block j ⟨k + 1, hi⟩) ≤ ENNReal.ofReal (2 / 3) * y (block j ⟨k, by omega⟩) := h1
      _ ≤ ENNReal.ofReal (2 / 3) * (ENNReal.ofReal ((2 / 3) ^ k) * y (block j 0)) :=
        mul_le_mul_right (ih (by omega)) _
      _ = ENNReal.ofReal ((2 / 3) ^ (k + 1)) * y (block j 0) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), pow_succ (2 / 3 : ℝ) k,
          mul_comm ((2 / 3 : ℝ) ^ k)]

/-- Along the climb, a vector excessive for the mean matrix of the block climb grows by at most `4`
per rule. -/
theorem gate_le_of_isExcessive {y : BlockRule → ℝ≥0∞}
    (hy : (blockSkeleton.meanMatrix blockLaw.rows).IsExcessive y) (j : ℕ) :
    y (gate j) ≤ ENNReal.ofReal (4 ^ j) * y (gate 0) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hstep := hy (gate k)
    rw [smul_apply_gate] at hstep
    have h1 := le_of_ofReal_mul_le (by norm_num) (show (1 / 4 : ℝ) * 4 = 1 by norm_num)
      (le_add_self.trans hstep)
    calc y (gate (k + 1)) ≤ ENNReal.ofReal 4 * y (gate k) := h1
      _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (4 ^ k) * y (gate 0)) := mul_le_mul_right ih _
      _ = ENNReal.ofReal (4 ^ (k + 1)) * y (gate 0) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), pow_succ (4 : ℝ) k,
          mul_comm ((4 : ℝ) ^ k)]

/-- **The decay along the block exits**: a vector excessive for the mean matrix of the block climb
has `y(D_{j+1,(j+1)²}) ≤ 2·(64/81)^j·y(G_1)`. -/
theorem exit_le_of_isExcessive {y : BlockRule → ℝ≥0∞}
    (hy : (blockSkeleton.meanMatrix blockLaw.rows).IsExcessive y) (j : ℕ) :
    y (block j (lastLevel j)) ≤ ENNReal.ofReal (2 * (64 / 81) ^ j) * y (gate 0) := by
  have hb := block_le_of_isExcessive hy j (lastLevel j)
  have hg := hy (gate j)
  rw [smul_apply_gate] at hg
  have h0 := le_of_ofReal_mul_le (by norm_num) (show (1 / 2 : ℝ) * 2 = 1 by norm_num)
    (le_self_add.trans hg)
  have hreal : (2 / 3 : ℝ) ^ ((j + 1) ^ 2) * (2 * 4 ^ j) ≤ 2 * (64 / 81) ^ j := by
    have hexp : 4 * j ≤ (j + 1) ^ 2 := by
      have : (4 * j : ℤ) ≤ ((j : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg ((j : ℤ) - 1)]
      exact_mod_cast this
    have h1 : (2 / 3 : ℝ) ^ ((j + 1) ^ 2) ≤ (2 / 3) ^ (4 * j) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    have h2 : (2 / 3 : ℝ) ^ (4 * j) * 4 ^ j = (64 / 81) ^ j := by
      rw [pow_mul, ← mul_pow]; norm_num
    nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) j]
  calc y (block j (lastLevel j))
      ≤ ENNReal.ofReal ((2 / 3) ^ ((j + 1) ^ 2)) * y (block j 0) := by
        simpa [lastLevel] using hb
    _ ≤ ENNReal.ofReal ((2 / 3) ^ ((j + 1) ^ 2)) *
          (ENNReal.ofReal 2 * (ENNReal.ofReal (4 ^ j) * y (gate 0))) :=
        mul_le_mul_right (h0.trans (mul_le_mul_right (gate_le_of_isExcessive hy j) _)) _
    _ = ENNReal.ofReal ((2 / 3) ^ ((j + 1) ^ 2) * (2 * 4 ^ j)) * y (gate 0) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal (2 * (64 / 81) ^ j) * y (gate 0) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) _

/-- **Every vector excessive for the mean matrix of the block climb and finite at `G_1` tends to
zero along the block exits.** -/
theorem tendsto_exit_of_isExcessive {y : BlockRule → ℝ≥0∞}
    (hy : (blockSkeleton.meanMatrix blockLaw.rows).IsExcessive y) (hfin : y (gate 0) ≠ ⊤) :
    Tendsto (fun j => y (block j (lastLevel j))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (2 * (64 / 81) ^ j) * y (gate 0)) atTop
      (𝓝 0) := by
    have hr : Tendsto (fun j : ℕ => 2 * (64 / 81 : ℝ) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 64 / 81)
        (by norm_num)).const_mul 2
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hr) (Or.inr hfin)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    (exit_le_of_isExcessive hy)

/-- **No vector excessive for the mean matrix of the block climb and finite at `G_1` is bounded
below by a positive constant.** -/
theorem not_exists_isExcessive_ge :
    ¬ ∃ (y : BlockRule → ℝ≥0∞) (c : ℝ≥0∞), 0 < c ∧ y (gate 0) ≠ ⊤ ∧ (∀ R, c ≤ y R) ∧
      (blockSkeleton.meanMatrix blockLaw.rows).IsExcessive y := by
  rintro ⟨y, c, hc, hfin, hge, hy⟩
  obtain ⟨j, hj⟩ := ((tendsto_exit_of_isExcessive hy hfin).eventually
    (gt_mem_nhds (ENNReal.half_pos hc.ne'))).exists
  exact absurd ((hge _).trans hj.le) (not_le.mpr (ENNReal.half_lt_self hc.ne'
    (ne_top_of_le_ne_top hfin (hge (gate 0)))))

/-- **Local certificates, no bounded one**: for the mean matrix of the block climb a positive finite
excessive vector exists, every diagonal return mean is at most one, and every excessive vector
finite at `G_1` tends to zero along the block exits. -/
theorem localCertificates :
    (∃ y : BlockRule → ℝ≥0∞, (∀ R, 0 < y R ∧ y R ≠ ⊤) ∧
      (blockSkeleton.meanMatrix blockLaw.rows).IsExcessive y) ∧
    (∀ R n, (blockSkeleton.meanMatrix blockLaw.rows ^ n) R R ≤ 1) ∧
    (∀ y : BlockRule → ℝ≥0∞, (blockSkeleton.meanMatrix blockLaw.rows).IsExcessive y →
      y (gate 0) ≠ ⊤ → Tendsto (fun j => y (block j (lastLevel j))) atTop (𝓝 0)) :=
  ⟨⟨certificate, certificate_pos, isExcessive_certificate⟩, pow_meanMatrix_apply_self_le_one,
    fun _ hy hfin => tendsto_exit_of_isExcessive hy hfin⟩

/-! ### The law finishes -/

/-- **The law of the block climb finishes**: its finishing probabilities are `1` at every rule. -/
theorem isFinishing_blockLaw : blockSkeleton.IsFinishing blockLaw.rows := by
  set q := blockSkeleton.extinctionVector blockLaw.rows with hq
  set u : BlockRule → ℝ≥0∞ := 1 - q with hu
  have hsub : u ≤ blockSkeleton.meanMatrix blockLaw.rows • u :=
    one_sub_extinctionVector_le_meanMatrix_smul blockLaw
  have hu1 : ∀ R, u R ≤ 1 := fun R => tsub_le_self
  have hfin : ∀ R, u R ≠ ⊤ := fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hu1 R)
  set v : BlockRule → ℝ := fun R => (u R).toReal with hv
  have hv0 : ∀ R, 0 ≤ v R := fun R => ENNReal.toReal_nonneg
  have hv1 : ∀ R, v R ≤ 1 := fun R =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hu1 R)
  -- the real inequalities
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
  have hlast : ∀ j, v (block j (lastLevel j)) ≤ exitShare j * v root := by
    intro j
    have h := hsub (block j (lastLevel j))
    rw [smul_apply_block_last] at h
    exact toR (exitShare_pos j).le h
  have hblock : ∀ j k (i : ℕ) (hi : i + k = (j + 1) ^ 2),
      v (block j ⟨i, by omega⟩) ≤ (3 / 2) ^ k * exitShare j * v root := by
    intro j k
    induction k with
    | zero =>
      intro i hi
      have : (⟨i, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) = lastLevel j := by
        ext; simp [lastLevel]; omega
      rw [this, pow_zero, one_mul]
      exact hlast j
    | succ k ih =>
      intro i hi
      have hlt : i < (j + 1) ^ 2 := by omega
      have h := hsub (block j ⟨i, by omega⟩)
      rw [smul_apply_block_lt _ (show ((⟨i, by omega⟩ : Fin _) : ℕ) < _ from hlt)] at h
      have h1 := toR (by norm_num) h
      have h2 := ih (i + 1) (by omega)
      calc v (block j ⟨i, _⟩) ≤ 3 / 2 * v (block j ⟨i + 1, _⟩) := h1
        _ ≤ 3 / 2 * ((3 / 2) ^ k * exitShare j * v root) := by gcongr
        _ = (3 / 2) ^ (k + 1) * exitShare j * v root := by ring
  have hexit : ∀ j, (3 / 2 : ℝ) ^ ((j + 1) ^ 2) * exitShare j = 1 := fun j => by
    unfold exitShare; rw [← mul_pow]; norm_num
  have hblock0 : ∀ j, v (block j 0) ≤ v root := by
    intro j
    have := hblock j ((j + 1) ^ 2) 0 (by omega)
    rwa [hexit, one_mul] at this
  -- the climb
  have hclimb : ∀ N j, v (gate j) ≤ 2 / 3 * v root + (1 / 4) ^ N := by
    intro N
    induction N with
    | zero => intro j; simp only [pow_zero]; linarith [hv1 (gate j), hv0 root]
    | succ N ih =>
      intro j
      have := hgate j
      have := hblock0 j
      have := ih (j + 1)
      rw [pow_succ]
      nlinarith
  have hclimb' : ∀ j, v (gate j) ≤ 2 / 3 * v root := fun j =>
    le_of_forall_le_add_mul_pow (B := 1) (q := 1 / 4) (by norm_num) (by norm_num) fun N =>
      (hclimb N j).trans_eq (by rw [one_mul])
  have hroot0 : v root = 0 := by
    have := hclimb' 0
    linarith [hv0 root]
  have hzero : ∀ R, v R = 0 := by
    intro R
    cases R with
    | root => exact hroot0
    | gate j => exact le_antisymm ((hclimb' j).trans_eq (by rw [hroot0, mul_zero])) (hv0 _)
    | block j i =>
      have := hblock j ((j + 1) ^ 2 - i) i (by omega)
      rw [hroot0, mul_zero] at this
      exact le_antisymm (by simpa using this) (hv0 _)
  change q = 1
  funext R
  have h0 : u R = 0 := by
    rw [← ENNReal.ofReal_toReal (hfin R)]
    change ENNReal.ofReal (v R) = 0
    rw [hzero R, ENNReal.ofReal_zero]
  have hle : 1 ≤ q R := tsub_eq_zero_iff_le.mp h0
  exact le_antisymm (extinctionVector_le_one blockLaw R) hle

/-- **Finishing without a bounded certificate**: the law of the block climb finishes, and every
excessive vector finite at `G_1` tends to zero along the block exits. -/
theorem finishing_without_bounded_certificate :
    blockSkeleton.IsFinishing blockLaw.rows ∧
      ∀ y : BlockRule → ℝ≥0∞, (blockSkeleton.meanMatrix blockLaw.rows).IsExcessive y →
        y (gate 0) ≠ ⊤ → Tendsto (fun j => y (block j (lastLevel j))) atTop (𝓝 0) :=
  ⟨isFinishing_blockLaw, fun _ hy hfin => tendsto_exit_of_isExcessive hy hfin⟩

/-! ### One infinite component -/

/-- **One component**: every rule of the block climb reaches every rule. -/
theorem mem_component (R S : BlockRule) : S ∈ blockSkeleton.component R := by
  have hroot : ∀ j, blockSkeleton.Reach root (gate j) := by
    intro j
    induction j with
    | zero => exact Relation.ReflTransGen.single ⟨(0 : Fin 2), by rw [mult_root_zero]; simp⟩
    | succ k ih => exact ih.tail ⟨(1 : Fin 3), by rw [mult_gate_one]; simp⟩
  have hup : ∀ j (i : ℕ) (hi : i < (j + 1) ^ 2 + 1),
      blockSkeleton.Reach (gate j) (block j ⟨i, hi⟩) := by
    intro j i
    induction i with
    | zero =>
      intro _
      exact Relation.ReflTransGen.single ⟨(0 : Fin 3), by rw [mult_gate_zero]; simp⟩
    | succ k ih =>
      intro hi
      have hk : ((⟨k, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) : ℕ) < (j + 1) ^ 2 := by
        change k < _; omega
      exact (ih (by omega)).tail ⟨(0 : Fin 2), by rw [(mult_block_lt hk).1]; simp⟩
  have hdown : ∀ j (k i : ℕ) (hi : i + k = (j + 1) ^ 2),
      blockSkeleton.Reach (block j ⟨i, by omega⟩) root := by
    intro j k
    induction k with
    | zero =>
      intro i hi
      have h : ¬ ((⟨i, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) : ℕ) < (j + 1) ^ 2 := by
        change ¬ i < _; omega
      exact Relation.ReflTransGen.single ⟨(0 : Fin 2), by rw [(mult_block_last h).1]; simp⟩
    | succ k ih =>
      intro i hi
      have hk : ((⟨i, by omega⟩ : Fin ((j + 1) ^ 2 + 1)) : ℕ) < (j + 1) ^ 2 := by
        change i < _; omega
      exact Relation.ReflTransGen.head ⟨(0 : Fin 2), by rw [(mult_block_lt hk).1]; simp⟩
        (ih (i + 1) (by omega))
  have hto : ∀ R, blockSkeleton.Reach R root := by
    intro R
    cases R with
    | root => exact Relation.ReflTransGen.refl
    | gate j => exact (hup j 0 (by omega)).trans (hdown j ((j + 1) ^ 2) 0 (by omega))
    | block j i => exact hdown j ((j + 1) ^ 2 - i) i (by omega)
  have hfrom : ∀ R, blockSkeleton.Reach root R := by
    intro R
    cases R with
    | root => exact Relation.ReflTransGen.refl
    | gate j => exact hroot j
    | block j i => exact (hroot j).trans (hup j i i.2)
  exact ⟨(hto R).trans (hfrom S), (hto S).trans (hfrom R)⟩

/-- The rules of the block climb are countably many. -/
instance countable_blockRule : Countable BlockRule := by
  refine Function.Injective.countable (f := fun R : BlockRule => match R with
    | .root => (Sum.inl 0 : ℕ ⊕ (ℕ ⊕ ℕ × ℕ))
    | .gate j => Sum.inr (Sum.inl j)
    | .block j i => Sum.inr (Sum.inr (j, (i : ℕ)))) ?_
  intro R S h
  cases R <;> cases S <;>
    simp_all only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      BlockRule.block.injEq]
  obtain ⟨rfl, h2⟩ := h
  exact ⟨trivial, heq_of_eq (Fin.ext h2)⟩

end BlockClimbWitness

end CountableSkeleton

end PricedGrammars

end
