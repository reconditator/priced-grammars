/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableLightBlockTowerWitness
import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Countable.Finishing

/-!
# The tower witness: irreducible, critical, light-block

On the tower witness `PricedGrammars.CountableSkeleton.LightBlockTowerWitness` (`o → ⟨o⟩⟨o⟩ | ⟨C_1⟩
| a`, `C_k → ⟨C_{k+1}⟩ | ⟨T_{k,0}⟩ | a`, the doubling towers `T_{k,i}` of height `k²` returning to
`o`, at the law with `t = (2 − S)/(4 − S)`, `S = Σ_{k ≥ 1} 2^{−k}(3/4)^{k²}`), the properties the
witness is used for: the mean matrix is irreducible (read through its entries of positive mean,
since the law has one zero entry); the first-return mass at `o` is exactly one, so the local rate at
`o` is one (critical); the taboo row sums at `o` grow at rate at most `7/8`; and the law is
light-block at `o`.

## Main results

* `CountableSkeleton.LightBlockTowerWitness.isIrreducible_meanMatrix` — irreducible mean matrix.
* `CountableSkeleton.LightBlockTowerWitness.evalENNReal_firstReturnSeries_one_eq_one`,
  `CountableSkeleton.LightBlockTowerWitness.localRate_hub` — `frm_o(1) = 1`, `ρ_loc(o) = 1`.
* `CountableSkeleton.LightBlockTowerWitness.coeffGrowthRate_tabooRowSumSeries_le` — block growth
  rate at `o` at most `7/8`.
* `CountableSkeleton.LightBlockTowerWitness.isLightBlock_law` — light-block at `o`.

## Modeling decisions

* The first-return mass is the first-entrance kernel at `{o}`, computed as the potential of the
  kernel tabooed at `o` against the column of `o`
  (`CountableSkeleton.LightBlockTowerWitness.returnVector`): the tower part by its finite
  recursion, the climb part as a least solution, bounded above by an explicit solution and below
  by its partial sums.
* The block growth rate is bounded by a vector `w ≥ 1` with `taboo_o(M) w ≤ (7/8) w`.

## Scope

A witness at one law. The block growth rate is bounded above by `7/8`; its exact value is not
proved. R-positivity, the radius of the first-return series and the unboundedness of the right
eigenvector are not stated here (R-positivity follows from light-block where every rule has finitely
many productions (`CountableSkeleton.IsLightBlock.isRPositive`)).

## Tags

witness, countable skeleton, light-block, critical, irreducible, first return, block growth rate
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LightBlockTowerWitness

/-! ### The mean matrix acting on vectors -/

theorem meanMatrix_smul_hub (y : Rule → ℝ≥0∞) :
    (skeleton.meanMatrix law.rows • y) .hub =
      ENNReal.ofReal hubShare * (2 * y .hub) +
        ENNReal.ofReal ((1 - hubShare) / 2) * y (.climb 0) := by
  rw [meanMatrix_smul_apply, tsum_fintype]
  change ∑ p : Fin 3, law.rows .hub p * _ = _
  rw [Fin.sum_univ_three, law_rows_hub, law_rows_hub, law_rows_hub]
  simp [hubRow]

theorem meanMatrix_smul_climb (k : ℕ) (y : Rule → ℝ≥0∞) :
    (skeleton.meanMatrix law.rows • y) (.climb k) =
      ENNReal.ofReal (1 / 2) * y (.climb (k + 1)) +
        ENNReal.ofReal ((1 / 2) ^ height k) * y (towerRule k 0) := by
  rw [meanMatrix_smul_apply, tsum_fintype]
  change ∑ p : Fin 3, law.rows (.climb k) p * _ = _
  rw [Fin.sum_univ_three, law_rows_climb, law_rows_climb, law_rows_climb]
  simp [climbRow, towerRule]

theorem meanMatrix_smul_tower (k i : ℕ) (hi : i < height k) (y : Rule → ℝ≥0∞) :
    (skeleton.meanMatrix law.rows • y) (towerRule k i) =
      ENNReal.ofReal (3 / 4) * (2 * y (towerRule k (i + 1))) := by
  have hm : min i ((k + 1) ^ 2) = i := min_eq_left hi.le
  have hm1 : min (i + 1) ((k + 1) ^ 2) = i + 1 := min_eq_left hi
  have he : towerRule k (i + 1) = Rule.tower k ⟨i + 1, by omega⟩ := by
    simp only [towerRule, Rule.tower.injEq, heq_eq_eq, true_and]
    exact Fin.ext hm1
  rw [meanMatrix_smul_apply, tsum_fintype]
  change ∑ p : Fin 2, law.rows (towerRule k i) p * _ = _
  rw [Fin.sum_univ_two, law_rows_tower, law_rows_tower, he]
  simp [towerRow, hm, show i < (k + 1) ^ 2 from hi]

theorem meanMatrix_smul_top (k : ℕ) (y : Rule → ℝ≥0∞) :
    (skeleton.meanMatrix law.rows • y) (towerRule k (height k)) =
      ENNReal.ofReal (1 / 2) * y .hub := by
  rw [meanMatrix_smul_apply, tsum_fintype]
  change ∑ p : Fin 2, law.rows (towerRule k (height k)) p * _ = _
  rw [Fin.sum_univ_two, law_rows_tower, law_rows_tower]
  simp [towerRow]

/-- The kernel tabooed at `o` acts as the kernel on the vector set to zero at `o`. Here the law is
that of the tower witness. -/
theorem taboo_smul (y : Rule → ℝ≥0∞) (R : Rule) :
    ((skeleton.meanMatrix law.rows).taboo {Rule.hub} • y) R =
      (skeleton.meanMatrix law.rows • fun j => if j = .hub then 0 else y j) R := by
  rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply]
  refine tsum_congr fun j => ?_
  by_cases hj : j = .hub
  · rw [if_pos hj, mul_zero, NonnegKernel.taboo_apply_of_mem _ (by simp [hj]), zero_mul]
  · rw [if_neg hj, NonnegKernel.taboo_apply_of_notMem _ (by simp [hj])]

/-! ### Irreducibility -/

theorem meanMatrix_apply_eq_smul (a b : Rule) :
    skeleton.meanMatrix law.rows a b =
      (skeleton.meanMatrix law.rows • fun j => if j = b then 1 else 0) a := by
  rw [NonnegKernel.smul_apply]
  simp

theorem towerRule_val (k : ℕ) (i : Fin ((k + 1) ^ 2 + 1)) : towerRule k i = .tower k i := by
  simp only [towerRule, Rule.tower.injEq, heq_eq_eq, true_and]
  exact Fin.ext (min_eq_left (Nat.lt_succ_iff.1 i.2))

/-- The rules reach `o` through entries of positive mean. Here the law is that of the tower witness.
-/
theorem transGen_hub (R : Rule) :
    Relation.TransGen (fun a b => skeleton.meanMatrix law.rows a b ≠ 0) R .hub := by
  have htop : ∀ k, Relation.TransGen (fun a b => skeleton.meanMatrix law.rows a b ≠ 0)
      (towerRule k (height k)) .hub := fun k => .single (by
    rw [meanMatrix_apply_eq_smul, meanMatrix_smul_top]; simp)
  have htower : ∀ k j, j ≤ height k → Relation.TransGen
      (fun a b => skeleton.meanMatrix law.rows a b ≠ 0) (towerRule k (height k - j)) .hub := by
    intro k j
    induction j with
    | zero => intro _; simpa using htop k
    | succ j ih =>
      intro hj
      refine Relation.TransGen.head ?_ (ih (by omega))
      rw [meanMatrix_apply_eq_smul, meanMatrix_smul_tower k _ (by omega),
        show height k - (j + 1) + 1 = height k - j by omega]
      simp
  have hclimb : ∀ k, Relation.TransGen (fun a b => skeleton.meanMatrix law.rows a b ≠ 0)
      (.climb k) .hub := fun k => by
    refine Relation.TransGen.head ?_ (by simpa using htower k (height k) le_rfl)
    rw [meanMatrix_apply_eq_smul, meanMatrix_smul_climb]
    simp
  match R with
  | .hub => exact .single (by
      rw [meanMatrix_apply_eq_smul, meanMatrix_smul_hub]; simp [hubShare_pos])
  | .climb k => exact hclimb k
  | .tower k i =>
    rw [← towerRule_val]
    have h := htower k (height k - i) (by omega)
    rwa [show height k - (height k - i) = i by have := i.2; simp only [height]; omega] at h

/-- `o` reaches every rule through entries of positive mean. Here the law is that of the tower
witness. -/
theorem reflTransGen_hub (S : Rule) :
    Relation.ReflTransGen (fun a b => skeleton.meanMatrix law.rows a b ≠ 0) .hub S := by
  have hclimb : ∀ k, Relation.ReflTransGen (fun a b => skeleton.meanMatrix law.rows a b ≠ 0)
      .hub (.climb k) := fun k => by
    induction k with
    | zero => exact .single (by
        rw [meanMatrix_apply_eq_smul, meanMatrix_smul_hub]; simp [hubShare_lt_one])
    | succ k ih => exact ih.tail (by rw [meanMatrix_apply_eq_smul, meanMatrix_smul_climb]; simp)
  have htower : ∀ k i, i ≤ height k → Relation.ReflTransGen
      (fun a b => skeleton.meanMatrix law.rows a b ≠ 0) .hub (towerRule k i) := by
    intro k i
    induction i with
    | zero =>
      intro _
      exact (hclimb k).tail (by rw [meanMatrix_apply_eq_smul, meanMatrix_smul_climb]; simp)
    | succ i ih =>
      intro hi
      exact (ih (by omega)).tail (by
        rw [meanMatrix_apply_eq_smul, meanMatrix_smul_tower k i (by omega)]; simp)
  match S with
  | .hub => exact .refl
  | .climb k => exact hclimb k
  | .tower k i =>
    rw [← towerRule_val]
    exact htower k i (Nat.lt_succ_iff.1 i.2)

/-- **The mean matrix is irreducible**, through its entries of positive mean (the law is not
strictly positive, so this is read on the kernel, not on the references). Here the law is that of
the tower witness. -/
theorem isIrreducible_meanMatrix : (skeleton.meanMatrix law.rows).IsIrreducible :=
  fun R S => (transGen_hub R).trans_left (reflTransGen_hub S)

/-! ### The first-return mass at `o` -/

/-- The mean mass `(3/4)^{(k+1)²}/2` of `o`-leaves of the tower of `C_{k+1}`, per entry of
`C_{k+1}`. -/
def towerReturn (k : ℕ) : ℝ := (3 / 4) ^ height k / 2

theorem summable_climbReturn (k : ℕ) :
    Summable fun j : ℕ => (1 / 2 : ℝ) ^ j * towerReturn (k + j) :=
  Summable.of_nonneg_of_le (fun j => by unfold towerReturn; positivity)
    (fun j => by
      unfold towerReturn
      exact mul_le_of_le_one_right (by positivity)
        (by have := pow_le_one₀ (n := height (k + j)) (by norm_num : (0 : ℝ) ≤ 3 / 4)
              (by norm_num); linarith))
    (summable_geometric_two)

/-- The first-passage mass from `C_{k+1}` to `o`: `Σ_j 2^{−j}(3/4)^{(k+j+1)²}/2`. -/
def climbReturn (k : ℕ) : ℝ := ∑' j : ℕ, (1 / 2) ^ j * towerReturn (k + j)

theorem climbReturn_nonneg (k : ℕ) : 0 ≤ climbReturn k :=
  tsum_nonneg fun j => by unfold towerReturn; positivity

theorem climbReturn_eq (k : ℕ) :
    climbReturn k = towerReturn k + 1 / 2 * climbReturn (k + 1) := by
  unfold climbReturn
  rw [(summable_climbReturn k).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul, add_zero]
  congr 1
  refine tsum_congr fun j => ?_
  rw [show k + (j + 1) = k + 1 + j by omega, pow_succ]
  ring

theorem climbReturn_zero : climbReturn 0 = towerSum := by
  unfold climbReturn towerSum towerReturn
  refine tsum_congr fun j => ?_
  rw [zero_add, pow_succ]
  ring

theorem hubShare_return : 2 * hubShare + (1 - hubShare) / 2 * towerSum = 1 := by
  have h := towerSum_le_one
  unfold hubShare
  have : 4 - towerSum ≠ 0 := by linarith
  field_simp
  ring

/-- The first-passage vector to `o` counted at the mean: the potential of the kernel tabooed at
`o` against the column of `o`. -/
def returnVector : Rule → ℝ≥0∞ :=
  ((skeleton.meanMatrix law.rows).taboo {Rule.hub}).potential
    fun r => skeleton.meanMatrix law.rows r .hub

theorem evalENNReal_firstReturnSeries_one :
    evalENNReal ((skeleton.meanMatrix law.rows).firstReturnSeries .hub) 1 = returnVector .hub := by
  rw [← NonnegKernel.firstEntranceKernel_singleton_apply_self,
    NonnegKernel.firstEntranceKernel_apply, returnVector, NonnegKernel.potential_apply]
  refine tsum_congr fun n => ?_
  rw [NonnegKernel.mul_apply, NonnegKernel.smul_apply]

theorem returnVector_eq (R : Rule) :
    returnVector R = skeleton.meanMatrix law.rows R .hub +
      (skeleton.meanMatrix law.rows • fun j => if j = .hub then 0 else returnVector j) R := by
  have h := (NonnegKernel.isLeast_potential_of_eq
    ((skeleton.meanMatrix law.rows).taboo {Rule.hub})
    fun r => skeleton.meanMatrix law.rows r .hub).1
  have h' := congrFun h R
  rw [Pi.add_apply, taboo_smul] at h'
  exact h'

theorem towerRule_ne_hub (k i : ℕ) : towerRule k i ≠ .hub := by simp [towerRule]

theorem meanMatrix_hub_hub :
    skeleton.meanMatrix law.rows .hub .hub = ENNReal.ofReal hubShare * 2 := by
  rw [meanMatrix_apply_eq_smul, meanMatrix_smul_hub]; simp

theorem meanMatrix_climb_hub (k : ℕ) : skeleton.meanMatrix law.rows (.climb k) .hub = 0 := by
  rw [meanMatrix_apply_eq_smul, meanMatrix_smul_climb]; simp [towerRule]

theorem meanMatrix_tower_hub (k i : ℕ) (hi : i < height k) :
    skeleton.meanMatrix law.rows (towerRule k i) .hub = 0 := by
  rw [meanMatrix_apply_eq_smul, meanMatrix_smul_tower k i hi]; simp [towerRule]

theorem meanMatrix_top_hub (k : ℕ) :
    skeleton.meanMatrix law.rows (towerRule k (height k)) .hub = ENNReal.ofReal (1 / 2) := by
  rw [meanMatrix_apply_eq_smul, meanMatrix_smul_top]; simp

theorem returnVector_tower (k j : ℕ) (hj : j ≤ height k) :
    returnVector (towerRule k (height k - j)) = ENNReal.ofReal (1 / 2 * (3 / 2) ^ j) := by
  induction j with
  | zero =>
    rw [returnVector_eq, Nat.sub_zero, meanMatrix_top_hub, meanMatrix_smul_top]
    simp
  | succ j ih =>
    have hi : height k - (j + 1) < height k := by omega
    rw [returnVector_eq, meanMatrix_tower_hub k _ hi, meanMatrix_smul_tower k _ hi, zero_add,
      if_neg (towerRule_ne_hub _ _), show height k - (j + 1) + 1 = height k - j by omega,
      ih (by omega), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

theorem returnVector_climb (k : ℕ) :
    returnVector (.climb k) = ENNReal.ofReal (1 / 2) * returnVector (.climb (k + 1)) +
      ENNReal.ofReal (towerReturn k) := by
  have h0 := returnVector_tower k (height k) le_rfl
  rw [Nat.sub_self] at h0
  rw [returnVector_eq, meanMatrix_climb_hub, meanMatrix_smul_climb, zero_add, if_neg (by simp),
    if_neg (towerRule_ne_hub _ _), h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold towerReturn
  rw [show (3 / 4 : ℝ) ^ height k = (1 / 2) ^ height k * (3 / 2) ^ height k by
    rw [← mul_pow]; norm_num]
  ring

theorem returnVector_hub :
    returnVector .hub = ENNReal.ofReal hubShare * 2 +
      ENNReal.ofReal ((1 - hubShare) / 2) * returnVector (.climb 0) := by
  rw [returnVector_eq, meanMatrix_hub_hub, meanMatrix_smul_hub, if_pos rfl, if_neg (by simp)]
  simp

theorem le_returnVector_climb (J k : ℕ) :
    ENNReal.ofReal (∑ j ∈ Finset.range J, (1 / 2) ^ j * towerReturn (k + j)) ≤
      returnVector (.climb k) := by
  induction J generalizing k with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ', returnVector_climb]
    have h := ih (k + 1)
    have hs : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ (j + 1) * towerReturn (k + (j + 1)) =
        1 / 2 * ∑ j ∈ Finset.range J, (1 / 2) ^ j * towerReturn (k + 1 + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show k + (j + 1) = k + 1 + j by omega, pow_succ]
      ring
    rw [hs, pow_zero, one_mul, add_zero, ENNReal.ofReal_add (by
        unfold towerReturn; positivity) (by unfold towerReturn; positivity),
      ENNReal.ofReal_mul (by norm_num)]
    gcongr

theorem ofReal_climbReturn_le (k : ℕ) :
    ENNReal.ofReal (climbReturn k) ≤ returnVector (.climb k) := by
  rw [climbReturn, ENNReal.ofReal_tsum_of_nonneg (fun j => by unfold towerReturn; positivity)
    (summable_climbReturn k), ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun J => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by unfold towerReturn; positivity)]
  exact le_returnVector_climb J k

/-- The candidate first-passage vector to `o`: `2t + (1 − t)/2 · S` at `o`, the climb's
first-passage mass along the climb, and `(3/2)^{(k+1)² − i}/2` up the tower. Here
`S = Σ_{k ≥ 0} 2^{−(k+1)} (3/4)^{(k+1)²}` is the tower sum. -/
def returnBound : Rule → ℝ≥0∞
  | .hub => ENNReal.ofReal (2 * hubShare + (1 - hubShare) / 2 * climbReturn 0)
  | .climb k => ENNReal.ofReal (climbReturn k)
  | .tower k i => ENNReal.ofReal (1 / 2 * (3 / 2) ^ (height k - i))

theorem returnBound_towerRule (k i : ℕ) (hi : i ≤ height k) :
    returnBound (towerRule k i) = ENNReal.ofReal (1 / 2 * (3 / 2) ^ (height k - i)) := by
  simp only [returnBound, min_eq_left hi]

theorem returnVector_le_returnBound : returnVector ≤ returnBound := by
  have ht := hubShare_lt_one
  have ht0 := hubShare_pos
  refine NonnegKernel.potential_le_of_le _ fun R => ?_
  rw [Pi.add_apply, taboo_smul]
  match R with
  | .hub =>
    rw [meanMatrix_hub_hub, meanMatrix_smul_hub, if_pos rfl, if_neg (by simp)]
    simp only [mul_zero, zero_add, returnBound]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by linarith) (climbReturn_nonneg 0)), mul_comm hubShare 2]
  | .climb k =>
    rw [meanMatrix_climb_hub, meanMatrix_smul_climb, if_neg (by simp),
      if_neg (towerRule_ne_hub _ _), returnBound_towerRule k 0 (Nat.zero_le _), zero_add]
    simp only [returnBound, Nat.sub_zero]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (climbReturn_nonneg _)) (by positivity),
      climbReturn_eq k]
    refine le_of_eq (congrArg _ ?_)
    unfold towerReturn
    rw [show (3 / 4 : ℝ) ^ height k = (1 / 2) ^ height k * (3 / 2) ^ height k by
      rw [← mul_pow]; norm_num]
    ring
  | .tower k i =>
    have hi : (i : ℕ) ≤ height k := Nat.lt_succ_iff.1 i.2
    rw [← towerRule_val, returnBound_towerRule k i hi]
    rcases hi.lt_or_eq with hlt | heq
    · rw [meanMatrix_tower_hub k i hlt, meanMatrix_smul_tower k i hlt,
        if_neg (towerRule_ne_hub _ _), returnBound_towerRule k (i + 1) hlt, zero_add,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)]
      refine le_of_eq (congrArg _ ?_)
      have key : ∀ a b : ℕ, b < a →
          (3 / 4 : ℝ) * (2 * (1 / 2 * (3 / 2) ^ (a - (b + 1)))) = 1 / 2 * (3 / 2) ^ (a - b) := by
        intro a b hab
        rw [show a - b = a - (b + 1) + 1 by omega, pow_succ]
        ring
      exact key _ _ hlt
    · have h : towerRule k (i : ℕ) = towerRule k (height k) := by rw [heq]
      rw [h, meanMatrix_top_hub, meanMatrix_smul_top, if_pos rfl, heq]
      simp

/-- **Criticality: the first-return mass at `o` is one**, `frm_o(1) = 2t + (1 − t)S/2 = 1`. Here
`S = Σ_{k ≥ 0} 2^{−(k+1)} (3/4)^{(k+1)²}` is the tower sum. -/
theorem evalENNReal_firstReturnSeries_one_eq_one :
    evalENNReal ((skeleton.meanMatrix law.rows).firstReturnSeries .hub) 1 = 1 := by
  have ht := hubShare_lt_one
  have ht0 := hubShare_pos
  have hval : ENNReal.ofReal hubShare * 2 +
      ENNReal.ofReal ((1 - hubShare) / 2) * ENNReal.ofReal (climbReturn 0) = 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (climbReturn_nonneg 0)),
      climbReturn_zero, mul_comm hubShare 2, hubShare_return, ENNReal.ofReal_one]
  rw [evalENNReal_firstReturnSeries_one]
  refine le_antisymm ((returnVector_le_returnBound .hub).trans_eq ?_) ?_
  · rw [← hval, returnBound, climbReturn_zero, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) towerSum_nonneg),
      mul_comm hubShare 2]
  · rw [← hval, returnVector_hub]
    gcongr
    exact ofReal_climbReturn_le 0

/-- **The local rate at `o` is one** (critical). Here the law is that of the tower witness. -/
theorem localRate_hub : skeleton.localRate law.rows .hub = 1 := by
  rw [localRate_eq, NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one
    evalENNReal_firstReturnSeries_one_eq_one, inv_one]

/-! ### The block growth rate and the light-block property -/

/-- A vector `w ≥ 1` with `taboo_o(M) w ≤ (7/8) w`: `4` at `o`, `3` along the climb,
`(12/7)^{(k+1)² − i}` up the tower. -/
def blockWeight : Rule → ℝ≥0∞
  | .hub => 4
  | .climb _ => 3
  | .tower k i => ENNReal.ofReal ((12 / 7) ^ (height k - i))

theorem blockWeight_towerRule (k i : ℕ) (hi : i ≤ height k) :
    blockWeight (towerRule k i) = ENNReal.ofReal ((12 / 7) ^ (height k - i)) := by
  simp only [blockWeight, min_eq_left hi]

theorem one_le_blockWeight (R : Rule) : 1 ≤ blockWeight R := by
  match R with
  | .hub => simp [blockWeight]
  | .climb _ => simp [blockWeight]
  | .tower k i =>
    simp only [blockWeight]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))

theorem taboo_smul_blockWeight_le :
    (skeleton.meanMatrix law.rows).taboo {Rule.hub} • blockWeight ≤
      ENNReal.ofReal (7 / 8) • blockWeight := by
  have ht := hubShare_lt_one
  have ht0 := hubShare_pos
  intro R
  rw [taboo_smul, Pi.smul_apply, smul_eq_mul]
  match R with
  | .hub =>
    rw [meanMatrix_smul_hub, if_pos rfl, if_neg (by simp)]
    simp only [blockWeight, mul_zero, zero_add]
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  | .climb k =>
    rw [meanMatrix_smul_climb, if_neg (by simp), if_neg (towerRule_ne_hub _ _),
      blockWeight_towerRule k 0 (Nat.zero_le _)]
    simp only [blockWeight, Nat.sub_zero]
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : (1 / 2 : ℝ) ^ height k * (12 / 7) ^ height k ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  | .tower k i =>
    have hi : (i : ℕ) ≤ height k := Nat.lt_succ_iff.1 i.2
    rw [← towerRule_val, blockWeight_towerRule k i hi]
    rcases hi.lt_or_eq with hlt | heq
    · rw [meanMatrix_smul_tower k i hlt, if_neg (towerRule_ne_hub _ _),
        blockWeight_towerRule k (i + 1) hlt, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)]
      refine le_of_eq (congrArg _ ?_)
      have key : ∀ a b : ℕ, b < a →
          (3 / 4 : ℝ) * (2 * (12 / 7) ^ (a - (b + 1))) = 7 / 8 * (12 / 7) ^ (a - b) := by
        intro a b hab
        rw [show a - b = a - (b + 1) + 1 by omega, pow_succ]
        ring
      exact key _ _ hlt
    · have h : towerRule k (i : ℕ) = towerRule k (height k) := by rw [heq]
      rw [h, meanMatrix_smul_top, if_pos rfl]
      simp

/-- **The taboo row sums at `o` grow at rate at most `7/8`**: `(taboo_o(M)^m 𝟙)(o) ≤ 4 (7/8)^m`.
Here the law is that of the tower witness. -/
theorem coeffGrowthRate_tabooRowSumSeries_le :
    ((skeleton.meanMatrix law.rows).tabooRowSumSeries .hub).coeffGrowthRate ≤
      ENNReal.ofReal (7 / 8) := by
  have hc : ∀ m, coeff m ((skeleton.meanMatrix law.rows).tabooRowSumSeries .hub) ≤
      4 * ENNReal.ofReal (7 / 8) ^ m := fun m => by
    rw [NonnegKernel.coeff_tabooRowSumSeries]
    have h1 := NonnegKernel.smul_mono_right
      ((skeleton.meanMatrix law.rows).taboo {Rule.hub} ^ m) one_le_blockWeight .hub
    have h2 := NonnegKernel.pow_smul_le_pow_smul_of_smul_le taboo_smul_blockWeight_le m .hub
    rw [Pi.smul_apply, smul_eq_mul] at h2
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = 4 * ENNReal.ofReal (7 / 8) ^ m := by simp only [blockWeight]; ring
  unfold PowerSeries.coeffGrowthRate
  rw [← (ENNReal.tendsto_mul_pow_rpow_one_div (c := 4) (by norm_num) (by norm_num)
    (ENNReal.ofReal (7 / 8))).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun m =>
    ENNReal.rpow_le_rpow (hc m) (by positivity))

/-- **Light-block at `o`**: the block growth rate (at most `7/8`) lies below the local rate `1`, and
the column of `o` is bounded (by `2`). Here the law is that of the tower witness. -/
theorem isLightBlock_law : skeleton.IsLightBlock law.rows .hub := by
  refine ⟨?_, lt_of_le_of_lt (iSup_le fun R => ?_) (by norm_num : (2 : ℝ≥0∞) < ⊤)⟩
  · rw [← localRate_eq, localRate_hub]
    exact coeffGrowthRate_tabooRowSumSeries_le.trans_lt (by rw [ENNReal.ofReal_lt_one]; norm_num)
  · have ht := hubShare_lt_one
    match R with
    | .hub =>
      rw [meanMatrix_hub_hub]
      calc ENNReal.ofReal hubShare * 2 ≤ 1 * 2 := by
            gcongr; exact ENNReal.ofReal_le_one.2 ht.le
        _ = 2 := one_mul 2
    | .climb k => rw [meanMatrix_climb_hub]; exact zero_le
    | .tower k i =>
      have hi : (i : ℕ) ≤ height k := Nat.lt_succ_iff.1 i.2
      rw [← towerRule_val]
      rcases hi.lt_or_eq with hlt | heq
      · rw [meanMatrix_tower_hub k i hlt]; exact zero_le
      · have h : towerRule k (i : ℕ) = towerRule k (height k) := by rw [heq]
        rw [h, meanMatrix_top_hub]
        exact (ENNReal.ofReal_le_one.2 (by norm_num)).trans (by norm_num)

end LightBlockTowerWitness

end CountableSkeleton

end PricedGrammars
