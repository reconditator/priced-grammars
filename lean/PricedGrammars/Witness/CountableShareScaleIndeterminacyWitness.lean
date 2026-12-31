/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PricedGrammars.Countable.Law
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.FamilyOfALaw

/-!
# Witnesses: where the share scale determines neither the charge per node nor the mean row

Along the family of a law the share scale is `ms_R(sp^y) = (d^γ_Q(R) + (M_Q y)(R))/y(R)`. Where the
charge per node or an entry of the mean row at `R` is infinite, it is `∞` at every finite positive
`y`, and then the share scales over all `y` do not determine the first moments at `R`. Two two-rule
grammars show the two halves (the rule `R` is `false`, the rule `S` is `true`).

* **The charge per node is not determined.** `R → p_k` (`k ≥ 1`, `p_k` holding `k` references to
  `S`), `S → e`, with `p_k` charged `1` at odd and `2` at even `k`. Two strictly positive laws, each
  with an infinite mean `M_Q(R, S) = ∞` (a mass `2^{−(j+2)}` on `p_{2^{j+1}}`, respectively on
  `p_{2^{j+1}+1}`, over a geometric row `2^{−(n+2)}` on `p_{n+1}`), have the same share scale at
  every rule and every `y ∈ (0, ∞)^V`, and charges per node at `R` that differ by `1/2`.
* **The mean row is not determined.** `R → b | a_1 | a_2 | …` (`b` holding one reference to `S`,
  every `a_k` terminal), `S → e`, with `b` charged `1` and `a_k` charged `2^k`. Two strictly
  positive laws, each with an infinite charge per node at `R`, have the same share scale at every
  rule and every `y ∈ (0, ∞)^V`, and mean entries `M_Q(R, S) = 3/4` and `1/2`.

In the first grammar the two mean matrices agree (the only nonzero entry is `M_Q(R, S) = ∞`): it
shows the charge per node undetermined, not the mean row; the second grammar shows the mean row.

## Main definitions

* `ShareScaleIndeterminacyWitness.paritySkeleton`, `ShareScaleIndeterminacyWitness.parityCharge`,
  `ShareScaleIndeterminacyWitness.evenSpikeLaw`, `ShareScaleIndeterminacyWitness.oddSpikeLaw` —
  the first grammar, its charge and its two laws.
* `ShareScaleIndeterminacyWitness.exitSkeleton`, `ShareScaleIndeterminacyWitness.exitCharge`,
  `ShareScaleIndeterminacyWitness.heavyExitLaw`, `ShareScaleIndeterminacyWitness.lightExitLaw` —
  the second grammar, its charge and its two laws.

## Main results

* `ShareScaleIndeterminacyWitness.chargePerNode_not_determined` — the first grammar's two laws:
  strictly positive, infinite mean entry `M_Q(R, S) = ∞`, equal share scales at every rule and every
  `y ∈ (0, ∞)^V`, and different charges per node at `R`; exactly `d_even(R) = d_odd(R) + 1/2` with
  `d_odd(R)` finite (`ShareScaleIndeterminacyWitness.chargePerNode_evenSpikeLaw`,
  `ShareScaleIndeterminacyWitness.chargePerNode_oddSpikeLaw_ne_top`).
* `ShareScaleIndeterminacyWitness.meanRow_not_determined` — the second grammar's two laws:
  strictly positive, infinite charge per node at `R`, equal share scales at every rule and every
  finite `y`, and mean entries `M_Q(R, S) = 3/4` and `1/2`.

## Modeling decisions

* The rules are `Bool`: `false` is `R`, `true` is `S`. On `R` the production `n : ℕ` is `p_{n+1}`
  in the first grammar; in the second, `n = 0` is `b` and `n ≥ 1` is `a_n`. `S` has one production.
* The laws are given rows, read and never edited; the spikes are placed by `Function.extend` along
  an injective index map, so their sums are the sums of the spike masses.

## Scope

Witness grammars only; nothing else is claimed. The two general facts they rest on are
`CountableSkeleton.shareScale_lawFamily_eq_top_of_meanMatrix_eq_top` and
`CountableSkeleton.shareScale_lawFamily_eq_top_of_chargePerNode_eq_top`
(`PricedGrammars/Countable/FamilyOfALaw.lean`).

## Tags

witness, countable skeleton, family of a law, share scale, charge per node, mean matrix, infinite
mean
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### Where the share scale is infinite at every finite `y` -/

namespace ShareScaleIndeterminacyWitness

/-! ### Series used by both grammars -/

theorem tsum_inv_two_pow_add_two : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) = 2⁻¹ := by
  simp_rw [pow_succ _ (_ + 1)]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_inv_two_pow_add_one, one_mul]

/-- A series of spikes placed along an injective index map, against any weight. -/
theorem tsum_extend_mul {f : ℕ → ℕ} (hf : Function.Injective f) (s h : ℕ → ℝ≥0∞) :
    ∑' n, Function.extend f s 0 n * h n = ∑' j, s j * h (f j) := by
  have key : ∀ n, Function.extend f s 0 n * h n =
      Function.extend f (fun j => s j * h (f j)) 0 n := by
    intro n
    by_cases hn : ∃ j, f j = n
    · obtain ⟨j, rfl⟩ := hn
      rw [hf.extend_apply, hf.extend_apply]
    · rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn, Pi.zero_apply,
        zero_mul]
  rw [tsum_congr key, tsum_extend_zero hf]

/-! ### The first grammar: the charge per node is not determined -/

/-- **The parity grammar** `R → p_k` (`k ≥ 1`), `S → e`: the rule `R` is `false`, its production
`n : ℕ` is `p_{n+1}`, holding `n + 1` references to `S` (`true`); `S` has one terminal
production. -/
abbrev paritySkeleton : CountableSkeleton Bool where
  Production b := match b with
    | false => ℕ
    | true => Unit
  countable b := by cases b <;> infer_instance
  nonempty b := by cases b <;> infer_instance
  mult b := match b with
    | false => fun n => Finsupp.single true (n + 1)
    | true => fun _ => 0

/-- **The parity charge**: `p_k` is charged `1` at odd `k` and `2` at even `k` (`k = n + 1`); the
production of `S` is charged `1`. -/
def parityCharge : ∀ R, paritySkeleton.Production R → ℝ≥0
  | false, (n : ℕ) => if n % 2 = 0 then 1 else 2
  | true, _ => 1

/-- The spike index of the even-spike law: `p_{2^{j+1}}`, at an even `k`. -/
def evenSpike (j : ℕ) : ℕ := 2 ^ (j + 1) - 1

/-- The spike index of the odd-spike law: `p_{2^{j+1}+1}`, at an odd `k`. -/
def oddSpike (j : ℕ) : ℕ := 2 ^ (j + 1)

theorem evenSpike_injective : Function.Injective evenSpike := by
  intro a b h
  have ha : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
  have h' : 2 ^ (a + 1) = 2 ^ (b + 1) := by unfold evenSpike at h; omega
  exact Nat.succ_injective (Nat.pow_right_injective le_rfl h')

theorem oddSpike_injective : Function.Injective oddSpike := fun _ _ h =>
  Nat.succ_injective (Nat.pow_right_injective le_rfl h)

/-- The row on `R` of a spike law: `2^{−(n+2)}` at `p_{n+1}`, plus the mass `2^{−(j+2)}` at the
spike `f j`. -/
def spikeRow (f : ℕ → ℕ) (n : ℕ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ (n + 2) + Function.extend f (fun j => (2⁻¹ : ℝ≥0∞) ^ (j + 2)) 0 n

theorem tsum_spikeRow {f : ℕ → ℕ} (hf : Function.Injective f) : ∑' n, spikeRow f n = 1 := by
  unfold spikeRow
  rw [ENNReal.tsum_add, tsum_inv_two_pow_add_two, tsum_extend_zero hf, tsum_inv_two_pow_add_two,
    ENNReal.inv_two_add_inv_two]

theorem spikeRow_pos (f : ℕ → ℕ) (n : ℕ) : 0 < spikeRow f n :=
  (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _).trans_le le_self_add

/-- The law on the parity grammar whose row on `R` is the spike row of an injective spike map `f`.
-/
def parityLaw (f : ℕ → ℕ) (hf : Function.Injective f) : paritySkeleton.ProperLaw where
  productionLaw b := match b with
    | false => ⟨spikeRow f, ENNReal.summable.hasSum_iff.mpr (tsum_spikeRow hf)⟩
    | true => PMF.pure ()

/-- **The even-spike law**: the geometric row plus the spikes at `p_{2^{j+1}}` (even `k`). -/
def evenSpikeLaw : paritySkeleton.ProperLaw := parityLaw evenSpike evenSpike_injective

/-- **The odd-spike law**: the geometric row plus the spikes at `p_{2^{j+1}+1}` (odd `k`). -/
def oddSpikeLaw : paritySkeleton.ProperLaw := parityLaw oddSpike oddSpike_injective

theorem isPositiveLaw_parityLaw {f : ℕ → ℕ} (hf : Function.Injective f) :
    IsPositiveLaw (parityLaw f hf) := by
  rintro (_ | _) p
  · exact spikeRow_pos f p
  · change 0 < PMF.pure () p
    simp

theorem mult_paritySkeleton (n : ℕ) : (paritySkeleton.mult false n true : ℝ≥0∞) = n + 1 := by
  change ((Finsupp.single true (n + 1) true : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.single_eq_same]
  push_cast
  rfl

/-- **An infinite mean**: at the spike law `Q` on the parity grammar of an injective spike map with
`f j + 1 ≥ 2^{j+1}`, `M_Q(R, S) = ∞`. -/
theorem meanMatrix_parityLaw {f : ℕ → ℕ} (hf : Function.Injective f)
    (hge : ∀ j, 2 ^ (j + 1) ≤ f j + 1) :
    paritySkeleton.meanMatrix (parityLaw f hf).rows false true = ⊤ := by
  rw [meanMatrix_apply]
  have hterm : ∀ n : paritySkeleton.Production false,
      Function.extend f (fun j => (2⁻¹ : ℝ≥0∞) ^ (j + 2)) 0 n * ((n : ℕ) + 1 : ℝ≥0∞) ≤
        (parityLaw f hf).rows false n * (paritySkeleton.mult false n true : ℝ≥0∞) := by
    intro n
    rw [mult_paritySkeleton]
    exact mul_le_mul_left le_add_self _
  refine top_le_iff.mp (le_trans ?_ (ENNReal.tsum_le_tsum hterm))
  change ⊤ ≤ ∑' n : ℕ, Function.extend f (fun j => (2⁻¹ : ℝ≥0∞) ^ (j + 2)) 0 n * ((n : ℕ) + 1)
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  rw [tsum_extend_mul hf, ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) h2]
  refine ENNReal.tsum_le_tsum fun j => ?_
  calc (2⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ (j + 2) * (2 : ℝ≥0∞) ^ (j + 1) := by
        rw [pow_succ _ (j + 1), mul_right_comm, ← mul_pow,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 2) * ((f j : ℝ≥0∞) + 1) := by
        gcongr
        exact_mod_cast hge j

theorem meanMatrix_evenSpikeLaw : paritySkeleton.meanMatrix evenSpikeLaw.rows false true = ⊤ :=
  meanMatrix_parityLaw evenSpike_injective fun j => by
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    unfold evenSpike; omega

theorem meanMatrix_oddSpikeLaw : paritySkeleton.meanMatrix oddSpikeLaw.rows false true = ⊤ :=
  meanMatrix_parityLaw oddSpike_injective fun j => by unfold oddSpike; omega

/-- The charge per node at `R`, at the parity charge, of the spike law of an injective spike map:
the geometric part plus the spikes' masses times their charge. -/
theorem chargePerNode_parityLaw {f : ℕ → ℕ} (hf : Function.Injective f) :
    paritySkeleton.chargePerNode parityCharge (parityLaw f hf).rows false =
      (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) * (parityCharge false n : ℝ≥0∞)) +
        ∑' j, (2⁻¹ : ℝ≥0∞) ^ (j + 2) * (parityCharge false (f j) : ℝ≥0∞) := by
  rw [chargePerNode_apply]
  change ∑' n : ℕ, spikeRow f n * (parityCharge false n : ℝ≥0∞) = _
  simp_rw [spikeRow, add_mul]
  rw [ENNReal.tsum_add, tsum_extend_mul hf]

theorem parityCharge_le_two (n : ℕ) : (parityCharge false n : ℝ≥0∞) ≤ 2 := by
  change ((if n % 2 = 0 then 1 else 2 : ℝ≥0) : ℝ≥0∞) ≤ 2
  split_ifs <;> norm_num

theorem tsum_geometric_parityCharge_ne_top :
    ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) * (parityCharge false n : ℝ≥0∞) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) * 2) ?_
    (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (parityCharge_le_two n) _)
  rw [ENNReal.tsum_mul_right, tsum_inv_two_pow_add_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact ENNReal.one_ne_top

/-- **The charges per node differ by one half**: `d_even(R) = d_odd(R) + 1/2`, the odd-spike charge
per node finite (`chargePerNode_oddSpikeLaw_ne_top`). Here the charge is the parity charge. -/
theorem chargePerNode_evenSpikeLaw :
    paritySkeleton.chargePerNode parityCharge evenSpikeLaw.rows false =
      paritySkeleton.chargePerNode parityCharge oddSpikeLaw.rows false + 2⁻¹ := by
  have heven : ∀ j, (parityCharge false (evenSpike j) : ℝ≥0∞) = 2 := fun j => by
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hmod : evenSpike j % 2 ≠ 0 := by unfold evenSpike; rw [pow_succ]; omega
    change ((if evenSpike j % 2 = 0 then 1 else 2 : ℝ≥0) : ℝ≥0∞) = 2
    rw [if_neg hmod]
    rfl
  have hodd : ∀ j, (parityCharge false (oddSpike j) : ℝ≥0∞) = 1 := fun j => by
    have hmod : oddSpike j % 2 = 0 := by unfold oddSpike; rw [pow_succ]; omega
    change ((if oddSpike j % 2 = 0 then 1 else 2 : ℝ≥0) : ℝ≥0∞) = 1
    rw [if_pos hmod]
    rfl
  rw [evenSpikeLaw, oddSpikeLaw, chargePerNode_parityLaw, chargePerNode_parityLaw]
  simp_rw [heven, hodd, mul_one]
  rw [ENNReal.tsum_mul_right, tsum_inv_two_pow_add_two, add_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ENNReal.inv_two_add_inv_two]

/-- **The odd-spike law has a finite charge per node at `R`**, at the parity charge. -/
theorem chargePerNode_oddSpikeLaw_ne_top :
    paritySkeleton.chargePerNode parityCharge oddSpikeLaw.rows false ≠ ⊤ := by
  rw [oddSpikeLaw, chargePerNode_parityLaw]
  refine ENNReal.add_ne_top.mpr ⟨tsum_geometric_parityCharge_ne_top, ?_⟩
  refine ne_top_of_le_ne_top (b := ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 2) * 2) ?_
    (ENNReal.tsum_le_tsum fun j => mul_le_mul_right (parityCharge_le_two _) _)
  rw [ENNReal.tsum_mul_right, tsum_inv_two_pow_add_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact ENNReal.one_ne_top

/-- **The charge per node is not determined by the share scales**: the even- and odd-spike laws are
strictly positive, have `M_Q(R, S) = ∞`, have equal share scales at every rule and every
`y ∈ (0, ∞)^V`, and different charges per node at `R` (exactly: `d_even(R) = d_odd(R) + 1/2` with
`d_odd(R)` finite, `chargePerNode_evenSpikeLaw` and `chargePerNode_oddSpikeLaw_ne_top`). Here the
charge is the parity charge. -/
theorem chargePerNode_not_determined :
    IsPositiveLaw evenSpikeLaw ∧ IsPositiveLaw oddSpikeLaw ∧
      paritySkeleton.meanMatrix evenSpikeLaw.rows false true = ⊤ ∧
      paritySkeleton.meanMatrix oddSpikeLaw.rows false true = ⊤ ∧
      (∀ y : Bool → ℝ≥0∞, (∀ b, 0 < y b) → (∀ b, y b ≠ ⊤) → ∀ b,
        paritySkeleton.shareScale (paritySkeleton.lawFamily parityCharge evenSpikeLaw y) b =
          paritySkeleton.shareScale (paritySkeleton.lawFamily parityCharge oddSpikeLaw y) b) ∧
      paritySkeleton.chargePerNode parityCharge evenSpikeLaw.rows false ≠
        paritySkeleton.chargePerNode parityCharge oddSpikeLaw.rows false := by
  refine ⟨isPositiveLaw_parityLaw _, isPositiveLaw_parityLaw _, meanMatrix_evenSpikeLaw,
    meanMatrix_oddSpikeLaw, fun y hpos hfin b => ?_, fun h => ?_⟩
  swap
  · rw [chargePerNode_evenSpikeLaw] at h
    have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
    exact h2 ((ENNReal.add_right_inj chargePerNode_oddSpikeLaw_ne_top).mp
      (h.trans (add_zero _).symm))
  cases b
  · rw [shareScale_lawFamily_eq_top_of_meanMatrix_eq_top _ meanMatrix_evenSpikeLaw (hpos true)
        (hfin false),
      shareScale_lawFamily_eq_top_of_meanMatrix_eq_top _ meanMatrix_oddSpikeLaw (hpos true)
        (hfin false)]
  · rfl

/-! ### The second grammar: the mean row is not determined -/

/-- **The exit grammar** `R → b | a_1 | a_2 | …`, `S → e`: the rule `R` is `false`, its production
`0` is `b`, holding one reference to `S` (`true`), and its production `n ≥ 1` is the terminal
`a_n`; `S` has one terminal production. -/
abbrev exitSkeleton : CountableSkeleton Bool where
  Production b := match b with
    | false => ℕ
    | true => Unit
  countable b := by cases b <;> infer_instance
  nonempty b := by cases b <;> infer_instance
  mult b := match b with
    | false => fun n => if n = 0 then Finsupp.single true 1 else 0
    | true => fun _ => 0

/-- **The exit charge**: production `n` of `R` is charged `2^n` (`b` is charged `1`, `a_n` is
charged `2^n`); the production of `S` is charged `1`. -/
def exitCharge : ∀ R, exitSkeleton.Production R → ℝ≥0
  | false, (n : ℕ) => 2 ^ n
  | true, _ => 1

/-- The row on `R` of a law of the family: `a` at `b`, plus `c·2^{−(n+1)}` at production `n`. -/
def exitSkeletonLaw (a c : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := (if n = 0 then a else 0) + c * 2⁻¹ ^ (n + 1)

theorem tsum_exitSkeletonLaw (a c : ℝ≥0∞) : ∑' n, exitSkeletonLaw a c n = a + c := by
  unfold exitSkeletonLaw
  rw [ENNReal.tsum_add, tsum_ite_eq, ENNReal.tsum_mul_left,
    ENNReal.tsum_inv_two_pow_add_one, mul_one]

/-- **The heavy-exit law**: `Q(b) = 1/2 + 1/4`, `Q(a_n) = 2^{−(n+2)}`. -/
def heavyExitLaw : exitSkeleton.ProperLaw where
  productionLaw b := match b with
    | false => ⟨exitSkeletonLaw 2⁻¹ 2⁻¹, ENNReal.summable.hasSum_iff.mpr
        (by rw [tsum_exitSkeletonLaw, ENNReal.inv_two_add_inv_two])⟩
    | true => PMF.pure ()

/-- **The light-exit law**: `Q(b) = 1/2`, `Q(a_n) = 2^{−(n+1)}`. -/
def lightExitLaw : exitSkeleton.ProperLaw where
  productionLaw b := match b with
    | false => ⟨exitSkeletonLaw 0 1, ENNReal.summable.hasSum_iff.mpr
        (by rw [tsum_exitSkeletonLaw, zero_add])⟩
    | true => PMF.pure ()

theorem exitSkeletonLaw_pos (a : ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ 0) (n : ℕ) : 0 < exitSkeletonLaw a c n
    :=
  (ENNReal.mul_pos hc (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))).trans_le
    le_add_self

/-- The mean entry `M_Q(R, S)` of a law on the exit grammar is its mass at `b`. -/
theorem meanMatrix_exitSkeletonLaw (Q : exitSkeleton.ProperLaw) :
    exitSkeleton.meanMatrix Q.rows false true = Q.rows false (0 : ℕ) := by
  rw [meanMatrix_apply, tsum_eq_single (0 : ℕ)]
  · change Q.rows false (0 : ℕ) * ((Finsupp.single true 1 true : ℕ) : ℝ≥0∞) = _
    rw [Finsupp.single_eq_same, Nat.cast_one, mul_one]
  · intro n hn
    change Q.rows false n * (((if n = 0 then Finsupp.single true 1 else 0 : Bool →₀ ℕ) true : ℕ) :
      ℝ≥0∞) = 0
    rw [if_neg hn, Finsupp.zero_apply, Nat.cast_zero, mul_zero]

/-- **An infinite charge per node**: at a row of the family with `c ≠ 0`, `d^γ_Q(R) = ∞`. Here `Q`
is a law on the exit grammar and the charge is the exit charge. -/
theorem chargePerNode_exitSkeletonLaw_eq_top (Q : exitSkeleton.ProperLaw) {a c : ℝ≥0∞} (hc : c ≠ 0)
    (hQ : ∀ n : ℕ, Q.rows false n = exitSkeletonLaw a c n) :
    exitSkeleton.chargePerNode exitCharge Q.rows false = ⊤ := by
  rw [chargePerNode_apply]
  refine top_le_iff.mp (le_trans ?_ (ENNReal.tsum_le_tsum fun (n : ℕ) =>
    (mul_le_mul_left (show c * 2⁻¹ ^ (n + 1) ≤ Q.rows false n from by
      rw [hQ]; exact le_add_self) (exitCharge false n : ℝ≥0∞))))
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (mul_ne_zero hc h2)]
  refine ENNReal.tsum_le_tsum fun n => le_of_eq ?_
  change c * 2⁻¹ = c * 2⁻¹ ^ (n + 1) * ((2 ^ n : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.coe_pow, ENNReal.coe_ofNat, pow_succ, mul_assoc, mul_assoc, mul_comm (2⁻¹ : ℝ≥0∞),
    ← mul_assoc (2⁻¹ ^ n), ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_pow, one_mul]

/-- **The mean row is not determined by the share scales**: the heavy- and light-exit laws are
strictly positive, have infinite charges per node at `R`, have equal share scales at every rule and
every finite `y`, and mean entries `M_Q(R, S) = 1/2 + 1/4` and `1/2`.

Here the charge is the exit charge. The family of a law runs over the positive finite `y`, its
possible solved charges; the equality holds at zero values of `y` too. -/
theorem meanRow_not_determined :
    IsPositiveLaw heavyExitLaw ∧ IsPositiveLaw lightExitLaw ∧
      exitSkeleton.chargePerNode exitCharge heavyExitLaw.rows false = ⊤ ∧
      exitSkeleton.chargePerNode exitCharge lightExitLaw.rows false = ⊤ ∧
      (∀ y : Bool → ℝ≥0∞, (∀ b, y b ≠ ⊤) → ∀ b,
        exitSkeleton.shareScale (exitSkeleton.lawFamily exitCharge heavyExitLaw y) b =
          exitSkeleton.shareScale (exitSkeleton.lawFamily exitCharge lightExitLaw y) b) ∧
      exitSkeleton.meanMatrix heavyExitLaw.rows false true = 2⁻¹ + 4⁻¹ ∧
      exitSkeleton.meanMatrix lightExitLaw.rows false true = 2⁻¹ := by
  have hpos2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hdh := chargePerNode_exitSkeletonLaw_eq_top heavyExitLaw hpos2 fun _ => rfl
  have hdl := chargePerNode_exitSkeletonLaw_eq_top lightExitLaw one_ne_zero fun _ => rfl
  refine ⟨?_, ?_, hdh, hdl, fun y hfin b => ?_, ?_, ?_⟩
  · rintro (_ | _) p
    · exact exitSkeletonLaw_pos _ hpos2 p
    · change 0 < PMF.pure () p
      simp
  · rintro (_ | _) p
    · exact exitSkeletonLaw_pos _ one_ne_zero p
    · change 0 < PMF.pure () p
      simp
  · cases b
    · rw [shareScale_lawFamily_eq_top_of_chargePerNode_eq_top _ hdh (hfin false),
        shareScale_lawFamily_eq_top_of_chargePerNode_eq_top _ hdl (hfin false)]
    · rfl
  · rw [meanMatrix_exitSkeletonLaw]
    change exitSkeletonLaw 2⁻¹ 2⁻¹ 0 = _
    rw [exitSkeletonLaw, if_pos rfl, zero_add, pow_one, ← pow_two, ← ENNReal.inv_pow]
    norm_num
  · rw [meanMatrix_exitSkeletonLaw]
    change exitSkeletonLaw 0 1 0 = _
    rw [exitSkeletonLaw, if_pos rfl, zero_add, one_mul, pow_one]

end ShareScaleIndeterminacyWitness

end CountableSkeleton

end PricedGrammars

end
