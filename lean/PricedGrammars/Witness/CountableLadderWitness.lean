/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.ReadOff
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-!
# A ladder: every rule its own component, the component radii tending to one

Rules `R_n` (`n ≥ 1`) with the productions `R_n → a | ⟨R_n⟩ | ⟨R_{n+1}⟩` and the law
`((3/4)2^{−n}, 1 − 2^{−n}, (1/4)2^{−n})`, at the unit charge. Each rule reaches only itself and
the rules above it, so each rule is its own component, a linear cyclic one: the only return to
`R_n` is its loop, of mean `1 − 2^{−n}`, which is the local rate at `R_n`. The local rates are
below one and tend to one, so no uniform gap below one bounds them, and the bounded spectral
radius is one. Yet the expected charge is finite, `Γ̄(R_n) = 2^{n+1}`: the law is a law of finite
expected charge, in the chart's image, with an unbounded expected charge. Its read-off at `R_3` is
`(3/512, 119/128, 33/512)`.

The rule `R_n` is the rule `n − 1` of the skeleton: rule `k` carries `2^{−(k+1)}`.

## Main definitions

* `CountableSkeleton.LadderWitness.ladder` — the skeleton, rules `ℕ` (rule `k` is `R_{k+1}`),
  productions `Fin 3`.
* `CountableSkeleton.LadderWitness.ladderRow`, `CountableSkeleton.LadderWitness.ladderLaw` — the
  rows and the law.

## Main results

* `CountableSkeleton.LadderWitness.productive`, `CountableSkeleton.LadderWitness.isPositiveLaw` —
  a strictly positive law on a productive skeleton.
* `CountableSkeleton.LadderWitness.expectedCharge_ladderLaw` — `Γ̄(R_{k+1}) = 2^{k+2}` at the
  unit charge; `CountableSkeleton.LadderWitness.mem_lawsOfFiniteExpectedCharge` — the law is of
  finite expected charge; `CountableSkeleton.LadderWitness.iSup_expectedCharge` — unbounded.
* `CountableSkeleton.LadderWitness.component_eq` — every rule is its own component;
  `CountableSkeleton.LadderWitness.refs_self`, `CountableSkeleton.LadderWitness.refs_succ`,
  `CountableSkeleton.LadderWitness.refsBoundedBy_one` — each a loop, the components an infinite
  descending chain, at most one reference per production.
* `CountableSkeleton.LadderWitness.localRate_ladderLaw` — the local rate at `R_{k+1}` is
  `1 − 2^{−(k+1)}`; `CountableSkeleton.LadderWitness.tendsto_localRate`,
  `CountableSkeleton.LadderWitness.iSup_localRate` — the local rates tend to one, their supremum is
  one, and each is below one.
* `CountableSkeleton.LadderWitness.boundedSpectralRadius_ladderLaw` — `ρ_∞ = 1`.
* `CountableSkeleton.LadderWitness.chartInv_two` — the read-off at `R_3`.
* `CountableSkeleton.LadderWitness.mem_image_componentRadii_tendsto_one` — the law in the chart's
  image with the component radii and the bounded spectral radius, in one statement.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; the law is assembled by
  `PMF.ofFintype`. The rules are indexed from `0`, so rule `k` is `R_{k+1}`.
* The component of a rule is `CountableSkeleton.component`, its radius the local rate
  `CountableSkeleton.localRate` (the convergence norm of the mean matrix), the expected charge
  `CountableSkeleton.expectedCharge`, the chart's image the set
  `CountableSkeleton.lawsOfFiniteExpectedCharge`, the read-off `CountableSkeleton.chartInv`.

## Scope

A witness: one grammar with infinitely many rules, at one law and the unit charge. The global
rate and the composition of context laws along the ladder are not stated.

## Tags

witness, countable skeleton, ladder, components, local rate, expected charge, chart
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LadderWitness

/-- **The ladder**: rules `k = 0, 1, …` (rule `k` is `R_{k+1}`), three productions at every rule,
in the order `a`, `⟨R_{k+1}⟩` (the loop), `⟨R_{k+2}⟩` (the step up). -/
abbrev ladder : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult k := ![0, Finsupp.single k 1, Finsupp.single (k + 1) 1]

/-- The rows of the law at rule `k` (`R_{k+1}`, `t = 2^{−(k+1)}`): `(3t/4, 1 − t, t/4)`. -/
def ladderRow (k : ℕ) : Fin 3 → ℝ :=
  ![3 / 4 * (1 / 2) ^ (k + 1), 1 - (1 / 2) ^ (k + 1), 1 / 4 * (1 / 2) ^ (k + 1)]

theorem half_pow_pos (k : ℕ) : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity

theorem half_pow_le (k : ℕ) : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 :=
  pow_le_of_le_one (by norm_num) (by norm_num) (by omega)

theorem ladderRow_pos (k : ℕ) (p : Fin 3) : 0 < ladderRow k p := by
  have h0 := half_pow_pos k
  have h1 := half_pow_le k
  fin_cases p
  · change 0 < 3 / 4 * (1 / 2 : ℝ) ^ (k + 1); positivity
  · change 0 < 1 - (1 / 2 : ℝ) ^ (k + 1); linarith
  · change 0 < 1 / 4 * (1 / 2 : ℝ) ^ (k + 1); positivity

theorem sum_ladderRow (k : ℕ) : ∑ p, ladderRow k p = 1 := by
  rw [Fin.sum_univ_three]
  change 3 / 4 * (1 / 2 : ℝ) ^ (k + 1) + (1 - (1 / 2) ^ (k + 1)) + 1 / 4 * (1 / 2) ^ (k + 1) = 1
  ring

/-- **The law** of the ladder: the row `(3t/4, 1 − t, t/4)`, `t = 2^{−(k+1)}`, at rule `k`. -/
def ladderLaw : ladder.ProperLaw where
  productionLaw k := PMF.ofFintype (fun p => ENNReal.ofReal (ladderRow k p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (ladderRow_pos k p).le, sum_ladderRow k,
      ENNReal.ofReal_one])

theorem ladderLaw_rows (k : ℕ) (p : Fin 3) :
    ladderLaw.rows k p = ENNReal.ofReal (ladderRow k p) := rfl

/-- **The law `ladderLaw` of the ladder is strictly positive.** -/
theorem isPositiveLaw : IsPositiveLaw ladderLaw := fun k p =>
  ENNReal.ofReal_pos.2 (ladderRow_pos k p)

/-- **The ladder is productive**: every rule has the terminal production. -/
theorem productive : ladder.Productive := fun _ =>
  IsProductive.step (0 : Fin 3) fun _ h => (h rfl).elim

/-! ### The mean matrix -/

theorem meanMatrix_apply' (k S : ℕ) :
    ladder.meanMatrix ladderLaw.rows k S =
      ENNReal.ofReal (ladderRow k 1) * (Finsupp.single k 1 S : ℕ) +
        ENNReal.ofReal (ladderRow k 2) * (Finsupp.single (k + 1) 1 S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_three]
  change ENNReal.ofReal (ladderRow k 0) * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (ladderRow k 1) * ((Finsupp.single k 1 S : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (ladderRow k 2) * ((Finsupp.single (k + 1) 1 S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add]

/-- The loop: `M(R_{k+1}, R_{k+1}) = 1 − 2^{−(k+1)}`. Here the law is `ladderLaw` on the ladder, and
`M` is its mean matrix. -/
theorem meanMatrix_self (k : ℕ) :
    ladder.meanMatrix ladderLaw.rows k k = ENNReal.ofReal (1 - (1 / 2) ^ (k + 1)) := by
  rw [meanMatrix_apply']
  simp [ladderRow]

/-- The step up: `M(R_{k+1}, R_{k+2}) = 2^{−(k+1)}/4`. Here the law is `ladderLaw` on the ladder,
and `M` is its mean matrix. -/
theorem meanMatrix_succ (k : ℕ) :
    ladder.meanMatrix ladderLaw.rows k (k + 1) = ENNReal.ofReal (1 / 4 * (1 / 2) ^ (k + 1)) := by
  rw [meanMatrix_apply']
  simp [ladderRow]

theorem meanMatrix_of_ne {k S : ℕ} (h0 : S ≠ k) (h1 : S ≠ k + 1) :
    ladder.meanMatrix ladderLaw.rows k S = 0 := by
  rw [meanMatrix_apply']
  simp [Ne.symm h0, Ne.symm h1]

/-- The mean matrix applied to a vector reads two entries, at the rule and at the next one. Here the
law is `ladderLaw` on the ladder. -/
theorem meanMatrix_smul_apply (y : ℕ → ℝ≥0∞) (k : ℕ) :
    (ladder.meanMatrix ladderLaw.rows • y) k =
      ENNReal.ofReal (1 - (1 / 2) ^ (k + 1)) * y k +
        ENNReal.ofReal (1 / 4 * (1 / 2) ^ (k + 1)) * y (k + 1) := by
  rw [NonnegKernel.smul_apply, tsum_eq_sum (s := {k, k + 1}) (fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [meanMatrix_of_ne hj.1 hj.2, zero_mul]),
    Finset.sum_pair (by omega), meanMatrix_self, meanMatrix_succ]

/-! ### The expected charge -/

/-- The real identity behind the expected charge: `1 + (1 − t)·2^{k+2} + (t/4)·2^{k+3} = 2^{k+2}`
with `t = 2^{−(k+1)}`. -/
theorem expectedCharge_identity (k : ℕ) :
    1 + (1 - (1 / 2 : ℝ) ^ (k + 1)) * 2 ^ (k + 2) + 1 / 4 * (1 / 2) ^ (k + 1) * 2 ^ (k + 1 + 2) =
      2 ^ (k + 2) := by
  have h : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  have e1 : (2 : ℝ) ^ (k + 2) = 2 ^ (k + 1) * 2 := pow_succ _ _
  have e2 : (2 : ℝ) ^ (k + 1 + 2) = 2 ^ (k + 1) * 4 := by rw [pow_add]; norm_num
  rw [e1, e2]
  linear_combination (-1 : ℝ) * h

theorem expectedSize_le :
    ladder.expectedSize ladderLaw.rows ≤ fun k => ENNReal.ofReal (2 ^ (k + 2)) := by
  refine NonnegKernel.potential_le_of_le _ fun k => ?_
  have ht := half_pow_le k
  have a0 : (0 : ℝ) ≤ (1 - (1 / 2) ^ (k + 1)) * 2 ^ (k + 2) :=
    mul_nonneg (by linarith) (by positivity)
  have a1 : (0 : ℝ) ≤ 1 / 4 * (1 / 2) ^ (k + 1) * 2 ^ (k + 1 + 2) := by positivity
  rw [Pi.add_apply, meanMatrix_smul_apply, Pi.one_apply,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add a0 a1, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (add_nonneg a0 a1), ← add_assoc,
    expectedCharge_identity]

/-- **The expected size**: `2^{k+2}` from `R_{k+1}`; the least solution of
`x_k = 2^{k+1} + x_{k+1}/4`. Here the law is `ladderLaw` on the ladder. -/
theorem expectedSize_ladderLaw :
    ladder.expectedSize ladderLaw.rows = fun k => ENNReal.ofReal (2 ^ (k + 2)) := by
  refine le_antisymm expectedSize_le fun k => ?_
  set x := ladder.expectedSize ladderLaw.rows with hx
  have hfin : ∀ k, x k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (expectedSize_le k)
  set a : ℕ → ℝ := fun k => (x k).toReal with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => ENNReal.toReal_nonneg
  have hxa : ∀ k, x k = ENNReal.ofReal (a k) := fun k => (ENNReal.ofReal_toReal (hfin k)).symm
  have heq : ∀ k, a k =
      1 + (1 - (1 / 2) ^ (k + 1)) * a k + 1 / 4 * (1 / 2) ^ (k + 1) * a (k + 1) := by
    intro k
    have ht := half_pow_le k
    have h := congrFun (NonnegKernel.potential_eq (ladder.meanMatrix ladderLaw.rows) 1) k
    rw [← expectedSize, ← hx, Pi.add_apply, meanMatrix_smul_apply, Pi.one_apply, hxa k,
      hxa (k + 1), ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (ha0 k))
        (mul_nonneg (by positivity) (ha0 (k + 1))),
      ← ENNReal.ofReal_add zero_le_one (add_nonneg (mul_nonneg (by linarith) (ha0 k))
        (mul_nonneg (by positivity) (ha0 (k + 1))))] at h
    have hnn : 0 ≤ 1 + ((1 - (1 / 2 : ℝ) ^ (k + 1)) * a k +
        1 / 4 * (1 / 2) ^ (k + 1) * a (k + 1)) :=
      add_nonneg zero_le_one (add_nonneg (mul_nonneg (by linarith) (ha0 k)) (by positivity))
    rw [ENNReal.ofReal_eq_ofReal_iff (ha0 k) hnn] at h
    linarith
  have hind : ∀ K k, 2 ^ (k + 2) * (1 - (1 / 2 : ℝ) ^ K) ≤ a k := by
    intro K
    induction K with
    | zero => intro k; simp [ha0 k]
    | succ K ih =>
      intro k
      have h1 := heq k
      have h2 := ih (k + 1)
      set t : ℝ := (1 / 2) ^ (k + 1) with htdef
      set T : ℝ := 2 ^ (k + 1) with hT
      have htT : t * T = 1 := by rw [htdef, hT, ← mul_pow]; norm_num
      have ht0 : 0 < t := half_pow_pos k
      have e1 : (2 : ℝ) ^ (k + 2) = 2 * T := by rw [hT, pow_succ]; ring
      have e2 : (2 : ℝ) ^ (k + 1 + 2) = 4 * T := by rw [hT, pow_add]; norm_num; ring
      have e3 : (1 / 2 : ℝ) ^ (K + 1) = (1 / 2) ^ K / 2 := by rw [pow_succ]; ring
      rw [e2] at h2
      rw [e1, e3]
      have h3 : t * a k = 1 + t / 4 * a (k + 1) := by linarith
      have h4 : t / 4 * (4 * T * (1 - (1 / 2) ^ K)) ≤ t / 4 * a (k + 1) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : a k = T * (t * a k) := by rw [← mul_assoc, mul_comm T t, htT, one_mul]
      rw [h5, h3]
      nlinarith [htT, mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ T)]
  have hlim : Tendsto (fun K : ℕ => 2 ^ (k + 2) * (1 - (1 / 2 : ℝ) ^ K)) atTop
      (𝓝 (2 ^ (k + 2) * (1 - 0))) :=
    (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num))).const_mul _
  rw [sub_zero, mul_one] at hlim
  rw [hxa k]
  exact ENNReal.ofReal_le_ofReal (le_of_tendsto' hlim fun K => hind K k)

/-- **The expected charge at the unit charge** is `Γ̄(R_{k+1}) = 2^{k+2}`. Here the law is
`ladderLaw` on the ladder. -/
theorem expectedCharge_ladderLaw :
    ladder.expectedCharge ladder.unitCharge ladderLaw.rows =
      fun k => ENNReal.ofReal (2 ^ (k + 2)) := by
  rw [expectedCharge_unitCharge, expectedSize_ladderLaw]

/-- **The law is in the chart's image**: strictly positive, of finite expected charge at the unit
charge. Here the law is `ladderLaw` on the ladder. -/
theorem mem_lawsOfFiniteExpectedCharge :
    ladderLaw ∈ ladder.lawsOfFiniteExpectedCharge ladder.unitCharge :=
  ⟨isPositiveLaw, fun k => by rw [expectedCharge_ladderLaw]; exact ENNReal.ofReal_ne_top⟩

/-- **The expected charge is unbounded**: its supremum over the rules is `∞`, at the unit charge.
Here the law is `ladderLaw` on the ladder. -/
theorem iSup_expectedCharge :
    ⨆ k, ladder.expectedCharge ladder.unitCharge ladderLaw.rows k = ⊤ := by
  rw [expectedCharge_ladderLaw]
  refine iSup_eq_top.2 fun b hb => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b.toReal one_lt_two
  refine ⟨n, (ENNReal.lt_ofReal_iff_toReal_lt hb.ne).2 (hn.trans_le ?_)⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-! ### The components -/

theorem eq_or_eq_of_refs {k j : ℕ} (h : ladder.Refs k j) : j = k ∨ j = k + 1 := by
  obtain ⟨p, hp⟩ := h
  fin_cases p <;> simp [Finsupp.single_apply] at hp <;> omega

theorem le_of_reach {k j : ℕ} (h : ladder.Reach k j) : k ≤ j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hr ih => rcases eq_or_eq_of_refs hr with rfl | rfl <;> omega

/-- **Every rule of the ladder is its own component**: a rule reaches only itself and the rules
above it. -/
theorem component_eq (k : ℕ) : ladder.component k = {k} := by
  ext j
  rw [mem_component_iff, Set.mem_singleton_iff]
  refine ⟨fun h => le_antisymm (le_of_reach h.2) (le_of_reach h.1), ?_⟩
  rintro rfl
  exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- **An infinite descending chain of components**: each rule of the ladder references the next, and
each is its own component (`component_eq`). -/
theorem refs_succ (k : ℕ) : ladder.Refs k (k + 1) := ⟨(2 : Fin 3), by simp⟩

/-- **Every component is a loop**: each rule of the ladder references itself, and is its own
component (`component_eq`). -/
theorem refs_self (k : ℕ) : ladder.Refs k k := ⟨(1 : Fin 3), by simp⟩

/-- **Linear**: every production of the ladder has at most one reference. -/
theorem refsBoundedBy_one : ladder.RefsBoundedBy 1 := by
  intro k p
  fin_cases p <;> simp [refCount]

/-! ### The local rates -/

theorem pow_apply_of_lt (m : ℕ) {k j : ℕ} (h : j < k) :
    (ladder.meanMatrix ladderLaw.rows ^ m) k j = 0 := by
  induction m generalizing j with
  | zero => exact NonnegKernel.one_apply_of_ne (by omega)
  | succ m ih =>
    rw [pow_succ, NonnegKernel.mul_apply]
    refine ENNReal.tsum_eq_zero.2 fun i => ?_
    rcases lt_or_ge i k with hi | hi
    · rw [ih hi, zero_mul]
    · rw [meanMatrix_of_ne (by omega) (by omega), mul_zero]

/-- **The returns to `R_{k+1}` are its loops**: `M^m(R_{k+1}, R_{k+1}) = (1 − 2^{−(k+1)})^m`. Here
the law is `ladderLaw` on the ladder, and `M` is its mean matrix. -/
theorem pow_apply_self (m k : ℕ) :
    (ladder.meanMatrix ladderLaw.rows ^ m) k k =
      ENNReal.ofReal ((1 - (1 / 2) ^ (k + 1)) ^ m) := by
  induction m with
  | zero => rw [pow_zero, NonnegKernel.one_apply_self, pow_zero, ENNReal.ofReal_one]
  | succ m ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single k fun i hi => ?_]
    · rw [ih, meanMatrix_self, ← ENNReal.ofReal_mul (pow_nonneg (by linarith [half_pow_le k]) m)]
      exact congrArg ENNReal.ofReal (pow_succ _ m).symm
    rcases lt_or_gt_of_ne hi with hi | hi
    · rw [pow_apply_of_lt m hi, zero_mul]
    · rw [meanMatrix_of_ne (by omega) (by omega), mul_zero]

/-- **The radius of the component of `R_{k+1}`**: the local rate is `1 − 2^{−(k+1)}`. Here the law
is `ladderLaw` on the ladder. -/
theorem localRate_ladderLaw (k : ℕ) :
    ladder.localRate ladderLaw.rows k = ENNReal.ofReal (1 - (1 / 2) ^ (k + 1)) := by
  rw [localRate_eq, NonnegKernel.convergenceNorm]
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [pow_apply_self, ENNReal.ofReal_pow (by linarith [half_pow_le k]),
    show (1 : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ from one_div _, ENNReal.pow_rpow_inv_natCast (by omega)]

/-- **Every local rate is below one.** Here the law is `ladderLaw` on the ladder. -/
theorem localRate_lt_one (k : ℕ) : ladder.localRate ladderLaw.rows k < 1 := by
  rw [localRate_ladderLaw, ENNReal.ofReal_lt_one]
  linarith [half_pow_pos k]

/-- **The component radii tend to one.** Here the law is `ladderLaw` on the ladder. -/
theorem tendsto_localRate :
    Tendsto (fun k => ladder.localRate ladderLaw.rows k) atTop (𝓝 1) := by
  simp only [localRate_ladderLaw]
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at h
  rw [← ENNReal.ofReal_one]
  exact ENNReal.tendsto_ofReal h

/-- **No uniform gap below one**: the supremum of the component radii is one. Here the law is
`ladderLaw` on the ladder. -/
theorem iSup_localRate : ⨆ k, ladder.localRate ladderLaw.rows k = 1 :=
  le_antisymm (iSup_le fun k => (localRate_lt_one k).le)
    (le_of_tendsto' tendsto_localRate fun k =>
      le_iSup (fun k => ladder.localRate ladderLaw.rows k) k)

/-- **The bounded spectral radius is one.** Here the law is `ladderLaw` on the ladder. -/
theorem boundedSpectralRadius_ladderLaw : ladder.boundedSpectralRadius ladderLaw.rows = 1 := by
  have hnorm : (ladder.meanMatrix ladderLaw.rows).linftyNorm ≤ 1 := by
    refine iSup_le fun k => ?_
    have h := meanMatrix_smul_apply (fun _ => 1) k
    rw [NonnegKernel.smul_apply] at h
    simp only [mul_one] at h
    rw [h, ← ENNReal.ofReal_add (by linarith [half_pow_le k]) (by positivity)]
    exact ENNReal.ofReal_le_one.2 (by linarith [half_pow_pos k])
  rw [boundedSpectralRadius_eq]
  refine le_antisymm ?_ ?_
  · rw [NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius
      (ne_top_of_le_ne_top ENNReal.one_ne_top hnorm)]
    exact (NonnegKernel.linftySpectralRadius_le_linftyNorm _).trans hnorm
  · rw [← iSup_localRate]
    exact iSup_le fun k => (NonnegKernel.convergenceNorm_le_rowGrowthRate _ k).trans
      (NonnegKernel.rowGrowthRate_le_boundedSpectralRadius _ k)

/-! ### The read-off at `R_3` -/

theorem prodCharge_unitCharge (y : ℕ → ℝ≥0∞) (k : ℕ) (p : Fin 3) :
    ladder.prodCharge ladder.unitCharge y (R := k) p = ![1, 1 + y k, 1 + y (k + 1)] p := by
  fin_cases p <;> simp [prodCharge, unitCharge]

/-- **The read-off at `R_3`** (rule `2`) is `(3/512, 119/128, 33/512)`, at the unit charge. Here the
law is `ladderLaw` on the ladder. -/
theorem chartInv_two (p : Fin 3) :
    ladder.chartInv ladder.unitCharge ladderLaw 2 p =
      ![ENNReal.ofReal (3 / 512), ENNReal.ofReal (119 / 128), ENNReal.ofReal (33 / 512)] p := by
  rw [chartInv, lawFamily_apply, expectedCharge_ladderLaw]
  change ENNReal.ofReal (ladderRow 2 p) * ladder.prodCharge ladder.unitCharge _ p /
    ENNReal.ofReal (2 ^ (2 + 2)) = _
  rw [prodCharge_unitCharge, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  fin_cases p
  · change ENNReal.ofReal (2 ^ (2 + 2))⁻¹ * (ENNReal.ofReal (ladderRow 2 0) * 1) =
      ENNReal.ofReal (3 / 512)
    rw [mul_one, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [ladderRow]
  · change ENNReal.ofReal (2 ^ (2 + 2))⁻¹ * (ENNReal.ofReal (ladderRow 2 1) *
      (1 + ENNReal.ofReal (2 ^ (2 + 2)))) = ENNReal.ofReal (119 / 128)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul (ladderRow_pos 2 1).le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [ladderRow]
  · change ENNReal.ofReal (2 ^ (2 + 2))⁻¹ * (ENNReal.ofReal (ladderRow 2 2) *
      (1 + ENNReal.ofReal (2 ^ (2 + 1 + 2)))) = ENNReal.ofReal (33 / 512)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul (ladderRow_pos 2 2).le, ← ENNReal.ofReal_mul (by positivity),
      show ladderRow 2 2 = 1 / 4 * (1 / 2) ^ (2 + 1) from rfl]
    norm_num

/-- **The ladder is in the image while its component radii tend to one**: the strictly positive law
`ladderLaw`, of finite expected charge at the unit charge on a productive skeleton, every rule its
own component, the component radius at `R_{k+1}` equal to `1 − 2^{−(k+1)}`, each below one, tending
to one, with supremum one, and bounded spectral radius one. -/
theorem mem_image_componentRadii_tendsto_one :
    ladder.Productive ∧ ladderLaw ∈ ladder.lawsOfFiniteExpectedCharge ladder.unitCharge ∧
      (∀ k, ladder.component k = {k}) ∧
      (∀ k, ladder.localRate ladderLaw.rows k = ENNReal.ofReal (1 - (1 / 2) ^ (k + 1))) ∧
      (∀ k, ladder.localRate ladderLaw.rows k < 1) ∧
      Tendsto (fun k => ladder.localRate ladderLaw.rows k) atTop (𝓝 1) ∧
      (⨆ k, ladder.localRate ladderLaw.rows k) = 1 ∧
      ladder.boundedSpectralRadius ladderLaw.rows = 1 :=
  ⟨productive, mem_lawsOfFiniteExpectedCharge, component_eq, localRate_ladderLaw,
    localRate_lt_one, tendsto_localRate, iSup_localRate, boundedSpectralRadius_ladderLaw⟩

end LadderWitness

end CountableSkeleton

end PricedGrammars
