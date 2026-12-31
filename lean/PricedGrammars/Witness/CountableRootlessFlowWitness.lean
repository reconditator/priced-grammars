/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.FlowsAndUses

/-!
# A flow with no root mass and no harmonic function

The skeleton `s → ⟨R_n⟩` (`n ≥ 0`), `R_0 → a`, `R_n → a | ⟨R_{n−1}⟩` (`n ≥ 1`), at the law
`2^{−n−1}` on the choices of `s` and `(1/2, 1/2)` at `R_n`, `n ≥ 1`. The finite invariant measures
of its mean matrix are `ϰ_c(R_n) = c·2^n`, vanishing at `s`; its only harmonic function is `0`; the
tree-law visitation from `s` is `1` at `s` and `(2/3)·2^{−n}` at `R_n`, the expected size `7/3`. So
`(Gr_Q(s, ·) + ϰ_c)·Q`, `0 < c < ∞`, conserves flow with root mass `𝟙_s`, is anchored and strictly
positive, and is the tree-law expected uses of no law, while the harmonic cone is `{0}`: the
invariant measure cone and the harmonic cone are different objects.

## Main definitions

* `CountableSkeleton.RootlessFlowWitness.rootlessSkeleton` — the skeleton on `Option ℕ`, with
  `s` the rule `none` and `R_n` the rule `some n`.
* `CountableSkeleton.RootlessFlowWitness.rootlessLaw` — the law.
* `CountableSkeleton.RootlessFlowWitness.invariantFn` — `ϰ_c`.
* `CountableSkeleton.RootlessFlowWitness.flow` — `(Gr_Q(s, ·) + ϰ_c)·Q`.

## Main results

* `CountableSkeleton.RootlessFlowWitness.mem_invariantMeasureCone_iff` — `𝒩_∞(Q) = {ϰ_c : c < ∞}`.
* `CountableSkeleton.RootlessFlowWitness.eq_zero_of_isHarmonic` — every harmonic function is `0`.
* `CountableSkeleton.RootlessFlowWitness.treeLawVisitation_rootlessLaw`,
  `CountableSkeleton.RootlessFlowWitness.expectedSize_rootlessLaw` — the tree-law visitation from
  `s`; the expected size `7/3`.
* `CountableSkeleton.RootlessFlowWitness.conservesFlow_flow`,
  `CountableSkeleton.RootlessFlowWitness.isAnchored_flow`,
  `CountableSkeleton.RootlessFlowWitness.flow_pos`,
  `CountableSkeleton.RootlessFlowWitness.not_forall_treeLawExpectedUses_eq_flow` — for `0 < c < ∞`
  the flow conserves flow, is anchored, strictly positive, and no law's tree-law expected uses.

## Modeling decisions

* Rules are `Option ℕ`: `none` is `s`, `some n` is `R_n`. The choices of `s` are `ℕ`, `R_0` has
  one production and `R_n`, `n ≥ 1`, two (`0` the terminal, `1` the step down).

## Scope

A witness: one hand-built grammar with infinitely many rules. The count system at the law's
expected uses is not stated here.

## Tags

witness, countable skeleton, invariant measure, harmonic function, flow conservation
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RootlessFlowWitness

/-- The productions: the choices `ℕ` of `s`, one at `R_0`, two at `R_n`, `n ≥ 1`. -/
def Prod : Option ℕ → Type
  | none => ℕ
  | some 0 => Fin 1
  | some (_ + 1) => Fin 2

/-- The reference multisets: `s → ⟨R_k⟩`, `R_0 → a`, `R_n → a | ⟨R_{n−1}⟩`. -/
def mult : ∀ R, Prod R → Option ℕ →₀ ℕ
  | none, k => Finsupp.single (some k) 1
  | some 0, _ => 0
  | some (n + 1), p => ![0, Finsupp.single (some n) 1] p

/-- **The skeleton** `s → ⟨R_n⟩`, `R_0 → a`, `R_n → a | ⟨R_{n−1}⟩`. -/
def rootlessSkeleton : CountableSkeleton (Option ℕ) where
  Production := Prod
  countable R := match R with
    | none => (inferInstance : Countable ℕ)
    | some 0 => (inferInstance : Countable (Fin 1))
    | some (_ + 1) => (inferInstance : Countable (Fin 2))
  nonempty R := match R with
    | none => (inferInstance : Nonempty ℕ)
    | some 0 => (inferInstance : Nonempty (Fin 1))
    | some (_ + 1) => (inferInstance : Nonempty (Fin 2))
  mult := mult

/-- The entries of the law `rootlessLaw`. -/
def lawRow : ∀ R, Prod R → ℝ≥0∞
  | none, k => 2⁻¹ ^ Nat.succ k
  | some 0, _ => 1
  | some (_ + 1), _ => 2⁻¹

theorem sum_lawRow (R : Option ℕ) : ∑' p, lawRow R p = 1 := by
  match R with
  | none =>
    change ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  | some 0 =>
    change ∑' _ : Fin 1, (1 : ℝ≥0∞) = 1
    simp
  | some (_ + 1) =>
    change ∑' _ : Fin 2, (2⁻¹ : ℝ≥0∞) = 1
    rw [tsum_fintype, Fin.sum_univ_two, ENNReal.inv_two_add_inv_two]

/-- **The law**: `2^{−k−1}` at `s`, `1` at `R_0`, `(1/2, 1/2)` at `R_n`, `n ≥ 1`. -/
def rootlessLaw : rootlessSkeleton.ProperLaw where
  productionLaw R := ⟨lawRow R, ENNReal.summable.hasSum_iff.mpr (sum_lawRow R)⟩

theorem rootlessLaw_rows (R : Option ℕ) (p : rootlessSkeleton.Production R) :
    rootlessLaw.rows R p = lawRow R p := rfl

/-! ### The mean matrix -/

theorem meanMatrix_none_some (m : ℕ) :
    rootlessSkeleton.meanMatrix rootlessLaw.rows none (some m) = 2⁻¹ ^ (m + 1) := by
  rw [meanMatrix_apply]
  change ∑' k : ℕ, lawRow none k * ((Finsupp.single (some k) 1 : Option ℕ →₀ ℕ) (some m) : ℝ≥0∞)
    = _
  rw [tsum_eq_single m fun k hk => by
    rw [Finsupp.single_apply, if_neg (by simpa using hk)]
    simp]
  simp [lawRow]

theorem meanMatrix_none_none : rootlessSkeleton.meanMatrix rootlessLaw.rows none none = 0 := by
  rw [meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.2 fun k => ?_
  change lawRow none k * ((Finsupp.single (some k) 1 : Option ℕ →₀ ℕ) none : ℝ≥0∞) = 0
  simp

theorem meanMatrix_some_zero (R : Option ℕ) :
    rootlessSkeleton.meanMatrix rootlessLaw.rows (some 0) R = 0 := by
  rw [meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.2 fun k => ?_
  change lawRow (some 0) k * ((0 : Option ℕ →₀ ℕ) R : ℝ≥0∞) = 0
  simp

theorem meanMatrix_some_succ (n : ℕ) (R : Option ℕ) :
    rootlessSkeleton.meanMatrix rootlessLaw.rows (some (n + 1)) R =
      if R = some n then 2⁻¹ else 0 := by
  rw [meanMatrix_apply]
  change ∑' p : Fin 2, lawRow (some (n + 1)) p *
    ((![0, Finsupp.single (some n) 1] p : Option ℕ →₀ ℕ) R : ℝ≥0∞) = _
  rw [tsum_fintype, Fin.sum_univ_two]
  by_cases h : R = some n
  · subst h; simp [lawRow]
  · simp [lawRow, h]

/-- The transposed mean matrix at `s`: nothing references `s`. Here the law is `rootlessLaw`. -/
theorem transpose_smul_none (ϰ : Option ℕ → ℝ≥0∞) :
    ((rootlessSkeleton.meanMatrix rootlessLaw.rows).transpose • ϰ) none = 0 := by
  rw [NonnegKernel.smul_apply]
  refine ENNReal.tsum_eq_zero.2 fun S => ?_
  rw [NonnegKernel.transpose_apply]
  match S with
  | none => rw [meanMatrix_none_none, zero_mul]
  | some 0 => rw [meanMatrix_some_zero, zero_mul]
  | some (n + 1) => rw [meanMatrix_some_succ, if_neg (by simp), zero_mul]

/-- The transposed mean matrix at `R_m`: `2^{−m−1}·ϰ(s) + (1/2)·ϰ(R_{m+1})`. Here the law is
`rootlessLaw`. -/
theorem transpose_smul_some (ϰ : Option ℕ → ℝ≥0∞) (m : ℕ) :
    ((rootlessSkeleton.meanMatrix rootlessLaw.rows).transpose • ϰ) (some m) =
      2⁻¹ ^ (m + 1) * ϰ none + 2⁻¹ * ϰ (some (m + 1)) := by
  rw [NonnegKernel.smul_apply, tsum_eq_sum (s := {none, some (m + 1)}) fun S hS => ?_]
  · rw [sum_pair (by simp), NonnegKernel.transpose_apply, NonnegKernel.transpose_apply,
      meanMatrix_none_some, meanMatrix_some_succ, if_pos rfl]
  · simp only [mem_insert, mem_singleton, not_or] at hS
    rw [NonnegKernel.transpose_apply]
    rcases S with _ | _ | n
    · exact absurd rfl hS.1
    · rw [meanMatrix_some_zero, zero_mul]
    · rw [meanMatrix_some_succ, if_neg, zero_mul]
      intro h
      apply hS.2
      simp only [Option.some.injEq] at h ⊢
      omega

/-! ### The two cones -/

/-- **The invariant measure** `ϰ_c`: `0` at `s`, `c·2^n` at `R_n`. -/
def invariantFn (c : ℝ≥0∞) : Option ℕ → ℝ≥0∞
  | none => 0
  | some n => c * 2 ^ n

/-- **The finite invariant measures are the `ϰ_c`, `c < ∞`.** Here the mean matrix is that of the
law `rootlessLaw`. -/
theorem mem_invariantMeasureCone_iff (ϰ : Option ℕ → ℝ≥0∞) :
    ϰ ∈ rootlessSkeleton.invariantMeasureCone rootlessLaw.rows ↔
      ∃ c, c ≠ ⊤ ∧ ϰ = invariantFn c := by
  constructor
  · rintro ⟨hh, hfin⟩
    have h0 : ϰ none = 0 := by rw [← hh, transpose_smul_none]
    have hrec : ∀ m, ϰ (some (m + 1)) = 2 * ϰ (some m) := fun m => by
      have := congrFun hh (some m)
      rw [transpose_smul_some, h0, mul_zero, zero_add] at this
      rw [← this, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    refine ⟨ϰ (some 0), hfin _, funext fun R => ?_⟩
    match R with
    | none => exact h0
    | some n =>
      induction n with
      | zero => simp [invariantFn]
      | succ n ih => rw [hrec, ih, invariantFn, invariantFn, pow_succ]; ring
  · rintro ⟨c, hc, rfl⟩
    refine ⟨funext fun R => ?_, fun R => ?_⟩
    · match R with
      | none => rw [transpose_smul_none]; rfl
      | some n =>
        rw [transpose_smul_some]
        simp only [invariantFn, mul_zero, zero_add, pow_succ]
        rw [mul_comm (2⁻¹ : ℝ≥0∞), mul_assoc c, mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    · match R with
      | none => simp [invariantFn]
      | some n => exact ENNReal.mul_ne_top hc (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- **The only harmonic function is `0`.** Here the mean matrix is that of the law `rootlessLaw`. -/
theorem eq_zero_of_isHarmonic {h : Option ℕ → ℝ≥0∞}
    (hh : (rootlessSkeleton.meanMatrix rootlessLaw.rows).IsHarmonic h) : h = 0 := by
  have hR : ∀ m, h (some m) = 0 := by
    intro m
    induction m with
    | zero =>
      rw [← hh, NonnegKernel.smul_apply]
      exact ENNReal.tsum_eq_zero.2 fun S => by rw [meanMatrix_some_zero, zero_mul]
    | succ m ih =>
      rw [← hh, NonnegKernel.smul_apply, tsum_eq_single (some m) fun S hS => by
        rw [meanMatrix_some_succ, if_neg hS, zero_mul], ih, mul_zero]
  funext R
  match R with
  | none =>
    rw [← hh, NonnegKernel.smul_apply]
    refine ENNReal.tsum_eq_zero.2 fun S => ?_
    match S with
    | none => rw [meanMatrix_none_none, zero_mul]
    | some m => rw [hR, mul_zero]
  | some m => exact hR m

/-! ### The tree-law visitation from `s` -/

/-- The candidate tree-law visitation: `1` at `s`, `(2/3)·2^{−n}` at `R_n`. -/
def visitFn : Option ℕ → ℝ≥0∞
  | none => 1
  | some n => 2 / 3 * 2⁻¹ ^ n

theorem visitFn_ne_top (R : Option ℕ) : visitFn R ≠ ⊤ := by
  match R with
  | none => simp [visitFn]
  | some n => exact ENNReal.mul_ne_top (by finiteness) (by finiteness)

theorem visitFn_le_one (R : Option ℕ) : visitFn R ≤ 1 := by
  match R with
  | none => simp [visitFn]
  | some n =>
    calc visitFn (some n) = 2 / 3 * 2⁻¹ ^ n := rfl
      _ ≤ 1 * 1 := mul_le_mul' (ENNReal.div_le_of_le_mul (by norm_num))
          (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two))
      _ = 1 := one_mul 1

theorem two_inv_add : (2⁻¹ : ℝ≥0∞) + 2⁻¹ * (2 / 3 * 2⁻¹) = 2 / 3 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_div]
  norm_num

/-- The candidate solves the visitation equation. Here the law is `rootlessLaw`. -/
theorem visitFn_eq : visitFn =
    Pi.single none 1 + (rootlessSkeleton.meanMatrix rootlessLaw.rows).transpose • visitFn := by
  funext R
  rw [Pi.add_apply]
  match R with
  | none => rw [transpose_smul_none]; simp [visitFn]
  | some n =>
    rw [transpose_smul_some, Pi.single_apply, if_neg (by simp), zero_add]
    simp only [visitFn, mul_one]
    calc 2 / 3 * (2⁻¹ : ℝ≥0∞) ^ n = 2⁻¹ ^ n * (2⁻¹ + 2⁻¹ * (2 / 3 * 2⁻¹)) := by
          rw [two_inv_add, mul_comm]
      _ = 2⁻¹ ^ (n + 1) + 2⁻¹ * (2 / 3 * 2⁻¹ ^ (n + 1)) := by rw [pow_succ]; ring

/-- **The tree-law visitation from `s`**: `1` at `s`, `(2/3)·2^{−n}` at `R_n`. Here the law is
`rootlessLaw`. -/
theorem treeLawVisitation_rootlessLaw :
    rootlessSkeleton.treeLawVisitation rootlessLaw.rows none = visitFn := by
  obtain ⟨ϰ, hϰ, heq⟩ := exists_mem_invariantMeasureCone_eq_treeLawVisitation_add visitFn_eq
      visitFn_ne_top
  obtain ⟨c, hc, rfl⟩ := (mem_invariantMeasureCone_iff ϰ).1 hϰ
  have hc0 : c = 0 := by
    by_contra hc0
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.2 hc0)
    have hle : c * 2 ^ k ≤ 1 := by
      have := congrFun heq (some k)
      rw [Pi.add_apply] at this
      calc c * 2 ^ k = invariantFn c (some k) := rfl
        _ ≤ visitFn (some k) := this ▸ le_add_self
        _ ≤ 1 := visitFn_le_one _
    have hlt : 1 < c * 2 ^ k := by
      calc (1 : ℝ≥0∞) = c * c⁻¹ := (ENNReal.mul_inv_cancel hc0 hc).symm
        _ < c * k := ENNReal.mul_lt_mul_right hc0 hc hk
        _ ≤ c * 2 ^ k := by
          gcongr
          exact_mod_cast (Nat.lt_two_pow_self).le
    exact absurd hle (not_le.2 hlt)
  rw [heq, hc0]
  funext R
  match R with
  | none => simp [invariantFn]
  | some n => simp [invariantFn]

/-- **The expected size from `s` is `7/3`.** Here the law is `rootlessLaw`. -/
theorem expectedSize_rootlessLaw :
    rootlessSkeleton.expectedSize rootlessLaw.rows none = 7 / 3 := by
  rw [expectedSize, potential_eq_tsum_treeLawVisitation_mul, treeLawVisitation_rootlessLaw]
  simp only [Pi.one_apply, mul_one]
  have h := (Option.some_injective ℕ).tsum_eq
    (f := fun R : Option ℕ => if R = none then (0 : ℝ≥0∞) else visitFn R) fun R hR => by
      rcases R with _ | n
      · simp at hR
      · exact ⟨n, rfl⟩
  simp only [reduceCtorEq, if_false] at h
  rw [show ∑' R, visitFn R = visitFn none + ∑' n, visitFn (some n) by
    rw [ENNReal.tsum_eq_add_tsum_ite none]
    congr 1
    convert h.symm]
  simp only [visitFn]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_div]
  norm_num

theorem treeLawVisitation_ne_top (R : Option ℕ) :
    rootlessSkeleton.treeLawVisitation rootlessLaw.rows none R ≠ ⊤ := by
  rw [treeLawVisitation_rootlessLaw]
  exact visitFn_ne_top R

/-! ### The flow with no root mass -/

/-- **The flow** `(Gr_Q(s, ·) + ϰ_c)·Q`, with `Q` the law `rootlessLaw` and `ϰ_c` the invariant
measure. -/
def flow (c : ℝ≥0∞) : ∀ R, rootlessSkeleton.Production R → ℝ≥0∞ :=
  fun R p => (rootlessSkeleton.treeLawVisitation rootlessLaw.rows none R + invariantFn c R) *
    rootlessLaw.rows R p

/-- **The flow conserves flow** with root mass `𝟙_s`, for every finite `c`. Here the flow is
`(Gr_Q(s, ·) + ϰ_c)·Q` on the rootless-flow skeleton, with `s` the start, `Q` the law `rootlessLaw`
and `ϰ_c` the invariant measure. -/
theorem conservesFlow_flow {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    rootlessSkeleton.ConservesFlow (flow c) (Pi.single none 1) :=
  conservesFlow_treeLawVisitation_add_mul ((mem_invariantMeasureCone_iff _).2 ⟨c, hc, rfl⟩)

theorem lawRow_pos (R : Option ℕ) (p : Prod R) : 0 < lawRow R p := by
  have h2 : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.2 (by norm_num)
  match R with
  | none => exact ENNReal.pow_pos h2 _
  | some 0 => exact (one_pos : (0 : ℝ≥0∞) < 1)
  | some (_ + 1) => exact h2

theorem visitFn_pos (R : Option ℕ) : 0 < visitFn R := by
  match R with
  | none => exact (one_pos : (0 : ℝ≥0∞) < 1)
  | some n =>
    exact ENNReal.mul_pos (by simp) (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num)) _).ne'

/-- **The flow is strictly positive** on every production, for every `c` in `[0, ∞]`. Here the flow
is `(Gr_Q(s, ·) + ϰ_c)·Q` on the rootless-flow skeleton, with `s` the start, `Q` the law
`rootlessLaw` and `ϰ_c` the invariant measure. -/
theorem flow_pos (c : ℝ≥0∞) (R : Option ℕ) (p : rootlessSkeleton.Production R) :
    0 < flow c R p := by
  refine ENNReal.mul_pos ?_ (lawRow_pos R p).ne'
  rw [treeLawVisitation_rootlessLaw]
  exact ((visitFn_pos R).trans_le le_self_add).ne'

/-- **The flow is anchored** at `𝟙_s`: every `R_n` is a choice of `s`. This holds for every `c` in
`[0, ∞]`. Here the flow is `(Gr_Q(s, ·) + ϰ_c)·Q` on the rootless-flow skeleton, with `s` the start,
`Q` the law `rootlessLaw` and `ϰ_c` the invariant measure. -/
theorem isAnchored_flow (c : ℝ≥0∞) :
    rootlessSkeleton.IsAnchored (flow c) (Pi.single none 1) := by
  intro R _
  refine ⟨none, by simp, ?_⟩
  match R with
  | none => exact Relation.ReflTransGen.refl
  | some m =>
    exact Relation.ReflTransGen.single ⟨(m : Prod none), (flow_pos c none _).ne', by
      change (Finsupp.single (some m) 1 : Option ℕ →₀ ℕ) (some m) ≠ 0
      simp⟩

/-- **The flow is no law's expected uses** under the tree law, for `0 < c < ∞`. Here the flow is
`(Gr_Q(s, ·) + ϰ_c)·Q` (`flow c`) on `s → ⟨R_n⟩`, `R_0 → a`, `R_n → a | ⟨R_{n−1}⟩`, with `Q` the law
`rootlessLaw` and `ϰ_c` the invariant measure. -/
theorem not_forall_treeLawExpectedUses_eq_flow {c : ℝ≥0∞} (hc : c ≠ ⊤) (hc0 : c ≠ 0)
    (Q' : rootlessSkeleton.ProperLaw) :
    ¬ ∀ R p, rootlessSkeleton.treeLawExpectedUses Q'.rows none R p = flow c R p :=
  not_forall_treeLawExpectedUses_eq_treeLawVisitation_add_mul ((mem_invariantMeasureCone_iff _).2
      ⟨c, hc,
      rfl⟩)
    (fun h => hc0 (by simpa [invariantFn] using congrFun h (some 0)))
        RootlessFlowWitness.treeLawVisitation_ne_top

end RootlessFlowWitness

end CountableSkeleton

end PricedGrammars
