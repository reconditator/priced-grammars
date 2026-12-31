/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableSurvivingLineWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealProductConvergence
import PricedGrammars.Classical.Analysis.ENNRealProductDivergence

/-!
# A line that does not finish: its conditioned law has infinite expected size

For the line with returns of `PricedGrammars.Witness.CountableSurvivingLineWitness`
(`R_n → ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_0⟩ | a` at `(1 − e_n − 2b_n, b_n, b_n, e_n)`,
`e_n = (n+2)^{−2}`, `b_n = 2^{−(n+4)}`), the conditioned law `Q_fin` — the rows conditioned by the
finishing probabilities `q` — has infinite expected size from every rule. The law's global rate is
one (`CountableSkeleton.SurvivingLineWitness.rates_eq_one`), while with bounded numbers of
references, a finishing floor and a Doeblin mean matrix with a bounded Perron vector at an
eigenvalue above one the conditioned law has finite expected size
(`CountableSkeleton.hasFiniteExpectedSize_extinctionDualRows`).

The route: the tree system gives `q(R_n) ≥ e_n + a_n·q(R_{n+1})`, `a_n = 1 − e_n − 2b_n` the climb
probability; the climb products `Π_{k<j} a_{n+k}` stay at least `1/2` from `n = 2` on (the
Weierstrass product bound and a telescoping tail), so `q(R_m) ≥ 1/(8(m+2))` for `m ≥ 2`. The
conditioned mean matrix has `M_fin(R_n, R_{n+1}) ≥ a_n q(R_{n+1})/q(R_n)`, so `u := q·S`, `S` the
conditioned expected size, satisfies `u(R_n) ≥ q(R_n) + a_n u(R_{n+1})`; iterating,
`u(R_n) ≥ Σ_j (1/2)·q(R_{n+j})`, a divergent harmonic series.

## Main results

* `CountableSkeleton.SurvivingLineWitness.expectedSize_extinctionDualRows_eq_top` — the conditioned
  rows have infinite expected size from every rule.
* `CountableSkeleton.SurvivingLineWitness.not_hasFiniteExpectedSize_conditionedLaw` — the
  conditioned law is not of finite expected size.
* `CountableSkeleton.SurvivingLineWitness.inv_le_extinctionVector` — `q(R_m) ≥ 1/(8(m+2))` for
  `m ≥ 2`.

## Modeling decisions

* The conditioned law is `CountableSkeleton.ProperLaw.conditionedLaw` at the finishing
  probabilities, which are positive at every rule
  (`CountableSkeleton.SurvivingLineWitness.extinctionVector_lineLaw_pos`).
* The step `CountableSkeleton.SurvivingLineWitness.sum_prod_mul_le_of_le_add_mul` iterates a
  one-step lower bound `u(n) ≥ b(n) + a(n)·u(n+1)` in `[0, ∞]`; it is stated for any such
  sequences.

## Scope

* The lower bound `1/(8(m+2))` on the finishing probability is not sharp; no decimal value of `q` is
  claimed.

## Tags

witness, countable skeleton, conditioned law, infinite expected size, finishing probability
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SurvivingLineWitness

/-- **Iterating a one-step lower bound**: in `[0, ∞]`, if `u(n) ≥ b(n) + a(n)·u(n+1)` at every
`n`, then `u(n) ≥ Σ_{j<J} (Π_{k<j} a(n+k))·b(n+j)` for every `J`. -/
theorem sum_prod_mul_le_of_le_add_mul {u a b : ℕ → ℝ≥0∞} (h : ∀ n, b n + a n * u (n + 1) ≤ u n)
    (J n : ℕ) :
    ∑ j ∈ Finset.range J, (∏ k ∈ Finset.range j, a (n + k)) * b (n + j) ≤ u n := by
  induction J generalizing n with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ']
    simp only [Finset.prod_range_succ', add_zero, Finset.prod_range_zero, one_mul]
    calc ∑ j ∈ Finset.range J, (∏ k ∈ Finset.range j, a (n + (k + 1))) * a n * b (n + (j + 1))
          + b n
        = b n + a n * ∑ j ∈ Finset.range J,
            (∏ k ∈ Finset.range j, a (n + 1 + k)) * b (n + 1 + j) := by
          rw [add_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [add_assoc, add_comm 1]
          ring
      _ ≤ b n + a n * u (n + 1) := by gcongr; exact ih (n + 1)
      _ ≤ u n := h n

theorem extinctionVector_lineLaw_ne_top (n : ℕ) :
    lineSkeleton.extinctionVector lineLaw.rows n ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one lineLaw n)

/-- **The tree system read from below along the climb**: `q(R_n) ≥ e_n + a_n·q(R_{n+1})`, where `q`
is the finishing probability of the line with returns, `e_n` its stop mass and
`a_n = 1 − e_n − 2b_n` its climb probability. -/
theorem climbStop_le_extinctionVector (n : ℕ) :
    ENNReal.ofReal (lineRow n 3) +
        ENNReal.ofReal (lineRow n 0) * lineSkeleton.extinctionVector lineLaw.rows (n + 1) ≤
      lineSkeleton.extinctionVector lineLaw.rows n := by
  set q := lineSkeleton.extinctionVector lineLaw.rows
  have h : lineSkeleton.generatingMap lineLaw.rows q n = q n :=
    congrFun (generatingMap_extinctionVector lineLaw.rows) n
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_four] at h
  rw [← h]
  simp only [lineLaw_rows]
  change ENNReal.ofReal (lineRow n 3) + ENNReal.ofReal (lineRow n 0) * q (n + 1) ≤
    ENNReal.ofReal (lineRow n 0) * (Finsupp.single (n + 1) 1).prod (fun S k => q S ^ k) +
    ENNReal.ofReal (lineRow n 1) * (Finsupp.single (n + 1) 2).prod (fun S k => q S ^ k) +
    ENNReal.ofReal (lineRow n 2) * (Finsupp.single 0 1).prod (fun S k => q S ^ k) +
    ENNReal.ofReal (lineRow n 3) * (0 : ℕ →₀ ℕ).prod (fun S k => q S ^ k)
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_zero_index, pow_one, mul_one, add_comm]
  gcongr
  calc ENNReal.ofReal (lineRow n 0) * q (n + 1)
      ≤ ENNReal.ofReal (lineRow n 0) * q (n + 1) +
          ENNReal.ofReal (lineRow n 1) * (Finsupp.single (n + 1) 2).prod (fun S k => q S ^ k) :=
        le_self_add
    _ ≤ _ := le_self_add

/-- The finishing probabilities of the line with returns are positive at every rule. -/
theorem extinctionVector_lineLaw_pos (n : ℕ) : 0 < lineSkeleton.extinctionVector lineLaw.rows n :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.2 (lineRow_pos n 3))
    (le_trans le_self_add (climbStop_le_extinctionVector n))

/-- The stop mass plus twice the branch mass at `R_m`, which is one minus the climb probability, is
at most a telescoping difference. -/
theorem stop_add_branch_le (m : ℕ) :
    stopMass m + 2 * branchMass m ≤
      (1 / ((m : ℝ) + 1) + (1 / 2) ^ (m + 2)) - (1 / ((m : ℝ) + 2) + (1 / 2) ^ (m + 3)) := by
  have hb : 2 * branchMass m = (1 / 2) ^ (m + 2) - (1 / 2) ^ (m + 3) := by
    unfold branchMass; rw [pow_succ, pow_succ, pow_succ]; ring
  have he : stopMass m ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
    unfold stopMass
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith
  linarith

/-- **The climb products are at least one half from `R_2` on**: `Π_{k<j} a_{n+k} ≥ 1/2` for `n ≥ 2`
and every `j`. Here `a_n = 1 − e_n − 2b_n` is the climb probability of the line with returns. -/
theorem half_le_prod_climb {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    ENNReal.ofReal (1 / 2) ≤ ∏ k ∈ Finset.range j, ENNReal.ofReal (lineRow (n + k) 0) := by
  set x : ℕ → ℝ := fun m => stopMass m + 2 * branchMass m
  have hx0 : ∀ m, 0 ≤ x m := fun m => by
    have := stopMass_pos m; have := branchMass_pos m; simp only [x]; positivity
  have hrow : ∀ m, ENNReal.ofReal (lineRow m 0) = 1 - ENNReal.ofReal (x m) := fun m => by
    change ENNReal.ofReal (1 - stopMass m - 2 * branchMass m) = _
    rw [sub_sub, ENNReal.ofReal_sub _ (hx0 m), ENNReal.ofReal_one]
  set F : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) + (1 / 2) ^ (m + 2)
  have hsum : ∑ k ∈ Finset.range j, x (n + k) ≤ F n - F (n + j) := by
    have ht := Finset.sum_range_sub' (fun k => F (n + k)) j
    simp only [add_zero] at ht
    rw [← ht]
    refine Finset.sum_le_sum fun k _ => ?_
    have := stop_add_branch_le (n + k)
    simp only [x, F]
    push_cast at this ⊢
    rw [show n + (k + 1) + 2 = n + k + 3 by ring]
    rw [show (n : ℝ) + ((k : ℝ) + 1) + 1 = n + k + 2 by ring]
    exact this
  have hF : F n - F (n + j) ≤ 1 / 2 := by
    have hFj : 0 ≤ F (n + j) := by simp only [F]; positivity
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hFn : F n ≤ 1 / 3 + (1 / 2) ^ 4 := add_le_add h1 h2
    norm_num at hFn
    linarith
  calc ENNReal.ofReal (1 / 2) = 1 - ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
    _ ≤ 1 - ∑ k ∈ Finset.range j, ENNReal.ofReal (x (n + k)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hx0 _]
        exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (hsum.trans hF)) _
    _ ≤ ∏ k ∈ Finset.range j, (1 - ENNReal.ofReal (x (n + k))) :=
        ENNReal.one_sub_sum_le_prod_one_sub _ _
    _ = _ := by simp only [hrow]

/-- **A lower bound on the finishing probability** of the line with returns: `q(R_m) ≥ 1/(8(m+2))`
for `m ≥ 2`. -/
theorem inv_le_extinctionVector {m : ℕ} (hm : 2 ≤ m) :
    ENNReal.ofReal (1 / (8 * ((m : ℝ) + 2))) ≤ lineSkeleton.extinctionVector lineLaw.rows m := by
  refine le_trans ?_ (sum_prod_mul_le_of_le_add_mul climbStop_le_extinctionVector (m + 2) m)
  have hterm : ∀ i ∈ Finset.range (m + 2), ENNReal.ofReal (1 / (2 * (2 * (m : ℝ) + 4) ^ 2)) ≤
      (∏ k ∈ Finset.range i, ENNReal.ofReal (lineRow (m + k) 0)) *
        ENNReal.ofReal (lineRow (m + i) 3) := by
    intro i hi
    have hi' : (i : ℝ) ≤ m + 1 := by
      have := Finset.mem_range.mp hi; exact_mod_cast (by omega : i ≤ m + 1)
    have he : 1 / (2 * (m : ℝ) + 4) ^ 2 ≤ lineRow (m + i) 3 := by
      change _ ≤ stopMass (m + i)
      unfold stopMass
      push_cast
      have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      linarith
    calc ENNReal.ofReal (1 / (2 * (2 * (m : ℝ) + 4) ^ 2))
        = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / (2 * (m : ℝ) + 4) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; field_simp
      _ ≤ _ := by gcongr; exact half_le_prod_climb hm i
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  push_cast
  field_simp
  ring

/-- **The conditioned climb**: `M_fin(R_n, R_{n+1}) ≥ a_n q(R_{n+1})/q(R_n)`, so
`q(R_n)·M_fin(R_n, R_{n+1}) ≥ a_n·q(R_{n+1})`. Here `q` is the finishing probability of the line
with returns, `a_n` its climb probability and `M_fin` the mean matrix of its conditioned rows. -/
theorem climb_le_mul_meanMatrix_extinctionDualRows (n : ℕ) :
    ENNReal.ofReal (lineRow n 0) * lineSkeleton.extinctionVector lineLaw.rows (n + 1) ≤
      lineSkeleton.extinctionVector lineLaw.rows n *
        lineSkeleton.meanMatrix (lineSkeleton.extinctionDualRows lineLaw.rows) n
        (n + 1) := by
  set q := lineSkeleton.extinctionVector lineLaw.rows
  rw [meanMatrix_apply]
  refine le_trans ?_ (mul_le_mul' le_rfl (ENNReal.le_tsum (0 : Fin 4)))
  rw [extinctionDualRows_apply, lineLaw_rows]
  change _ ≤ q n * (ENNReal.ofReal (lineRow n 0) *
    (Finsupp.single (n + 1) 1).prod (fun S k => q S ^ k) / q n *
      ((Finsupp.single (n + 1) 1 (n + 1) : ℕ) : ℝ≥0∞))
  rw [Finsupp.prod_single_index (by simp), pow_one, Finsupp.single_eq_same, Nat.cast_one,
    mul_one, ENNReal.mul_div_cancel (extinctionVector_lineLaw_pos n).ne'
      (extinctionVector_lineLaw_ne_top n)]

/-- **The conditioned rows of the line with returns have infinite expected size from every rule.**
-/
theorem expectedSize_extinctionDualRows_eq_top (n : ℕ) :
    lineSkeleton.expectedSize (lineSkeleton.extinctionDualRows lineLaw.rows) n = ⊤ := by
  set q := lineSkeleton.extinctionVector lineLaw.rows
  set S := lineSkeleton.expectedSize (lineSkeleton.extinctionDualRows lineLaw.rows)
  set Mf := lineSkeleton.meanMatrix (lineSkeleton.extinctionDualRows lineLaw.rows)
  set u : ℕ → ℝ≥0∞ := fun m => q m * S m
  have hS : ∀ m, 1 + Mf m (m + 1) * S (m + 1) ≤ S m := fun m => by
    have h := congrFun (NonnegKernel.potential_eq Mf 1) m
    change S m = 1 + (Mf • S) m at h
    rw [h]
    gcongr
    rw [NonnegKernel.smul_apply]
    exact ENNReal.le_tsum (m + 1)
  have hu : ∀ m, q m + ENNReal.ofReal (lineRow m 0) * u (m + 1) ≤ u m := fun m => by
    calc q m + ENNReal.ofReal (lineRow m 0) * u (m + 1)
        = q m + ENNReal.ofReal (lineRow m 0) * q (m + 1) * S (m + 1) := by
          simp only [u]; ring
      _ ≤ q m + q m * Mf m (m + 1) * S (m + 1) := by
          exact add_le_add le_rfl
            (mul_le_mul' (climb_le_mul_meanMatrix_extinctionDualRows m) le_rfl)
      _ = q m * (1 + Mf m (m + 1) * S (m + 1)) := by ring
      _ ≤ u m := mul_le_mul' le_rfl (hS m)
  -- `u` is infinite from `R_2` on
  have hbig : ∀ m, 2 ≤ m → u m = ⊤ := by
    intro m hm
    refine eq_top_iff.mpr ?_
    have hdiv : ∑' j : ℕ, ((16 * ((m : ℝ≥0∞) + 2)) + 16 * (j : ℝ≥0∞))⁻¹ = ⊤ :=
      ENNReal.tsum_inv_add_mul_eq_top (by finiteness) (by finiteness)
    rw [← hdiv, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun J => le_trans ?_ (sum_prod_mul_le_of_le_add_mul hu J m)
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := half_le_prod_climb hm j
    have h2 := inv_le_extinctionVector (m := m + j) (by omega)
    calc ((16 * ((m : ℝ≥0∞) + 2)) + 16 * (j : ℝ≥0∞))⁻¹
        = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / (8 * (((m + j : ℕ) : ℝ) + 2))) := by
          rw [← ENNReal.ofReal_mul (by norm_num), show (16 * ((m : ℝ≥0∞) + 2) +
              16 * (j : ℝ≥0∞)) = ((16 * (m + 2) + 16 * j : ℕ) : ℝ≥0∞) by push_cast; ring,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity)]
          congr 1
          push_cast
          field_simp
          ring
      _ ≤ _ := by gcongr
  have hu1 : u 1 = ⊤ := by
    have := hu 1
    rw [hbig 2 le_rfl, ENNReal.mul_top (ENNReal.ofReal_pos.2 (lineRow_pos 1 0)).ne'] at this
    exact eq_top_iff.mpr (le_trans le_add_self this)
  have hu0 : u 0 = ⊤ := by
    have := hu 0
    rw [hu1, ENNReal.mul_top (ENNReal.ofReal_pos.2 (lineRow_pos 0 0)).ne'] at this
    exact eq_top_iff.mpr (le_trans le_add_self this)
  have hall : u n = ⊤ := by
    rcases n with _ | _ | n
    · exact hu0
    · exact hu1
    · exact hbig _ (by omega)
  by_contra hne
  exact (ENNReal.mul_ne_top (extinctionVector_lineLaw_ne_top n) hne) hall

/-- **The conditioned law of the line with returns is not of finite expected size.** -/
theorem not_hasFiniteExpectedSize_conditionedLaw :
    ¬ lineSkeleton.HasFiniteExpectedSize
        (lineLaw.conditionedLaw extinctionVector_lineLaw_pos).rows := fun h =>
  h 0 (expectedSize_extinctionDualRows_eq_top 0)

end SurvivingLineWitness

end CountableSkeleton

end PricedGrammars
