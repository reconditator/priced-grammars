/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Witness.CountableChainFinishingWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.PolynomialGrowthRate
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PhaseCells
import PricedGrammars.Countable.ThresholdSurvival
import PricedGrammars.Witness.CountableChainFinishingRateWitness

/-!
# Survival at bounded Collatz–Wielandt number one without a line of asymptotically one child

At a rule whose finishing probability is below one, the bounded Collatz–Wielandt number is at least
one (`CountableSkeleton.one_le_boundedCollatzWielandt_of_extinctionVector_lt_one`). Two laws that do
not finish, the first with bounded Collatz–Wielandt number one at some rule and the second at every
rule, are read here along the lines of their derivations, the infinite sequences of rules each
referencing the next. On neither do the one-child probabilities tend to one along any line.

## Main definitions

* `CountableSkeleton.oneChildProb` — the probability of a production with exactly one reference.
* `CountableSkeleton.oneSurvivorProb` — the probability that exactly one child does not finish.
* `CountableSkeleton.SparseDoublingWitness.climb`,
  `CountableSkeleton.SparseDoublingWitness.sparseLaw` — a climb with returns that doubles at the
  sparse levels `2^i − 2`.

## Main results

* `CountableSkeleton.ChainFinishingWitness.survives_with_oneChildProb_tendsto_half` — on the chain
  `R_k → ε | ⟨R_{k+1}⟩ | ⟨R_{k+1}⟩⟨R_{k+1}⟩` at the rows
  `(1/4, 1/2 − c/(k+5), 1/4 + c/(k+5))`, `1 < c < 5/2`: the one-child probabilities tend to `1/2`
  along every line, and every rule stops with probability `1/4`.
* `CountableSkeleton.SparseDoublingWitness.survives_with_sparse_doubling` — at an irreducible mean
  matrix, on a productive skeleton with at most two references per production: along every line
  infinitely many rules have one-child probability at most `1/8`, and at those rules the probability
  that exactly one child does not finish is at most a quarter of the probability of not finishing.

## Modeling decisions

* **A line** is a sequence of rules `L : ℕ → V` with `L n` referencing `L (n + 1)` at every `n`.
* **One child** is read twice: on the productions with exactly one reference, and on the children
  whose own derivations do not finish, against the probability that the rule does not finish.

## Scope

* At bounded Collatz–Wielandt number one a law may finish, as on the climb with returns
  (`CountableSkeleton.TwoFatesClimbWitness.isCell3_finishingLaw`,
  `CountableSkeleton.TwoFatesClimbWitness.oneMeanMatrix_oneChargePerNode_openBlock`); the two laws
  here do not.

## Tags

countable skeleton, survival, Collatz–Wielandt number, one-child probability, witness
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section OneChild

variable {V : Type*} (G : CountableSkeleton V)

open Classical in
/-- **The one-child probability** of a rule under a row function: the total mass of the productions
with exactly one reference. -/
def oneChildProb (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p : G.Production R, if G.refCount p = 1 then Q R p else 0

open Classical in
/-- **The one-survivor probability** of a rule under a row function: the mass of "exactly one child
does not finish", with `q` the finishing probabilities and the children independent,
`Σ_p Q(p|R)·Σ_S c_p(S)·(1 − q(S))·q(S)^{c_p(S) − 1}·Π_{T ≠ S} q(T)^{c_p(T)}`. The difference
`1 − q(S)` is read in `[0, ∞]`, zero where `q(S) > 1`. -/
def oneSurvivorProb (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p : G.Production R, Q R p * ∑ S ∈ (G.mult R p).support,
    (G.mult R p S : ℝ≥0∞) * (1 - G.extinctionVector Q S) *
      G.extinctionVector Q S ^ (G.mult R p S - 1) *
        ∏ T ∈ (G.mult R p).support.erase S, G.extinctionVector Q T ^ G.mult R p T

end OneChild

namespace ChainFinishingWitness

/-- On the chain `R_n → ε | ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩` a rule references only the next one. -/
theorem endChain_refs_iff {n S : ℕ} : endChain.Refs n S ↔ S = n + 1 := by
  constructor
  · rintro ⟨p, hp⟩
    by_contra hS
    exact hp (Finsupp.single_eq_of_ne hS)
  · rintro rfl
    refine ⟨(1 : Fin 3), ?_⟩
    change (Finsupp.single (n + 1) 1 : ℕ →₀ ℕ) (n + 1) ≠ 0
    simp

/-- **Survival at bounded Collatz–Wielandt number one with one-child probabilities tending to one
half.** On the chain `R_k → ε | ⟨R_{k+1}⟩ | ⟨R_{k+1}⟩⟨R_{k+1}⟩`, for `1 < c < 5/2`, the strictly
positive law with rows `(1/4, 1/2 − c/(k+5), 1/4 + c/(k+5))` does not finish; its bounded
Collatz–Wielandt number is one at some rule, and the global rate is one at every rule; every rule
stops with probability `1/4`; and along every line the one-child probabilities tend to `1/2`. -/
theorem survives_with_oneChildProb_tendsto_half {c : ℝ} (hc : 1 < c) (hc' : c < 5 / 2) :
    IsPositiveLaw (endLaw c (by linarith) hc'.le) ∧
      ¬ endChain.IsFinishing (endLaw c (by linarith) hc'.le).rows ∧
      (∃ n, endChain.extinctionVector (endLaw c (by linarith) hc'.le).rows n < 1 ∧
        endChain.boundedCollatzWielandt (endLaw c (by linarith) hc'.le).rows n = 1) ∧
      (∀ n, endChain.globalRate (endLaw c (by linarith) hc'.le).rows n = 1) ∧
      (∀ n, (endLaw c (by linarith) hc'.le).rows n (0 : Fin 3) = ENNReal.ofReal (1 / 4)) ∧
      ∀ L : ℕ → ℕ, (∀ n, endChain.Refs (L n) (L (n + 1))) →
        Tendsto (fun n => endChain.oneChildProb (endLaw c (by linarith) hc'.le).rows (L n)) atTop
          (𝓝 (ENNReal.ofReal (1 / 2))) := by
  have hc0 : 0 ≤ c := by linarith
  have hnf : ¬ endChain.IsFinishing (endLaw c hc0 hc'.le).rows := by
    rw [isFinishing_endLaw_iff]
    exact not_le.mpr hc
  refine ⟨isPositiveLaw_endLaw hc', hnf, ?_, globalRate_endLaw hc0 hc'.le,
    fun n => ?_, fun L hL => ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, endChain.extinctionVector (endLaw c hc0 hc'.le).rows n ≠ 1 := by
      by_contra h
      push Not at h
      exact hnf (funext h)
    have hlt := lt_of_le_of_ne (extinctionVector_le_one (endLaw c hc0 hc'.le) n) hn
    exact ⟨n, hlt, le_antisymm
      ((localRate_le_boundedCollatzWielandt_le_globalRate _ n).2.trans_eq
        (globalRate_endLaw hc0 hc'.le n))
      (one_le_boundedCollatzWielandt_of_extinctionVector_lt_one _ hlt)⟩
  · rfl
  · have hline : ∀ n, L n = L 0 + n := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [endChain_refs_iff.mp (hL n), ih, add_assoc]
    have hone : ∀ k, endChain.oneChildProb (endLaw c hc0 hc'.le).rows k =
        (endLaw c hc0 hc'.le).rows k (1 : Fin 3) := by
      intro k
      have hrc : ∀ i : Fin 3, endChain.refCount (R := k) i = i.val := fun i => by
        change (Finsupp.single (k + 1) i.val : ℕ →₀ ℕ).degree = i.val
        exact Finsupp.degree_single _ _
      unfold oneChildProb
      change ∑' i : Fin 3, _ = _
      rw [tsum_fintype, Fin.sum_univ_three, hrc, hrc, hrc]
      simp
    have hlim := (tendsto_rows_endLaw (hc0 := hc0) (hc1 := hc'.le) (1 : Fin 3)).comp
      (tendsto_atTop_mono (fun n => Nat.le_add_left n (L 0)) tendsto_id)
    refine hlim.congr fun n => ?_
    rw [hline n]
    exact (hone _).symm

end ChainFinishingWitness

namespace SparseDoublingWitness

/-- **The climb with returns**: rules `R_n = n`, four productions at every rule, in the order `ε`,
`⟨R_{n+1}⟩`, `⟨R_{n+1}⟩⟨R_{n+1}⟩`, `⟨R_0⟩`. -/
abbrev climb : CountableSkeleton ℕ where
  Production _ := Fin 4
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := ![0, Finsupp.single (n + 1) 1, Finsupp.single (n + 1) 2, Finsupp.single 0 1]

section Bodies

variable (n : ℕ)

/-- Production `0` of the rule `R_n` of the climb with returns has no reference. -/
theorem mult_zero : climb.mult n 0 = 0 := rfl

/-- Production `1` of the rule `R_n` of the climb with returns references `R_{n+1}` once. -/
theorem mult_one : climb.mult n 1 = Finsupp.single (n + 1) 1 := rfl

/-- Production `2` of the rule `R_n` of the climb with returns references `R_{n+1}` twice. -/
theorem mult_two : climb.mult n 2 = Finsupp.single (n + 1) 2 := rfl

/-- Production `3` of the rule `R_n` of the climb with returns references `R_0` once. -/
theorem mult_three : climb.mult n 3 = Finsupp.single 0 1 := rfl

end Bodies

/-- The small mass `e_n = 16^{−(n+1)}`. -/
def small (n : ℕ) : ℝ := (1 / 16) ^ (n + 1)

/-- **The doubling levels**: the `n` at which the binary logarithm of `n + 1` grows, that is
`n + 2` is a power of two. -/
def IsDoubling (n : ℕ) : Prop := Nat.log 2 (n + 2) ≠ Nat.log 2 (n + 1)

/-- Whether a level `n` is a doubling level of the climb, `n + 2` a power of two, is decidable. -/
instance (n : ℕ) : Decidable (IsDoubling n) := inferInstanceAs (Decidable (_ ≠ _))

/-- The small mass of `R_n` is positive. -/
theorem small_pos (n : ℕ) : 0 < small n := by unfold small; positivity

/-- The small mass of `R_n` is at most `1/16`. -/
theorem small_le (n : ℕ) : small n ≤ 1 / 16 := by
  unfold small
  exact pow_le_of_le_one (by norm_num) (by norm_num) n.succ_ne_zero

/-- The small mass falls by the factor `16` at each rule. -/
theorem small_succ (n : ℕ) : small (n + 1) = small n / 16 := by
  unfold small
  rw [pow_succ]
  ring

/-- **The rows**: `(e, e, 1 − 3e, e)` at a doubling level and `(e, 1 − 3e, e, e)` at the others,
`e = 16^{−(n+1)}`. -/
def sparseRow (n : ℕ) : Fin 4 → ℝ :=
  ![small n, if IsDoubling n then small n else 1 - 3 * small n,
    if IsDoubling n then 1 - 3 * small n else small n, small n]

/-- The sparse row is positive at every production. -/
theorem sparseRow_pos (n : ℕ) (i : Fin 4) : 0 < sparseRow n i := by
  have h1 := small_pos n
  have h2 := small_le n
  have h3 : 0 < 1 - 3 * small n := by linarith
  unfold sparseRow
  fin_cases i
  · exact h1
  · change 0 < if IsDoubling n then small n else 1 - 3 * small n
    split_ifs <;> assumption
  · change 0 < if IsDoubling n then 1 - 3 * small n else small n
    split_ifs <;> assumption
  · exact h1

/-- The sparse row sums to one. -/
theorem sum_sparseRow (n : ℕ) : ∑ i, sparseRow n i = 1 := by
  simp only [sparseRow, Fin.sum_univ_four, Matrix.cons_val]
  split_ifs <;> ring

/-- **The sparse law**: the law with rows `sparseRow`. -/
def sparseLaw : climb.ProperLaw where
  productionLaw n := PMF.ofFintype (fun i : Fin 4 => ENNReal.ofReal (sparseRow n i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (sparseRow_pos n i).le, sum_sparseRow,
      ENNReal.ofReal_one])

/-- The rows of the sparse law on the climb with returns are the sparse rows, read in `[0, ∞]`. -/
theorem sparseLaw_rows (n : ℕ) (i : Fin 4) :
    sparseLaw.rows n i = ENNReal.ofReal (sparseRow n i) := rfl

/-- The sparse law on the climb with returns is strictly positive. -/
theorem isPositiveLaw_sparseLaw : IsPositiveLaw sparseLaw := fun n i =>
  ENNReal.ofReal_pos.mpr (sparseRow_pos n i)

/-- On the climb with returns the rule `R_n` references exactly `R_{n+1}` and `R_0`. -/
theorem climb_refs_iff {n S : ℕ} : climb.Refs n S ↔ S = n + 1 ∨ S = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    by_contra h
    push Not at h
    refine hp ?_
    change Fin 4 at p
    fin_cases p
    · rfl
    · exact Finsupp.single_eq_of_ne h.1
    · exact Finsupp.single_eq_of_ne h.1
    · exact Finsupp.single_eq_of_ne h.2
  · rintro (rfl | rfl)
    · exact ⟨(1 : Fin 4), by rw [mult_one]; simp⟩
    · exact ⟨(3 : Fin 4), by rw [mult_three]; simp⟩

/-- Every rule can finish: the climb with returns is productive. -/
theorem climb_productive : climb.Productive := fun n =>
  IsProductive.step (0 : Fin 4) fun S hS => absurd (by rw [mult_zero]; rfl) hS

/-- Every production of the climb with returns has at most two references. -/
theorem climb_refsBoundedBy : climb.RefsBoundedBy 2 := by
  intro n p
  change Fin 4 at p
  unfold refCount
  fin_cases p
  · change (0 : ℕ →₀ ℕ).degree ≤ 2
    simp
  · change (Finsupp.single (n + 1) 1 : ℕ →₀ ℕ).degree ≤ 2
    simp
  · change (Finsupp.single (n + 1) 2 : ℕ →₀ ℕ).degree ≤ 2
    simp
  · change (Finsupp.single 0 1 : ℕ →₀ ℕ).degree ≤ 2
    simp

/-- **The mean matrix of the sparse law is irreducible**: every rule returns to `R_0`, which climbs
to every rule. Here the sparse law is that of the climb with returns. -/
theorem isIrreducible_meanMatrix : (climb.meanMatrix sparseLaw.rows).IsIrreducible := by
  rw [isIrreducible_meanMatrix_iff isPositiveLaw_sparseLaw]
  have h0 : ∀ R, Relation.TransGen climb.Refs R 0 := fun R =>
    .single (climb_refs_iff.mpr (Or.inr rfl))
  intro R S
  induction S with
  | zero => exact h0 R
  | succ S ih => exact ih.tail (climb_refs_iff.mpr (Or.inl rfl))

/-! ### Survival -/

/-- The generating map of the sparse law, term by term. Here the sparse law is that of the climb
with returns. -/
theorem generatingMap_sparseLaw_apply (y : ℕ → ℝ≥0∞) (n : ℕ) :
    climb.generatingMap sparseLaw.rows y n =
      ENNReal.ofReal (sparseRow n 0) + ENNReal.ofReal (sparseRow n 1) * y (n + 1) +
        ENNReal.ofReal (sparseRow n 2) * y (n + 1) ^ 2 + ENNReal.ofReal (sparseRow n 3) * y 0 := by
  rw [generatingMap_apply]
  change ∑' i : Fin 4, _ = _
  rw [tsum_fintype, Fin.sum_univ_four, mult_zero, mult_one, mult_two, mult_three]
  simp only [Finsupp.prod_zero_index, Finsupp.prod_single_index, pow_zero, mul_one, pow_one]
  rfl

/-- **The finishing probability from `R_n` under the sparse law is at most `3·16^{−(n+1)}`.** Here
the sparse law is that of the climb with returns. -/
theorem extinctionVector_sparseLaw_le (n : ℕ) :
    climb.extinctionVector sparseLaw.rows n ≤ ENNReal.ofReal (3 * small n) := by
  refine extinctionVector_le_of_generatingMap_le (s := fun k => ENNReal.ofReal (3 * small k))
    (fun k => ?_) n
  have h1 := small_pos k
  have h2 := small_le k
  have hr := sparseRow_pos k
  have hs := sum_sparseRow k
  rw [Fin.sum_univ_four] at hs
  have e0 : sparseRow k 0 = small k := rfl
  have e3 : sparseRow k 3 = small k := rfl
  rw [generatingMap_sparseLaw_apply, small_succ,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (hr 1).le,
    ← ENNReal.ofReal_mul (hr 2).le, ← ENNReal.ofReal_mul (hr 3).le,
    ← ENNReal.ofReal_add (hr 0).le (by have := hr 1; positivity),
    ← ENNReal.ofReal_add (by have := hr 0; have := hr 1; positivity)
      (by have := hr 2; positivity),
    ← ENNReal.ofReal_add (by have := hr 0; have := hr 1; have := hr 2; positivity)
      (mul_nonneg (hr 3).le (by have := small_pos 0; positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hz : small 0 = 1 / 16 := by norm_num [small]
  rw [e0, e3] at hs ⊢
  rw [hz]
  have hy0 : 0 ≤ 3 * (small k / 16) := by positivity
  have hy1 : 3 * (small k / 16) ≤ 1 := by linarith
  have hsq : (3 * (small k / 16)) ^ 2 ≤ 3 * (small k / 16) := by nlinarith
  have ha := mul_le_mul_of_nonneg_left hsq (hr 2).le
  have hb : (sparseRow k 1 + sparseRow k 2) * (3 * (small k / 16)) ≤ 1 * (3 * (small k / 16)) :=
    mul_le_mul_of_nonneg_right (by linarith) hy0
  nlinarith

/-- From every rule the sparse law finishes with probability below one. Here the sparse law is that
of the climb with returns. -/
theorem extinctionVector_sparseLaw_lt_one (n : ℕ) :
    climb.extinctionVector sparseLaw.rows n < 1 := by
  refine (extinctionVector_sparseLaw_le n).trans_lt ?_
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
  linarith [small_le n]

/-! ### The global rate -/

/-- The scale `w(n) = 2^{⌊log₂(n+1)⌋}`, which doubles across the doubling levels only. -/
def scale (n : ℕ) : ℝ := 2 ^ Nat.log 2 (n + 1)

/-- The scale `w(n) = 2^{⌊log₂(n+1)⌋}` is at least one. -/
theorem one_le_scale (n : ℕ) : 1 ≤ scale n := one_le_pow₀ (by norm_num)

/-- The scale `w(n) = 2^{⌊log₂(n+1)⌋}` at `n` is at most `n + 1`. -/
theorem scale_le (n : ℕ) : scale n ≤ n + 1 := by
  unfold scale
  exact_mod_cast Nat.pow_log_le_self 2 n.succ_ne_zero

/-- The mean number of references of `R_n` to `R_{n+1}` under the sparse rows times the scale at `n`
is at most the scale at `n + 1`. -/
theorem mean_mul_scale_le (n : ℕ) :
    (sparseRow n 1 + 2 * sparseRow n 2) * scale n ≤ scale (n + 1) := by
  have h1 := small_pos n
  have hw : 0 < scale n := one_pos.trans_le (one_le_scale n)
  have hmono : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (Nat.le_succ _)
  by_cases hD : IsDoubling n
  · have hr : sparseRow n 1 + 2 * sparseRow n 2 = 2 - 5 * small n := by
      simp only [sparseRow, Matrix.cons_val, if_pos hD]
      ring
    have hs : 2 * scale n ≤ scale (n + 1) := by
      unfold scale
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (lt_of_le_of_ne hmono (Ne.symm hD))
    rw [hr]
    nlinarith
  · have hr : sparseRow n 1 + 2 * sparseRow n 2 = 1 - small n := by
      simp only [sparseRow, Matrix.cons_val, if_neg hD]
      ring
    have hs : scale n ≤ scale (n + 1) := by
      unfold scale
      exact pow_le_pow_right₀ (by norm_num) hmono
    rw [hr]
    nlinarith

/-- The mean matrix of the sparse law acting on a vector. Here the sparse law is that of the climb
with returns. -/
theorem meanMatrix_sparseLaw_smul_apply (y : ℕ → ℝ≥0∞) (n : ℕ) :
    (climb.meanMatrix sparseLaw.rows • y) n =
      ENNReal.ofReal (sparseRow n 1 + 2 * sparseRow n 2) * y (n + 1) +
        ENNReal.ofReal (small n) * y 0 := by
  rw [meanMatrix_smul_apply]
  change ∑' i : Fin 4, _ = _
  rw [tsum_fintype, Fin.sum_univ_four, mult_zero, mult_one, mult_two, mult_three]
  have h1 := (sparseRow_pos n 1).le
  have h2 := (sparseRow_pos n 2).le
  rw [ENNReal.ofReal_add h1 (by positivity), ENNReal.ofReal_mul (by norm_num)]
  have e3 : sparseRow n 3 = small n := rfl
  simp only [sparseLaw_rows, e3, Finsupp.support_zero, Finset.sum_empty, mul_zero, zero_add,
    Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ two_ne_zero,
    Finset.sum_singleton, Finsupp.single_eq_same, Nat.cast_one, one_mul, Nat.cast_ofNat,
    ENNReal.ofReal_ofNat]
  ring

/-- Twice the small mass of `R_n` times the scale at `n` is at most `(1/2)^{n+1}`. -/
theorem small_mul_scale_le (n : ℕ) : 2 * small n * scale n ≤ (1 / 2) ^ (n + 1) := by
  have h1 : scale n ≤ 2 ^ n := (scale_le n).trans (by exact_mod_cast Nat.lt_two_pow_self)
  have h2 : small n = (1 / 2) ^ (n + 1) * (1 / 8) ^ (n + 1) := by
    unfold small
    rw [← mul_pow]
    norm_num
  have h3 : (1 / 8 : ℝ) ^ (n + 1) * (2 * 2 ^ n) ≤ 1 := by
    rw [← pow_succ', ← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have h5 := small_pos n
  calc 2 * small n * scale n ≤ 2 * small n * 2 ^ n := by gcongr
    _ = (1 / 2) ^ (n + 1) * ((1 / 8 : ℝ) ^ (n + 1) * (2 * 2 ^ n)) := by rw [h2]; ring
    _ ≤ (1 / 2) ^ (n + 1) * 1 := by gcongr
    _ = _ := mul_one _

/-- **The generation means grow at most linearly**: under the sparse law the expected number of
nodes at depth `j` from `R_n` is at most `(w(n+j) + 2^{−n}(j+1))/w(n)`. Here
`w(n) = 2^{⌊log₂(n+1)⌋}` is the scale, and the sparse law is that of the climb with returns. -/
theorem meanMatrix_pow_smul_one_le (j n : ℕ) :
    (climb.meanMatrix sparseLaw.rows ^ j • fun _ => (1 : ℝ≥0∞)) n ≤
      ENNReal.ofReal ((scale (n + j) + (1 / 2) ^ n * (j + 1)) / scale n) := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, one_smul, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw : 0 < scale n := one_pos.trans_le (one_le_scale n)
    rw [le_div_iff₀ hw, one_mul, Nat.add_zero]
    have : (0 : ℝ) < (1 / 2) ^ n * (((0 : ℕ) : ℝ) + 1) := by positivity
    linarith
  | succ j ih =>
    rw [pow_succ', mul_smul, meanMatrix_sparseLaw_smul_apply]
    have hw := one_le_scale n
    have hw' := one_le_scale (n + 1)
    have hw0 : scale 0 = 1 := by simp [scale]
    have hm := mean_mul_scale_le n
    have hr1 := sparseRow_pos n 1
    have hr2 := sparseRow_pos n 2
    have he := small_pos n
    have hse := small_mul_scale_le n
    have hj := scale_le j
    have hsj := one_le_scale j
    have hsj' := one_le_scale (n + 1 + j)
    refine (add_le_add (mul_le_mul_right (ih (n + 1)) _) (mul_le_mul_right (ih 0) _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul he.le,
      ← ENNReal.ofReal_add (by positivity) (by rw [hw0, zero_add]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hw0, div_one, zero_add, pow_zero, one_mul, le_div_iff₀ (by linarith), add_mul,
      show n + (j + 1) = n + 1 + j by ring]
    set A := scale (n + 1 + j) + (1 / 2) ^ (n + 1) * ((j : ℝ) + 1) with hA
    have hA0 : 0 < A := by positivity
    have h1 : (sparseRow n 1 + 2 * sparseRow n 2) * (A / scale (n + 1)) * scale n ≤ A := by
      calc (sparseRow n 1 + 2 * sparseRow n 2) * (A / scale (n + 1)) * scale n =
            ((sparseRow n 1 + 2 * sparseRow n 2) * scale n) * (A / scale (n + 1)) := by ring
        _ ≤ scale (n + 1) * (A / scale (n + 1)) := by gcongr
        _ = A := by field_simp
    have h2 : small n * (scale j + ((j : ℝ) + 1)) * scale n ≤
        (1 / 2) ^ (n + 1) * ((j : ℝ) + 1) := by
      calc small n * (scale j + ((j : ℝ) + 1)) * scale n ≤
            small n * (((j : ℝ) + 1) + ((j : ℝ) + 1)) * scale n := by gcongr
        _ = 2 * small n * scale n * ((j : ℝ) + 1) := by ring
        _ ≤ _ := by gcongr
    have h3 : (1 / 2 : ℝ) ^ n = 2 * (1 / 2) ^ (n + 1) := by rw [pow_succ]; ring
    push_cast
    rw [h3]
    have h4 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    nlinarith

/-- **The sparse law has global rate at most one** at every rule. Here the sparse law is that of the
climb with returns. -/
theorem globalRate_sparseLaw_le (n : ℕ) : climb.globalRate sparseLaw.rows n ≤ 1 := by
  rw [globalRate_eq, NonnegKernel.rowGrowthRate]
  refine ENNReal.limsup_rpow_one_div_le_one_of_le_pow (C := 2) n 1 fun j => ?_
  refine (meanMatrix_pow_smul_one_le j n).trans (ENNReal.ofReal_le_ofReal ?_)
  have hw := one_le_scale n
  have h1 := scale_le (n + j)
  have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  push_cast at h1
  rw [div_le_iff₀ (by linarith), pow_one]
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ (j : ℝ) + 1),
    mul_le_mul_of_nonneg_left hw (by linarith : (0 : ℝ) ≤ 2 * ((j : ℝ) + n + 1))]

/-! ### The lines -/

/-- **Every line of the climb with returns meets the doubling levels infinitely often**, a line
being a sequence of rules each referencing the next. -/
theorem exists_isDoubling_of_line {L : ℕ → ℕ} (hL : ∀ n, climb.Refs (L n) (L (n + 1))) (N : ℕ) :
    ∃ n, N ≤ n ∧ IsDoubling (L n) := by
  by_contra h
  push Not at h
  have h0 : IsDoubling 0 := by decide
  have hstep : ∀ i, L (N + i) = L N + i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rcases climb_refs_iff.mp (hL (N + i)) with h1 | h1
      · rw [← Nat.add_assoc, h1, ih, Nat.add_assoc]
      · exact absurd (h1 ▸ h0) (h (N + i + 1) (by omega))
  have hlog : ∀ i, Nat.log 2 (L N + i + 1) = Nat.log 2 (L N + 1) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 := h (N + i) (by omega)
      rw [hstep, IsDoubling, not_not] at h1
      rw [← ih, ← h1]
      congr 1
  have h2 := hlog (2 ^ (Nat.log 2 (L N + 1) + 1))
  have h3 := Nat.le_log_of_pow_le (b := 2) one_lt_two
    (show 2 ^ (Nat.log 2 (L N + 1) + 1) ≤ L N + 2 ^ (Nat.log 2 (L N + 1) + 1) + 1 by omega)
  omega

/-- At a doubling level the one-child probability under the sparse law is at most `1/8`. Here the
sparse law is that of the climb with returns. -/
theorem oneChildProb_le_of_isDoubling {n : ℕ} (hn : IsDoubling n) :
    climb.oneChildProb sparseLaw.rows n ≤ ENNReal.ofReal (1 / 8) := by
  have h1 := small_pos n
  have h2 := small_le n
  have c0 : climb.refCount (R := n) (0 : Fin 4) = 0 := by
    unfold refCount; rw [mult_zero]; simp
  have c1 : climb.refCount (R := n) (1 : Fin 4) = 1 := by
    unfold refCount; rw [mult_one]; simp
  have c2 : climb.refCount (R := n) (2 : Fin 4) = 2 := by
    unfold refCount; rw [mult_two]; simp
  have c3 : climb.refCount (R := n) (3 : Fin 4) = 1 := by
    unfold refCount; rw [mult_three]; simp
  have hq1 : sparseRow n 1 = small n := by simp only [sparseRow, Matrix.cons_val, if_pos hn]
  have hq3 : sparseRow n 3 = small n := rfl
  unfold oneChildProb
  change ∑' i : Fin 4, _ ≤ _
  rw [tsum_fintype, Fin.sum_univ_four, c0, c1, c2, c3]
  simp only [sparseLaw_rows, hq1, hq3, zero_ne_one, if_false, if_true, zero_add,
    OfNat.ofNat_ne_one, add_zero]
  rw [← ENNReal.ofReal_add h1.le h1.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- At a doubling level, under the sparse law exactly one child does not finish with probability at
most a quarter of the probability of not finishing. Here the sparse law is that of the climb with
returns. -/
theorem oneSurvivorProb_le_of_isDoubling {n : ℕ} (hn : IsDoubling n) :
    climb.oneSurvivorProb sparseLaw.rows n ≤
      ENNReal.ofReal (1 / 4) * (1 - climb.extinctionVector sparseLaw.rows n) := by
  have h1 := small_pos n
  have h2 := small_le n
  have hq1 : sparseRow n 1 = small n := by simp only [sparseRow, Matrix.cons_val, if_pos hn]
  have hq3 : sparseRow n 3 = small n := rfl
  have hq2 : sparseRow n 2 ≤ 1 := by
    have := sum_sparseRow n
    rw [Fin.sum_univ_four] at this
    linarith [sparseRow_pos n 0, sparseRow_pos n 1, sparseRow_pos n 3]
  have hlow : ENNReal.ofReal (1 / 4 * (13 / 16)) ≤
      ENNReal.ofReal (1 / 4) * (1 - climb.extinctionVector sparseLaw.rows n) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul_right ?_ _
    refine ENNReal.le_sub_of_add_le_left ((extinctionVector_sparseLaw_lt_one n).trans
      ENNReal.one_lt_top).ne ?_
    refine (add_le_add_left (extinctionVector_sparseLaw_le n) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine le_trans ?_ hlow
  have hq := extinctionVector_sparseLaw_le (n + 1)
  set q := climb.extinctionVector sparseLaw.rows
  have hsum : climb.oneSurvivorProb sparseLaw.rows n =
      ENNReal.ofReal (small n) * (1 - q (n + 1)) +
        ENNReal.ofReal (sparseRow n 2) * (2 * (1 - q (n + 1)) * q (n + 1)) +
          ENNReal.ofReal (small n) * (1 - q 0) := by
    unfold oneSurvivorProb
    change ∑' i : Fin 4, _ = _
    rw [tsum_fintype, Fin.sum_univ_four, mult_zero, mult_one, mult_two, mult_three]
    simp only [sparseLaw_rows, hq1, hq3, Finsupp.support_zero, Finset.sum_empty, mul_zero,
      zero_add, Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ two_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, Nat.cast_one, one_mul, Nat.cast_ofNat,
      Finset.erase_singleton, Finset.prod_empty, mul_one, Nat.sub_self, pow_zero,
      Nat.add_one_sub_one, pow_one, q]
  rw [hsum]
  calc _ ≤ ENNReal.ofReal (small n) * 1 + ENNReal.ofReal 1 *
          (2 * 1 * ENNReal.ofReal (3 * small (n + 1))) + ENNReal.ofReal (small n) * 1 := by
        gcongr <;> exact tsub_le_self
    _ = ENNReal.ofReal (small n + 2 * (3 * small (n + 1)) + small n) := by
        have h3 := small_pos (n + 1)
        rw [mul_one, mul_one, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_add (by positivity) h1.le,
          ENNReal.ofReal_add h1.le (by positivity), ENNReal.ofReal_mul (p := 2) (by norm_num),
          ENNReal.ofReal_ofNat]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [small_succ]
        linarith

/-- **Survival at bounded Collatz–Wielandt number one without asymptotically one child, at an
irreducible law.** On the climb `R_n → ε | ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_0⟩`, productive with
at most two references per production, the sparse law is strictly positive with an irreducible mean
matrix; from no rule does it finish with probability one; its bounded Collatz–Wielandt number and
its global rate are one at every rule; and in every line infinitely many terms are rules whose
one-child probability is at most `1/8` and at which exactly one child does not finish with
probability at most a quarter of the probability of not finishing. -/
theorem survives_with_sparse_doubling :
    climb.Productive ∧ climb.RefsBoundedBy 2 ∧ IsPositiveLaw sparseLaw ∧
      (climb.meanMatrix sparseLaw.rows).IsIrreducible ∧
      (∀ n, climb.extinctionVector sparseLaw.rows n < 1) ∧
      (∀ n, climb.boundedCollatzWielandt sparseLaw.rows n = 1) ∧
      (∀ n, climb.globalRate sparseLaw.rows n = 1) ∧
      ∀ L : ℕ → ℕ, (∀ n, climb.Refs (L n) (L (n + 1))) → ∀ N, ∃ n, N ≤ n ∧
        climb.oneChildProb sparseLaw.rows (L n) ≤ ENNReal.ofReal (1 / 8) ∧
        climb.oneSurvivorProb sparseLaw.rows (L n) ≤
          ENNReal.ofReal (1 / 4) * (1 - climb.extinctionVector sparseLaw.rows (L n)) := by
  have hge := fun n => one_le_boundedCollatzWielandt_of_extinctionVector_lt_one sparseLaw
    (extinctionVector_sparseLaw_lt_one n)
  have hle := fun n => (localRate_le_boundedCollatzWielandt_le_globalRate sparseLaw.rows n).2
  refine ⟨climb_productive, climb_refsBoundedBy, isPositiveLaw_sparseLaw,
    isIrreducible_meanMatrix, extinctionVector_sparseLaw_lt_one,
    fun n => le_antisymm ((hle n).trans (globalRate_sparseLaw_le n)) (hge n),
    fun n => le_antisymm (globalRate_sparseLaw_le n) ((hge n).trans (hle n)), fun L hL N => ?_⟩
  obtain ⟨n, hn, hD⟩ := exists_isDoubling_of_line hL N
  exact ⟨n, hn, oneChildProb_le_of_isDoubling hD, oneSurvivorProb_le_of_isDoubling hD⟩

end SparseDoublingWitness

end CountableSkeleton

end PricedGrammars

end

end
