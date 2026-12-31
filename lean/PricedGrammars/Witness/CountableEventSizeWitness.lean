/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawFamily
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ThresholdRate

/-!
# A chain with side loops indexed by an event sequence: finite expected size

An *event sequence* `ev : ℕ → Bool` marks the stages `t` at which something happens. The size
chain has rules `R_t` and `C_t`: `R_t → ⟨R_{t+1}⟩ | a` at a stage without event,
`R_t → ⟨R_{t+1}⟩⟨C_t⟩ | a` at an event, and the loop `C_t → ⟨C_t⟩ | a`. The size law passes at
`R_t` with probability `((t+1)/(t+2))²`, so that `R_t` is reached from `R_0` with probability
`(t+1)^{−2}`, and repeats `C_t` with probability `1 − (t+2)^{−2}`, so that a loop has expected size
`(t+2)²`. Each event therefore adds at least one to the expected size from `R_0`, and the stages
without event add a convergent series: the size law has finite expected size exactly when there
are finitely many events.

## Main definitions

* `CountableSkeleton.EventChainWitness.sizeChain` — the size chain of an event sequence.
* `CountableSkeleton.EventChainWitness.sizeLaw` — the size law.
* `CountableSkeleton.EventChainWitness.sizeBound` — the finite supersolution of the expected size
  when every event lies before a given stage.

## Main results

* `EventChainWitness.hasFiniteExpectedSize_sizeLaw_iff` — finite expected size from every rule
  iff finitely many events; `EventChainWitness.expectedSize_sizeLaw_inl_zero_ne_top_iff` — the
  same from `R_0`.
* `EventChainWitness.card_filter_le_expectedSize_sizeLaw` — the expected size from `R_0` is at
  least the number of events before any stage.
* `EventChainWitness.isPositiveLaw_sizeLaw`, `productive_sizeChain`,
  `refsBoundedBy_two_sizeChain` — the law is strictly positive, every rule is productive, every
  production has at most two references, and every rule has two productions.

## Modeling decisions

* **Rules `ℕ ⊕ ℕ`.** `inl t` is `R_t` and `inr t` is `C_t`; the production `true` references, the
  production `false` is the terminal `a`. The skeleton depends on the event sequence through the
  references of the referencing production of `R_t` only.
* **The loop exits with probability `(t+2)^{−2}`**, not `(t+1)^{−2}`: at `t = 0` the latter would
  give `C_0` the row `(0, 1)`, a zero entry; with `(t+2)^{−2}` the law is strictly positive and each
  event still adds at least `(t+2)^{−2}·(t+2)² = 1` to the expected size.
* **Probabilities as reals.** The rows are `ENNReal.ofReal` of real expressions.

## Scope

One family of laws on one family of skeletons; the event sequence is arbitrary. Nothing here
formalises computability or the arithmetical hierarchy: no degree and no completeness is claimed.
The expected size from `R_0` is bounded below by the count of events, not computed.

## Tags

witness, countable skeleton, chain grammar, event sequence, expected size, potential,
supersolution
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EventChainWitness

/-- The references of the referencing production of a rule of the size chain: `R_t` references
`R_{t+1}`, and `C_t` too at a stage carrying an event; `C_t` references itself. -/
def sizePassMult (ev : ℕ → Bool) : ℕ ⊕ ℕ → (ℕ ⊕ ℕ) →₀ ℕ
  | Sum.inl t => Finsupp.single (Sum.inl (t + 1)) 1 +
      if ev t then Finsupp.single (Sum.inr t) 1 else 0
  | Sum.inr t => Finsupp.single (Sum.inr t) 1

/-- **The size chain** of an event sequence: rules `R_t = inl t` and `C_t = inr t`, two
productions each (`true` referencing, `false` the terminal `a`):
`R_t → ⟨R_{t+1}⟩ | a` at a stage without event, `R_t → ⟨R_{t+1}⟩⟨C_t⟩ | a` at an event, and
`C_t → ⟨C_t⟩ | a`. -/
abbrev sizeChain (ev : ℕ → Bool) : CountableSkeleton (ℕ ⊕ ℕ) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R b := if b then sizePassMult ev R else 0

/-- The probability of the referencing production: `((t+1)/(t+2))²` at `R_t`, `1 − (t+2)^{−2}`
at `C_t`. -/
def sizePass : ℕ ⊕ ℕ → ℝ
  | Sum.inl t => (((t : ℝ) + 1) / (t + 2)) ^ 2
  | Sum.inr t => 1 - (((t : ℝ) + 2) ^ 2)⁻¹

theorem sizePass_pos (R : ℕ ⊕ ℕ) : 0 < sizePass R := by
  cases R with
  | inl t => simp only [sizePass]; positivity
  | inr t =>
    simp only [sizePass]
    have : (((t : ℝ) + 2) ^ 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)])
    linarith

theorem sizePass_lt_one (R : ℕ ⊕ ℕ) : sizePass R < 1 := by
  cases R with
  | inl t =>
    simp only [sizePass]
    have : ((t : ℝ) + 1) / (t + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith [(by positivity : (0 : ℝ) ≤ ((t : ℝ) + 1) / (t + 2))]
  | inr t =>
    simp only [sizePass]
    linarith [(by positivity : (0 : ℝ) < (((t : ℝ) + 2) ^ 2)⁻¹)]

/-- **The size law**: at `R_t` the referencing production has probability `((t+1)/(t+2))²` (so
`R_t` is reached from `R_0` with probability `(t+1)^{−2}`), at `C_t` probability
`1 − (t+2)^{−2}` (so a loop at `C_t` has expected size `(t+2)²`). -/
def sizeLaw (ev : ℕ → Bool) : (sizeChain ev).ProperLaw where
  productionLaw R := (⟨fun b : Bool => if b then ENNReal.ofReal (sizePass R)
      else ENNReal.ofReal (1 - sizePass R),
    ENNReal.summable.hasSum_iff.mpr (by
      rw [tsum_bool]
      simp only [if_true, Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_add (by linarith [sizePass_lt_one R]) (sizePass_pos R).le]
      simp)⟩ : PMF Bool)

theorem sizeLaw_rows (ev : ℕ → Bool) (R : ℕ ⊕ ℕ) (b : Bool) :
    (sizeLaw ev).rows R b =
      if b then ENNReal.ofReal (sizePass R) else ENNReal.ofReal (1 - sizePass R) := rfl

/-- The size law is strictly positive. -/
theorem isPositiveLaw_sizeLaw (ev : ℕ → Bool) : IsPositiveLaw (sizeLaw ev) := by
  intro R b
  change 0 < (sizeLaw ev).rows R b
  rw [sizeLaw_rows]
  cases b
  · simpa using sizePass_lt_one R
  · simpa using sizePass_pos R

/-- Every rule of the size chain is productive (each has the terminal production). -/
theorem productive_sizeChain (ev : ℕ → Bool) : (sizeChain ev).Productive := fun _ =>
  IsProductive.step (G := sizeChain ev) false fun _ h => absurd rfl h

/-- Every production of the size chain has at most two references. -/
theorem refsBoundedBy_two_sizeChain (ev : ℕ → Bool) : (sizeChain ev).RefsBoundedBy 2 := by
  intro R b
  cases b
  · simp [refCount]
  · cases R with
    | inl t =>
      cases h : ev t <;> simp [refCount, sizePassMult, h, map_add, Finsupp.degree_single]
    | inr t => simp [refCount, sizePassMult]

theorem tsum_single_mul (a : ℕ ⊕ ℕ) (y : ℕ ⊕ ℕ → ℝ≥0∞) :
    ∑' S, ((Finsupp.single a 1 S : ℕ) : ℝ≥0∞) * y S = y a := by
  rw [tsum_eq_single a fun _ hS => by simp [Ne.symm hS]]
  simp

/-- The mean matrix of the size law at `R_t`. -/
theorem meanMatrix_smul_inl (ev : ℕ → Bool) (y : ℕ ⊕ ℕ → ℝ≥0∞) (t : ℕ) :
    ((sizeChain ev).meanMatrix (sizeLaw ev).rows • y) (Sum.inl t) =
      ENNReal.ofReal (sizePass (Sum.inl t)) *
        (y (Sum.inl (t + 1)) + if ev t then y (Sum.inr t) else 0) := by
  rw [meanMatrix_smul_apply_eq_tsum_tsum, tsum_bool]
  simp only [sizeChain, Bool.false_eq_true, if_false, if_true, sizePassMult,
    Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_mul, tsum_zero, zero_add]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  cases h : ev t
  · simp [tsum_single_mul]
  · simp only [if_true, Finsupp.add_apply, Nat.cast_add, add_mul]
    rw [ENNReal.tsum_add, tsum_single_mul, tsum_single_mul]

/-- The mean matrix of the size law at `C_t`. -/
theorem meanMatrix_smul_inr (ev : ℕ → Bool) (y : ℕ ⊕ ℕ → ℝ≥0∞) (t : ℕ) :
    ((sizeChain ev).meanMatrix (sizeLaw ev).rows • y) (Sum.inr t) =
      ENNReal.ofReal (sizePass (Sum.inr t)) * y (Sum.inr t) := by
  rw [meanMatrix_smul_apply_eq_tsum_tsum, tsum_bool]
  simp only [sizeChain, Bool.false_eq_true, if_false, if_true, sizePassMult,
    Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_mul, tsum_zero, zero_add]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left, tsum_single_mul]
  rfl

/-! ### Finite expected size -/

/-- The supersolution behind finite expected size, with every event before stage `M`. -/
def sizeBound (M : ℕ) : ℕ ⊕ ℕ → ℝ≥0∞ :=
  Sum.elim (fun t => ENNReal.ofReal (((t : ℝ) + 1) ^ 2 * ((M - t : ℕ) : ℝ) + 2 * ((t : ℝ) + 1)))
    (fun t => ENNReal.ofReal (((t : ℝ) + 2) ^ 2))

theorem sizeBound_supersolution (ev : ℕ → Bool) {M : ℕ} (hM : ∀ t, ev t = true → t < M) :
    1 + (sizeChain ev).meanMatrix (sizeLaw ev).rows • sizeBound M ≤ sizeBound M := by
  intro R
  have ht0 : ∀ t : ℕ, (0 : ℝ) ≤ t := fun t => t.cast_nonneg
  cases R with
  | inr t =>
    simp only [Pi.add_apply, Pi.one_apply, meanMatrix_smul_inr, sizeBound, Sum.elim_inr,
      sizePass]
    rw [← ENNReal.ofReal_mul (by
        linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ ((t : ℝ) + 2) ^ 2 by nlinarith [ht0 t])]),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg (by
        linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ ((t : ℝ) + 2) ^ 2 by nlinarith [ht0 t])])
        (by positivity))]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    have : ((t : ℝ) + 2) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  | inl t =>
    simp only [Pi.add_apply, Pi.one_apply, meanMatrix_smul_inl, sizeBound, Sum.elim_inl,
      Sum.elim_inr, sizePass]
    have hp : (0 : ℝ) ≤ (((t : ℝ) + 1) / (t + 2)) ^ 2 := by positivity
    have hA' : (0 : ℝ) ≤ ((t + 1 : ℕ) + 1 : ℝ) ^ 2 * ((M - (t + 1) : ℕ) : ℝ) +
        2 * (((t + 1 : ℕ) : ℝ) + 1) := by positivity
    have hkey : (((t : ℝ) + 1) / (t + 2)) ^ 2 * (((t + 1 : ℕ) + 1 : ℝ) ^ 2 *
        ((M - (t + 1) : ℕ) : ℝ) + 2 * (((t + 1 : ℕ) : ℝ) + 1)) =
        ((t : ℝ) + 1) ^ 2 * ((M - (t + 1) : ℕ) : ℝ) + 2 * ((t : ℝ) + 1) ^ 2 / (t + 2) := by
      have : (t : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hfrac : 1 + 2 * ((t : ℝ) + 1) ^ 2 / (t + 2) ≤ 2 * ((t : ℝ) + 1) := by
      rw [← sub_nonneg]
      have : 2 * ((t : ℝ) + 1) - (1 + 2 * ((t : ℝ) + 1) ^ 2 / (t + 2)) = t / (t + 2) := by
        have : (t : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        ring
      rw [this]
      positivity
    cases hev : ev t
    · simp only [Bool.false_eq_true, if_false, add_zero]
      rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (mul_nonneg hp hA')]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hkey]
      have hc : ((M - (t + 1) : ℕ) : ℝ) ≤ ((M - t : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ ((t : ℝ) + 1) ^ 2)]
    · simp only [if_true]
      rw [← ENNReal.ofReal_add hA' (by positivity), ← ENNReal.ofReal_mul hp,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hp (by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_add, hkey]
      have ht := hM t hev
      have hc : ((M - t : ℕ) : ℝ) = ((M - (t + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega)
      have hB : (((t : ℝ) + 1) / (t + 2)) ^ 2 * ((t : ℝ) + 2) ^ 2 = ((t : ℝ) + 1) ^ 2 := by
        have : (t : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      rw [hB, hc]
      nlinarith

theorem sizeBound_ne_top (M : ℕ) (R : ℕ ⊕ ℕ) : sizeBound M R ≠ ⊤ := by
  cases R <;> simp [sizeBound]

/-- **With finitely many events the size law has finite expected size** from every rule. -/
theorem hasFiniteExpectedSize_sizeLaw_of_finite (ev : ℕ → Bool)
    (hfin : {t | ev t = true}.Finite) : (sizeChain ev).HasFiniteExpectedSize (sizeLaw ev).rows := by
  obtain ⟨M, hM⟩ := hfin.bddAbove
  intro R
  exact ne_top_of_le_ne_top (sizeBound_ne_top (M + 1) R)
    (NonnegKernel.potential_le_of_le _
      (sizeBound_supersolution ev fun t ht => Nat.lt_succ_of_le (hM ht)) R)

/-! ### Infinite expected size -/

theorem expectedSize_sizeLaw_eq (ev : ℕ → Bool) (R : ℕ ⊕ ℕ) :
    (sizeChain ev).expectedSize (sizeLaw ev).rows R =
      1 + ((sizeChain ev).meanMatrix (sizeLaw ev).rows •
        (sizeChain ev).expectedSize (sizeLaw ev).rows) R :=
  congrFun (NonnegKernel.potential_eq _ _) R

/-- Under the size law a loop `C_t` has expected size at least `(t+2)²`. -/
theorem le_expectedSize_sizeLaw_inr (ev : ℕ → Bool) (t : ℕ) :
    ENNReal.ofReal (((t : ℝ) + 2) ^ 2) ≤
      (sizeChain ev).expectedSize (sizeLaw ev).rows (Sum.inr t) := by
  have h := expectedSize_sizeLaw_eq ev (Sum.inr t)
  rw [meanMatrix_smul_inr] at h
  set e := (sizeChain ev).expectedSize (sizeLaw ev).rows (Sum.inr t)
  by_cases htop : e = ⊤
  · rw [htop]; exact le_top
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop),
    ENNReal.toReal_mul, ENNReal.toReal_one, ENNReal.toReal_ofReal (sizePass_pos _).le] at hr
  have he : e.toReal = ((t : ℝ) + 2) ^ 2 := by
    simp only [sizePass] at hr
    have : ((t : ℝ) + 2) ^ 2 ≠ 0 := by positivity
    have h2 : (((t : ℝ) + 2) ^ 2)⁻¹ * e.toReal = 1 := by linarith
    field_simp at h2
    linarith
  rw [← ENNReal.ofReal_toReal htop, he]

/-- One step of the lower bound along the size chain, under the size law: the expected size at `R_t`
is at least that at `R_{t+1}` times the passing probability of `R_t`, plus `(t + 1)²` at a stage
carrying an event. -/
theorem le_expectedSize_sizeLaw_inl (ev : ℕ → Bool) (t : ℕ) :
    ENNReal.ofReal (sizePass (Sum.inl t)) *
        (sizeChain ev).expectedSize (sizeLaw ev).rows (Sum.inl (t + 1)) +
      (if ev t then ENNReal.ofReal (((t : ℝ) + 1) ^ 2) else 0) ≤
      (sizeChain ev).expectedSize (sizeLaw ev).rows (Sum.inl t) := by
  rw [expectedSize_sizeLaw_eq ev (Sum.inl t), meanMatrix_smul_inl]
  refine le_trans ?_ le_add_self
  rw [mul_add]
  refine add_le_add le_rfl ?_
  cases ev t
  · simp
  · simp only [if_true]
    calc ENNReal.ofReal (((t : ℝ) + 1) ^ 2)
        = ENNReal.ofReal (sizePass (Sum.inl t)) * ENNReal.ofReal (((t : ℝ) + 2) ^ 2) := by
          rw [← ENNReal.ofReal_mul (sizePass_pos _).le]
          congr 1
          simp only [sizePass]
          have : (t : ℝ) + 2 ≠ 0 := by positivity
          field_simp
      _ ≤ _ := mul_le_mul_right (le_expectedSize_sizeLaw_inr ev t) _

/-- **The expected size of the size law from `R_0` counts the events**: at least the number of
events before stage `T`, for every `T`. -/
theorem card_filter_le_expectedSize_sizeLaw (ev : ℕ → Bool) (T : ℕ) :
    (((range T).filter fun t => ev t = true).card : ℝ≥0∞) ≤
      (sizeChain ev).expectedSize (sizeLaw ev).rows (Sum.inl 0) := by
  suffices h : ∀ T, (((range T).filter fun t => ev t = true).card : ℝ≥0∞) +
      ENNReal.ofReal ((((T : ℝ) + 1) ^ 2)⁻¹) *
        (sizeChain ev).expectedSize (sizeLaw ev).rows (Sum.inl T) ≤
      (sizeChain ev).expectedSize (sizeLaw ev).rows (Sum.inl 0) from
    le_trans le_self_add (h T)
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    refine le_trans ?_ ih
    have hstep := mul_le_mul_right (le_expectedSize_sizeLaw_inl ev T)
      (ENNReal.ofReal ((((T : ℝ) + 1) ^ 2)⁻¹))
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hstep
    have hu : (((T : ℝ) + 1) ^ 2)⁻¹ * sizePass (Sum.inl T) = ((((T + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
      simp only [sizePass]
      have : (T : ℝ) + 1 ≠ 0 := by positivity
      have : (T : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [hu] at hstep
    rw [Finset.range_add_one, filter_insert]
    cases hev : ev T
    · simp only [hev, Bool.false_eq_true, if_false, mul_zero, add_zero] at hstep ⊢
      exact add_le_add le_rfl hstep
    · simp only [hev, if_true] at hstep ⊢
      rw [card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
      rw [← ENNReal.ofReal_mul (by positivity),
        show (((T : ℝ) + 1) ^ 2)⁻¹ * ((T : ℝ) + 1) ^ 2 = 1 by
          have : ((T : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp, ENNReal.ofReal_one] at hstep
      calc _ = (((range T).filter fun t => ev t = true).card : ℝ≥0∞) +
            (ENNReal.ofReal ((((T + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ *
              (sizeChain ev).expectedSize (sizeLaw ev).rows (Sum.inl (T + 1)) + 1) := by ring
        _ ≤ _ := add_le_add le_rfl hstep

/-- **With infinitely many events the expected size of the size law from `R_0` is infinite.** -/
theorem expectedSize_sizeLaw_inl_zero_eq_top (ev : ℕ → Bool) (hinf : {t | ev t = true}.Infinite) :
    (sizeChain ev).expectedSize (sizeLaw ev).rows (Sum.inl 0) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨F, hFE, hcard⟩ := hinf.exists_subset_card_eq (⌈(r : ℝ)⌉₊)
  have hsub : F ⊆ (range (F.sup id + 1)).filter fun t => ev t = true := by
    intro t ht
    simp only [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (le_sup (f := id) ht), hFE ht⟩
  calc (r : ℝ≥0∞) ≤ (⌈(r : ℝ)⌉₊ : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    _ ≤ (((range (F.sup id + 1)).filter fun t => ev t = true).card : ℝ≥0∞) := by
        rw [← hcard]; exact_mod_cast card_le_card hsub
    _ ≤ _ := card_filter_le_expectedSize_sizeLaw ev _

/-- **Finite expected size of the size law iff finitely many events** (from every rule). -/
theorem hasFiniteExpectedSize_sizeLaw_iff (ev : ℕ → Bool) :
    (sizeChain ev).HasFiniteExpectedSize (sizeLaw ev).rows ↔ {t | ev t = true}.Finite :=
  ⟨fun h => Set.not_infinite.mp fun hinf =>
    h (Sum.inl 0) (expectedSize_sizeLaw_inl_zero_eq_top ev hinf),
    hasFiniteExpectedSize_sizeLaw_of_finite ev⟩

/-- **Finite expected size of the size law from `R_0` iff finitely many events.** -/
theorem expectedSize_sizeLaw_inl_zero_ne_top_iff (ev : ℕ → Bool) :
    (sizeChain ev).expectedSize (sizeLaw ev).rows (Sum.inl 0) ≠ ⊤ ↔ {t | ev t = true}.Finite :=
  ⟨fun h => Set.not_infinite.mp fun hinf => h (expectedSize_sizeLaw_inl_zero_eq_top ev hinf),
    fun h => hasFiniteExpectedSize_sizeLaw_of_finite ev h _⟩

end EventChainWitness

end CountableSkeleton

end PricedGrammars
