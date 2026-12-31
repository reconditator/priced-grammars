/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableProgramFloorWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
import PricedGrammars.Countable.RecursiveMarkovChainVertexLaw
import PricedGrammars.Witness.CountablePassChainUniquenessWitness

/-!
# The one-outlet program at every charge base `c`: it returns exactly when `c ≤ 2`

The program of `CountableProgramFloorWitness` (one routine, the ordinary vertices `R_n`, one outlet;
pass step charged `c^{-n}`, step to the outlet `1/2`, shares `1/2, 1/2`) at an arbitrary base `c >
0`. Priced at its least fixed point, the chain read from the law fails to reach the outlet from
`R_m` with positive probability when `c > 2`, and reaches it with probability one when `c ≤ 2`; so
the run returns exactly when the least and greatest fixed points of the pass/stop chain agree. At
`c = 4`
the scaled least fixed point `4^n Γ̄(R_n)` is also bounded below by `4 - (64/7) 4^{-n}`, so it tends
to `4`.

## Main results

* `FloorlessProgram.family` — the base `c > 0`: non-return probability from every `R_m` is
  positive iff `c > 2`, and zero iff `c ≤ 2` iff the least and greatest fixed points agree.
* `FloorlessProgram.qq_ge` — `4 - (64/7) 4^{-n} ≤ 4^n Γ̄(R_n)` at `c = 4`.
* `FloorlessProgram.tendsto_four` — `4^n Γ̄(R_n) → 4`.
* `FloorlessProgram.finish_le_ratio` — on a linear pass/stop chain at positive charges and positive
  finite shares, two solved charges `x ≤ x'`: the law priced at `x` finishes from `R_n` with
  probability at most `x(n)/x'(n)`.

## Modeling decisions

* The program, charge and shares are those of `CountableProgramFloorWitness`; the law is priced at
  the least fixed point, a solved charge by `isSolvedCharge_chargedLfp`.
* "The run returns" is the outcome probability of `ofVertexLaw` at the outlet, as in
  `CountableProgramFloorWitness`; `c ≤ 2` is read through the library's `chargedLfp_eq_gfp_iff`.

## Scope

The base `c` is any positive number; one reference in the pass production, shares `1/2, 1/2`.
The finishing-ratio bound is stated on the library's pass/stop chain with one reference in the pass
production, any positive charges and any positive finite shares (a zero pass charge is not treated
here; here `γ > 0`), in the finishing form; the converse of the finishing-ratio bound is not
treated here.

## Tags

witness, recursive Markov chain, charge floor, pass/stop chain, outlet, non-return, threshold
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

namespace FloorlessProgram

open SolvedChargeContinuumWitness

/-- the least fixed point of the pass/stop chain at the base `c` and the equal shares `1/2`, read in
`ℝ`. -/
def qc (c : ℝ≥0) (n : ℕ) : ℝ := ((passChain 1).chargedLfp (passCharge c) halfShares n).toReal

theorem qc_nonneg (c : ℝ≥0) (n : ℕ) : 0 ≤ qc c n := ENNReal.toReal_nonneg

theorem qc_rec {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) :
    qc c n = (1 / 2 + (1 / 2) / (((c : ℝ)⁻¹) ^ n + qc c (n + 1)))⁻¹ := by
  have h := toReal_eq (bs := 1) hc (isSolvedCharge_least (c := c) (bs := 1) hc) n
  simp only [Nat.cast_one, one_mul] at h
  exact h

theorem X_some_c {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) :
    G.chargedLfp (charge c) shares (some n) = ENNReal.ofReal (qc c n) := by
  rw [(chargedLfp_eq c).2 n]
  exact (ENNReal.ofReal_toReal
    ((isSolvedCharge_least (c := c) (bs := 1) hc).ne_top n)).symm

theorem solvedC {c : ℝ≥0} (hc : c ≠ 0) :
    G.IsSolvedCharge (charge c) shares (G.chargedLfp (charge c) shares) :=
  isSolvedCharge_chargedLfp productive shares_unnormalized (hasPositiveRuleFloor hc)

/-- The law priced at the program's least fixed point at the base `c`. -/
def Qc {c : ℝ≥0} (hc : c ≠ 0) : G.ProperLaw := (solvedC hc).pricedLaw

theorem rowsC_stop {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) :
    (Qc hc).rows (some n) (stopP n) = ENNReal.ofReal (qc c n / 2) := by
  have hr : (Qc hc).rows = G.pricingOutput (charge c) shares (G.chargedLfp (charge c) shares) :=
    (solvedC hc).pricedLaw_rows
  rw [hr, pricingOutput_apply, prodCharge_stop, (chargedLfp_eq c).1, X_some_c hc,
    ENNReal.inv_two_add_inv_two, div_one]
  change 2⁻¹ * _ = _
  rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem qc_le_two {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) : qc c n ≤ 2 := by
  have h := (Qc hc).tsum_rows (some n)
  rw [tsum_prod_some, rowsC_stop] at h
  have : ENNReal.ofReal (qc c n / 2) ≤ 1 := by rw [← h]; exact le_add_self
  have := (ENNReal.ofReal_le_one.1 this)
  linarith

theorem rowsC_pass {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) :
    (Qc hc).rows (some n) (passP n) = ENNReal.ofReal (1 - qc c n / 2) := by
  have h := (Qc hc).tsum_rows (some n)
  rw [tsum_prod_some, rowsC_stop] at h
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h, ENNReal.ofReal_sub _ (by
    have := qc_nonneg c n; positivity), ENNReal.ofReal_one]

/-- At a nonzero base `c`, with `q_n` the least fixed point of the pass/stop chain at `R_n`, the
extinction vector of the priced law satisfies `e_n = q_n/2 + (1 - q_n/2) e_{n+1}`. -/
theorem ext_rec {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) :
    G.extinctionVector (Qc hc).rows (some n) =
      ENNReal.ofReal (qc c n / 2) + ENNReal.ofReal (1 - qc c n / 2) *
        G.extinctionVector (Qc hc).rows (some (n + 1)) := by
  have h := congrFun (generatingMap_extinctionVector (G := G) (Qc hc).rows) (some n)
  rw [generatingMap_apply, tsum_prod_some, vertexSkeleton_mult_ordinary rfl,
    vertexSkeleton_mult_ordinary rfl, rowsC_pass, rowsC_stop] at h
  have hn : G.extinctionVector (Qc hc).rows none = 1 := by
    have h2 := congrFun (generatingMap_extinctionVector (G := G) (Qc hc).rows) none
    rw [generatingMap_apply, tsum_prod_none, vertexSkeleton_mult_outlet rfl] at h2
    simp only [ProperLaw.rows_apply, Finsupp.prod_zero_index, mul_one] at h2
    rw [← h2]
    have := (Qc hc).tsum_rows none
    rwa [tsum_prod_none] at this
  simp only [passP, stopP, Finsupp.prod_single_index, pow_zero, pow_one, hn, mul_one] at h
  rw [← h]
  exact add_comm _ _

theorem qc_lt_two {c : ℝ≥0} (hc : c ≠ 0) (n : ℕ) : qc c n < 2 := by
  rw [qc_rec hc n]
  have hr : (0 : ℝ) < ((c : ℝ)⁻¹) ^ n := by
    have : (0 : ℝ) < c := by positivity
    positivity
  have hD : 0 < ((c : ℝ)⁻¹) ^ n + qc c (n + 1) := by have := qc_nonneg c (n + 1); linarith
  have : (0 : ℝ) < 1 / 2 / (((c : ℝ)⁻¹) ^ n + qc c (n + 1)) := by positivity
  rw [inv_lt_comm₀ (by linarith) (by norm_num)]
  linarith

theorem hQ {c : ℝ≥0} (hc : c ≠ 0) : IsPositiveLaw (Qc hc) :=
  (solvedC hc).isPositiveLaw_pricedLaw shares_unnormalized

/-- Under the law priced at the least fixed point at a nonzero base `c`, the non-return probability
from `R_m` plus the finishing probability is `1`. -/
theorem outcome_add_ext {c : ℝ≥0} (hc : c ≠ 0) (m : ℕ) :
    (prog.ofVertexLaw (Qc hc)).outcomeProb ((prog.ofVertexLaw (Qc hc)).pair (some m) none) +
      G.extinctionVector (Qc hc).rows (some m) = 1 := by
  have h1 : (prog.ofVertexLaw (Qc hc)).AtMostOneOutlet := atMostOneOutlet
  have hext := ext_congr (vertexSkeleton_ofVertexLaw (Qc hc) (hQ hc)) _ (Qc hc)
    (vertexLaw_ofVertexLaw (Qc hc) (hQ hc)) (some m)
  have hsum := outcomeProb_pair_none_add_tsum_eq_one (𝔠 := prog.ofVertexLaw (Qc hc)) (some m)
  rw [← extinctionVector_vertexLaw_eq_tsum_outcomeTotal h1, hext] at hsum
  exact hsum

/-- At a nonzero base `c`, with `q_n` the least fixed point of the pass/stop chain at `R_n`: a
sequence `ℓ` in `[0, 1]` with `ℓ_n ≤ (1 - q_n/2) ℓ_{n+1}` bounds the finishing probability of the
priced law from `R_m` by `1 - ℓ_m`. -/
theorem ext_le_of_step {c : ℝ≥0} (hc : c ≠ 0) (l : ℕ → ℝ) (hl : ∀ n, 0 ≤ l n ∧ l n ≤ 1)
    (hs' : ∀ n, l n ≤ (1 - qc c n / 2) * l (n + 1)) (m : ℕ) :
    G.extinctionVector (Qc hc).rows (some m) ≤ ENNReal.ofReal (1 - l m) := by
  let s : Option ℕ → ℝ≥0∞ := fun v => v.elim 1 fun n => ENNReal.ofReal (1 - l n)
  have hs : G.generatingMap (Qc hc).rows s ≤ s := by
    intro v
    cases v with
    | none =>
      have h := (Qc hc).tsum_rows none
      rw [tsum_prod_none] at h
      rw [generatingMap_apply, tsum_prod_none, vertexSkeleton_mult_outlet rfl]
      simp only [ProperLaw.rows_apply, Finsupp.prod_zero_index, mul_one, s, Option.elim]
      exact h.le
    | some n =>
      rw [generatingMap_apply, tsum_prod_some, vertexSkeleton_mult_ordinary rfl,
        vertexSkeleton_mult_ordinary rfl, rowsC_pass, rowsC_stop]
      simp only [passP, stopP, Finsupp.prod_single_index, pow_zero, pow_one, s, Option.elim]
      have hq := qc_le_two hc n
      have h0 := qc_nonneg c n
      have h1 := hl (n + 1)
      have h2 := hl n
      rw [← ENNReal.ofReal_mul (by linarith), mul_one, ← ENNReal.ofReal_add (by
        nlinarith) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hs' n
      nlinarith
  exact (extinctionVector_le_of_generatingMap_le hs (some m))

/-- At a nonzero base `c`, with `q_n` the least fixed point of the pass/stop chain at `R_n`: if `ℓ`
lies in `[0, 1]` with `ℓ_n ≤ (1 - q_n/2) ℓ_{n+1}`, the chain read from the priced law fails to
return from `R_m` with probability at least `ℓ_m`. -/
theorem nonReturn_ge_of_step {c : ℝ≥0} (hc : c ≠ 0) (l : ℕ → ℝ) (hl : ∀ n, 0 ≤ l n ∧ l n ≤ 1)
    (hs' : ∀ n, l n ≤ (1 - qc c n / 2) * l (n + 1)) (m : ℕ) :
    ENNReal.ofReal (l m) ≤ (prog.ofVertexLaw (Qc hc)).outcomeProb
      ((prog.ofVertexLaw (Qc hc)).pair (some m) none) := by
  have hsum := outcome_add_ext hc m
  have hle := ext_le_of_step hc l hl hs' m
  have hne : G.extinctionVector (Qc hc).rows (some m) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hone : ENNReal.ofReal (l m) + ENNReal.ofReal (1 - l m) = 1 := by
    rw [← ENNReal.ofReal_add (hl m).1 (by linarith [(hl m).2])]; simp
  refine (ENNReal.add_le_add_iff_right hne).1 ?_
  calc ENNReal.ofReal (l m) + G.extinctionVector (Qc hc).rows (some m)
      ≤ ENNReal.ofReal (l m) + ENNReal.ofReal (1 - l m) := by gcongr
    _ = 1 := hone
    _ = _ := hsum.symm

/-! ### `c > 2`: the run fails to return with positive probability -/

/-- A sequence `ℓ`: from `N` on the tail `1 - A c^{-n}` with `A = c²/((c-2)(c-1))` (zero at `c = 1`
and `c = 2`, where the denominator vanishes), and before `N` the value of the tail at `N` times the
products of the staying probabilities `1 - q_j/2`, with `q_j` the least fixed point at `R_j`. Where
it lies in `[0, 1]` and meets the step inequality, it bounds the non-return probability from below
(`nonReturn_ge_of_step`). -/
def lseq (c : ℝ≥0) (N : ℕ) (n : ℕ) : ℝ :=
  if N ≤ n then 1 - (c : ℝ) ^ 2 / (((c : ℝ) - 2) * ((c : ℝ) - 1)) * ((c : ℝ)⁻¹) ^ n
  else (∏ j ∈ Finset.Ico n N, (1 - qc c j / 2)) *
    (1 - (c : ℝ) ^ 2 / (((c : ℝ) - 2) * ((c : ℝ) - 1)) * ((c : ℝ)⁻¹) ^ N)

theorem lseq_good {c : ℝ≥0} (hc2 : 2 < c) :
    ∃ N, (∀ n, 0 < lseq c N n ∧ lseq c N n ≤ 1) ∧
      ∀ n, lseq c N n ≤ (1 - qc c n / 2) * lseq c N (n + 1) := by
  have hc : c ≠ 0 := by rintro rfl; exact absurd hc2 (by simp)
  have hcr : (2 : ℝ) < c := by exact_mod_cast hc2
  set A : ℝ := (c : ℝ) ^ 2 / (((c : ℝ) - 2) * ((c : ℝ) - 1)) with hA
  have hA0 : 0 < A := by
    rw [hA]; apply div_pos (by positivity); apply mul_pos <;> linarith
  have hr0 : (0 : ℝ) < (c : ℝ)⁻¹ := by positivity
  have hr1 : (c : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hA0) hr1
  have hTN : A * ((c : ℝ)⁻¹) ^ N < 1 := by
    have := mul_lt_mul_of_pos_left hN hA0
    rwa [mul_inv_cancel₀ hA0.ne'] at this
  have hTmono : ∀ n, N ≤ n → A * ((c : ℝ)⁻¹) ^ n ≤ A * ((c : ℝ)⁻¹) ^ N := fun n hn =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hn) hA0.le
  have hfac : ∀ j, 0 < 1 - qc c j / 2 ∧ 1 - qc c j / 2 ≤ 1 := fun j =>
    ⟨by linarith [qc_lt_two hc j], by linarith [qc_nonneg c j]⟩
  have hprod : ∀ n, 0 < ∏ j ∈ Finset.Ico n N, (1 - qc c j / 2) ∧
      ∏ j ∈ Finset.Ico n N, (1 - qc c j / 2) ≤ 1 := fun n =>
    ⟨Finset.prod_pos fun j _ => (hfac j).1,
      Finset.prod_le_one (fun j _ => (hfac j).1.le) fun j _ => (hfac j).2⟩
  -- the value of `lseq` at `n ≤ N`
  have hlow : ∀ n, n ≤ N → lseq c N n =
      (∏ j ∈ Finset.Ico n N, (1 - qc c j / 2)) * (1 - A * ((c : ℝ)⁻¹) ^ N) := by
    intro n hn
    rcases hn.lt_or_eq with h | rfl
    · simp [lseq, hA, not_le.2 h]
    · simp [lseq, hA]
  have hhigh : ∀ n, N ≤ n → lseq c N n = 1 - A * ((c : ℝ)⁻¹) ^ n := fun n hn => by
    simp [lseq, hn, hA]
  refine ⟨N, fun n => ?_, fun n => ?_⟩
  · by_cases hn : N ≤ n
    · rw [hhigh n hn]
      have := hTmono n hn
      have : 0 < A * ((c : ℝ)⁻¹) ^ n := by positivity
      constructor <;> linarith
    · rw [hlow n (by omega)]
      constructor
      · exact mul_pos (hprod n).1 (by linarith)
      · have hT0 : 0 < A * ((c : ℝ)⁻¹) ^ N := by positivity
        have h1 := (hprod n).2
        have h2 := (hprod n).1
        nlinarith
  · by_cases hn : N ≤ n
    · rw [hhigh n hn, hhigh (n + 1) (by omega)]
      have hq : qc c n ≤ 2 * c / (c - 2) * ((c : ℝ)⁻¹) ^ n := by
        have h := chargedLfp_le (c := c) (bs := 1) (by exact_mod_cast hc2) n
        have := ENNReal.toReal_le_of_le_ofReal (by
          have : (0 : ℝ) < c := by positivity
          have : (0 : ℝ) < c - 2 := by linarith
          exact mul_nonneg (div_nonneg (by positivity) (by push_cast; linarith)) (by positivity)) h
        simpa [qc] using this
      have hpow : ((c : ℝ)⁻¹) ^ (n + 1) = ((c : ℝ)⁻¹) ^ n * (c : ℝ)⁻¹ := pow_succ _ _
      have hdiff : A * ((c : ℝ)⁻¹) ^ n - A * ((c : ℝ)⁻¹) ^ (n + 1) =
          2 * c / (c - 2) * ((c : ℝ)⁻¹) ^ n / 2 := by
        rw [hpow, hA]
        have h1 : (c : ℝ) - 2 ≠ 0 := by linarith
        have h2 : (c : ℝ) - 1 ≠ 0 := by linarith
        have h3 : (c : ℝ) ≠ 0 := by linarith
        field_simp
      have hT : 0 < A * ((c : ℝ)⁻¹) ^ (n + 1) := by positivity
      have hp := (qc_nonneg c n)
      nlinarith
    · rw [hlow n (by omega), hlow (n + 1) (by omega), Finset.prod_eq_prod_Ico_succ_bot
        (by omega)]
      apply le_of_eq
      ring

theorem lseq_nonReturn {c : ℝ≥0} (hc2 : 2 < c) :
    ∀ m, 0 < (prog.ofVertexLaw (Qc (ne_zero_of_lt hc2))).outcomeProb
      ((prog.ofVertexLaw (Qc (ne_zero_of_lt hc2))).pair (some m) none) := by
  have hc : c ≠ 0 := ne_zero_of_lt hc2
  obtain ⟨N, hl, hs⟩ := lseq_good hc2
  intro m
  refine lt_of_lt_of_le ?_ (nonReturn_ge_of_step hc (lseq c N) (fun n => ⟨(hl n).1.le, (hl n).2⟩)
    hs m)
  exact ENNReal.ofReal_pos.2 (hl m).1

/-! ### `c ≤ 2`: the run returns -/

theorem qc_ge_one {c : ℝ≥0} (hc : c ≠ 0) (hc2 : c ≤ 2) (n : ℕ) : 1 ≤ qc c n := by
  have heq := (chargedLfp_eq_gfp_iff (c := c) (bs := 1) hc one_ne_zero).2 (by simpa using hc2)
  have h := le_gfp (c := c) (bs := 1) hc one_ne_zero n
  rw [← heq] at h
  have h1 : ENNReal.ofReal 1 ≤ (passChain 1).chargedLfp (passCharge c) halfShares n := by
    convert h using 2; norm_num
  exact (ENNReal.ofReal_le_iff_le_toReal
    ((isSolvedCharge_least (c := c) (bs := 1) hc).ne_top n)).1 h1

theorem ext_eq_one {c : ℝ≥0} (hc : c ≠ 0) (hc2 : c ≤ 2) (m : ℕ) :
    G.extinctionVector (Qc hc).rows (some m) = 1 := by
  have hle : ∀ n, G.extinctionVector (Qc hc).rows (some n) ≤ 1 := fun n =>
    extinctionVector_le_one (Qc hc) (some n)
  have hfin : ∀ n, G.extinctionVector (Qc hc).rows (some n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hle n)
  set r : ℕ → ℝ := fun n => (G.extinctionVector (Qc hc).rows (some n)).toReal with hr
  have hr0 : ∀ n, 0 ≤ r n := fun n => ENNReal.toReal_nonneg
  have hr1 : ∀ n, r n ≤ 1 := fun n => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hle n)
  have hrec : ∀ n, r n = qc c n / 2 + (1 - qc c n / 2) * r (n + 1) := fun n => by
    have h := congrArg ENNReal.toReal (ext_rec hc n)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith [qc_nonneg c n]),
      ENNReal.toReal_ofReal (by linarith [qc_le_two hc n])] at h
    exact h
  have hbound : ∀ N n, 1 - r n ≤ (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero => intro n; simpa using hr0 n
    | succ N ih =>
      intro n
      have h1 := qc_ge_one hc hc2 n
      have h2 := qc_le_two hc n
      have h3 := ih (n + 1)
      have h4 := hr1 (n + 1)
      have h5 := hrec n
      rw [pow_succ]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - qc c n / 2)
        (by linarith : (0 : ℝ) ≤ 1 - r (n + 1))]
  have hone : r m = 1 := by
    by_contra hne
    have hlt : r m < 1 := lt_of_le_of_ne (hr1 m) hne
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hlt) (by norm_num : (1 / 2 : ℝ) < 1)
    linarith [hbound N m]
  exact (ENNReal.toReal_eq_one_iff _).1 hone

/-- **The family** (the pass/stop chain as a one-outlet program at the base `c > 0`): priced at its
least
fixed point, the chain from `R_m` fails to reach the outlet with positive probability when `c > 2`
and reaches it with probability one when `c ≤ 2`; and `c ≤ 2` is exactly the agreement of the least
and greatest fixed points of the pass/stop chain. -/
theorem family {c : ℝ≥0} (hc : c ≠ 0) :
    IsPositiveLaw (Qc hc) ∧
    (2 < c → ∀ m, 0 < (prog.ofVertexLaw (Qc hc)).outcomeProb
      ((prog.ofVertexLaw (Qc hc)).pair (some m) none)) ∧
    (c ≤ 2 → ∀ m, (prog.ofVertexLaw (Qc hc)).outcomeProb
      ((prog.ofVertexLaw (Qc hc)).pair (some m) none) = 0) ∧
    (c ≤ 2 ↔ (passChain 1).chargedLfp (passCharge c) halfShares =
      ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp) := by
  refine ⟨hQ hc, fun h2 m => lseq_nonReturn h2 m, fun h2 m => ?_, ?_⟩
  · have hs := outcome_add_ext hc m
    rw [ext_eq_one hc h2 m] at hs
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 (hs.trans (zero_add 1).symm)
  · have := chargedLfp_eq_gfp_iff (c := c) (bs := 1) hc one_ne_zero
    rw [this]
    simp

/-! ### The lower bound at `c = 4` -/

theorem qq_step (n : ℕ) :
    2 + (4 : ℝ) ^ (n + 1) * qq (n + 1) / 2 - 8 * (1 / 4) ^ n ≤ (4 : ℝ) ^ n * qq n := by
  have ha : (0 : ℝ) < (1 / 4) ^ n := by positivity
  have hP : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hq1 := qq_le (n + 1)
  have hq0 := qq_nonneg (n + 1)
  have hpow : ((1 : ℝ) / 4) ^ (n + 1) = (1 / 4) ^ n / 4 := by rw [pow_succ]; ring
  rw [hpow] at hq1
  set a : ℝ := (1 / 4) ^ n with hadef
  set q' := qq (n + 1)
  have hy : 0 < a + q' := by linarith
  have hqn : qq n = 2 * (a + q') / (1 + (a + q')) := by
    have hr : qq n = (1 / 2 + (1 / 2) / (a + q'))⁻¹ := qq_rec n
    rw [hr]
    have := hy.ne'
    field_simp
    ring
  have hlow : 2 * (a + q') - 2 * (a + q') ^ 2 ≤ qq n := by
    rw [hqn, le_div_iff₀ (by linarith)]
    nlinarith [pow_pos hy 3]
  have hP4 : (4 : ℝ) ^ (n + 1) = 4 * 4 ^ n := by ring
  rw [hP4]
  have hyle : a + q' ≤ 2 * a := by linarith
  have h2 : (a + q') ^ 2 ≤ 4 * a ^ 2 := by nlinarith
  have hPpos : (0 : ℝ) < 4 ^ n := by positivity
  have h3 : (4 : ℝ) ^ n * (2 * a + 2 * q' - 8 * a ^ 2) ≤ 4 ^ n * qq n := by
    apply mul_le_mul_of_nonneg_left _ hPpos.le
    nlinarith
  have h4 : (4 : ℝ) ^ n * (2 * a + 2 * q' - 8 * a ^ 2) =
      2 + 4 * 4 ^ n * q' / 2 - 8 * a := by
    have : (4 : ℝ) ^ n * a ^ 2 = a := by rw [sq, ← mul_assoc, hP, one_mul]
    nlinarith [this, hP]
  linarith

/-- **The lower bound** at `c = 4`: `4 - (64/7) 4^{-n} ≤ 4^n Γ̄(R_n)`. -/
theorem qq_ge (n : ℕ) : 4 - 64 / 7 * (1 / 4 : ℝ) ^ n ≤ (4 : ℝ) ^ n * qq n := by
  set b : ℕ → ℝ := fun n => (4 : ℝ) ^ n * qq n with hb
  set u : ℕ → ℝ := fun n => b n - (4 - 64 / 7 * (1 / 4 : ℝ) ^ n) with hu
  have hstep : ∀ n, u (n + 1) / 2 ≤ u n := by
    intro n
    have h := qq_step n
    have hpow : ((1 : ℝ) / 4) ^ (n + 1) = (1 / 4) ^ n / 4 := by rw [pow_succ]; ring
    simp only [hu, hb, hpow] at h ⊢
    linarith
  have hJ : ∀ J n, -(4 : ℝ) * (1 / 2) ^ J ≤ u n := by
    intro J
    induction J with
    | zero =>
      intro n
      have h0 : 0 ≤ b n := mul_nonneg (by positivity) (qq_nonneg n)
      have h1 : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
      simp only [hu]
      norm_num
      linarith
    | succ J ih =>
      intro n
      have := ih (n + 1)
      have := hstep n
      rw [pow_succ]
      linarith
  have hnn : 0 ≤ u n := by
    by_contra hneg
    replace hneg := not_le.1 hneg
    obtain ⟨J, hJ'⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < -u n / 4)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have := hJ J n
    linarith
  simp only [hu, hb] at hnn
  linarith

/-- **The scaled least fixed point tends to four**: `4^n Γ̄(R_n) → 4` on the pass/stop chain with
the stop charged `1` and the pass of `R_n` charged `4^{-n}`, at the equal shares `1/2`. -/
theorem tendsto_four : Filter.Tendsto (fun n : ℕ => (4 : ℝ) ^ n * qq n) Filter.atTop (nhds 4) := by
  have h1 : Filter.Tendsto (fun n : ℕ => 4 - 64 / 7 * (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 4) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (64 / 7)
    simpa using this.const_sub 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds qq_ge fun n => ?_
  have := qq_le n
  have hP : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc (4 : ℝ) ^ n * qq n ≤ 4 ^ n * (4 * (1 / 4) ^ n) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 4 := by rw [← mul_assoc, mul_comm _ (4 : ℝ), mul_assoc, hP]; ring

/-! ### Linear pass/stop chains: the finishing probability at a fixed point (the finishing-ratio
bound) -/

section Chain

variable {γ : ℕ → Bool → ℝ≥0} {m : ℕ → Bool → ℝ≥0∞}

/-- The pricing output of the pass/stop chain at a positive finite vector, at positive charges and
positive finite shares `m`, as `ofReal` of a real: the stop probability `m(a) x_n/γ(a)` and the pass
probability `m(p) x_n/(γ(p) + x_{n+1})`. -/
theorem output_eq_ofReal (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x : ℕ → ℝ≥0∞} (hx : ∀ n, 0 < x n ∧ x n ≠ ⊤) (n : ℕ) :
    (passChain 1).pricingOutput γ m x n false =
        ENNReal.ofReal ((m n false).toReal * (x n).toReal / γ n false) ∧
    (passChain 1).pricingOutput γ m x n true =
        ENNReal.ofReal ((m n true).toReal * (x n).toReal / (γ n true + (x (n + 1)).toReal)) := by
  have hf : (0 : ℝ) < γ n false := hγ n false
  have ht : (0 : ℝ) < γ n true := hγ n true
  have hx1 : 0 < (x (n + 1)).toReal := ENNReal.toReal_pos (hx _).1.ne' (hx _).2
  constructor
  · rw [chain_pricingOutput_apply]
    simp only [Bool.toNat_false, mul_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [ENNReal.ofReal_div_of_pos hf, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hm n false).2, ENNReal.ofReal_toReal (hx n).2,
      ENNReal.ofReal_coe_nnreal]
  · rw [chain_pricingOutput_apply]
    simp only [Bool.toNat_true, mul_one, Nat.cast_one, one_mul]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hm n true).2, ENNReal.ofReal_toReal (hx n).2,
      ENNReal.ofReal_add ht.le hx1.le, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal (hx (n + 1)).2]

/-- **The finishing-ratio bound**: on a linear pass/stop chain, at positive charges and positive
finite shares, if `x ≤ x'` are two solved charges, the law priced at `x` finishes from `R_n` with
probability at most `x(n)/x'(n)`; so from `R_0` it fails to finish with probability at least
`1 - x(0)/x'(0)`. -/
theorem finish_le_ratio (hγ : ∀ n b, 0 < γ n b) (hm : ∀ n b, 0 < m n b ∧ m n b ≠ ⊤)
    {x x' : ℕ → ℝ≥0∞} (hx : (passChain 1).IsSolvedCharge (fun n b => γ n b) m x)
    (hx' : (passChain 1).IsSolvedCharge (fun n b => γ n b) m x') (hle : ∀ n, x n ≤ x' n)
    (n : ℕ) :
    (passChain 1).extinctionVector ((passChain 1).pricingOutput γ m x) n ≤
      ENNReal.ofReal ((x n).toReal / (x' n).toReal) := by
  have hxp : ∀ n, 0 < x n ∧ x n ≠ ⊤ := fun n => ⟨hx.pos n, hx.ne_top n⟩
  have hxp' : ∀ n, 0 < x' n ∧ x' n ≠ ⊤ := fun n => ⟨hx'.pos n, hx'.ne_top n⟩
  have hr : ∀ n, 0 < (x n).toReal := fun n => ENNReal.toReal_pos (hxp n).1.ne' (hxp n).2
  have hr' : ∀ n, 0 < (x' n).toReal := fun n => ENNReal.toReal_pos (hxp' n).1.ne' (hxp' n).2
  have hrle : ∀ n, (x n).toReal ≤ (x' n).toReal := fun n =>
    ENNReal.toReal_mono (hxp' n).2 (hle n)
  have e1 := fun n => toReal_passStop_eq (k := fun _ b => 1 * b.toNat) (by simp) hγ hm hx n
  have e2 := fun n => toReal_passStop_eq (k := fun _ b => 1 * b.toNat) (by simp) hγ hm hx' n
  refine extinctionVector_le_of_generatingMap_le
    (s := fun n => ENNReal.ofReal ((x n).toReal / (x' n).toReal)) (fun n => ?_) n
  rw [chain_generatingMap_apply, tsum_bool, (output_eq_ofReal hγ hm hxp n).1,
    (output_eq_ofReal hγ hm hxp n).2]
  simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, pow_zero, pow_one]
  have hx'n : (x' n).toReal = ((m n false).toReal / γ n false + (m n true).toReal /
      (γ n true + (x' (n + 1)).toReal))⁻¹ := by
    rw [e2 n]; simp [passStopStep]
  have hk : (x n).toReal / (x' n).toReal = (x n).toReal * ((m n false).toReal / γ n false +
      (m n true).toReal / (γ n true + (x' (n + 1)).toReal)) := by
    rw [hx'n, div_inv_eq_mul]
  have hf : (0 : ℝ) < γ n false := hγ n false
  have ht : (0 : ℝ) < γ n true := hγ n true
  have hmt : 0 < (m n true).toReal := ENNReal.toReal_pos (hm n true).1.ne' (hm n true).2
  rw [← ENNReal.ofReal_mul (by have := hr (n + 1); have := hr (n + 1); positivity),
    ← ENNReal.ofReal_add (by have := hr n; have := (hm n false); positivity)
      (by have := hr n; have := hr (n + 1); positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hk]
  have h1 := hr n
  have h2 := hr (n + 1)
  have h3 := hr' (n + 1)
  have h4 := hrle (n + 1)
  have key : (m n true).toReal * (x n).toReal / (γ n true + (x (n + 1)).toReal) *
      ((x (n + 1)).toReal / (x' (n + 1)).toReal) ≤
      (x n).toReal * ((m n true).toReal / (γ n true + (x' (n + 1)).toReal)) := by
    rw [div_mul_div_comm, mul_div_assoc', mul_comm (x n).toReal, mul_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    · nlinarith [mul_nonneg (mul_nonneg hmt.le h1.le) (mul_nonneg ht.le (sub_nonneg.2 h4)),
        mul_pos hmt h1, mul_pos hmt h1]
  have : (m n false).toReal * (x n).toReal / γ n false =
      (x n).toReal * ((m n false).toReal / γ n false) := by ring
  rw [this, mul_add]
  linarith

end Chain

end FloorlessProgram

end RecursiveMarkovChain

end PricedGrammars

end
