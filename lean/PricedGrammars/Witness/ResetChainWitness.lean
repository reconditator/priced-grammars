/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.ChartCoordinates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Estimation.ShrinkMarginBounds

/-!
# The reset chain: no charge-free margin is polynomial in `1/|V|`

The reset chain on `k` rules `R_1, …, R_k` has two productions per rule: the advance
`R_i → ⟨R_{i+1}⟩` (`R_k → e` at the last rule) and the reset `R_i → ⟨R_1⟩`. It is an admissible
grammar from `R_1` at the unit charge, with every out-degree `2`, and all its rules form one
component.

At the shrink `(2 − λ, λ)` (reset, advance) toward equal shares of the closed share vector
`(2, 0)`, a derivation leaves the chain only by advancing through all `k` rules without a reset.
This file shows that the escape probability `q = ∏_i P(advance|R_i)` of the drawn rows is at most
`k·(λ/2)^{k/2}` and that the mean matrix has spectral radius at least `1 − q`. Hence every
charge-free margin `δ(λ, n_max, |V|)` valid on every admissible grammar is at most `k·(λ/2)^{k/2}`
at `n_max = 2`, `|V| = k`, and is bounded below by no polynomial in `1/|V|`.

## Main definitions

* `ResetChainWitness.resetChain` — the reset chain on `Fin k`.
* `ResetChainWitness.IsChainNonnegFixedPoint` — the fixed-point equation of the reset chain at the
  shrink, read on `ℕ`.
* `ResetChainWitness.advProb`, `ResetChainWitness.resetProb` — the drawn probabilities of the
  advance and of the reset at a given state.
* `ResetChainWitness.shrinkShares`, `ResetChainWitness.chainChargedLfp` — the shrink
  `(2 − λ, λ)` and its from-zero solves.

## Main results

* `ResetChainWitness.resetChain_isAdmissibleGrammar` — the reset chain is admissible from `R_1` at
  the unit charge (`k ≥ 1`).
* `ResetChainWitness.cutIf_chargedLfp` — on either arm the from-zero
  solves are those of the reset chain (one component, so the cut deletes no reference).
* `ResetChainWitness.IsChainNonnegFixedPoint.prod_le` — at any nonnegative fixed point solving the
  fixed-point equation, the escape probability is at most `k·(λ/2)^{k/2}`, for `k ≥ 1` and
  `λ ∈ (0, 1]`.
* `ResetChainWitness.ofReal_one_sub_escape_le_spectralRadius` — on either arm, at the unit charge
  and the shrink, `ρ ≥ 1 − q`, for `k ≥ 1` and `λ ∈ (0, 1]`.
* `ResetChainWitness.resetChain_witness` — the witness: admissibility, closedness of `(2, 0)`,
  out-degree `2`, `ρ ≥ 1 − k·(λ/2)^{k/2}` on either arm, and `δ_ret(λ/2) ≤ k·(λ/2)^{k/2}`, for
  `k ≥ 1` and `λ ∈ (0, 1]`.
* `ResetChainWitness.no_polynomial_margin` — every charge-free margin valid on all admissible
  grammars over rule types in `Type` is at most `k·(λ/2)^{k/2}` at out-degree `2` and `k` rules,
  and is bounded below by `c/k^d` (`c > 0`) at no `λ ∈ (0, 1]`.

## Modeling decisions

* **The charge is the unit charge.** The witness is priced at `γ ≡ 1`; the `cost` field is `0`
  and never read. The shares are the shrink `(1 − λ)·(2, 0) + λ·𝟙 = (2 − λ, λ)`, installed as a
  share vector; the drawn probabilities are the pricing output at the from-zero solves.
* **Solved charges on `ℕ`.** The chain arithmetic is done on `natExt Γ̄ : ℕ → ℝ`, the solved
  charges extended by `0` from index `k` on; the advance of the last rule then carries production
  charge `1`, as its empty reference list requires.
* **The test vector.** The lower bound is a Collatz–Wielandt bound with the positive vector
  `v(R_i) = 1 − ∏_{i ≤ j ≤ k} P(advance|R_j)`, one minus the chance of escaping from `R_i` before
  the next reset; the solved charges themselves give only `ρ ≥ 1 − 1/min Γ̄`, which is useless here.
* **Escape bound.** The solved-charge balance `Γ̄ = 1 + M·Γ̄` telescopes along the survival
  products to `q·Γ̄(R_1) ≤ k`, and the advance pricing gives `q ≤ (λ/2)^k·Γ̄(R_1)`; their product is
  `q² ≤ k·(λ/2)^k`.
* **The largest out-degree** is written `Finset.univ.sup G.n`, the real power `k/2` as `rpow`.
* **The retirement margin bound** `δ_ret(t) ≤ t^{|V|}` on every finite rule type is another
  module's lemma (`ResetChainWitness.retirementMargin_le_pow` of `ShareEstimators`), used here.

## Scope

The lower bound on `ρ` is proved for this one family, at the unit charge and at the shrink of the
shares `(2, 0)` only; it is a witness that the charge-free margin of the general upper bound
cannot be made polynomial in `1/|V|`, not a lower bound for other grammars. The bound
`k·(λ/2)^{k/2}` is not claimed sharp. The impossibility statement quantifies over grammars on
rule types in `Type`, which is where the witness lives; it is stated at out-degree `2` only.

## Tags

witness
-/

@[expose] public section

open Matrix

namespace PricedGrammars

namespace ResetChainWitness

open Skeleton

/-- **The reset chain** on `Fin k`: every rule `R_i` has two productions, the advance
(`true`), which references `R_{i+1}` once (nothing at the last rule), and the reset (`false`),
which references the first rule once. -/
@[reducible] def resetChain (k : ℕ) : Skeleton (Fin k) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if R.val + 1 = S.val then 1 else 0) else (if S.val = 0 then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

variable {k : ℕ}

/-- Every rule of the reset chain has two productions. -/
theorem resetChain_n (R : Fin k) : (resetChain k).n R = 2 := by
  exact Fintype.card_bool

/-- The largest out-degree of the reset chain is `2`, for `k ≥ 1`. -/
theorem resetChain_sup_n (hk : 0 < k) : Finset.univ.sup (resetChain k).n = 2 := by
  apply le_antisymm
  · exact Finset.sup_le fun R _ => (resetChain_n R).le
  · exact (resetChain_n ⟨0, hk⟩).symm.le.trans (Finset.le_sup (Finset.mem_univ _))

/-- Every rule of the reset chain references the first rule once through its reset, and no other
rule. -/
theorem resetChain_mult_false (R S : Fin k) :
    (resetChain k).mult R false S = if S.val = 0 then 1 else 0 := rfl

/-- In the reset chain the advance of `R_i` references `R_{i+1}` once and no other rule. -/
theorem resetChain_mult_true (R S : Fin k) :
    (resetChain k).mult R true S = if R.val + 1 = S.val then 1 else 0 := rfl

/-- **The reset chain is productive.** -/
theorem resetChain_productive : (resetChain k).Productive := by
  have key : ∀ d (R : Fin k), R.val + d + 1 = k → (resetChain k).IsProductive R := by
    intro d
    induction d with
    | zero =>
      intro R hR
      refine IsProductive.step (G := resetChain k) true fun S hS => absurd ?_ hS
      rw [resetChain_mult_true, if_neg]
      omega
    | succ d ih =>
      intro R hR
      refine IsProductive.step (G := resetChain k) true fun S hS => ?_
      rw [resetChain_mult_true] at hS
      have hRS : R.val + 1 = S.val := by
        by_contra h
        exact hS (if_neg h)
      exact ih S (by omega)
  intro R
  exact key (k - 1 - R.val) R (by omega)

/-- **The reset chain is preconditioned at the first rule.** -/
theorem resetChain_isPreconditioned (hk : 0 < k) :
    (resetChain k).IsPreconditioned ⟨0, hk⟩ := by
  have key : ∀ i (hi : i < k), (resetChain k).Reach ⟨0, hk⟩ ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact CountFlow.UsedReaches.refl
    | succ i ih =>
      intro hi
      refine CountFlow.UsedReaches.step (ih (by omega)) true trivial ?_
      rw [resetChain_mult_true, if_pos rfl]
      exact one_ne_zero
  intro R
  exact key R.val R.isLt

/-- **The reset chain is an admissible grammar** at the first rule and the unit charge. -/
theorem resetChain_isAdmissibleGrammar (hk : 0 < k) :
    (resetChain k).IsAdmissibleGrammar ⟨0, hk⟩ (resetChain k).unitCharge where
  preconditioned := resetChain_isPreconditioned hk
  productive := resetChain_productive
  activeCharge := fun _ _ _ => one_pos

/-- The input shares `(2, 0)` (reset, advance) form a closed share vector of the reset chain. -/
theorem resetChain_isClosedShare :
    (resetChain k).IsClosedShare (fun _ p => cond (show Bool from p) 0 2) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · cases p <;> norm_num
  · rw [resetChain_n]
    change ∑ p : Bool, cond p (0 : ℝ) 2 = _
    norm_num

/-- Every rule of the reset chain reaches every rule along references. -/
theorem resetChain_reach (hk : 0 < k) (R S : Fin k) :
    Condensation.ReachByStep (resetChain k) R S := by
  have h0 : ∀ T : Fin k, Condensation.ReachByStep (resetChain k) T ⟨0, hk⟩ := fun T =>
    Relation.TransGen.single ⟨false, by rw [resetChain_mult_false, if_pos rfl]; exact one_ne_zero⟩
  have hS : ∀ i (hi : i < k), Condensation.ReachByStep (resetChain k) ⟨0, hk⟩ ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact h0 _
    | succ i ih =>
      intro hi
      exact Relation.TransGen.tail (ih (by omega))
        ⟨true, by rw [resetChain_mult_true, if_pos rfl]; exact one_ne_zero⟩
  exact (h0 R).trans (hS S.val S.isLt)

/-- **The cut skeleton of the reset chain has the multiplicities of the reset chain**: the chain
is one component, so the cut deletes no reference. -/
theorem cutIf_mult (hk : 0 < k) (cut : Bool) (R : Fin k) (p : (resetChain k).Production R)
    (S : Fin k) : ((resetChain k).cutIf cut).mult R p S = (resetChain k).mult R p S := by
  cases cut
  · rfl
  · exact Condensation.cutGraph_mult_of_mem (resetChain k) p
      ((Condensation.mem_component_iff (resetChain k) R S).2 (Or.inr ⟨resetChain_reach hk R S,
        resetChain_reach hk S R⟩))

theorem cutIf_prodCharge (hk : 0 < k) (cut : Bool) (γ : (resetChain k).ProdFun)
    (x : Fin k → ℝ) (R : Fin k) (p : ((resetChain k).cutIf cut).Production R) :
    ((resetChain k).cutIf cut).prodCharge γ x (R := R) p =
      (resetChain k).prodCharge γ x (R := R) p := by
  unfold prodCharge
  congr 1
  exact Finset.sum_congr rfl fun S _ =>
    congrArg (fun n : ℕ => (n : ℝ) * x S) (cutIf_mult hk cut R p S)

theorem cutIf_chargedPhiAtShares (hk : 0 < k) (cut : Bool) (γ m : (resetChain k).ProdFun) :
    ((resetChain k).cutIf cut).chargedPhiAtShares γ m
        = (resetChain k).chargedPhiAtShares γ m := by
  funext x R
  simp only [chargedPhiAtShares, cutIf_prodCharge hk]
  rfl

/-- On either arm the from-zero solves are those of the reset chain. -/
theorem cutIf_chargedLfp (hk : 0 < k) (cut : Bool) (γ m : (resetChain k).ProdFun) :
    ((resetChain k).cutIf cut).chargedLfp γ m
        = (resetChain k).chargedLfp γ m := by
  funext R
  simp only [chargedLfp, cutIf_chargedPhiAtShares hk]

/-! ### The fixed points of the charged operator along the chain -/

/-- **A fixed point of the charged operator of the reset chain** on `k` rules at an advance share
`λ ∈ (0, 1]`, read on `ℕ`: a nonnegative vector `Γ`, zero at `k` (past the last rule), with
`Γ(i)·(λ/(1 + Γ(i+1)) + (2 − λ)/(1 + Γ(0))) = 2` at every rule `i < k` — the fixed-point equation of
the reset chain at the unit charge and the shares `(2 − λ, λ)` of the reset and the advance. -/
structure IsChainNonnegFixedPoint (k : ℕ) (lam : ℝ) (Γ : ℕ → ℝ) : Prop where
  /-- The advance share is positive. -/
  lam_pos : 0 < lam
  /-- The advance share is at most one. -/
  lam_le_one : lam ≤ 1
  /-- The fixed point is nonnegative. -/
  nonneg : ∀ i, 0 ≤ Γ i
  /-- At the index `k`, just past the last rule, the fixed point of the charged operator is zero. -/
  last : Γ k = 0
  /-- The fixed-point equation at every rule. -/
  fixed : ∀ i < k, Γ i * (lam / (1 + Γ (i + 1)) + (2 - lam) / (1 + Γ 0)) = 2

/-- The advance probability `λ·x(i)/(2·(1 + x(i+1)))` of rule `i` of the reset chain at the unit
charge and the shares `(2 − λ, λ)`, priced at the state `x`. -/
noncomputable def advProb (lam : ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  lam * x i / (2 * (1 + x (i + 1)))

/-- The reset probability `(2 − λ)·x(i)/(2·(1 + x(0)))` of rule `i` of the reset chain at the unit
charge and the shares `(2 − λ, λ)`, priced at the state `x`. -/
noncomputable def resetProb (lam : ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  (2 - lam) * x i / (2 * (1 + x 0))

namespace IsChainNonnegFixedPoint

variable {lam : ℝ} {x : ℕ → ℝ}

theorem pos (h : IsChainNonnegFixedPoint k lam x) {i : ℕ} (hi : i < k) : 0 < x i := by
  rcases (h.nonneg i).lt_or_eq with hp | hp
  · exact hp
  · have := h.fixed i hi
    rw [← hp, zero_mul] at this
    norm_num at this

theorem advProb_nonneg (h : IsChainNonnegFixedPoint k lam x) (i : ℕ) : 0 ≤ advProb lam x i := by
  have := h.nonneg i
  have := h.nonneg (i + 1)
  have := h.lam_pos
  unfold advProb
  positivity

theorem resetProb_pos (h : IsChainNonnegFixedPoint k lam x) {i : ℕ} (hi : i < k) :
    0 < resetProb lam x i := by
  have hx := h.pos hi
  have h0 := h.nonneg 0
  have hl := h.lam_le_one
  unfold resetProb
  apply div_pos (mul_pos (by linarith) hx)
  positivity

theorem advProb_add_resetProb (h : IsChainNonnegFixedPoint k lam x) {i : ℕ} (hi : i < k) :
    advProb lam x i + resetProb lam x i = 1 := by
  have hf := h.fixed i hi
  have h1 : 0 < 1 + x (i + 1) := by linarith [h.nonneg (i + 1)]
  have h0 : 0 < 1 + x 0 := by linarith [h.nonneg 0]
  unfold advProb resetProb
  field_simp
  field_simp at hf
  linarith

theorem advProb_lt_one (h : IsChainNonnegFixedPoint k lam x) {i : ℕ} (hi : i < k) :
    advProb lam x i < 1 := by
  linarith [h.advProb_add_resetProb hi, h.resetProb_pos hi]

theorem advProb_mul (h : IsChainNonnegFixedPoint k lam x) (i : ℕ) :
    advProb lam x i * (1 + x (i + 1)) = lam * x i / 2 := by
  have h1 : 0 < 1 + x (i + 1) := by linarith [h.nonneg (i + 1)]
  unfold advProb
  field_simp

/-- The balance of the fixed point `x(i) = 1 + P(reset|i)·x(0) + P(advance|i)·x(i+1)`. Here `x` is a
nonnegative fixed point of the charged operator of the reset chain at the unit charge and the shares
`(2 − λ, λ)`, `λ ∈ (0, 1]` (`IsChainNonnegFixedPoint`), and `i < k`. -/
theorem balance (h : IsChainNonnegFixedPoint k lam x) {i : ℕ} (hi : i < k) :
    x i = 1 + resetProb lam x i * x 0 + advProb lam x i * x (i + 1) := by
  have hs := h.advProb_add_resetProb hi
  have ha := h.advProb_mul i
  have hr : resetProb lam x i * (1 + x 0) = (2 - lam) * x i / 2 := by
    have h0 : 0 < 1 + x 0 := by linarith [h.nonneg 0]
    unfold resetProb
    field_simp
  linarith

/-- **The telescoping identity**: the escape probability `∏_{i<k} P(advance|i)` times `x(0)` is the
sum of the survival products `∏_{i<j} P(advance|i)`, `j < k`. Here `x` is a nonnegative fixed point
of the charged operator of the reset chain at the unit charge and the shares `(2 − λ, λ)`,
`λ ∈ (0, 1]` (`IsChainNonnegFixedPoint`). -/
theorem prod_mul_eq_sum (h : IsChainNonnegFixedPoint k lam x) :
    (∏ i ∈ Finset.range k, advProb lam x i) * x 0 =
      ∑ j ∈ Finset.range k, ∏ i ∈ Finset.range j, advProb lam x i := by
  set π : ℕ → ℝ := fun j => ∏ i ∈ Finset.range j, advProb lam x i with hπ
  have step : ∀ j < k, π j * x j - π (j + 1) * x (j + 1) = π j + (π j - π (j + 1)) * x 0 := by
    intro j hj
    have hb := h.balance hj
    have hs := h.advProb_add_resetProb hj
    have hsucc : π (j + 1) = π j * advProb lam x j := Finset.prod_range_succ _ _
    rw [hsucc]
    have : resetProb lam x j = 1 - advProb lam x j := by linarith
    rw [this] at hb
    nth_rewrite 1 [hb]
    ring
  have tel := Finset.sum_range_sub' (fun j => π j * x j) k
  rw [Finset.sum_congr rfl fun j hj => step j (Finset.mem_range.1 hj),
    Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub'] at tel
  simp only [hπ, Finset.range_zero, Finset.prod_empty, one_mul, h.last, mul_zero, sub_zero] at tel
  linarith

theorem prod_le_one (h : IsChainNonnegFixedPoint k lam x) {j : ℕ} (hj : j ≤ k) :
    ∏ i ∈ Finset.range j, advProb lam x i ≤ 1 :=
  Finset.prod_le_one (fun i _ => h.advProb_nonneg i) fun _ hi =>
    (h.advProb_lt_one ((Finset.mem_range.1 hi).trans_le hj)).le

/-- The escape probability times `x(0)` is at most `k`. Here `x` is a nonnegative fixed point of the
charged operator of the reset chain at the unit charge and the shares `(2 − λ, λ)`, `λ ∈ (0, 1]`
(`IsChainNonnegFixedPoint`). -/
theorem prod_mul_le (h : IsChainNonnegFixedPoint k lam x) :
    (∏ i ∈ Finset.range k, advProb lam x i) * x 0 ≤ k := by
  rw [h.prod_mul_eq_sum]
  calc ∑ j ∈ Finset.range k, ∏ i ∈ Finset.range j, advProb lam x i
      ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_le_sum fun j hj => h.prod_le_one (Finset.mem_range.1 hj).le
    _ = k := by simp

/-- The tail products: `∏_{i ≤ j < k} P(advance|j) ≤ (λ/2)^{k−i}·x(i)` for `i < k`. Here `x` is a
nonnegative fixed point of the charged operator of the reset chain at the unit charge and the shares
`(2 − λ, λ)`, `λ ∈ (0, 1]` (`IsChainNonnegFixedPoint`). -/
theorem prod_Ico_le (h : IsChainNonnegFixedPoint k lam x) :
    ∀ d i, i + d + 1 = k →
      ∏ j ∈ Finset.Ico i k, advProb lam x j ≤ (lam / 2) ^ (d + 1) * x i := by
  have hl : 0 ≤ lam / 2 := by linarith [h.lam_pos]
  intro d
  induction d with
  | zero =>
    intro i hi
    have hk : i + 1 = k := by omega
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), hk, Finset.Ico_self, Finset.prod_empty,
      mul_one]
    have := h.advProb_mul i
    rw [hk, h.last, add_zero, mul_one] at this
    rw [this]
    ring_nf
    rfl
  | succ d ih =>
    intro i hi
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega)]
    have hrec := ih (i + 1) (by omega)
    have ha := h.advProb_nonneg i
    have hm := h.advProb_mul i
    calc advProb lam x i * ∏ j ∈ Finset.Ico (i + 1) k, advProb lam x j
        ≤ advProb lam x i * ((lam / 2) ^ (d + 1) * x (i + 1)) :=
          mul_le_mul_of_nonneg_left hrec ha
      _ ≤ advProb lam x i * ((lam / 2) ^ (d + 1) * (1 + x (i + 1))) := by
          apply mul_le_mul_of_nonneg_left _ ha
          have := pow_nonneg hl (d + 1)
          nlinarith
      _ = (lam / 2) ^ (d + 1 + 1) * x i := by
          rw [mul_left_comm, hm, pow_succ]
          ring

/-- The escape probability is at most `(λ/2)^k·x(0)`. Here `x` is a nonnegative fixed point of the
charged operator of the reset chain at the unit charge and the shares `(2 − λ, λ)`, `λ ∈ (0, 1]`
(`IsChainNonnegFixedPoint`), and `k ≥ 1`. -/
theorem prod_le_pow_mul (h : IsChainNonnegFixedPoint k lam x) (hk : 0 < k) :
    ∏ i ∈ Finset.range k, advProb lam x i ≤ (lam / 2) ^ k * x 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := h.prod_Ico_le j 0 (by omega)
  rwa [Finset.range_eq_Ico]

/-- **The escape bound**: `∏_{i<k} P(advance|i) ≤ k·(λ/2)^{k/2}`. Here `x` is a nonnegative fixed
point of the charged operator of the reset chain at the unit charge and the shares `(2 − λ, λ)`,
`λ ∈ (0, 1]` (`IsChainNonnegFixedPoint`), and `k ≥ 1`. -/
theorem prod_le (h : IsChainNonnegFixedPoint k lam x) (hk : 0 < k) :
    ∏ i ∈ Finset.range k, advProb lam x i ≤ k * (lam / 2) ^ ((k : ℝ) / 2) := by
  set q := ∏ i ∈ Finset.range k, advProb lam x i
  set y := (lam / 2) ^ ((k : ℝ) / 2)
  have hl : 0 ≤ lam / 2 := by linarith [h.lam_pos]
  have hy : 0 ≤ y := Real.rpow_nonneg hl _
  have hy2 : y ^ 2 = (lam / 2) ^ k := by
    rw [← Real.rpow_natCast y, ← Real.rpow_mul hl]
    norm_num
  have hq : 0 ≤ q := Finset.prod_nonneg fun i _ => h.advProb_nonneg i
  have h1 := h.prod_mul_le
  have h2 := h.prod_le_pow_mul hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsq : q ^ 2 ≤ k * y ^ 2 := by
    rw [hy2]
    have : q * q ≤ q * ((lam / 2) ^ k * x 0) := mul_le_mul_of_nonneg_left h2 hq
    have hp : 0 ≤ (lam / 2) ^ k := pow_nonneg hl k
    nlinarith
  by_contra hc
  have hc' : (k : ℝ) * y < q := lt_of_not_ge hc
  have hky : 0 ≤ (k : ℝ) * y := mul_nonneg (by linarith) hy
  have h3 := mul_self_lt_mul_self hky hc'
  have h4 : (k : ℝ) * y ^ 2 ≤ (k : ℝ) * y * ((k : ℝ) * y) := by
    have := mul_le_mul_of_nonneg_right hk1 (mul_nonneg (by linarith : (0 : ℝ) ≤ k) (sq_nonneg y))
    nlinarith
  nlinarith

theorem tailProd_nonneg (h : IsChainNonnegFixedPoint k lam x) (i : ℕ) :
    0 ≤ ∏ j ∈ Finset.Ico i k, advProb lam x j :=
  Finset.prod_nonneg fun j _ => h.advProb_nonneg j

theorem tailProd_le_one (h : IsChainNonnegFixedPoint k lam x) (i : ℕ) :
    ∏ j ∈ Finset.Ico i k, advProb lam x j ≤ 1 :=
  Finset.prod_le_one (fun j _ => h.advProb_nonneg j) fun _ hj =>
    (h.advProb_lt_one (Finset.mem_Ico.1 hj).2).le

/-- The escape probability is below one. Here `x` is a nonnegative fixed point of the charged
operator of the reset chain at the unit charge and the shares `(2 − λ, λ)`, `λ ∈ (0, 1]`
(`IsChainNonnegFixedPoint`), and `k ≥ 1`. -/
theorem prod_lt_one (h : IsChainNonnegFixedPoint k lam x) (hk : 0 < k) :
    ∏ i ∈ Finset.range k, advProb lam x i < 1 := by
  rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hk]
  exact (mul_le_of_le_one_right (h.advProb_nonneg 0) (h.tailProd_le_one 1)).trans_lt
    (h.advProb_lt_one hk)

/-- **The row inequality of the test vector** `v(i) = 1 − ∏_{i ≤ j < k} P(advance|j)`:
`(1 − q₀)·v(i) ≤ P(advance|i)·v(i+1) + P(reset|i)·v(0)`, with `q₀` the escape probability. Here `x`
is a nonnegative fixed point of the charged operator of the reset chain at the unit charge and the
shares `(2 − λ, λ)`, `λ ∈ (0, 1]` (`IsChainNonnegFixedPoint`), and `i < k`. -/
theorem row_le (h : IsChainNonnegFixedPoint k lam x) {i : ℕ} (hi : i < k) :
    (1 - ∏ j ∈ Finset.Ico 0 k, advProb lam x j) * (1 - ∏ j ∈ Finset.Ico i k, advProb lam x j) ≤
      advProb lam x i * (1 - ∏ j ∈ Finset.Ico (i + 1) k, advProb lam x j) +
        resetProb lam x i * (1 - ∏ j ∈ Finset.Ico 0 k, advProb lam x j) := by
  rw [Finset.prod_eq_prod_Ico_succ_bot hi]
  have hr : resetProb lam x i = 1 - advProb lam x i := by
    linarith [h.advProb_add_resetProb hi]
  rw [hr]
  have h0 := h.tailProd_nonneg 0
  have ha := h.advProb_nonneg i
  have h1 := h.tailProd_le_one (i + 1)
  have := mul_nonneg (mul_nonneg h0 ha) (sub_nonneg.2 h1)
  nlinarith

end IsChainNonnegFixedPoint

/-! ### The pricing of the reset chain -/

/-- A vector on the rules of the chain read on `ℕ`: the value of `f` at the rule of index `i` for
`i < k`, and `0` from `k` on. -/
noncomputable def natExt (f : Fin k → ℝ) (i : ℕ) : ℝ := if h : i < k then f ⟨i, h⟩ else 0

theorem natExt_of_lt (f : Fin k → ℝ) {i : ℕ} (h : i < k) : natExt f i = f ⟨i, h⟩ := dif_pos h

theorem sum_mult_true (f : Fin k → ℝ) (R : Fin k) :
    ∑ S, ((resetChain k).mult R true S : ℝ) * f S = natExt f (R.val + 1) := by
  rw [natExt]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨R.val + 1, h⟩]
    · simp
    · intro S _ hS
      rw [resetChain_mult_true, if_neg fun h' => hS (Fin.ext h'.symm)]
      simp
    · simp
  · refine Finset.sum_eq_zero fun S _ => ?_
    rw [resetChain_mult_true, if_neg (by omega)]
    simp

theorem sum_mult_false (f : Fin k → ℝ) (R : Fin k) :
    ∑ S, ((resetChain k).mult R false S : ℝ) * f S = natExt f 0 := by
  have hk : 0 < k := R.pos
  rw [natExt_of_lt f hk, Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro S _ hS
    rw [resetChain_mult_false, if_neg fun h' => hS (Fin.ext h')]
    simp
  · simp

/-- A sum over the productions of a rule of the reset chain: the advance plus the reset. -/
theorem sum_production (R : Fin k) (f : (resetChain k).Production R → ℝ) :
    ∑ p, f p = f true + f false :=
  Fintype.sum_bool f

/-- The production charges of the reset chain at the unit charge:
`1 + x(R_{i+1})` on the advance of `R_i` (`1` at the last rule) and `1 + x(R_1)` on a reset. -/
theorem prodCharge_unitCharge (x : Fin k → ℝ) (R : Fin k) (p : Bool) :
    (resetChain k).prodCharge (resetChain k).unitCharge x (R := R) p =
      cond p (1 + natExt x (R.val + 1)) (1 + natExt x 0) := by
  cases p
  · exact congrArg (1 + ·) (sum_mult_false x R)
  · exact congrArg (1 + ·) (sum_mult_true x R)

/-- On the reset chain the shrink at `λ` of the input shares `(2, 0)` toward equal shares is
`(2 − λ, λ)`. -/
theorem shrinkToward_apply_resetShares (lam : ℝ) (R : Fin k) (p : Bool) :
    (resetChain k).shrinkToward (resetChain k).equalShares lam
        (fun _ p => cond (show Bool from p) 0 2) R p = cond p lam (2 - lam) := by
  cases p
  · simp [shrinkToward, equalShares, unitCharge]
    ring
  · simp [shrinkToward, equalShares, unitCharge]

/-- **The from-zero solves of the shrink are chain fixed points of the charged operator**: at the
unit charge, the shares `(2, 0)` shrunk toward the equal shares by `λ ∈ (0, 1]`. -/
theorem isChainNonnegFixedPoint_chargedLfp (hk : 0 < k) {lam : ℝ} (hlam0 : 0
    < lam) (hlam1 : lam ≤ 1) :
    IsChainNonnegFixedPoint k lam (natExt ((resetChain k).chargedLfp (resetChain
        k).unitCharge
      ((resetChain k).shrinkToward (resetChain k).equalShares lam
        (fun _ p => cond (show Bool from p) 0 2)))) := by
  set m' := (resetChain k).shrinkToward (resetChain k).equalShares lam
    (fun _ p => cond (show Bool from p) 0 2)
  set Γ := (resetChain k).chargedLfp (resetChain k).unitCharge m'
  have hfp : (resetChain k).IsNonnegFixedPoint (resetChain k).unitCharge m' Γ :=
    ((ShrinkMargins.shrinkToward_equalShares_pricesSafely (resetChain k) ⟨0, hk⟩ _
      resetChain_isClosedShare lam hlam0 hlam1).2.2 false _ (resetChain_isAdmissibleGrammar hk)).1
  have hnn : ∀ i, 0 ≤ natExt Γ i := fun i => by
    unfold natExt
    split_ifs
    exacts [hfp.1 _, le_rfl]
  refine ⟨hlam0, hlam1, hnn, dif_neg (lt_irrefl k), fun i hi => ?_⟩
  have h := hfp.2 ⟨i, hi⟩
  rw [chargedPhiAtShares_apply, resetChain_n, sum_production,
    prodCharge_unitCharge, prodCharge_unitCharge] at h
  have hmt : m' ⟨i, hi⟩ true = lam := shrinkToward_apply_resetShares lam _ true
  have hmf : m' ⟨i, hi⟩ false = 2 - lam := shrinkToward_apply_resetShares lam _ false
  simp only [cond_true, cond_false] at h
  rw [hmt, hmf] at h
  rw [natExt_of_lt Γ hi, ← h]
  have h1 : 0 < 1 + natExt Γ (i + 1) := by linarith [hnn (i + 1)]
  have h0 : 0 < 1 + natExt Γ 0 := by linarith [hnn 0]
  have hS : 0 < lam * (1 + natExt Γ (i + 1))⁻¹ + (2 - lam) * (1 + natExt Γ 0)⁻¹ := by
    have : 0 < 2 - lam := by linarith
    positivity
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  push_cast
  field_simp
  exact div_self (ne_of_gt (by nlinarith))

/-- The shrink `(2 − λ, λ)` (reset, advance) of the input shares `(2, 0)` of the reset chain toward
equal shares, at the weight `λ` of the equal shares. -/
noncomputable def shrinkShares (k : ℕ) (lam : ℝ) : (resetChain k).ProdFun :=
  (resetChain k).shrinkToward (resetChain k).equalShares lam
    (fun _ p => cond (show Bool from p) 0 2)

/-- The from-zero solves of the reset chain at the unit charge and the shrink, read on
`ℕ`. -/
noncomputable def chainChargedLfp (k : ℕ) (lam : ℝ) : ℕ → ℝ :=
  natExt ((resetChain k).chargedLfp (resetChain k).unitCharge (shrinkShares k lam))

/-- **The drawn rows at the shrink**, on either arm: the advance of `R_i` is drawn with probability
`advProb`, the reset with probability `resetProb`, at the chain solved charges. Here the grammar is
the reset chain at the unit charge and the shrink is `(2 − λ, λ)`. -/
theorem drawnChart_apply (hk : 0 < k) (lam : ℝ) (cut : Bool) (R : Fin k) (p : Bool) :
    (resetChain k).drawnChart cut (resetChain k).unitCharge (shrinkShares k lam) R p =
      cond p (advProb lam (chainChargedLfp k lam) R.val) (resetProb lam (chainChargedLfp k
          lam) R.val) := by
  change shrinkShares k lam R p * ((resetChain k).cutIf cut).chargedLfp
      (resetChain k).unitCharge (shrinkShares k lam) R / (((2 : ℕ) : ℝ) *
      ((resetChain k).cutIf cut).prodCharge (resetChain k).unitCharge
        (((resetChain k).cutIf cut).chargedLfp (resetChain k).unitCharge
          (shrinkShares k lam)) (R := R) p) = _
  have hc : ∀ x : Fin k → ℝ, ((resetChain k).cutIf cut).prodCharge
      (resetChain k).unitCharge x (R := R) p = cond p (1 + natExt x (R.val + 1)) (1 + natExt x 0) :=
    fun x => (cutIf_prodCharge hk cut _ x R p).trans (prodCharge_unitCharge x R p)
  have hW : (resetChain k).chargedLfp (resetChain k).unitCharge (shrinkShares k lam) R =
      chainChargedLfp k lam R.val := (natExt_of_lt _ R.isLt).symm
  have hm : shrinkShares k lam R p = cond p lam (2 - lam) := shrinkToward_apply_resetShares lam R p
  rw [cutIf_chargedLfp hk, hc, hm, hW]
  cases p <;> rfl

/-- The mean matrix of the drawn rows at the shrink, applied to a vector `v`, at rule `R_i`:
`P(advance|i)·v(R_{i+1}) + P(reset|i)·v(R_1)`, with `v(R_{k+1}) = 0` past the last rule. Here the
grammar is the reset chain at the unit charge and the shrink is `(2 − λ, λ)`. -/
theorem mulVec_meanMatrix_drawnChart (hk : 0 < k) (lam : ℝ) (cut : Bool) (v : Fin k → ℝ)
    (R : Fin k) :
    ((resetChain k).meanMatrix ((resetChain k).drawnChart cut (resetChain k).unitCharge
      (shrinkShares k lam)) *ᵥ v) R =
      advProb lam (chainChargedLfp k lam) R.val * natExt v (R.val + 1) +
        resetProb lam (chainChargedLfp k lam) R.val * natExt v 0 := by
  set P := (resetChain k).drawnChart cut (resetChain k).unitCharge (shrinkShares k lam) with hP
  have h : ∀ S, (resetChain k).meanMatrix P R S * v S =
      P R true * (((resetChain k).mult R true S : ℝ) * v S) +
        P R false * (((resetChain k).mult R false S : ℝ) * v S) := fun S => by
    rw [meanMatrix_apply, sum_production]
    ring
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun S _ => h S, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_mult_true, sum_mult_false, hP, drawnChart_apply hk, drawnChart_apply hk]
  rfl

/-- **The escape lower bound**: on either arm, the mean matrix of the drawn rows at the shrink has
`ρ ≥ 1 − q`, `q = ∏_{i<k} P(advance|i)` the probability of escaping from `R_1` through the whole
chain without a reset. Here the grammar is the reset chain at the unit charge, the shrink is
`(2 − λ, λ)`, `k ≥ 1` and `0 < λ ≤ 1`. -/
theorem ofReal_one_sub_escape_le_spectralRadius (hk : 0 < k) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (cut : Bool) :
    ENNReal.ofReal (1 - ∏ i ∈ Finset.range k, advProb lam (chainChargedLfp k lam) i) ≤
      spectralRadius ℂ (((resetChain k).meanMatrix ((resetChain k).drawnChart cut
        (resetChain k).unitCharge (shrinkShares k lam))).map Complex.ofReal) := by
  have hW : IsChainNonnegFixedPoint k lam (chainChargedLfp k lam) :=
      isChainNonnegFixedPoint_chargedLfp hk hlam0 hlam1
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set a := advProb lam (chainChargedLfp k lam)
  set q : ℕ → ℝ := fun i => ∏ j ∈ Finset.Ico i k, a j with hq
  have hqi : ∀ i < k, q i ≤ a i := fun i hi => by
    simp only [hq, Finset.prod_eq_prod_Ico_succ_bot hi]
    exact mul_le_of_le_one_right (hW.advProb_nonneg i) (hW.tailProd_le_one (i + 1))
  have hext : ∀ i ≤ k, natExt (fun R : Fin k => 1 - q R.val) i = 1 - q i := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact natExt_of_lt _ hi
    · simp [natExt, hq]
  have hq0 : q 0 < 1 := by
    have := hW.prod_lt_one hk
    rw [Finset.range_eq_Ico] at this
    exact this
  rw [Finset.range_eq_Ico]
  refine Matrix.le_spectralRadius_of_le_mulVec (v := fun R : Fin k => 1 - q R.val)
    (meanMatrix_nonneg _ fun R p => ?_) (fun R => ?_) (by linarith) fun R => ?_
  · rw [drawnChart_apply hk]
    cases p
    exacts [(hW.resetProb_pos R.isLt).le, hW.advProb_nonneg _]
  · linarith [hqi R.val R.isLt, hW.advProb_lt_one R.isLt]
  · rw [mulVec_meanMatrix_drawnChart hk, hext _ R.isLt, hext 0 (Nat.zero_le _)]
    exact hW.row_le R.isLt

/-! ### The witness -/

/-- **The reset chain witness.** On the reset chain at the unit charge, the input shares `(2, 0)`
form a closed share vector, the grammar is admissible from the first rule, the largest out-degree is
`2`, and on either arm the mean matrix of the drawn rows at the shrink `(2 − λ, λ)` of those shares
toward equal shares has `ρ ≥ 1 − k·(λ/2)^{k/2}`; the retirement margin `δ_ret(λ/2)` at `k` rules is
at most `k·(λ/2)^{k/2}`. Here `k ≥ 1` and `0 < λ ≤ 1`. -/
theorem resetChain_witness (k : ℕ) (hk : 0 < k) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (resetChain k).IsAdmissibleGrammar ⟨0, hk⟩ (resetChain k).unitCharge ∧
    (resetChain k).IsClosedShare (fun _ p => cond (show Bool from p) 0 2) ∧
    Finset.univ.sup (resetChain k).n = 2 ∧
    (∀ cut : Bool, ENNReal.ofReal (1 - k * (lam / 2) ^ ((k : ℝ) / 2)) ≤
      spectralRadius ℂ (((resetChain k).meanMatrix
        ((resetChain k).drawnChart cut (resetChain k).unitCharge
          ((resetChain k).shrinkToward (resetChain k).equalShares lam
            (fun _ p => cond (show Bool from p) 0 2)))).map Complex.ofReal)) ∧
    retirementMargin (Fin k) (lam / 2) ≤ k * (lam / 2) ^ ((k : ℝ) / 2) := by
  have hW : IsChainNonnegFixedPoint k lam (chainChargedLfp k lam) :=
      isChainNonnegFixedPoint_chargedLfp hk hlam0 hlam1
  have hl0 : 0 ≤ lam / 2 := by linarith
  have hl1 : lam / 2 ≤ 1 := by linarith
  refine ⟨resetChain_isAdmissibleGrammar hk, resetChain_isClosedShare, resetChain_sup_n hk,
    fun cut => ?_, ?_⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_one_sub_escape_le_spectralRadius hk hlam0 hlam1 cut)
    linarith [hW.prod_le hk]
  · set y := (lam / 2) ^ ((k : ℝ) / 2)
    have hy0 : 0 ≤ y := Real.rpow_nonneg hl0 _
    have hy1 : y ≤ 1 := Real.rpow_le_one hl0 hl1 (by positivity)
    have hy2 : y ^ 2 = (lam / 2) ^ k := by
      rw [← Real.rpow_natCast y, ← Real.rpow_mul hl0]
      norm_num
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc retirementMargin (Fin k) (lam / 2) ≤ (lam / 2) ^ Fintype.card (Fin k) :=
          retirementMargin_le_pow (Fin k) hl0 hl1
      _ = y ^ 2 := by rw [Fintype.card_fin, hy2]
      _ ≤ k * y := by nlinarith

/-- **No charge-free margin is polynomial in `1/|V|`.** Let `δ(λ, n_max, |V|)` be a margin with
`ρ ≤ 1 − δ(λ, n_max, |V|)` for the drawn rows at the shrink toward equal shares of every closed
share vector of every admissible grammar on a rule type in `Type`, at every admissible charge, on
either arm (`n_max` the largest out-degree). Then `δ(λ, 2, k) ≤ k·(λ/2)^{k/2}`, and at no
`λ ∈ (0, 1]` is `δ(λ, 2, k)` bounded below by `c/k^d` with `c > 0`, `d ∈ ℕ`, for all `k ≥ 1`. -/
theorem no_polynomial_margin (δ : ℝ → ℕ → ℕ → ℝ)
    (hδ : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
      (m : G.ProdFun), G.IsClosedShare m → ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
        spectralRadius ℂ ((G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - δ lam (Finset.univ.sup G.n) (Fintype.card V))) :
    (∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ k : ℕ, 0 < k → δ lam 2 k ≤ k * (lam / 2) ^ ((k : ℝ) / 2)) ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ¬ ∃ (c : ℝ) (d : ℕ), 0 < c ∧ ∀ k : ℕ, 0 < k → c / (k : ℝ) ^ d ≤ δ lam 2 k := by
  have hbound : ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ k : ℕ, 0 < k →
      δ lam 2 k ≤ k * (lam / 2) ^ ((k : ℝ) / 2) := by
    intro lam hlam0 hlam1 k hk
    have hW : IsChainNonnegFixedPoint k lam (chainChargedLfp k lam) :=
        isChainNonnegFixedPoint_chargedLfp hk hlam0 hlam1
    have hup := hδ (Fin k) (resetChain k) ⟨0, hk⟩ _ resetChain_isClosedShare lam hlam0 hlam1
      false _ (resetChain_isAdmissibleGrammar hk)
    rw [resetChain_sup_n hk, Fintype.card_fin] at hup
    have hlow := ofReal_one_sub_escape_le_spectralRadius hk hlam0 hlam1 false
    have hq1 := hW.prod_lt_one hk
    rcases (ENNReal.ofReal_le_ofReal_iff'.1 (hlow.trans hup)) with h | h
    · linarith [hW.prod_le hk]
    · linarith
  refine ⟨hbound, fun lam hlam0 hlam1 ⟨c, d, hc, hcd⟩ => ?_⟩
  have hl0 : 0 ≤ lam / 2 := by linarith
  set r := (lam / 2) ^ (1 / 2 : ℝ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hl0 _
  have hr1 : r < 1 := Real.rpow_lt_one hl0 (by linarith) (by norm_num)
  have hpow : ∀ k : ℕ, (lam / 2) ^ ((k : ℝ) / 2) = r ^ k := fun k => by
    rw [← Real.rpow_natCast r, ← Real.rpow_mul hl0]
    ring_nf
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one (d + 1) hr0 hr1).eventually
    (gt_mem_nhds hc)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hlim
  have hk : 0 < N + 1 := Nat.succ_pos N
  have h1 := (hcd (N + 1) hk).trans (hbound lam hlam0 hlam1 (N + 1) hk)
  rw [hpow] at h1
  have hkd : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ d := by positivity
  rw [div_le_iff₀ hkd] at h1
  have h2 := hN (N + 1) (Nat.le_succ N)
  have : c ≤ ((N + 1 : ℕ) : ℝ) ^ (d + 1) * r ^ (N + 1) := by
    rw [pow_succ]
    linarith
  linarith

end ResetChainWitness

end PricedGrammars
