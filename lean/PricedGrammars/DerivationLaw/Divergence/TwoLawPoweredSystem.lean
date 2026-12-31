/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.Calculus.LogExpansion
import PricedGrammars.Classical.Convex.ExpConvexCombination
import PricedGrammars.DerivationLaw.Divergence.VisitWeightedLedger
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The two-law powered system

Two row assignments `P` (proper subcritical, zeros allowed) and `Q` (proper subcritical, strictly
positive) on a skeleton give each order `α` the two-law powered sums `Z^{(α)}(R) = Σ_τ
P(τ)^α·Q(τ)^{1−α}` over the derivations from `R` (the derivations `P` does not reach contribute
nothing), valued in `[0, ∞]`. This file proves the theory of these sums:

* **the system.** At every real order, `Z^{(α)}` solves
  `Z^{(α)}(R) = Σ_p P(p|R)^α·Q(p|R)^{1−α}·Π_S Z^{(α)}(S)^{c_p(S)}`, lies below every other solution,
  and is the supremum of the iteration from zero, which increases;
* **the normalisation.** `Z_1 = 1`, and `0 < Z^{(α)} ≤ 1` for `α ∈ [0, 1]`;
* **log-convexity.** `α ↦ ln Z^{(α)}(s)` is convex on the (convex) set of orders where `Z^{(α)}(s)`
  is finite, by the termwise weighted arithmetic–geometric mean inequality;
* **the slope at one.** Its left derivative at `α = 1` is the Kullback–Leibler divergence
  `KL_s(P ‖ Q)`, by dominated convergence of the difference quotients;
* **the Rényi divergences.** `D_α = ln Z^{(α)}(s)/(α − 1)` is nondecreasing in `α` where
  `Z^{(α)}(s)` is finite, and tends to `KL_s(P ‖ Q)` as `α ↑ 1`;
* **the divergence order.** `α_c ≥ 1`, with `Z^{(α)}(s)` finite for `1 ≤ α < α_c` and infinite
  above.

## Main definitions

* `Skeleton.twoLawTerm` — the contribution `P(τ)^α·Q(τ)^{1−α}` of one derivation, `0` where
  `P(τ) = 0`.
* `Skeleton.twoLawTrunc` — the two-law powered sum over the derivations of height at most
  `n`.
* `Skeleton.twoLawReal` — the real contribution `P(τ)·e^{(α−1)(ln P(τ) − ln Q(τ))}` of one
  derivation, the same number as `twoLawTerm` when `Q` is strictly positive.

## Main results

* `Skeleton.twoLawPoweredStep_twoLawPoweredSum`, `Skeleton.iSup_twoLawPoweredIter`,
  `Skeleton.monotone_twoLawPoweredIter` — the system and the iteration.
* `Skeleton.twoLawPoweredSum_one`, `Skeleton.twoLawPoweredSum_pos`,
  `Skeleton.twoLawPoweredSum_le_one` — the normalisation.
* `Skeleton.convexOn_log_twoLawPoweredSum` — log-convexity.
* `Skeleton.hasDerivWithinAt_log_twoLawPoweredSum` — the left slope at one.
* `Skeleton.monotoneOn_renyiDivergence`, `Skeleton.tendsto_renyiDivergence` — the
  Rényi divergences.
* `Skeleton.one_le_twoLawDivergenceOrder`,
  `Skeleton.twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder`,
  `Skeleton.twoLawPoweredSum_eq_top_of_twoLawDivergenceOrder_lt` — the divergence order.
* `Skeleton.one_le_twoLawPoweredSum` — the floor `Z^{(α)} ≥ 1` for `α ≥ 1`.
* `Skeleton.twoLawPoweredSum_le_of_step_le` — `Z^{(α)}` lies below every supersolution of its
  system; `Skeleton.twoLawPoweredSum_ne_top_of_mult` — finiteness at a rule passes to every
  rule a production of nonzero factor references.
* `Skeleton.twoLawDivergenceOrder_le_of_eq_top` — an order `α ≥ 1` with `Z^{(α)}(s)` infinite
  bounds the divergence order.
* `Skeleton.twoLawPoweredStep_twoLawPoweredSum_of_isDrawnRows`,
  `Skeleton.twoLawPoweredSum_le_of_step_eq_of_isDrawnRows`,
  `Skeleton.iSup_twoLawPoweredIter_of_isDrawnRows` and their forms at proper `P` — the two-law
  powered sum is the least solution of its system and the limit of its iteration.
* `Skeleton.twoLawPoweredSum_one_of_isDrawnRows`,
  `Skeleton.twoLawPoweredSum_pos_of_isDrawnRows`,
  `Skeleton.twoLawPoweredSum_le_one_of_isDrawnRows` and their forms at proper subcritical `P`
  and drawn `Q` — the values on `[0, 1]`.
* `Skeleton.convexOn_log_twoLawPoweredSum_of_isDrawnRows`,
  `Skeleton.hasDerivWithinAt_log_twoLawPoweredSum_of_isDrawnRows`,
  `Skeleton.monotoneOn_renyiDivergence_of_isDrawnRows`,
  `Skeleton.tendsto_renyiDivergence_of_isDrawnRows`,
  `Skeleton.one_le_twoLawDivergenceOrder_of_isDrawnRows`,
  `Skeleton.twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder_of_isDrawnRows`,
  `Skeleton.twoLawPoweredSum_eq_top_of_twoLawDivergenceOrder_lt_of_isDrawnRows` and their forms at
  proper subcritical `P` and drawn `Q` — the log-convex profile, its slope at order one, the Rényi
  divergences and the divergence order.

## Modeling decisions

* **Rows, not priced grammars.** `P` and `Q` are row assignments; `P` may vanish on some
  productions (the pricing of a mask), `Q` is strictly positive (a pricing output or drawn rows).
* **Powers in `[0, ∞]`, analysis in `ℝ`.** The system is stated for the `ℝ≥0∞`-valued sums; the
  convexity and the slope are read through the real sums `Σ_τ P(τ)·e^{(α−1)ℓ(τ)}` with
  `ℓ(τ) = ln P(τ) − ln Q(τ)`, which equal `Z^{(α)}` wherever it is finite.

## Scope

Whether `α_c` is a spectral-radius condition is not addressed. The slope at one is the left slope;
nothing is claimed to the right of `1`, where `Z^{(α)}(s)` may be infinite.

## Tags

Rényi divergence, powered sum, least fixed point, log-convexity, Kullback–Leibler divergence
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

open Filter Set MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The terms of the two-law powered sum -/

/-- **The contribution of one derivation** to the two-law powered sum at order `α`:
`P(τ)^α·Q(τ)^{1−α}` in `[0, ∞]`, and `0` where `P(τ) ≤ 0`. -/
noncomputable def twoLawTerm (P Q : G.ProdFun) (α : ℝ) {R : V} (τ : G.Derivation R) : ℝ≥0∞ :=
  if 0 < τ.prob P then ENNReal.ofReal (τ.prob P) ^ α * ENNReal.ofReal (τ.prob Q) ^ (1 - α)
  else 0

/-- The two-law powered sum is the sum of the contributions of the derivations. -/
lemma twoLawPoweredSum_eq_tsum_twoLawTerm (P Q : G.ProdFun) (α : ℝ) (R : V) :
    G.twoLawPoweredSum P Q α R = ∑' τ : G.Derivation R, twoLawTerm P Q α τ := rfl

/-- **The contribution of a derivation factors over its root.** At nonnegative `P` and strictly
positive `Q`, the contribution of `node p ch` is the production factor of `p` times the product of
the contributions of the subderivations. -/
theorem twoLawTerm_node {P Q : G.ProdFun} (hP : ∀ T (q : G.Production T), 0 ≤ P T q)
    (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    twoLawTerm P Q α (Derivation.node p ch)
      = G.twoLawFactor P Q α R p *
          ∏ c : Σ S : V, Fin (G.mult R p S), twoLawTerm P Q α (ch c.1 c.2) := by
  classical
  have hQc : ∀ c : Σ S : V, Fin (G.mult R p S), 0 < (ch c.1 c.2).prob Q :=
    fun c => RootConditioning.prob_pos hQ _
  unfold twoLawTerm
  rw [Derivation.prob_node, Derivation.prob_node, twoLawFactor_eq]
  by_cases hp : 0 < P R p
  · by_cases hall : ∀ c : Σ S : V, Fin (G.mult R p S), 0 < (ch c.1 c.2).prob P
    · have hprodpos : 0 < ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob P :=
        Finset.prod_pos fun c _ => hall c
      rw [if_pos (mul_pos hp hprodpos), if_pos hp,
        Finset.prod_congr rfl fun c _ => if_pos (hall c),
        ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul (hQ R p).le,
        ENNReal.ofReal_prod_of_nonneg fun c _ => (hall c).le,
        ENNReal.ofReal_prod_of_nonneg fun c _ => (hQc c).le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          (ENNReal.prod_ne_top fun c _ => ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          (ENNReal.prod_ne_top fun c _ => ENNReal.ofReal_ne_top),
        ← ENNReal.prod_rpow_of_ne_top fun c _ => ENNReal.ofReal_ne_top,
        ← ENNReal.prod_rpow_of_ne_top fun c _ => ENNReal.ofReal_ne_top,
        Finset.prod_mul_distrib]
      ring
    · simp only [not_forall, not_lt] at hall
      obtain ⟨c, hc⟩ := hall
      have hc0 : (ch c.1 c.2).prob P = 0 := le_antisymm hc (Derivation.prob_nonneg hP _)
      have hz : P R p * ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob P = 0 := by
        rw [Finset.prod_eq_zero (Finset.mem_univ c) hc0, mul_zero]
      rw [hz, if_neg (lt_irrefl 0), Finset.prod_eq_zero (Finset.mem_univ c)
        (by rw [hc0, if_neg (lt_irrefl 0)]), mul_zero]
  · have hp0 : P R p = 0 := le_antisymm (not_lt.1 hp) (hP R p)
    rw [hp0, zero_mul, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), zero_mul]

/-- **The two-law powered sum solves its system at a rule.** Here `P` is nonnegative and `Q` is
strictly positive. -/
theorem twoLawPoweredSum_recursion {P Q : G.ProdFun} (hP : ∀ T (q : G.Production T), 0 ≤ P T q)
    (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ) {R : V} :
    G.twoLawPoweredSum P Q α R
      = ∑ p : G.Production R, G.twoLawFactor P Q α R p *
          ∏ S, G.twoLawPoweredSum P Q α S ^ G.mult R p S :=
  DerivationLaw.tsum_derivation (fun τ => twoLawTerm P Q α τ)
    (fun _ τ => twoLawTerm P Q α τ) (G.twoLawFactor P Q α R) (twoLawTerm_node hP hQ α)

/-! ### Truncation by height -/

/-- **The two-law powered sum truncated by height**: the same total over the derivations of
height at most `n` only. -/
noncomputable def twoLawTrunc (P Q : G.ProdFun) (α : ℝ) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R,
    if DerivationLaw.height τ ≤ n then twoLawTerm P Q α τ else 0

/-- No derivation from a rule has height zero. -/
theorem twoLawTrunc_zero (P Q : G.ProdFun) (α : ℝ) {R : V} :
    G.twoLawTrunc P Q α 0 R = 0 := by
  have hz : ∀ τ : G.Derivation R,
      (if DerivationLaw.height τ ≤ 0 then twoLawTerm P Q α τ else 0) = (0 : ℝ≥0∞) := by
    intro τ
    cases τ with
    | node p ch => exact if_neg (DerivationLaw.height_node_ne_zero p ch)
  rw [twoLawTrunc, tsum_congr hz, tsum_zero]

/-- **One level of the system for the truncations.** Here `P` is nonnegative and `Q` is strictly
positive. -/
theorem twoLawTrunc_succ {P Q : G.ProdFun} (hP : ∀ T (q : G.Production T), 0 ≤ P T q)
    (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ) {R : V} (n : ℕ) :
    G.twoLawTrunc P Q α (n + 1) R
      = ∑ p : G.Production R, G.twoLawFactor P Q α R p *
          ∏ S, G.twoLawTrunc P Q α n S ^ G.mult R p S := by
  refine DerivationLaw.tsum_derivation _
    (fun _ τ => if DerivationLaw.height τ ≤ n then twoLawTerm P Q α τ else 0)
    (G.twoLawFactor P Q α R) ?_
  intro p ch
  by_cases H : ∀ c : Σ S : V, Fin (G.mult R p S), DerivationLaw.height (ch c.1 c.2) ≤ n
  · rw [if_pos ((DerivationLaw.height_node_le_succ p ch n).mpr H), twoLawTerm_node hP hQ α]
    exact congrArg _ (Finset.prod_congr rfl fun c _ => (if_pos (H c)).symm)
  · obtain ⟨c, hc⟩ := not_forall.mp H
    rw [if_neg fun hle => hc ((DerivationLaw.height_node_le_succ p ch n).mp hle c),
      Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc), mul_zero]

/-- **The sum is the supremum of its truncations.** -/
theorem twoLawPoweredSum_eq_iSup_twoLawTrunc (P Q : G.ProdFun) (α : ℝ) (R : V) :
    G.twoLawPoweredSum P Q α R = ⨆ n : ℕ, G.twoLawTrunc P Q α n R := by
  classical
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · rw [twoLawPoweredSum_eq_tsum_twoLawTerm, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hs : ∑ τ ∈ s, twoLawTerm P Q α τ
        = ∑ τ ∈ s, (if DerivationLaw.height τ ≤ s.sup DerivationLaw.height then
            twoLawTerm P Q α τ else 0) :=
      Finset.sum_congr rfl fun τ hτ => (if_pos (Finset.le_sup hτ)).symm
    rw [hs]
    exact le_trans (ENNReal.sum_le_tsum s)
      (le_iSup (fun m : ℕ => G.twoLawTrunc P Q α m R) (s.sup DerivationLaw.height))
  · rw [twoLawTrunc, twoLawPoweredSum_eq_tsum_twoLawTerm]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    split_ifs
    · exact le_rfl
    · exact bot_le

/-- **On a skeleton the truncations are the iterates from zero.** Here `P` is nonnegative and `Q` is
strictly positive. -/
theorem twoLawTrunc_eq_twoLawPoweredIter {P Q : G.ProdFun}
    (hP : ∀ T (q : G.Production T), 0 ≤ P T q) (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ)
    (n : ℕ) : G.twoLawTrunc P Q α n = G.twoLawPoweredIter P Q α n := by
  induction n with
  | zero =>
      funext R
      rw [twoLawTrunc_zero P Q α, twoLawPoweredIter_zero]
      rfl
  | succ n ih =>
      funext R
      rw [twoLawTrunc_succ hP hQ α n, twoLawPoweredIter_succ,
        G.twoLawPoweredStep_apply P Q α _, ih]

/-- **The two-law powered sum solves its system.** On a skeleton, at nonnegative `P` and strictly
positive `Q`, at every real order `α`, `Z^{(α)}` is a fixed point of the two-law powered operator
(it lies below every supersolution, `twoLawPoweredSum_le_of_step_le`).
-/
theorem twoLawPoweredStep_twoLawPoweredSum {P Q : G.ProdFun}
    (hP : ∀ T (q : G.Production T), 0 ≤ P T q) (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ) :
    G.twoLawPoweredStep P Q α (G.twoLawPoweredSum P Q α) = G.twoLawPoweredSum P Q α := by
  funext R
  rw [G.twoLawPoweredStep_apply P Q α _,
    twoLawPoweredSum_recursion hP hQ α]

/-- **The two-law powered sum is the supremum of the iteration from zero**, on a skeleton, at
nonnegative `P` and strictly positive `Q`. -/
theorem iSup_twoLawPoweredIter {P Q : G.ProdFun}
    (hP : ∀ T (q : G.Production T), 0 ≤ P T q) (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ)
    (R : V) :
    ⨆ t : ℕ, G.twoLawPoweredIter P Q α t R = G.twoLawPoweredSum P Q α R := by
  rw [twoLawPoweredSum_eq_iSup_twoLawTrunc]
  exact iSup_congr fun n => by rw [twoLawTrunc_eq_twoLawPoweredIter hP hQ α n]

/-- **The iteration of the two-law powered operator from zero increases.** -/
theorem monotone_twoLawPoweredIter (P Q : G.ProdFun) (α : ℝ) :
    Monotone (G.twoLawPoweredIter P Q α) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => rw [twoLawPoweredIter_zero]; exact bot_le
  | succ n ih =>
      rw [twoLawPoweredIter_succ, G.twoLawPoweredIter_succ P Q α (n + 1)]
      exact twoLawPoweredStep_mono P Q α ih

/-! ### The real form of the terms -/

/-- **The real contribution of one derivation** at order `α`:
`P(τ)·e^{(α−1)(ln P(τ) − ln Q(τ))}`, and `0` where `P(τ) ≤ 0`. At strictly positive `Q` this is
`P(τ)^α·Q(τ)^{1−α}`, the real value of `twoLawTerm`. -/
noncomputable def twoLawReal (P Q : G.ProdFun) (α : ℝ) {R : V} (τ : G.Derivation R) : ℝ :=
  if 0 < τ.prob P then
    τ.prob P * Real.exp ((α - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q)))
  else 0

/-- The real contributions are nonnegative. -/
lemma twoLawReal_nonneg (P Q : G.ProdFun) (α : ℝ) {R : V} (τ : G.Derivation R) :
    0 ≤ twoLawReal P Q α τ := by
  unfold twoLawReal
  split_ifs with h
  · exact mul_nonneg h.le (Real.exp_pos _).le
  · exact le_rfl

/-- **The contribution is the real contribution**, at strictly positive `Q`. -/
theorem twoLawTerm_eq_ofReal {P Q : G.ProdFun} (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ)
    {R : V} (τ : G.Derivation R) :
    twoLawTerm P Q α τ = ENNReal.ofReal (twoLawReal P Q α τ) := by
  have hq : 0 < τ.prob Q := RootConditioning.prob_pos hQ τ
  unfold twoLawTerm twoLawReal
  split_ifs with h
  · rw [ENNReal.ofReal_rpow_of_pos h, ENNReal.ofReal_rpow_of_pos hq,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h.le _), Real.rpow_def_of_pos h,
      Real.rpow_def_of_pos hq, ← Real.exp_add,
      show Real.log (τ.prob P) * α + Real.log (τ.prob Q) * (1 - α)
        = Real.log (τ.prob P) + (α - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q)) by ring,
      Real.exp_add, Real.exp_log h]
  · rw [ENNReal.ofReal_zero]

/-- **The real value of the two-law powered sum** is the sum of the real contributions (both sides
`0` when the sum diverges). Here `Q` is strictly positive. -/
theorem toReal_twoLawPoweredSum {P Q : G.ProdFun} (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ)
    (R : V) :
    (G.twoLawPoweredSum P Q α R).toReal = ∑' τ : G.Derivation R, twoLawReal P Q α τ := by
  rw [twoLawPoweredSum_eq_tsum_twoLawTerm, tsum_congr (twoLawTerm_eq_ofReal hQ α),
    ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun τ => ENNReal.toReal_ofReal (twoLawReal_nonneg P Q α τ)

/-- **The two-law powered sum is finite exactly when the real contributions are summable.** Here `Q`
is strictly positive. -/
theorem twoLawPoweredSum_ne_top_iff {P Q : G.ProdFun} (hQ : ∀ T (q : G.Production T), 0 < Q T q)
    (α : ℝ) (R : V) :
    G.twoLawPoweredSum P Q α R ≠ ⊤ ↔ Summable fun τ : G.Derivation R => twoLawReal P Q α τ := by
  rw [twoLawPoweredSum_eq_tsum_twoLawTerm, tsum_congr (twoLawTerm_eq_ofReal hQ α)]
  constructor
  · intro h
    exact (ENNReal.summable_toReal h).congr fun τ =>
      ENNReal.toReal_ofReal (twoLawReal_nonneg P Q α τ)
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun τ => twoLawReal_nonneg P Q α τ) h]
    exact ENNReal.ofReal_ne_top

/-! ### The normalisation -/

/-- At order one the contribution of a derivation is its `P`-probability. -/
theorem twoLawTerm_one {P : G.ProdFun} (hP : ∀ T (q : G.Production T), 0 ≤ P T q) (Q : G.ProdFun)
    {R : V} (τ : G.Derivation R) : twoLawTerm P Q 1 τ = ENNReal.ofReal (τ.prob P) := by
  unfold twoLawTerm
  split_ifs with h
  · rw [ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, mul_one]
  · rw [le_antisymm (not_lt.1 h) (Derivation.prob_nonneg hP τ), ENNReal.ofReal_zero]

section Normalisation

variable [DecidableEq V]

/-- **`Z_1 = 1`** at proper subcritical `P`. -/
theorem twoLawPoweredSum_one {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (Q : G.ProdFun) (R : V) : G.twoLawPoweredSum P Q 1 R = 1 := by
  rw [twoLawPoweredSum_eq_tsum_twoLawTerm, tsum_congr (twoLawTerm_one hPp.1 Q),
    tsum_ofReal_prob_eq_one hPp hPs R]

/-- **`Z^{(α)} > 0` at every order**, at proper subcritical `P` and strictly positive `Q`. -/
theorem twoLawPoweredSum_pos {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQ : ∀ T (q : G.Production T), 0 < Q T q) (α : ℝ)
    (R : V) :
    0 < G.twoLawPoweredSum P Q α R := by
  obtain ⟨τ, hτ⟩ := exists_prob_pos hPp hPs R
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
  change 0 < twoLawTerm P Q α τ
  unfold twoLawTerm
  rw [if_pos hτ]
  exact ENNReal.mul_pos
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hτ) ENNReal.ofReal_ne_top).ne'
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hQ τ))
        ENNReal.ofReal_ne_top).ne'

/-- **`Z^{(α)} ≤ 1` for `α ∈ [0, 1]`**, at proper subcritical `P` and proper subcritical strictly
positive `Q`: termwise weighted arithmetic–geometric means. -/
theorem twoLawPoweredSum_le_one {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q)
    (hQ : ∀ T (q : G.Production T), 0 < Q T q) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (R : V) :
    G.twoLawPoweredSum P Q α R ≤ 1 := by
  have h1' : 0 ≤ 1 - α := sub_nonneg.2 h1
  have hterm : ∀ τ : G.Derivation R, twoLawTerm P Q α τ ≤
      ENNReal.ofReal α * ENNReal.ofReal (τ.prob P)
        + ENNReal.ofReal (1 - α) * ENNReal.ofReal (τ.prob Q) := by
    intro τ
    unfold twoLawTerm
    split_ifs with h
    · have hq := RootConditioning.prob_pos hQ τ
      rw [ENNReal.ofReal_rpow_of_pos h, ENNReal.ofReal_rpow_of_pos hq,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h.le _), ← ENNReal.ofReal_mul h0,
        ← ENNReal.ofReal_mul h1', ← ENNReal.ofReal_add (mul_nonneg h0 h.le)
          (mul_nonneg h1' hq.le)]
      exact ENNReal.ofReal_le_ofReal
        (Real.geom_mean_le_arith_mean2_weighted h0 h1' h.le hq.le (add_sub_cancel α 1))
    · exact zero_le
  calc G.twoLawPoweredSum P Q α R
      ≤ ∑' τ : G.Derivation R, (ENNReal.ofReal α * ENNReal.ofReal (τ.prob P)
          + ENNReal.ofReal (1 - α) * ENNReal.ofReal (τ.prob Q)) := ENNReal.tsum_le_tsum hterm
    _ = 1 := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          tsum_ofReal_prob_eq_one hPp hPs, tsum_ofReal_prob_eq_one hQp hQs, mul_one, mul_one,
          ← ENNReal.ofReal_add h0 h1', add_sub_cancel, ENNReal.ofReal_one]

end Normalisation

/-! ### Log-convexity -/

/-- **The termwise bound behind log-convexity**: for weights `a, b ≥ 0` with `a + b = 1` and any
reals `ℓ_A`, `ℓ_B`, the real contribution at the mixed order `aα + bβ` is at most
`e^{aℓ_A + bℓ_B}·(a·e^{−ℓ_A}·r_α + b·e^{−ℓ_B}·r_β)` (weighted arithmetic–geometric means of the
exponentials). Here `r_α`, `r_β` are the real contributions at the orders `α`, `β`. -/
theorem twoLawReal_mix_le {P Q : G.ProdFun} {R : V} (τ : G.Derivation R) {α β a b lA lB : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    twoLawReal P Q (a * α + b * β) τ ≤ Real.exp (a * lA + b * lB) *
      (a * (Real.exp (-lA) * twoLawReal P Q α τ) + b * (Real.exp (-lB) * twoLawReal P Q β τ)) := by
  unfold twoLawReal
  split_ifs with h
  · have key := Real.exp_add_mul_le_add_mul_exp
      (A := (α - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q)) - lA)
      (B := (β - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q)) - lB) ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    have e1 : (a * α + (1 - a) * β - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q))
        = (a * lA + (1 - a) * lB)
          + (a * ((α - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q)) - lA)
            + (1 - a) * ((β - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q)) - lB)) := by
      ring
    rw [e1, Real.exp_add]
    calc τ.prob P * (Real.exp (a * lA + (1 - a) * lB) *
          Real.exp (a * ((α - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q)) - lA)
            + (1 - a) * ((β - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q)) - lB)))
        ≤ τ.prob P * (Real.exp (a * lA + (1 - a) * lB) *
          (a * Real.exp ((α - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q)) - lA)
            + (1 - a) * Real.exp ((β - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q)) - lB))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (Real.exp_pos _).le) h.le
      _ = _ := by
          rw [Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_neg]
          ring
  · simp

section Convexity

variable [DecidableEq V]

/-- The sum of the real contributions is positive wherever it converges. Here `P` is proper and
subcritical. -/
theorem tsum_twoLawReal_pos {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) {α : ℝ} {R : V}
    (hsum : Summable fun τ : G.Derivation R => twoLawReal P Q α τ) :
    0 < ∑' τ : G.Derivation R, twoLawReal P Q α τ := by
  obtain ⟨τ, hτ⟩ := exists_prob_pos hPp hPs R
  refine hsum.tsum_pos (fun τ => twoLawReal_nonneg P Q α τ) τ ?_
  unfold twoLawReal
  rw [if_pos hτ]
  exact mul_pos hτ (Real.exp_pos _)

/-- **Hölder at the mixed order**, in real form: if the real contributions are summable at the
orders `α` and `β`, they are summable at `aα + bβ` (`a, b ≥ 0`, `a + b = 1`), and the logarithm of
the sum there is at most `a` times the logarithm at `α` plus `b` times the logarithm at `β`. Here
`P` is proper and subcritical. -/
theorem twoLaw_mix_bound {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) {R : V} {α β a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hα : Summable fun τ : G.Derivation R => twoLawReal P Q α τ)
    (hβ : Summable fun τ : G.Derivation R => twoLawReal P Q β τ) :
    (Summable fun τ : G.Derivation R => twoLawReal P Q (a * α + b * β) τ) ∧
    Real.log (∑' τ : G.Derivation R, twoLawReal P Q (a * α + b * β) τ)
      ≤ a * Real.log (∑' τ : G.Derivation R, twoLawReal P Q α τ)
        + b * Real.log (∑' τ : G.Derivation R, twoLawReal P Q β τ) := by
  set A := ∑' τ : G.Derivation R, twoLawReal P Q α τ with hAdef
  set B := ∑' τ : G.Derivation R, twoLawReal P Q β τ with hBdef
  have hA : 0 < A := tsum_twoLawReal_pos hPp hPs hα
  have hB : 0 < B := tsum_twoLawReal_pos hPp hPs hβ
  have hg : Summable fun τ : G.Derivation R => Real.exp (a * Real.log A + b * Real.log B) *
      (a * (Real.exp (-Real.log A) * twoLawReal P Q α τ)
        + b * (Real.exp (-Real.log B) * twoLawReal P Q β τ)) :=
    ((hα.mul_left _).mul_left _ |>.add ((hβ.mul_left _).mul_left _)).mul_left _
  have hmix : Summable fun τ : G.Derivation R => twoLawReal P Q (a * α + b * β) τ :=
    hg.of_nonneg_of_le (fun τ => twoLawReal_nonneg P Q _ τ) fun τ => twoLawReal_mix_le τ ha hb hab
  refine ⟨hmix, ?_⟩
  rw [Real.log_le_iff_le_exp (tsum_twoLawReal_pos hPp hPs hmix)]
  calc ∑' τ : G.Derivation R, twoLawReal P Q (a * α + b * β) τ
      ≤ ∑' τ : G.Derivation R, Real.exp (a * Real.log A + b * Real.log B) *
          (a * (Real.exp (-Real.log A) * twoLawReal P Q α τ)
            + b * (Real.exp (-Real.log B) * twoLawReal P Q β τ)) :=
        hmix.tsum_le_tsum (fun τ => twoLawReal_mix_le τ ha hb hab) hg
    _ = Real.exp (a * Real.log A + b * Real.log B) *
          (a * (Real.exp (-Real.log A) * A) + b * (Real.exp (-Real.log B) * B)) := by
        rw [tsum_mul_left, Summable.tsum_add ((hα.mul_left _).mul_left _)
          ((hβ.mul_left _).mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left,
          tsum_mul_left]
    _ = Real.exp (a * Real.log A + b * Real.log B) := by
        rw [Real.exp_neg, Real.exp_neg, Real.exp_log hA, Real.exp_log hB,
          inv_mul_cancel₀ hA.ne', inv_mul_cancel₀ hB.ne', mul_one, mul_one, hab, mul_one]

/-- **The logarithm `α ↦ ln Z^{(α)}(s)` of the two-law powered sum is convex where finite**, at
proper subcritical `P` and strictly positive `Q`: the set of orders with `Z^{(α)}(s) < ∞` is convex
and the real logarithm of `Z^{(α)}(s)` is convex on it. -/
theorem convexOn_log_twoLawPoweredSum {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQ : ∀ T (q : G.Production T), 0 < Q T q) (s : V) :
    ConvexOn ℝ {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤}
      (fun α : ℝ => Real.log (G.twoLawPoweredSum P Q α s).toReal) := by
  refine ⟨fun x hx y hy a b ha hb hab => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · have hx' := (twoLawPoweredSum_ne_top_iff hQ x s).1 hx
    have hy' := (twoLawPoweredSum_ne_top_iff hQ y s).1 hy
    change G.twoLawPoweredSum P Q (a * x + b * y) s ≠ ⊤
    exact (twoLawPoweredSum_ne_top_iff hQ _ s).2 (twoLaw_mix_bound hPp hPs ha hb hab hx' hy').1
  · have hx' := (twoLawPoweredSum_ne_top_iff hQ x s).1 hx
    have hy' := (twoLawPoweredSum_ne_top_iff hQ y s).1 hy
    simp only [smul_eq_mul, toReal_twoLawPoweredSum hQ]
    exact (twoLaw_mix_bound hPp hPs ha hb hab hx' hy').2

end Convexity

/-! ### The slope at order one -/

section Slope

variable [DecidableEq V]

/-- **The left derivative of the real sums at order one is the divergence**: at proper
subcritical `P` and proper subcritical strictly positive `Q`,
`α ↦ Σ_τ P(τ)·e^{(α−1)(ln P(τ) − ln Q(τ))}` has derivative `KL_s(P ‖ Q)` at `1` within `(−∞, 1]`,
by dominated convergence of the difference quotients. -/
theorem hasDerivWithinAt_tsum_twoLawReal {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q)
    (hQ : ∀ T (q : G.Production T), 0 < Q T q) (s : V) :
    HasDerivWithinAt (fun α : ℝ => ∑' τ : G.Derivation s, twoLawReal P Q α τ)
      (VisitKL.treeDivergence G s P Q) (Set.Iic 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right]
  have hsumm : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      Summable fun τ : G.Derivation s => twoLawReal P Q α τ := fun α h0 h1 =>
    (twoLawPoweredSum_ne_top_iff hQ α s).1 (ne_top_of_le_ne_top ENNReal.one_ne_top
      (twoLawPoweredSum_le_one hPp hPs hQp hQs hQ h0 h1 s))
  have hKL := summable_prob_mul_log_ratio hPp hPs hQ s
  have hQsum : Summable fun τ : G.Derivation s => τ.prob Q := by
    have h := ENNReal.summable_toReal (f := fun τ : G.Derivation s => ENNReal.ofReal (τ.prob Q))
      (by rw [tsum_ofReal_prob_eq_one hQp hQs]; exact ENNReal.one_ne_top)
    exact h.congr fun τ => ENNReal.toReal_ofReal (Derivation.prob_nonneg hQp.1 τ)
  have hev : (fun α : ℝ => ∑' τ : G.Derivation s,
        (α - 1)⁻¹ * (twoLawReal P Q α τ - twoLawReal P Q 1 τ))
      =ᶠ[𝓝[<] 1] slope (fun α : ℝ => ∑' τ : G.Derivation s, twoLawReal P Q α τ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with α hα
    rw [slope_def_field, ← (hsumm α hα.1.le hα.2.le).tsum_sub (hsumm 1 zero_le_one le_rfl),
      div_eq_inv_mul, ← tsum_mul_left]
  refine Tendsto.congr' hev ?_
  rw [treeDivergence_eq_tsum_prob]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun τ : G.Derivation s =>
      |τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q))| + τ.prob Q)
    (hKL.abs.add hQsum) (fun τ => ?_) ?_
  · by_cases h : 0 < τ.prob P
    · have hd : HasDerivAt (fun α : ℝ => τ.prob P *
          Real.exp ((α - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q))))
          (τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q))) 1 := by
        have := ((((hasDerivAt_id (1 : ℝ)).sub_const 1).mul_const
          (Real.log (τ.prob P) - Real.log (τ.prob Q))).exp).const_mul (τ.prob P)
        simpa using this
      refine (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)).congr fun α => ?_
      simp only [slope_def_field, twoLawReal, if_pos h]
      ring
    · have h0 : τ.prob P = 0 := le_antisymm (not_lt.1 h) (Derivation.prob_nonneg hPp.1 τ)
      simp only [twoLawReal, sub_self, mul_zero, h0, zero_mul]
      exact tendsto_const_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with α hα τ
    rw [Real.norm_eq_abs]
    by_cases h : 0 < τ.prob P
    · have hq := RootConditioning.prob_pos hQ τ
      simp only [twoLawReal, if_pos h, sub_self, zero_mul, Real.exp_zero, mul_one]
      have key := Real.abs_exp_mul_sub_one_div_le
        (L := Real.log (τ.prob P) - Real.log (τ.prob Q)) (by linarith [hα.2] : α - 1 < 0)
        (by linarith [hα.1] : -1 ≤ α - 1)
      have hQeq : τ.prob P * Real.exp (-(Real.log (τ.prob P) - Real.log (τ.prob Q)))
          = τ.prob Q := by
        rw [neg_sub, Real.exp_sub, Real.exp_log hq, Real.exp_log h]
        field_simp
      calc |(α - 1)⁻¹ * (τ.prob P * Real.exp ((α - 1) *
              (Real.log (τ.prob P) - Real.log (τ.prob Q))) - τ.prob P)|
          = τ.prob P * |(Real.exp ((α - 1) * (Real.log (τ.prob P) - Real.log (τ.prob Q))) - 1)
              / (α - 1)| := by
            rw [show (α - 1)⁻¹ * (τ.prob P * Real.exp ((α - 1) *
                (Real.log (τ.prob P) - Real.log (τ.prob Q))) - τ.prob P)
                = τ.prob P * ((Real.exp ((α - 1) *
                  (Real.log (τ.prob P) - Real.log (τ.prob Q))) - 1) / (α - 1)) by ring,
              abs_mul, abs_of_pos h]
        _ ≤ τ.prob P * (|Real.log (τ.prob P) - Real.log (τ.prob Q)|
              + Real.exp (-(Real.log (τ.prob P) - Real.log (τ.prob Q)))) :=
            mul_le_mul_of_nonneg_left key h.le
        _ = |τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q))| + τ.prob Q := by
            rw [mul_add, abs_mul, abs_of_pos h, hQeq]
    · simp only [twoLawReal, if_neg h, sub_self, mul_zero, abs_zero]
      exact add_nonneg (abs_nonneg _) (Derivation.prob_nonneg hQp.1 τ)

/-- **The left derivative of `α ↦ ln Z^{(α)}(s)` at one is the divergence** `KL_s(P ‖ Q)`. Here `P`
and `Q` are proper and subcritical, and `Q` is strictly positive. -/
theorem hasDerivWithinAt_log_twoLawPoweredSum {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q)
    (hQ : ∀ T (q : G.Production T), 0 < Q T q) (s : V) :
    HasDerivWithinAt (fun α : ℝ => Real.log (G.twoLawPoweredSum P Q α s).toReal)
      (VisitKL.treeDivergence G s P Q) (Set.Iic 1) 1 := by
  have hF := hasDerivWithinAt_tsum_twoLawReal hPp hPs hQp hQs hQ s
  have hF1 : ∑' τ : G.Derivation s, twoLawReal P Q 1 τ = 1 := by
    rw [← toReal_twoLawPoweredSum hQ, twoLawPoweredSum_one hPp hPs, ENNReal.toReal_one]
  have hlog := hF.log (by rw [hF1]; exact one_ne_zero)
  rw [hF1, div_one] at hlog
  convert hlog using 2 with α
  rw [toReal_twoLawPoweredSum hQ]

end Slope

/-! ### The Rényi divergences and the divergence order -/

section Renyi

variable [DecidableEq V]

/-- **The Rényi divergence is nondecreasing in the order** where the two-law powered sum is finite,
the order one left out: the chord slopes from order one of the convex function `α ↦ ln Z^{(α)}(s)`.
Here `P` is proper and subcritical, and `Q` is strictly positive. -/
theorem monotoneOn_renyiDivergence {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQ : ∀ T (q : G.Production T), 0 < Q T q) (s : V) :
    MonotoneOn (fun α : ℝ => G.renyiDivergence P Q α s)
      {α : ℝ | α ≠ 1 ∧ G.twoLawPoweredSum P Q α s ≠ ⊤} := by
  intro x hx y hy hxy
  have h1 : (1 : ℝ) ∈ {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} := by
    change G.twoLawPoweredSum P Q 1 s ≠ ⊤
    rw [twoLawPoweredSum_one hPp hPs]
    exact ENNReal.one_ne_top
  have hsec := (convexOn_log_twoLawPoweredSum hPp hPs hQ s).secant_mono h1 hx.2 hy.2 hx.1 hy.1 hxy
  simp only [twoLawPoweredSum_one hPp hPs, ENNReal.toReal_one, Real.log_one, sub_zero] at hsec
  simp only
  rw [renyiDivergence_eq_coe hx.2 (twoLawPoweredSum_pos hPp hPs hQ x s),
    renyiDivergence_eq_coe hy.2 (twoLawPoweredSum_pos hPp hPs hQ y s)]
  exact EReal.coe_le_coe_iff.2 hsec

/-- **The Rényi divergence tends to the Kullback–Leibler divergence as the order increases to one.**
Here `P` and `Q` are proper and subcritical, and `Q` is strictly positive. -/
theorem tendsto_renyiDivergence {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q)
    (hQ : ∀ T (q : G.Production T), 0 < Q T q) (s : V) :
    Tendsto (fun α : ℝ => G.renyiDivergence P Q α s) (𝓝[<] 1)
      (𝓝 ((VisitKL.treeDivergence G s P Q : ℝ) : EReal)) := by
  have hd := hasDerivWithinAt_log_twoLawPoweredSum hPp hPs hQp hQs hQ s
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right] at hd
  refine ((continuous_coe_real_ereal.tendsto _).comp hd).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with α hα
  have hfin : G.twoLawPoweredSum P Q α s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (twoLawPoweredSum_le_one hPp hPs hQp hQs hQ hα.1.le hα.2.le s)
  simp only [Function.comp_apply, slope_def_field, twoLawPoweredSum_one hPp hPs,
    ENNReal.toReal_one, Real.log_one, sub_zero]
  rw [renyiDivergence_eq_coe hfin (twoLawPoweredSum_pos hPp hPs hQ α s)]

/-- **The divergence order is at least one**, at proper subcritical `P`. -/
theorem one_le_twoLawDivergenceOrder {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (Q : G.ProdFun) (s : V) : 1 ≤ G.twoLawDivergenceOrder P Q s := by
  have h1 : G.twoLawPoweredSum P Q 1 s ≠ ⊤ := by
    rw [twoLawPoweredSum_one hPp hPs]
    exact ENNReal.one_ne_top
  have := le_twoLawDivergenceOrder (le_refl (1 : ℝ)) h1
  rwa [EReal.coe_one] at this

/-- **Below the divergence order the two-law powered sum is finite.** At proper subcritical `P` and
strictly positive `Q`, `Z^{(α)}(s)` is finite for `1 ≤ α < α_c`. -/
theorem twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQ : ∀ T (q : G.Production T), 0 < Q T q)
    (s : V) (α : ℝ) (hα : 1 ≤ α) (hlt : (α : EReal) < G.twoLawDivergenceOrder P Q s) :
    G.twoLawPoweredSum P Q α s ≠ ⊤ := by
  have h1 : G.twoLawPoweredSum P Q 1 s ≠ ⊤ := by
    rw [twoLawPoweredSum_one hPp hPs]
    exact ENNReal.one_ne_top
  rw [twoLawDivergenceOrder_eq, lt_sSup_iff] at hlt
  obtain ⟨b, ⟨β, ⟨_, hβ⟩, rfl⟩, hαβ⟩ := hlt
  have hconv := (convexOn_log_twoLawPoweredSum hPp hPs hQ s).1
  exact (convex_iff_ordConnected.1 hconv).out h1 hβ
    ⟨hα, (EReal.coe_lt_coe_iff.1 hαβ).le⟩

/-- **Past the divergence order the two-law powered sum diverges.** At proper subcritical `P`,
`Z^{(α)}(s) = ∞` for `α > α_c`. -/
theorem twoLawPoweredSum_eq_top_of_twoLawDivergenceOrder_lt {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (Q : G.ProdFun) (s : V) (α : ℝ)
    (hlt : G.twoLawDivergenceOrder P Q s < (α : EReal)) : G.twoLawPoweredSum P Q α s = ⊤ := by
  have hone := one_le_twoLawDivergenceOrder hPp hPs Q s
  by_contra h
  rcases le_or_gt 1 α with h1α | hα1
  · exact absurd (le_twoLawDivergenceOrder h1α h) (not_le.2 hlt)
  · have : (α : EReal) < 1 := by exact_mod_cast hα1
    exact absurd (hlt.trans this) (not_lt.2 hone)


open Matrix in
/-- **A finite two-law powered sum is finite at every child of a production of nonzero factor.** At
nonnegative `P` (proper subcritical) and strictly positive `Q`, on a skeleton. -/
theorem twoLawPoweredSum_ne_top_of_mult {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : ∀ (T : V) (q : G.Production T), (0 : ℝ) < Q T q) {α : ℝ} {R : V}
    (hR : G.twoLawPoweredSum P Q α R ≠ ⊤) {p : G.Production R}
    (hp : G.twoLawFactor P Q α R p ≠ (0 : ENNReal)) {S : V} (hS : G.mult R p S ≠ (0 : ℕ)) :
    G.twoLawPoweredSum P Q α S ≠ ⊤ := by
  intro hStop
  refine hR (top_le_iff.1 ?_)
  rw [twoLawPoweredSum_recursion hPp.1 hQ α]
  have hprod : ∏ S' : V, G.twoLawPoweredSum P Q α S' ^ G.mult R p S' = ⊤ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S), hStop, ENNReal.top_pow hS]
    refine ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun S' _ => ?_)
    exact pow_ne_zero _ (twoLawPoweredSum_pos hPp hPs hQ α S').ne'
  calc (⊤ : ℝ≥0∞) = G.twoLawFactor P Q α R p *
        ∏ S' : V, G.twoLawPoweredSum P Q α S' ^ G.mult R p S' := by
        rw [hprod, ENNReal.mul_top hp]
    _ ≤ ∑ q : G.Production R, G.twoLawFactor P Q α R q *
        ∏ S' : V, G.twoLawPoweredSum P Q α S' ^ G.mult R q S' :=
        Finset.single_le_sum (f := fun q : G.Production R => G.twoLawFactor P Q α R q *
          ∏ S' : V, G.twoLawPoweredSum P Q α S' ^ G.mult R q S')
          (fun q _ => bot_le) (Finset.mem_univ p)

open Matrix in
/-- **`Z^{(α)} ≥ 1` wherever finite, for `α ≥ 1`**, at proper subcritical `P` and proper subcritical
strictly positive `Q`. The convex function `α ↦ ln Z^{(α)}(R)` is `0` at `α = 1` and at most `0` at
`α = 0`, so its chord forces it to be nonnegative beyond `1`. -/
theorem one_le_twoLawPoweredSum {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q)
    (hQ : ∀ (T : V) (q : G.Production T), (0 : ℝ) < Q T q) {α : ℝ} (hα : (1 : ℝ) ≤ α) {R : V}
    (hfin : G.twoLawPoweredSum P Q α R ≠ ⊤) : (1 : ENNReal) ≤ G.twoLawPoweredSum P Q α R := by
  rcases eq_or_lt_of_le hα with rfl | hα1
  · rw [twoLawPoweredSum_one hPp hPs]
  have hconv := convexOn_log_twoLawPoweredSum hPp hPs hQ R
  have h0le : G.twoLawPoweredSum P Q 0 R ≤ 1 :=
    twoLawPoweredSum_le_one hPp hPs hQp hQs hQ le_rfl zero_le_one R
  have h0 : G.twoLawPoweredSum P Q 0 R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h0le
  have hα0 : 0 < α := lt_trans zero_lt_one hα1
  have ht : 0 < 1 / α := one_div_pos.2 hα0
  have ht' : 0 ≤ 1 - 1 / α := by
    rw [sub_nonneg, div_le_one hα0]
    exact hα
  have hmix := hconv.2 hfin h0 ht.le ht' (by ring)
  have hpt : (1 / α) • α + (1 - 1 / α) • (0 : ℝ) = 1 := by
    rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, one_div, inv_mul_cancel₀ hα0.ne']
  simp only at hmix
  rw [hpt, twoLawPoweredSum_one hPp hPs, ENNReal.toReal_one, Real.log_one] at hmix
  have hpos0 : 0 < (G.twoLawPoweredSum P Q 0 R).toReal :=
    ENNReal.toReal_pos (twoLawPoweredSum_pos hPp hPs hQ 0 R).ne' h0
  have hlog0 : Real.log (G.twoLawPoweredSum P Q 0 R).toReal ≤ 0 := by
    refine Real.log_nonpos hpos0.le ?_
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top h0le
  have hposα : 0 < (G.twoLawPoweredSum P Q α R).toReal :=
    ENNReal.toReal_pos (twoLawPoweredSum_pos hPp hPs hQ α R).ne' hfin
  have hlogα : 0 ≤ Real.log (G.twoLawPoweredSum P Q α R).toReal := by
    rw [smul_eq_mul, smul_eq_mul] at hmix
    have h2 : 0 ≤ (1 - 1 / α) * -Real.log (G.twoLawPoweredSum P Q 0 R).toReal :=
      mul_nonneg ht' (by linarith)
    have h3 : 0 ≤ 1 / α * Real.log (G.twoLawPoweredSum P Q α R).toReal := by nlinarith
    exact nonneg_of_mul_nonneg_right (by linarith) ht
  rw [Real.log_nonneg_iff hposα] at hlogα
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hlogα

open Matrix in
/-- **The two-law powered sum lies below every supersolution** of its system: `F(Y) ≤ Y` forces
`Z^{(α)} ≤ Y`, on a skeleton, at nonnegative `P` and strictly positive `Q`. -/
theorem twoLawPoweredSum_le_of_step_le {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : ∀ (T : V) (q : G.Production T), (0 : ℝ) ≤ P T q)
    (hQ : ∀ (T : V) (q : G.Production T), (0 : ℝ) < Q T q) (α : ℝ) {Y : V → ENNReal}
    (hY : G.twoLawPoweredStep P Q α Y ≤ Y) : G.twoLawPoweredSum P Q α ≤ Y := by
  have hsup := iSup_twoLawPoweredIter hP hQ α
  have hle : ∀ t : ℕ, G.twoLawPoweredIter P Q α t ≤ Y := by
    intro t
    induction t with
    | zero => rw [twoLawPoweredIter_zero]; exact bot_le
    | succ t ih =>
        rw [twoLawPoweredIter_succ]
        exact (twoLawPoweredStep_mono P Q α ih).trans hY
  intro R
  rw [← hsup R]
  exact iSup_le fun t => hle t R

open Matrix in
/-- An infinite two-law powered sum at an order `α ≥ 1` puts the divergence order at or below `α`.
Here `P` is proper and subcritical and `Q` is strictly positive. -/
theorem twoLawDivergenceOrder_le_of_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQ : ∀ (T : V) (q : G.Production T), (0 : ℝ) < Q T q) {s : V} {α :
        ℝ}
    (hα : (1 : ℝ) ≤ α) (htop : G.twoLawPoweredSum P Q α s = ⊤) : G.twoLawDivergenceOrder P Q s ≤ (↑α
    : EReal) := by
  by_contra hlt
  exact twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder hPp hPs hQ s α hα (not_le.1 hlt) htop

open Topology Matrix in
theorem twoLawPoweredStep_twoLawPoweredSum_of_isProperLaw {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (α : ℝ) :
    G.twoLawPoweredStep P Q α (G.twoLawPoweredSum P Q α) = G.twoLawPoweredSum P Q α :=
  twoLawPoweredStep_twoLawPoweredSum hPp.1 (Skeleton.isPositiveLaw_of_isDrawnRows hQ) α

open Topology Matrix in
/-- **The two-law powered sum solves its system**: at drawn rows `P`, `Q`, at every real order `α`,
`Z^{(α)}` is a fixed point of the two-law powered operator. -/
theorem twoLawPoweredStep_twoLawPoweredSum_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (α : ℝ) : G.twoLawPoweredStep P Q
    α (G.twoLawPoweredSum P Q α) = G.twoLawPoweredSum P Q α :=
  twoLawPoweredStep_twoLawPoweredSum_of_isProperLaw (Skeleton.isProperLaw_of_isDrawnRows hP) hQ α

open Topology Matrix in
theorem twoLawPoweredSum_le_of_step_eq_of_isProperLaw {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (α : ℝ)
    {Y : V → ENNReal} (hY : G.twoLawPoweredStep P Q α Y = Y) : G.twoLawPoweredSum P Q α ≤ Y :=
  twoLawPoweredSum_le_of_step_le hPp.1 (Skeleton.isPositiveLaw_of_isDrawnRows hQ) α hY.le

open Topology Matrix in
/-- **The two-law powered sum lies below every solution of its system**: at drawn rows `P`, `Q`, at
every real order `α`, `Z^{(α)} ≤ Y` for every fixed point `Y` of the two-law powered operator. -/
theorem twoLawPoweredSum_le_of_step_eq_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (α : ℝ) {Y : V → ENNReal}
    (hY : G.twoLawPoweredStep P Q α Y = Y) : G.twoLawPoweredSum P Q α ≤ Y :=
  twoLawPoweredSum_le_of_step_eq_of_isProperLaw (Skeleton.isProperLaw_of_isDrawnRows hP) hQ α hY

open Topology Matrix in
theorem iSup_twoLawPoweredIter_of_isProperLaw {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (α : ℝ)
    (R : V) : ⨆ t, G.twoLawPoweredIter P Q α t R = G.twoLawPoweredSum P Q α R :=
  iSup_twoLawPoweredIter hPp.1 (Skeleton.isPositiveLaw_of_isDrawnRows hQ) α R

open Topology Matrix in
/-- **The iteration from zero reaches the two-law powered sum**: at drawn rows `P`, `Q`, at every
real order `α`, `Z^{(α)}(R)` is the supremum of the iterates at `R`. -/
theorem iSup_twoLawPoweredIter_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (α : ℝ) (R : V) : ⨆ t,
    G.twoLawPoweredIter P Q α t R = G.twoLawPoweredSum P Q α R :=
  iSup_twoLawPoweredIter_of_isProperLaw (Skeleton.isProperLaw_of_isDrawnRows hP) hQ α R

open Topology Matrix in
/-- **The two-law powered sum at order one is one**: `Z_1 = 1` at drawn rows `P` and any rows `Q`.
-/
theorem twoLawPoweredSum_one_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P) (Q : G.ProdFun) (R : V) :
    G.twoLawPoweredSum P Q (1 : ℝ) R = (1 : ENNReal) :=
  twoLawPoweredSum_one (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP)
    Q R

open Topology Matrix in
/-- At proper subcritical `P` and drawn `Q` the two-law powered sum is positive at every order. -/
theorem twoLawPoweredSum_pos_of_isDrawnRows_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (α : ℝ) (R : V) : (0 : ENNReal) <
    G.twoLawPoweredSum P Q α R :=
  twoLawPoweredSum_pos hPp hPs (Skeleton.isPositiveLaw_of_isDrawnRows hQ) α R

open Topology Matrix in
/-- **The two-law powered sum `Z^{(α)}` is positive at every real order**, at drawn rows `P`, `Q`.
-/
theorem twoLawPoweredSum_pos_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (α : ℝ) (R : V) : (0 : ENNReal) <
    G.twoLawPoweredSum P Q α R :=
  twoLawPoweredSum_pos_of_isDrawnRows_right (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) hQ α R

open Topology Matrix in
/-- At proper subcritical `P`, drawn `Q` and an order in `[0, 1]` the two-law powered sum is at
most one. -/
theorem twoLawPoweredSum_le_one_of_isDrawnRows_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) (1 : ℝ)) (R : V) : G.twoLawPoweredSum P Q α R ≤ (1 : ENNReal) :=
  twoLawPoweredSum_le_one hPp hPs (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) hα.1
    hα.2 R

open Topology Matrix in
/-- **The two-law powered sum `Z^{(α)}` is at most one for `α ∈ [0, 1]`**, at drawn rows `P`, `Q`.
-/
theorem twoLawPoweredSum_le_one_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) (1 : ℝ)) (R : V) : G.twoLawPoweredSum P Q α R ≤ (1 : ENNReal) :=
  twoLawPoweredSum_le_one_of_isDrawnRows_right (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) hQ hα R

open Topology Matrix in
/-- At proper subcritical `P` and drawn `Q` the two-law powered sum at order zero is at most
one. -/
theorem twoLawPoweredSum_zero_le_one_of_isDrawnRows_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) : G.twoLawPoweredSum P Q
    (0 : ℝ) s ≤ (1 : ENNReal) :=
  twoLawPoweredSum_le_one_of_isDrawnRows_right hPp hPs hQ ⟨le_rfl, zero_le_one⟩ s

open Topology Matrix in
/-- **The log-profile is convex where finite**: at drawn rows `P`, `Q`, with `Z^{(α)}` the two-law
powered sum, `α ↦ ln Z^{(α)}(s)` is convex on the set of real orders where `Z^{(α)}(s)` is finite.
-/
theorem convexOn_log_twoLawPoweredSum_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) : ConvexOn ℝ {α |
    G.twoLawPoweredSum P Q α s ≠ ⊤} fun α ↦ Real.log (G.twoLawPoweredSum P Q α s).toReal :=
  convexOn_log_twoLawPoweredSum (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

open Topology Matrix in
/-- At proper subcritical `P` and drawn `Q` the log-profile is convex on the real orders
where the two-law powered sum is finite. -/
theorem convexOn_log_twoLawPoweredSum_of_isDrawnRows_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) : ConvexOn ℝ {α |
    G.twoLawPoweredSum P Q α s ≠ ⊤} fun α ↦ Real.log (G.twoLawPoweredSum P Q α s).toReal :=
  convexOn_log_twoLawPoweredSum hPp hPs (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

open Topology Matrix in
/-- **The left slope of the log-profile at order one is the divergence**: at drawn rows `P`, `Q`,
with `Z^{(α)}` the two-law powered sum, `α ↦ ln Z^{(α)}(s)` has derivative `KL_s(P ‖ Q)` at `1`
within `(−∞, 1]`. -/
theorem hasDerivWithinAt_log_twoLawPoweredSum_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) : HasDerivWithinAt (fun α
    ↦ Real.log (G.twoLawPoweredSum P Q α s).toReal) (PricedGrammars.VisitKL.treeDivergence
    G s P Q) (Set.Iic (1 : ℝ)) (1 : ℝ) :=
  hasDerivWithinAt_log_twoLawPoweredSum (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

open Topology Matrix in
/-- At proper subcritical `P` and drawn `Q` the slope of the log-profile at order one from the
orders below it is the divergence. -/
theorem hasDerivWithinAt_log_twoLawPoweredSum_of_isDrawnRows_right {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {P Q : G.ProdFun} (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) : HasDerivWithinAt (fun α
    ↦ Real.log (G.twoLawPoweredSum P Q α s).toReal) (PricedGrammars.VisitKL.treeDivergence
    G s P Q) (Set.Iic (1 : ℝ)) (1 : ℝ) :=
  hasDerivWithinAt_log_twoLawPoweredSum hPp hPs (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

open Topology Matrix in
/-- **The Rényi divergence is nondecreasing in the order** on the real orders `α ≠ 1` where the
two-law powered sum `Z^{(α)}(s)` is finite, at drawn rows `P`, `Q`. -/
theorem monotoneOn_renyiDivergence_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) : MonotoneOn (fun α
        ↦ G.renyiDivergence
    P Q α s) {α | α ≠ (1 : ℝ) ∧ G.twoLawPoweredSum P Q α s ≠ ⊤} :=
  monotoneOn_renyiDivergence (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

open Topology Matrix in
/-- At proper subcritical `P` and drawn `Q` the Rényi divergence increases in the order on the
real orders other than one where the two-law powered sum is finite. -/
theorem monotoneOn_renyiDivergence_of_isDrawnRows_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) : MonotoneOn (fun α
        ↦ G.renyiDivergence
    P Q α s) {α | α ≠ (1 : ℝ) ∧ G.twoLawPoweredSum P Q α s ≠ ⊤} :=
  monotoneOn_renyiDivergence hPp hPs (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

open Topology Matrix in
/-- **The Rényi divergence tends to the Kullback–Leibler divergence**: at drawn rows `P`, `Q`,
`D_α(P ‖ Q)` from `s` tends to `KL_s(P ‖ Q)` as `α ↑ 1`. -/
theorem tendsto_renyiDivergence_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) : Filter.Tendsto (fun α
        ↦ G.renyiDivergence
    P Q α s) (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds
    (↑(PricedGrammars.VisitKL.treeDivergence G s P Q) : EReal)) :=
  tendsto_renyiDivergence (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

open Topology Matrix in
theorem tendsto_renyiDivergence_of_isDrawnRows_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) : Filter.Tendsto (fun α
        ↦ G.renyiDivergence
    P Q α s) (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds
    (↑(PricedGrammars.VisitKL.treeDivergence G s P Q) : EReal)) :=
  tendsto_renyiDivergence hPp hPs (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

open Topology Matrix in
/-- **The divergence order is at least one**, at drawn rows `P` and any rows `Q`. -/
theorem one_le_twoLawDivergenceOrder_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P) (Q : G.ProdFun) (s : V) : (1 :
    EReal) ≤ G.twoLawDivergenceOrder P Q s :=
  one_le_twoLawDivergenceOrder (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) Q s

open Topology Matrix in
/-- **Below the divergence order the two-law powered sum is finite**: at drawn rows `P`, `Q`,
`Z^{(α)}(s)` is finite for `1 ≤ α < α_c`, `α_c` the divergence order from `s`. -/
theorem twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {P Q : G.ProdFun} (hP : PricedGrammars.Skeleton.IsDrawnRows G P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) (α : ℝ) (hα : (1 : ℝ) ≤ α)
    (hlt : (↑α : EReal) < G.twoLawDivergenceOrder P Q s) : G.twoLawPoweredSum P Q α s ≠ ⊤ :=
  twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s α hα
    hlt

open Topology Matrix in
theorem twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder_of_isDrawnRows_right {V : Type*}
    [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {P Q : G.ProdFun} (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P)
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) (s : V) (α : ℝ) (hα : (1 : ℝ) ≤ α)
    (hlt : (↑α : EReal) < G.twoLawDivergenceOrder P Q s) : G.twoLawPoweredSum P Q α s ≠ ⊤ :=
  twoLawPoweredSum_ne_top_of_lt_twoLawDivergenceOrder hPp hPs
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s α hα hlt

open Topology Matrix in
/-- **Past the divergence order the two-law powered sum diverges**: at drawn rows `P` and any rows
`Q`, `Z^{(α)}(s) = ∞` for `α > α_c`, `α_c` the divergence order from `s`. -/
theorem twoLawPoweredSum_eq_top_of_twoLawDivergenceOrder_lt_of_isDrawnRows {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {P : G.ProdFun} (hP : PricedGrammars.Skeleton.IsDrawnRows G P) (Q : G.ProdFun)
    (s : V) (α : ℝ) (hlt : G.twoLawDivergenceOrder P Q s < (↑α : EReal)) : G.twoLawPoweredSum P Q α
    s = ⊤ :=
  twoLawPoweredSum_eq_top_of_twoLawDivergenceOrder_lt (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) Q s α hlt

end Renyi

end Skeleton

end PricedGrammars
