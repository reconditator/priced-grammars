/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.TiltedStratumCounting
public import PricedGrammars.Diversity.RowPowerMeans
public import PricedGrammars.Pricing.ComponentSystems
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import PricedGrammars.Classical.Convex.GradedPressure
import PricedGrammars.Classical.InformationTheory.GibbsFintype

/-!
# The Rényi ladder of a priced row, read through power means

A priced row prices each production `p` of a rule `R` at `Q(p) = m_p·Γ̄(R)/(n_R·Γ̄(p))`, with `m_p`
the share of `p`, `n_R` the number of productions of `R` and the solved charge
`Γ̄(R) = n_R / Σ_p m_p/Γ̄(p)` the share-weighted harmonic mean of the solved charges through the
productions. Its Rényi entropies `H_α(R)` are then read off the share-weighted power means
`pm^m_{−α}(R) = (n_R⁻¹·Σ_p m_p^α·Γ̄(p)^{−α})^{−1/α}` of the solved charges through the productions:
the mean of order `−1` is the solved charge itself, and every rung of the ladder away from orders
`0` and `1` is `ln n_R` corrected by the logarithm of a ratio of two power means. The ladder
descends in the order, is floored by the min-entropy, and at every positive order is capped by
`ln n_R`, which it reaches there exactly when the solved-charge-to-share ratio `Γ̄(p)/m_p` is
constant on the rule.

## Main definitions

* `RenyiRowLadder.IsPricedRow` — the row identities of a priced row at a rule: positive shares and
  solved charges through the productions, the solved charge as their harmonic mean, and the row as
  the pricing output.

## Main results

* `RenyiRowLadder.rowRenyiEntropy_antitone` — for every strictly positive row summing to one,
  `α ↦ H_α(R)` is nonincreasing on the whole real line (the secant slopes of the convex
  `α ↦ ln Σ_p Q(p)^α` from order one, and Gibbs' inequality at order one).
* `RenyiRowLadder.rowMinEntropy_le_rowRenyiEntropy` — for such a row, the min-entropy is at most
  every rung.
* `RenyiRowLadder.rowRenyiEntropy_le_log_n`, `RenyiRowLadder.rowMinEntropy_le_log_n` — for such a
  row, every rung of positive order, and the min-entropy, is at most `ln n_R`, with equality exactly
  at a uniform row (strict Jensen for `x ↦ x^α` and for `x ↦ −x ln x`).
* `RenyiRowLadder.IsPricedRow.sharePowerMean_one` — the power mean of order `−1` of a priced row is
  its solved charge.
* `RenyiRowLadder.IsPricedRow.rowRenyiEntropy_eq` — the rungs of a priced row away from orders `0`
  and `1` as power-mean ratios; `rowRenyiEntropy_one_eq` and `rowMinEntropy_eq_log` — the Shannon
  and min-entropy rungs in solved-charge form.
* `RenyiRowLadder.IsPricedRow.ladder` — the whole ladder of a priced row assembled, at orders
  `α ≥ 0`, with equality at `ln n_R` at a positive order exactly when `Γ̄(p)/m_p` is constant on the
  rule.
* `RenyiRowLadder.isPricedRow_of_drawn` — the output of a priced grammar with its shares, solved
  charge and solved charges through the productions, and the drawn rows of a cut pricing with its
  cut triple, are priced rows at every rule of a skeleton.
* `Skeleton.PricedGrammar.sum_output_rpow_eq` — the power sums of a priced row.

## Modeling decisions

* **Pricing coordinates.** The priced rows are the rows produced by the pricing (the pricing output,
  or the drawn rows of a cut pricing read at the cut triple); the descent, the floor and the cap of
  the ladder hold for every strictly positive row summing to one. No row is edited, tilted or mixed;
  the power means are of the solved charges through the productions, the pricing's own objects.
* **One row at a time.** The priced-row identities are stated per rule, so the same conclusions
  serve a priced grammar and the cut triple of a cut pricing, whose solved charges through the
  productions are read on the cut skeleton.
* **Orders.** The ladder statements on the Rényi entropy hold at every real order where they are
  stated for real orders (monotonicity, the min-entropy floor); the power-mean identity is stated
  away from orders `0` and `1`, where both sides are the formula.

## Scope

1. Strictly positive rows summing to one. Rows with zeros are not treated (every priced row is
   strictly positive, `RenyiRowLadder.IsPricedRow.row_pos`).
2. No limit of `H_α` as `α → ∞` is proved; the min-entropy is related to the ladder by the floor
   inequality only.
3. Only the row level. The compounding of the ladder over a derivation is not treated here.

## Tags

Rényi entropy, power mean, min-entropy, Shannon entropy, Jensen inequality, priced row
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace RenyiRowLadder

open Real Skeleton

section Row

variable {V : Type*} [Fintype V] (G : Skeleton V) {Q : G.ProdFun} {R : V}

/-- **Gibbs' inequality at order `α`**: for a strictly positive row summing to one,
`(α − 1)·Σ_p Q(p)·ln Q(p) ≤ ln Σ_p Q(p)^α` (Jensen for the logarithm, weighted by the row). -/
theorem sub_one_mul_sum_mul_log_le (hq : ∀ p, 0 < Q R p) (hs : ∑ p, Q R p = 1) (α : ℝ) :
    (α - 1) * ∑ p, Q R p * Real.log (Q R p) ≤ Real.log (∑ p, Q R p ^ α) := by
  have h := Real.sum_negMulLog_add_le_log_sum (Q R) (fun p => Q R p ^ α)
    (fun p => (hq p).le) hs (fun p => Real.rpow_pos_of_pos (hq p) α)
  have e : ∀ p, Q R p * Real.log (Q R p ^ α) = α * (Q R p * Real.log (Q R p)) := by
    intro p; rw [Real.log_rpow (hq p)]; ring
  simp only [e, Real.negMulLog, ← Finset.mul_sum] at h
  have : ∑ p, -Q R p * Real.log (Q R p) = -∑ p, Q R p * Real.log (Q R p) := by
    rw [← Finset.sum_neg_distrib]; simp [neg_mul]
  rw [this] at h
  linarith

/-- The Shannon rung as minus the mean log-probability. -/
theorem rowRenyiEntropy_one_eq_neg_sum (Q : G.ProdFun) (R : V) :
    G.rowRenyiEntropy Q 1 R = -∑ p, Q R p * Real.log (Q R p) := by
  rw [rowRenyiEntropy_one, DerivationLaw.ruleEntropy_def, ← Finset.sum_neg_distrib]
  simp [Real.negMulLog, neg_mul]

/-- Away from order one the Rényi entropy is minus the secant slope of `α ↦ ln Σ_p Q(p)^α`
from order one, for a row summing to one. -/
theorem rowRenyiEntropy_eq_neg_slope (hs : ∑ p, Q R p = 1) {α : ℝ} (hα : α ≠ 1) :
    G.rowRenyiEntropy Q α R =
      -((Real.log (ProbabilityTheory.QuasiPower.gradedSum (Q R) α) - Real.log
          (ProbabilityTheory.QuasiPower.gradedSum (Q R) 1)) /
        (α - 1)) := by
  rw [rowRenyiEntropy_of_ne_one G Q hα, ConvexPressure.gradedSum_one, hs, Real.log_one, sub_zero]
  have h1 : (1 : ℝ) - α = -(α - 1) := by ring
  rw [h1, div_neg]
  rfl

/-- Above order one the Rényi entropy is at most the Shannon entropy. Here the row is strictly
positive and sums to one. -/
theorem rowRenyiEntropy_le_one (hq : ∀ p, 0 < Q R p) (hs : ∑ p, Q R p = 1) {α : ℝ}
    (hα : 1 < α) : G.rowRenyiEntropy Q α R ≤ G.rowRenyiEntropy Q 1 R := by
  rw [rowRenyiEntropy_of_ne_one G Q hα.ne', rowRenyiEntropy_one_eq_neg_sum]
  have h := sub_one_mul_sum_mul_log_le G hq hs α
  rw [div_le_iff_of_neg (by linarith)]
  nlinarith

/-- Below order one the Rényi entropy is at least the Shannon entropy. Here the row is strictly
positive and sums to one. -/
theorem rowRenyiEntropy_one_le (hq : ∀ p, 0 < Q R p) (hs : ∑ p, Q R p = 1) {α : ℝ}
    (hα : α < 1) : G.rowRenyiEntropy Q 1 R ≤ G.rowRenyiEntropy Q α R := by
  rw [rowRenyiEntropy_of_ne_one G Q hα.ne, rowRenyiEntropy_one_eq_neg_sum]
  have h := sub_one_mul_sum_mul_log_le G hq hs α
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **The Rényi ladder descends**: for a strictly positive row summing to one, `α ↦ H_α(R)` is
nonincreasing on the whole real line. -/
theorem rowRenyiEntropy_antitone (hq : ∀ p, 0 < Q R p) (hs : ∑ p, Q R p = 1) :
    Antitone (fun α : ℝ => G.rowRenyiEntropy Q α R) := by
  have hne : Nonempty (G.Production R) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hs
  have hconv := ConvexPressure.log_gradedSum_convexOn (T := G.Production R) hq
  intro a b hab
  simp only
  rcases hab.lt_or_eq with hlt | rfl
  · by_cases ha : a = 1
    · subst ha; exact rowRenyiEntropy_le_one G hq hs hlt
    by_cases hb : b = 1
    · subst hb; exact rowRenyiEntropy_one_le G hq hs hlt
    rw [rowRenyiEntropy_eq_neg_slope G hs ha, rowRenyiEntropy_eq_neg_slope G hs hb, neg_le_neg_iff]
    exact hconv.secant_mono (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) ha hb hlt.le
  · exact le_rfl

/-- **The min-entropy is the floor of the ladder**: for a strictly positive row summing to one,
`H_∞(R) ≤ H_α(R)` at every real order `α`. -/
theorem rowMinEntropy_le_rowRenyiEntropy (hq : ∀ p, 0 < Q R p) (hs : ∑ p, Q R p = 1) (α : ℝ) :
    G.rowMinEntropy Q R ≤ G.rowRenyiEntropy Q α R := by
  have hne := G.nonempty R
  set M := ⨆ p, Q R p with hM
  have hle : ∀ p, Q R p ≤ M := fun p => Finite.le_ciSup (Q R) p
  obtain ⟨p₀⟩ := hne
  have hMpos : 0 < M := lt_of_lt_of_le (hq p₀) (hle p₀)
  rw [rowMinEntropy_eq]
  have hsplit : ∀ p, Q R p ^ α = Q R p * Q R p ^ (α - 1) := by
    intro p
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add (hq p), Real.rpow_one]
  have hS : 0 < ∑ p, Q R p ^ α :=
    Finset.sum_pos (fun p _ => Real.rpow_pos_of_pos (hq p) α) ⟨p₀, Finset.mem_univ _⟩
  rcases lt_trichotomy α 1 with hα | rfl | hα
  · rw [rowRenyiEntropy_of_ne_one G Q hα.ne, le_div_iff₀ (by linarith)]
    have hlow : M ^ (α - 1) ≤ ∑ p, Q R p ^ α := by
      calc M ^ (α - 1) = ∑ p, Q R p * M ^ (α - 1) := by rw [← Finset.sum_mul, hs, one_mul]
        _ ≤ ∑ p, Q R p ^ α := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [hsplit p]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (hq p) (hle p) (by linarith)) (hq p).le
    have := Real.log_le_log (Real.rpow_pos_of_pos hMpos _) hlow
    rw [Real.log_rpow hMpos] at this
    nlinarith
  · rw [rowRenyiEntropy_one_eq_neg_sum, neg_le_neg_iff]
    calc ∑ p, Q R p * Real.log (Q R p) ≤ ∑ p, Q R p * Real.log M :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (Real.log_le_log (hq p) (hle p)) (hq p).le
      _ = Real.log M := by rw [← Finset.sum_mul, hs, one_mul]
  · rw [rowRenyiEntropy_of_ne_one G Q hα.ne', le_div_iff_of_neg (by linarith)]
    have hup : ∑ p, Q R p ^ α ≤ M ^ (α - 1) := by
      calc ∑ p, Q R p ^ α ≤ ∑ p, Q R p * M ^ (α - 1) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [hsplit p]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hq p).le (hle p) (by linarith)) (hq p).le
        _ = M ^ (α - 1) := by rw [← Finset.sum_mul, hs, one_mul]
    have := Real.log_le_log hS hup
    rw [Real.log_rpow hMpos] at this
    nlinarith

/-- A row summing to one is uniform exactly when its entries agree pairwise. -/
theorem forall_eq_inv_n_iff (hs : ∑ p, Q R p = 1) :
    (∀ p, Q R p = ((G.n R : ℝ))⁻¹) ↔ ∀ p p' : G.Production R, Q R p = Q R p' := by
  constructor
  · intro h p p'
    rw [h p, h p']
  · intro h p
    have hsum : ∑ p' : G.Production R, Q R p' = (G.n R : ℝ) * Q R p := by
      rw [Finset.sum_congr rfl fun p' _ => h p' p, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rfl
    have hn : (G.n R : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hsum
      rw [hsum] at hs
      exact zero_ne_one hs
    rw [hs] at hsum
    field_simp
    linarith

/-- **The min-entropy is at most `ln n_R`**, with equality exactly at a uniform row. -/
theorem rowMinEntropy_le_log_n (hq : ∀ p, 0 < Q R p) (hs : ∑ p, Q R p = 1) :
    G.rowMinEntropy Q R ≤ Real.log (G.n R : ℝ) ∧
      (G.rowMinEntropy Q R = Real.log (G.n R : ℝ) ↔ ∀ p p' : G.Production R, Q R p = Q R p') := by
  have hne := G.nonempty R
  set M := ⨆ p, Q R p with hM
  have hle : ∀ p, Q R p ≤ M := fun p => Finite.le_ciSup (Q R) p
  have p₀ : G.Production R := hne.some
  have hMpos : 0 < M := lt_of_lt_of_le (hq p₀) (hle p₀)
  have hnpos : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p₀⟩)
  have hnM : 1 ≤ (G.n R : ℝ) * M := by
    calc (1 : ℝ) = ∑ p, Q R p := hs.symm
      _ ≤ ∑ _p : G.Production R, M := Finset.sum_le_sum fun p _ => hle p
      _ = (G.n R : ℝ) * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  rw [rowMinEntropy_eq]
  have hlog : -Real.log M = Real.log (G.n R : ℝ) - Real.log ((G.n R : ℝ) * M) := by
    rw [Real.log_mul hnpos.ne' hMpos.ne']; ring
  rw [hlog]
  refine ⟨by linarith [Real.log_nonneg hnM], ?_⟩
  rw [← forall_eq_inv_n_iff G hs]
  constructor
  · intro h
    have h0 : Real.log ((G.n R : ℝ) * M) = 0 := by linarith
    have h1 : (G.n R : ℝ) * M = 1 := by
      rcases Real.log_eq_zero.1 h0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    have hzero : ∑ p, (M - Q R p) = 0 := by
      rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (G.n R : ℝ) * M - 1 = 0
      rw [h1, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sub_nonneg.2 (hle p)).1 hzero
    intro p
    have := hall p (Finset.mem_univ _)
    have hQM : Q R p = M := by linarith
    rw [hQM]
    exact eq_inv_of_mul_eq_one_right h1
  · intro h
    have hMeq : M = ((G.n R : ℝ))⁻¹ := by
      apply le_antisymm
      · exact ciSup_le fun p => (h p).le
      · rw [← h p₀]; exact hle p₀
    rw [hMeq, mul_inv_cancel₀ hnpos.ne', Real.log_one, sub_zero]

/-- The uniform weights `1/n_R` sum to one over the productions of a rule. -/
theorem sum_inv_n :
    ∑ _p ∈ (Finset.univ : Finset (G.Production R)), ((G.n R : ℝ))⁻¹ = 1 := by
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 inferInstance).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hn

/-- The uniform average of a row summing to one is `1/n_R`. -/
theorem sum_inv_n_smul (hs : ∑ p, Q R p = 1) :
    ∑ p ∈ (Finset.univ : Finset (G.Production R)), ((G.n R : ℝ))⁻¹ • Q R p = ((G.n R : ℝ))⁻¹ := by
  simp only [smul_eq_mul, ← Finset.mul_sum, hs, mul_one]

/-- **The power-mean inequality for the ladder, strict form**: for a strictly positive row summing
to one and an order `α > 0`, `H_α(R) ≤ ln n_R`, with equality exactly at a uniform row. -/
theorem rowRenyiEntropy_le_log_n (hq : ∀ p, 0 < Q R p) (hs : ∑ p, Q R p = 1) {α : ℝ}
    (hα : 0 < α) :
    G.rowRenyiEntropy Q α R ≤ Real.log (G.n R : ℝ) ∧
      (G.rowRenyiEntropy Q α R = Real.log (G.n R : ℝ) ↔ ∀ p p' : G.Production R, Q R p = Q R p')
          := by
  have hne := G.nonempty R
  have p₀ : G.Production R := hne.some
  have hnpos : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hne)
  have hw1 := sum_inv_n (R := R) G
  have hmean := sum_inv_n_smul G hs
  rw [← forall_eq_inv_n_iff G hs]
  set c : ℝ := ((G.n R : ℝ))⁻¹ with hc
  have hcpos : 0 < c := inv_pos.2 hnpos
  have hw : ∀ p ∈ (Finset.univ : Finset (G.Production R)), 0 < c := fun _ _ => hcpos
  have hw0 : ∀ p ∈ (Finset.univ : Finset (G.Production R)), 0 ≤ c := fun _ _ => hcpos.le
  have hmem : ∀ p ∈ (Finset.univ : Finset (G.Production R)), Q R p ∈ Set.Ici (0 : ℝ) :=
    fun p _ => (hq p).le
  have hlogc : Real.log c = -Real.log (G.n R : ℝ) := by rw [hc, Real.log_inv]
  have hS : 0 < ∑ p, Q R p ^ α :=
    Finset.sum_pos (fun p _ => Real.rpow_pos_of_pos (hq p) α) ⟨p₀, Finset.mem_univ _⟩
  have hsm : ∑ p ∈ (Finset.univ : Finset (G.Production R)), c • Q R p ^ α = c * ∑ p, Q R p ^ α := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
  -- the Jensen comparison `c^α` against `c · Σ Q^α`, through logarithms
  have hlogeq : Real.log (c * ∑ p, Q R p ^ α) - Real.log (c ^ α) =
      Real.log (∑ p, Q R p ^ α) - (1 - α) * Real.log (G.n R : ℝ) := by
    rw [Real.log_mul hcpos.ne' hS.ne', Real.log_rpow hcpos, hlogc]; ring
  have hceq : (c ^ α = c * ∑ p, Q R p ^ α) ↔
      Real.log (∑ p, Q R p ^ α) = (1 - α) * Real.log (G.n R : ℝ) := by
    constructor
    · intro h; rw [h, sub_self] at hlogeq; linarith
    · intro h
      exact Real.log_injOn_pos (Set.mem_Ioi.2 (Real.rpow_pos_of_pos hcpos α))
        (Set.mem_Ioi.2 (mul_pos hcpos hS)) (by linarith)
  rcases lt_trichotomy α 1 with h1 | rfl | h1
  · have hconc := strictConcaveOn_rpow hα h1
    have hjen := hconc.concaveOn.le_map_sum hw0 hw1 hmem
    have hiff := hconc.map_sum_eq_iff hw hw1 hmem
    simp only [hmean, hsm] at hjen hiff
    have hsub : 0 < 1 - α := by linarith
    rw [rowRenyiEntropy_of_ne_one G Q h1.ne, div_le_iff₀ hsub, div_eq_iff hsub.ne']
    have hl := Real.log_le_log (mul_pos hcpos hS) hjen
    refine ⟨by linarith, ?_⟩
    rw [show (∀ p, Q R p = c) ↔ ∀ j ∈ (Finset.univ : Finset (G.Production R)), Q R j = c by simp,
      ← hiff, eq_comm, hceq, mul_comm]
    exact eq_comm
  · have hconc := Real.strictConcaveOn_negMulLog
    have hjen := hconc.concaveOn.le_map_sum hw0 hw1 hmem
    have hiff := hconc.map_sum_eq_iff hw hw1 hmem
    simp only [hmean] at hjen hiff
    have hnml : Real.negMulLog c = c * Real.log (G.n R : ℝ) := by
      rw [Real.negMulLog, hlogc]; ring
    have hsum : ∑ p ∈ (Finset.univ : Finset (G.Production R)), c • Real.negMulLog (Q R p) =
        c * G.rowRenyiEntropy Q 1 R := by
      rw [rowRenyiEntropy_one, DerivationLaw.ruleEntropy_def]
      simp only [smul_eq_mul, ← Finset.mul_sum]
    rw [hsum, hnml] at hjen hiff
    refine ⟨le_of_mul_le_mul_left hjen hcpos, ?_⟩
    rw [show (∀ p, Q R p = c) ↔ ∀ j ∈ (Finset.univ : Finset (G.Production R)), Q R j = c by simp,
      ← hiff]
    constructor
    · intro h; rw [h]
    · intro h; exact (mul_left_cancel₀ hcpos.ne' h).symm
  · have hconv := strictConvexOn_rpow h1
    have hjen := hconv.convexOn.map_sum_le hw0 hw1 hmem
    have hiff := hconv.map_sum_eq_iff hw hw1 hmem
    simp only [hmean, hsm] at hjen hiff
    have hsub : 1 - α < 0 := by linarith
    rw [rowRenyiEntropy_of_ne_one G Q h1.ne', div_le_iff_of_neg hsub, div_eq_iff hsub.ne]
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hcpos α) hjen
    refine ⟨by linarith, ?_⟩
    rw [show (∀ p, Q R p = c) ↔ ∀ j ∈ (Finset.univ : Finset (G.Production R)), Q R j = c by simp,
      ← hiff, hceq, mul_comm]

end Row

section PricedRow

variable {V : Type*} [Fintype V] (G : Skeleton V) {Q m w : G.ProdFun} {x : V → ℝ} {R : V}

/-- **A priced row** at the rule `R`: positive shares `m` and solved charges through the
productions `w`, the solved charge the harmonic mean
`x(R) = n_R / Σ_p m_p/w(p)`, and the row `Q(p) = m_p·x(R)/(n_R·w(p))`. This is the row identity of
every pricing output. -/
structure IsPricedRow (Q m : G.ProdFun) (x : V → ℝ) (w : G.ProdFun) (R : V) : Prop where
  /-- The shares are positive. -/
  shares_pos : ∀ p, 0 < m R p
  /-- The solved charges through the productions are positive. -/
  prodSolvedCharge_pos : ∀ p, 0 < w R p
  /-- The solved charge is the share-weighted harmonic mean of the solved charges through the
  productions. -/
  harmonic : x R = (G.n R : ℝ) / ∑ p, m R p / w R p
  /-- The row is the pricing output. -/
  row_eq : ∀ p, Q R p = m R p * x R / ((G.n R : ℝ) * w R p)

namespace IsPricedRow

variable {G}

/-- The share-to-solved-charge sum of a priced row is positive. -/
theorem sum_pos (h : IsPricedRow G Q m x w R) : 0 < ∑ p, m R p / w R p :=
  Finset.sum_pos (fun p _ => div_pos (h.shares_pos p) (h.prodSolvedCharge_pos p))
    ⟨(G.nonempty R).some, Finset.mem_univ _⟩

/-- The solved charge of a priced row is positive. -/
theorem solvedCharge_pos (h : IsPricedRow G Q m x w R) : 0 < x R := by
  rw [h.harmonic]; exact div_pos ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)) h.sum_pos

/-- The entries of a priced row are positive. -/
theorem row_pos (h : IsPricedRow G Q m x w R) (p : G.Production R) : 0 < Q R p := by
  rw [h.row_eq]
  exact div_pos (mul_pos (h.shares_pos p) h.solvedCharge_pos)
    (mul_pos ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)) (h.prodSolvedCharge_pos p))

/-- An entry of a priced row is `x/n`, its solved charge over the number of productions of the rule,
divided by the solved-charge-to-share ratio of the production. -/
theorem row_eq_div (h : IsPricedRow G Q m x w R) (p : G.Production R) :
    Q R p = x R / (G.n R : ℝ) / (w R p / m R p) := by
  rw [h.row_eq]
  have := (h.shares_pos p).ne'
  have := (h.prodSolvedCharge_pos p).ne'
  have := ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)).ne'
  field_simp

/-- A priced row sums to one. -/
theorem sum_eq_one (h : IsPricedRow G Q m x w R) : ∑ p, Q R p = 1 := by
  have hrow : ∀ p, Q R p = x R / (G.n R : ℝ) * (m R p / w R p) := by
    intro p; rw [h.row_eq]; field_simp
  rw [Finset.sum_congr rfl fun p _ => hrow p, ← Finset.mul_sum, h.harmonic]
  have := ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)).ne'
  have := h.sum_pos.ne'
  field_simp

/-- **The power mean of order `−1` of a priced row is its solved charge** (the fixed-point
equation). -/
theorem sharePowerMean_one (h : IsPricedRow G Q m x w R) : G.sharePowerMean m w 1 R = x R := by
  rw [sharePowerMean_eq, h.harmonic, inv_one, Real.rpow_neg_one]
  have e : ∀ p, m R p ^ (1 : ℝ) * w R p ^ (-1 : ℝ) = m R p / w R p := by
    intro p; rw [Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
  simp only [e]
  rw [mul_inv, inv_inv, div_eq_mul_inv]

/-- **The power sum of a priced row**: `Σ_p Q(p)^α = (x/n)^α · Σ_p m_p^α·w(p)^{−α}`. Here the row
`Q` is a priced row over `n` productions, with solved charge `x`, shares `m` and solved charges `w`
through the productions. -/
theorem sum_rpow (h : IsPricedRow G Q m x w R) (α : ℝ) :
    ∑ p, Q R p ^ α = (x R / (G.n R : ℝ)) ^ α * ∑ p, m R p ^ α * w R p ^ (-α) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hQ : Q R p = x R / (G.n R : ℝ) * (m R p * (w R p)⁻¹) := by
    rw [h.row_eq]; field_simp
  have hxn : 0 ≤ x R / (G.n R : ℝ) :=
    (div_pos h.solvedCharge_pos ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))).le
  rw [hQ, Real.mul_rpow hxn (mul_nonneg (h.shares_pos p).le (inv_nonneg.2
      (h.prodSolvedCharge_pos p).le)),
    Real.mul_rpow (h.shares_pos p).le (inv_nonneg.2 (h.prodSolvedCharge_pos p).le),
    Real.inv_rpow (h.prodSolvedCharge_pos p).le, ← Real.rpow_neg (h.prodSolvedCharge_pos p).le]

/-- **The Rényi rungs as power means**: away from orders `0` and `1`,
`H_α(R) = ln n_R + (α/(1−α))·ln(pm^m_{−1}(R)/pm^m_{−α}(R))`. Here the row is a priced row with
shares `m`, and `pm^m_{−α}(R)` is the share-weighted power mean of order `−α` of its solved charges
through the productions. -/
theorem rowRenyiEntropy_eq (h : IsPricedRow G Q m x w R) {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    G.rowRenyiEntropy Q α R = Real.log (G.n R : ℝ) +
      α / (1 - α) * Real.log (G.sharePowerMean m w 1 R / G.sharePowerMean m w α R) := by
  have hn := ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))
  have hx := h.solvedCharge_pos
  set T := ∑ p, m R p ^ α * w R p ^ (-α) with hT
  have hTpos : 0 < T := Finset.sum_pos (fun p _ => mul_pos
      (Real.rpow_pos_of_pos (h.shares_pos p) α) (Real.rpow_pos_of_pos
          (h.prodSolvedCharge_pos p) _))
    ⟨(G.nonempty R).some, Finset.mem_univ _⟩
  have hnT : 0 < (G.n R : ℝ)⁻¹ * T := mul_pos (inv_pos.2 hn) hTpos
  rw [rowRenyiEntropy_of_ne_one G Q hα1, h.sum_rpow, h.sharePowerMean_one, sharePowerMean_eq, ← hT,
    Real.log_div hx.ne' (Real.rpow_pos_of_pos hnT _).ne', Real.log_rpow hnT,
    Real.log_mul (Real.rpow_pos_of_pos (div_pos hx hn) _).ne' hTpos.ne',
    Real.log_rpow (div_pos hx hn), Real.log_mul (inv_pos.2 hn).ne' hTpos.ne', Real.log_inv,
    Real.log_div hx.ne' hn.ne']
  have h1 : (1 : ℝ) - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα1)
  field_simp
  ring

/-- **The Shannon rung in solved-charge form**: `H_1(R) = ln n_R + ⟨ln w − ln m⟩_R − ln x(R)`, with
`⟨·⟩_R` the average under the row. Here the row is a priced row with solved charge `x`, shares `m`
and solved charges `w` through the productions. -/
theorem rowRenyiEntropy_one_eq (h : IsPricedRow G Q m x w R) :
    G.rowRenyiEntropy Q 1 R = Real.log (G.n R : ℝ) +
      G.pricedAvg Q R (fun p => Real.log (w R p) - Real.log (m R p)) - Real.log (x R) := by
  rw [rowRenyiEntropy_one_eq_neg_sum, pricedAvg]
  have hlog : ∀ p, Real.log (Q R p) =
      Real.log (m R p) + Real.log (x R) - Real.log (G.n R : ℝ) - Real.log (w R p) := by
    intro p
    rw [h.row_eq, Real.log_div (mul_pos (h.shares_pos p) h.solvedCharge_pos).ne'
      (mul_pos ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)) (h.prodSolvedCharge_pos p)).ne',
      Real.log_mul (h.shares_pos p).ne'
      h.solvedCharge_pos.ne', Real.log_mul ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)).ne'
      (h.prodSolvedCharge_pos p).ne']
    ring
  have hs := h.sum_eq_one
  have e : ∑ p, Q R p * Real.log (Q R p) =
      -∑ p, Q R p * (Real.log (w R p) - Real.log (m R p)) +
        (Real.log (x R) - Real.log (G.n R : ℝ)) * ∑ p, Q R p := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hlog p]; ring
  rw [e, hs]
  ring

/-- **The largest entry of a priced row** is `x(R)/(n_R · min_p w(p)/m_p)`. Here the row is a priced
row with solved charge `x`, shares `m` and solved charges `w` through the productions. -/
theorem iSup_row_eq (h : IsPricedRow G Q m x w R) :
    ⨆ p, Q R p = x R / ((G.n R : ℝ) * ⨅ p, w R p / m R p) := by
  have hne := G.nonempty R
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun p => w R p / m R p)
  rw [← hj]
  have hc : 0 < x R / (G.n R : ℝ) :=
    div_pos h.solvedCharge_pos ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))
  have hr : ∀ p, 0 < w R p / m R p := fun p => div_pos (h.prodSolvedCharge_pos p) (h.shares_pos p)
  have hmin : ∀ p, w R j / m R j ≤ w R p / m R p := fun p => by
    rw [hj]; exact ciInf_le (Set.finite_range _).bddBelow p
  have htarget : x R / ((G.n R : ℝ) * (w R j / m R j)) = x R / (G.n R : ℝ) / (w R j / m R j) := by
    rw [div_div]
  rw [htarget]
  apply le_antisymm
  · refine ciSup_le fun p => ?_
    rw [h.row_eq_div]
    exact div_le_div_of_nonneg_left hc.le (hr j) (hmin p)
  · rw [← h.row_eq_div]
    exact le_ciSup (Set.finite_range _).bddAbove j

/-- **The min-entropy rung**: `H_∞(R) = ln n_R − ln(x(R)/min_p (w(p)/m_p))`. Here the row is a
priced row with solved charge `x`, shares `m` and solved charges `w` through the productions. -/
theorem rowMinEntropy_eq_log (h : IsPricedRow G Q m x w R) :
    G.rowMinEntropy Q R =
      Real.log (G.n R : ℝ) - Real.log (x R / ⨅ p : G.Production R, w R p / m R p) := by
  have hne := G.nonempty R
  have hinf : 0 < ⨅ p : G.Production R, w R p / m R p := by
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun p => w R p / m R p)
    rw [← hj]; exact div_pos (h.prodSolvedCharge_pos j) (h.shares_pos j)
  rw [rowMinEntropy_eq, h.iSup_row_eq,
      Real.log_div h.solvedCharge_pos.ne'
        (mul_pos ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)) hinf).ne',
    Real.log_mul ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R)).ne' hinf.ne',
    Real.log_div h.solvedCharge_pos.ne' hinf.ne']
  ring

/-- A priced row is uniform exactly when the solved-charge-to-share ratio `w(p)/m_p` is constant.
-/
theorem row_const_iff (h : IsPricedRow G Q m x w R) :
    (∀ p p' : G.Production R, Q R p = Q R p') ↔ ∀ p p' : G.Production R, w R p / m R p = w R p' / m
        R p' := by
  have hc : 0 < x R / (G.n R : ℝ) :=
    div_pos h.solvedCharge_pos ((Nat.cast_pos (α := ℝ)).mpr (G.n_pos R))
  have hr : ∀ p, 0 < w R p / m R p := fun p => div_pos (h.prodSolvedCharge_pos p) (h.shares_pos p)
  refine forall₂_congr fun p p' => ?_
  rw [h.row_eq_div, h.row_eq_div, div_eq_div_iff (hr p).ne' (hr p').ne']
  constructor
  · intro e; exact (mul_left_cancel₀ hc.ne' e).symm
  · intro e; rw [e]

/-- **The Rényi ladder of a priced row** (the power-mean reading, every rung): the power mean of
order `−1` is the solved charge; the rungs of positive order `α ≠ 1` are power-mean ratios; the
Shannon rung and the min-entropy rung in solved-charge form; `H_0 = ln n_R`; the ladder is
nonincreasing on `[0, ∞)` with the min-entropy at most every rung there; and every rung of positive
order, the min-entropy included, is at most `ln n_R` with equality exactly when the
solved-charge-to-share ratio `w(p)/m_p` is constant on the rule.

Kept, though the proof does not read it: `α ≥ 0`, in the bound by the min-entropy. The Rényi
entropies of a row are read at orders `≥ 0`. -/
theorem ladder (h : IsPricedRow G Q m x w R) :
    G.sharePowerMean m w 1 R = x R ∧
    (∀ α : ℝ, 0 < α → α ≠ 1 →
      G.rowRenyiEntropy Q α R = Real.log (G.n R : ℝ) +
        α / (1 - α) * Real.log (G.sharePowerMean m w 1 R / G.sharePowerMean m w α R)) ∧
    G.rowRenyiEntropy Q 1 R = Real.log (G.n R : ℝ) +
      G.pricedAvg Q R (fun p => Real.log (w R p) - Real.log (m R p)) - Real.log (x R) ∧
    G.rowMinEntropy Q R = Real.log (G.n R : ℝ) - Real.log (x R / ⨅ p : G.Production R, w R p / m R
        p) ∧
    G.rowRenyiEntropy Q 0 R = Real.log (G.n R : ℝ) ∧
    AntitoneOn (fun α : ℝ => G.rowRenyiEntropy Q α R) (Set.Ici 0) ∧
    (∀ α : ℝ, 0 ≤ α → G.rowMinEntropy Q R ≤ G.rowRenyiEntropy Q α R) ∧
    (∀ α : ℝ, 0 < α →
      G.rowRenyiEntropy Q α R ≤ Real.log (G.n R : ℝ) ∧
      (G.rowRenyiEntropy Q α R = Real.log (G.n R : ℝ) ↔
        ∀ p q : G.Production R, w R p / m R p = w R q / m R q)) ∧
    G.rowMinEntropy Q R ≤ Real.log (G.n R : ℝ) ∧
    (G.rowMinEntropy Q R = Real.log (G.n R : ℝ) ↔
      ∀ p q : G.Production R, w R p / m R p = w R q / m R q) := by
  have hq := h.row_pos
  have hs := h.sum_eq_one
  refine ⟨h.sharePowerMean_one, fun α hα hα1 => h.rowRenyiEntropy_eq hα.ne' hα1,
    h.rowRenyiEntropy_one_eq, h.rowMinEntropy_eq_log, rowRenyiEntropy_zero G Q R,
    (rowRenyiEntropy_antitone G hq hs).antitoneOn _,
    fun α _ => rowMinEntropy_le_rowRenyiEntropy G hq hs α, fun α hα => ?_,
    (rowMinEntropy_le_log_n G hq hs).1, ?_⟩
  · refine ⟨(rowRenyiEntropy_le_log_n G hq hs hα).1, ?_⟩
    rw [(rowRenyiEntropy_le_log_n G hq hs hα).2, h.row_const_iff]
  · rw [(rowMinEntropy_le_log_n G hq hs).2, h.row_const_iff]

end IsPricedRow

end PricedRow

section Drawn

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **Every row of a priced grammar on a skeleton is a priced row** of its output,
shares, solved charge and solved charges through the productions. -/
theorem isPricedRow_of_pricedGrammar (P : G.PricedGrammar) (R : V) :
    IsPricedRow G P.output P.shares P.solvedCharge P.prodSolvedCharge R := by
  have hSA :=
      isShareAccounted_prodChargeFun G P.charge_pos P.isShareVector P.isFixedPoint
  exact ⟨P.isShareVector.1 R, hSA.prodSolvedCharge_pos R, hSA.harmonic R, fun _ => rfl⟩

/-- **Every drawn row of a cut pricing on a skeleton is a priced row** of the cut
triple (the row identities are read at the cut triple). -/
theorem isPricedRow_of_cutPricing [DecidableEq V] (cp : G.CutPricing)
    (R : V) : IsPricedRow G cp.drawnRows cp.shares cp.solvedCharge cp.prodSolvedCharge R := by
  have h := isPricedRow_of_pricedGrammar (Condensation.cutGraph G)
    cp R
  exact ⟨h.shares_pos, h.prodSolvedCharge_pos, h.harmonic, h.row_eq⟩

/-- **The priced rows are priced rows**: the output of a priced grammar with its shares,
solved charge and solved charges through the productions, or the drawn rows of a cut pricing
with its cut triple, satisfy the priced-row identities at every rule of a skeleton. -/
theorem isPricedRow_of_drawn [DecidableEq V] {Q m : G.ProdFun}
    {Γ : V → ℝ} {w : G.ProdFun}
    (hQ : (∃ P : G.PricedGrammar, P.output = Q ∧ P.shares = m ∧ P.solvedCharge = Γ ∧
        P.prodSolvedCharge = w) ∨
      ∃ cp : G.CutPricing, cp.drawnRows = Q ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧
        cp.prodSolvedCharge = w) (R : V) :
    IsPricedRow G Q m Γ w R := by
  rcases hQ with ⟨P, rfl, rfl, rfl, rfl⟩ | ⟨cp, rfl, rfl, rfl, rfl⟩
  · exact isPricedRow_of_pricedGrammar G P R
  · exact isPricedRow_of_cutPricing G cp R

end Drawn

end RenyiRowLadder

/-- The power sums of a priced row through the shares and the solved charges through the
productions. -/
theorem Skeleton.PricedGrammar.sum_output_rpow_eq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar) (R : V)
    (k : ℝ) : ∑ p, P.output R p ^ k = (P.solvedCharge R / (↑(G.n R) : ℝ)) ^ k * ∑ p, P.shares R p
    ^ k * P.prodSolvedCharge R p ^ (-k) := by
  classical
  exact (RenyiRowLadder.isPricedRow_of_pricedGrammar G P R).sum_rpow k

end PricedGrammars
