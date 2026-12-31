/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.Classical.InformationTheory.GibbsFintype
import PricedGrammars.Diversity.DiversityComponentLedger
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityFieldBounds
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# Maximality of the equal shares at an all-exit rule

Fix a productive skeleton, a strictly positive field `pool`, a share vector `m` and
a rule `R` all of whose productions are exits. Write `b(p)` for the count below the production
`p` (`Condensation.below`), `P` for the Diversity rows at `(pool, m)` and
`H_R = Σ_p negMulLog P(p)` for the Shannon entropy of the row at `R`. At such a rule the row is
`P(p) = m_p b(p) / Σ_q m_q b(q)`, and the row score `H_R + Σ_p P(p) ln b(p)` is at most
`ln Σ_p b(p)`, with equality exactly at the equal shares.

## Main results

* `Skeleton.diversityRows_eq_div_of_isAllExit` — at an all-exit rule,
  `P(p) = m_p b(p) / Σ_q m_q b(q)`.
* `Skeleton.rowEntropy_add_eq_of_isAllExit` — the score identity
  `H_R + Σ_p P ln b = ln Σ_p m_p b(p) − Σ_p P ln m_p`.
* `Skeleton.log_sum_mul_below_sub_le_of_isAllExit`,
  `Skeleton.log_sum_mul_below_sub_eq_iff_of_isAllExit` — the score is at most `ln Σ_p b(p)`,
  with equality iff `m ≡ 1` on `R`.
* `Skeleton.log_sum_below_sub_rowEntropy_add_eq` — at every rule, the gap
  `ln Σ_p b(p) − (H_R + Σ_p P ln b)` is the divergence of the row from the normalised counts
  `b / Σ b`.
* `Skeleton.rowScore_le_equalShares_of_isAllExit` — the equal-share row is the unique
  maximiser of the score over strictly positive rows at `R`.
* `Skeleton.diversity_allExit_maximality` — the five clauses together.
* `Skeleton.log_exportMap_diversityExportVector_eq_of_isAllExit` — with shares one strictly below
  `R`, the log-diversity at the Diversity field at `R` is the score
  `ln Σ_p m_p b(p) − Σ_p P ln m_p`.
* `Skeleton.exportMap_diversityExportVector_le_of_isAllExit` — with shares one at every other rule,
  the diversity at `R` is at most `Σ_p b(p)`, with equality iff `m ≡ 1` on `R`.

## Modeling decisions

* **Pricing coordinates only.** The row is the pricing output of the cut skeleton at the Diversity
  charge and the shares `m`; nothing edits a probability row. The comparison with an arbitrary
  strictly positive row `Q` is an inequality between numbers on rows, not an operation on a law.
* **General field, general shares.** The row statements hold at every strictly positive field and
  every share vector; the diversity statements specialise the field to the Diversity field.

## Scope

Apart from the gap identity and the positivity of `Σ_p m_p b(p)`, which hold at every rule, only an
all-exit rule is treated, and only the shares at that rule vary in the diversity statements (shares
strictly below, or at every other rule, are held at one). Varying the shares below is not covered
here.

## Tags

diversity, equal shares, entropy, Gibbs inequality, all-exit rule, maximality
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The row at an all-exit rule.** At a rule all of whose productions are exits, the Diversity row
is `P(p) = m_p b(p) / Σ_q m_q b(q)`, with `b` the count below. Here `G` is productive, `m` is a
share vector and `pool` is strictly positive. -/
theorem diversityRows_eq_div_of_isAllExit (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    (hR : Condensation.IsAllExit G R) (p : G.Production R) :
    G.diversityRows pool m R p = m R p * Condensation.below G pool R p /
      ∑ q : G.Production R, m R q * Condensation.below G pool R q := by
  have hsum := (G.diversityRows_isProperLaw_and_summable hG hpool hm).1.2 R
  have hrow : ∀ q : G.Production R, G.diversityRows pool m R q =
      m R q * Condensation.below G pool R q * (G.diversityChargedLfp pool m R
          / G.n R) := fun q => by
    rw [G.diversityRows_eq_of_isExit pool m (hR q)]; ring
  simp_rw [hrow] at hsum
  rw [← Finset.sum_mul] at hsum
  have hZ : (∑ q : G.Production R, m R q * Condensation.below G pool R q) ≠ 0 := by
    intro h; rw [h, zero_mul] at hsum; exact zero_ne_one hsum
  rw [hrow, eq_div_iff hZ, mul_assoc, mul_comm _ (∑ q : G.Production R, _), hsum, mul_one]

/-- The weighted count `Σ_p m_p b(p)` is positive at every rule. Here `b(p)` is the count below `p`
at a strictly positive field and `m` is a vector of positive unnormalised shares. -/
theorem sum_mul_below_pos {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) {R : V} :
    0 < ∑ q : G.Production R, m R q * Condensation.below G pool R q := by
  have hne : (Finset.univ : Finset (G.Production R)).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (G.n_ne_zero R)
  exact Finset.sum_pos (fun q _ => mul_pos (hm R q) (Condensation.below_pos G pool hpool R q)) hne

/-- **The score identity at an all-exit rule**: `H_R + Σ_p P ln b = ln Σ_p m_p b(p) − Σ_p P ln m_p`.
Here `G` is productive, `m` is a share vector and `pool` is strictly positive. -/
theorem rowEntropy_add_eq_of_isAllExit (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    (hR : Condensation.IsAllExit G R) :
    (∑ p : G.Production R, Real.negMulLog (G.diversityRows pool m R p)) +
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (Condensation.below G pool R p)
            =
      Real.log (∑ p : G.Production R, m R p * Condensation.below G pool R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) := by
  have hsum := (G.diversityRows_isProperLaw_and_summable hG hpool hm).1.2 R
  have hZ := G.sum_mul_below_pos (R := R) hpool hm.1
  have hterm : ∀ p : G.Production R, Real.negMulLog (G.diversityRows pool m R p) +
      G.diversityRows pool m R p * Real.log (Condensation.below G pool R p) =
      G.diversityRows pool m R p *
          Real.log (∑ q : G.Production R, m R q * Condensation.below G pool R q) -
        G.diversityRows pool m R p * Real.log (m R p) := fun p => by
    have hb := Condensation.below_pos G pool hpool R p
    have hlog : Real.log (G.diversityRows pool m R p) = Real.log (m R p) +
        Real.log (Condensation.below G pool R p) -
        Real.log (∑ q : G.Production R, m R q * Condensation.below G pool R q) := by
      rw [G.diversityRows_eq_div_of_isAllExit hG hpool hm hR p,
        Real.log_div (mul_pos (hm.1 R p) hb).ne' hZ.ne', Real.log_mul (hm.1 R p).ne' hb.ne']
    rw [Real.negMulLog, hlog]; ring
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsum, one_mul]

/-- **The score bound at an all-exit rule**: `ln Σ_p m_p b(p) − Σ_p P ln m_p ≤ ln Σ_p b(p)`. Here
`G` is productive, `m` is a share vector and `pool` is strictly positive. -/
theorem log_sum_mul_below_sub_le_of_isAllExit (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    (hR : Condensation.IsAllExit G R) :
    Real.log (∑ p : G.Production R, m R p * Condensation.below G pool R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) ≤
      Real.log (∑ p : G.Production R, Condensation.below G pool R p) := by
  have hP := (G.diversityRows_isProperLaw_and_summable hG hpool hm).1
  rw [← G.rowEntropy_add_eq_of_isAllExit hG hpool hm hR]
  exact Real.sum_negMulLog_add_le_log_sum _ _ (hP.1 R) (hP.2 R)
    (Condensation.below_pos G pool hpool R)

/-- **The equality case of the score bound**: equality holds iff `m ≡ 1` on `R`. Here `G` is
productive, `m` is a share vector, `pool` is strictly positive and every production of `R` is an
exit. -/
theorem log_sum_mul_below_sub_eq_iff_of_isAllExit (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    (hR : Condensation.IsAllExit G R) :
    Real.log (∑ p : G.Production R, m R p * Condensation.below G pool R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) =
      Real.log (∑ p : G.Production R, Condensation.below G pool R p) ↔ ∀ p : G.Production R, m R p
          = 1 := by
  have hP := (G.diversityRows_isProperLaw_and_summable hG hpool hm).1
  have hb := Condensation.below_pos G pool hpool R
  have hZ := G.sum_mul_below_pos (R := R) hpool hm.1
  have hB : 0 < ∑ p : G.Production R, Condensation.below G pool R p :=
    Finset.sum_pos (fun p _ => hb p) (by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; exact G.n_pos R)
  rw [← G.rowEntropy_add_eq_of_isAllExit hG hpool hm hR,
    Real.sum_negMulLog_add_eq_log_sum_iff _ _ (hP.1 R) (hP.2 R) hb]
  simp_rw [G.diversityRows_eq_div_of_isAllExit hG hpool hm hR]
  constructor
  · intro h
    have hc : ∀ p : G.Production R, m R p = (∑ q : G.Production R, m R q * Condensation.below G pool
        R q) /
        ∑ q : G.Production R, Condensation.below G pool R q := fun p => by
      have hp := h p
      rw [div_eq_div_iff hZ.ne' hB.ne'] at hp
      rw [eq_div_iff hB.ne']
      exact mul_left_cancel₀ (hb p).ne' (by linarith)
    have hn := hm.2 R
    rw [Finset.sum_congr rfl fun p _ => hc p] at hn
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
    have hn0 : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
    intro p
    rw [hc p]
    exact mul_left_cancel₀ hn0 (by rw [mul_one]; exact hn)
  · intro h p
    have hs : (∑ q : G.Production R, m R q * Condensation.below G pool R q) =
        ∑ q : G.Production R, Condensation.below G pool R q :=
      Finset.sum_congr rfl fun q _ => by rw [h q, one_mul]
    rw [h p, one_mul, hs]

/-- **The gap is a divergence.** At every positive row, the gap `ln Σ_p b(p) − (H_R + Σ_p P ln b)`
is the divergence `Σ_p P ln (P / (b / Σ b))` of the row from the normalised counts. Here `G` is
productive, `m` is a share vector and `pool` is strictly positive. -/
theorem log_sum_below_sub_rowEntropy_add_eq (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) :
    Real.log (∑ p : G.Production R, Condensation.below G pool R p) -
        ((∑ p : G.Production R, Real.negMulLog (G.diversityRows pool m R p)) +
          ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (Condensation.below G pool R
              p)) =
      ∑ p : G.Production R, G.diversityRows pool m R p *
        Real.log (G.diversityRows pool m R p /
          (Condensation.below G pool R p / ∑ q : G.Production R, Condensation.below G pool R q))
              := by
  have hL := G.diversityRows_isProperLaw_and_summable hG hpool hm
  have hsum := hL.1.2 R
  have hb := Condensation.below_pos G pool hpool R
  have hB : 0 < ∑ p : G.Production R, Condensation.below G pool R p :=
    Finset.sum_pos (fun p _ => hb p) (by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; exact G.n_pos R)
  have hterm : ∀ p : G.Production R, G.diversityRows pool m R p *
      Real.log (G.diversityRows pool m R p /
        (Condensation.below G pool R p / ∑ q : G.Production R, Condensation.below G pool R q)) =
      G.diversityRows pool m R p * Real.log (∑ q : G.Production R, Condensation.below G pool R q) -
        (Real.negMulLog (G.diversityRows pool m R p) +
          G.diversityRows pool m R p * Real.log (Condensation.below G pool R p)) := fun p => by
    rw [Real.log_div (hL.2.1 R p).ne' (div_pos (hb p) hB).ne', Real.log_div (hb p).ne' hB.ne',
      Real.negMulLog]
    ring
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    one_mul, Finset.sum_add_distrib]

/-- **The equal-share row is the unique maximiser of the score.** At an all-exit rule, every
strictly positive row `Q` summing to one has `H(Q) + Σ_p Q ln b` at most the value at the
equal-share Diversity row, and equality forces `Q` to be that row. Here `G` is productive and `pool`
is strictly positive. -/
theorem rowScore_le_equalShares_of_isAllExit (hG : G.Productive)
    {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {R : V} (hR : Condensation.IsAllExit G R)
    (Q : G.Production R → ℝ) (hQ : ∀ p, 0 < Q p) (hQ1 : ∑ p, Q p = 1) :
    (∑ p, Real.negMulLog (Q p)) + ∑ p, Q p * Real.log (Condensation.below G pool R p) ≤
        (∑ p, Real.negMulLog (G.diversityRows pool G.equalShares R p)) +
          ∑ p, G.diversityRows pool G.equalShares R p * Real.log (Condensation.below G pool R p) ∧
      ((∑ p, Real.negMulLog (Q p)) + ∑ p, Q p * Real.log (Condensation.below G pool R p) =
          (∑ p, Real.negMulLog (G.diversityRows pool G.equalShares R p)) +
            ∑ p, G.diversityRows pool G.equalShares R p *
              Real.log (Condensation.below G pool R p) →
        ∀ p, Q p = G.diversityRows pool G.equalShares R p) := by
  have he : ∀ p : G.Production R, G.equalShares R p = 1 := fun _ => rfl
  have hs : (∑ q : G.Production R, G.equalShares R q * Condensation.below G pool R q) =
      ∑ q : G.Production R, Condensation.below G pool R q :=
    Finset.sum_congr rfl fun q _ => by rw [he q, one_mul]
  have hval : (∑ p, Real.negMulLog (G.diversityRows pool G.equalShares R p)) +
      ∑ p, G.diversityRows pool G.equalShares R p * Real.log (Condensation.below G pool R p) =
      Real.log (∑ p : G.Production R, Condensation.below G pool R p) := by
    rw [G.rowEntropy_add_eq_of_isAllExit hG hpool isShareVector_equalShares hR, hs]
    simp only [he, Real.log_one, mul_zero, Finset.sum_const_zero, sub_zero]
  have hb := Condensation.below_pos G pool hpool R
  rw [hval]
  refine ⟨Real.sum_negMulLog_add_le_log_sum _ _ (fun p => (hQ p).le) hQ1 hb,
    fun h p => ?_⟩
  rw [(Real.sum_negMulLog_add_eq_log_sum_iff _ _ (fun p => (hQ p).le) hQ1 hb).1 h p,
    G.diversityRows_eq_div_of_isAllExit hG hpool isShareVector_equalShares hR p, hs, he p,
    one_mul]

/-- **Diversity maximality at equal shares on an all-exit rule.** At an all-exit rule, at every
positive field and share vector: the score identity, the bound by `ln Σ_p b(p)`, its equality case
`m ≡ 1` on `R`, the gap as a divergence from `b / Σ b`, and the equal-share row as the unique
maximiser of the score over strictly positive rows. Here `G` is productive. -/
theorem diversity_allExit_maximality (hG : G.Productive) (pool : V → ℝ)
    (hpool : ∀ S, 0 < pool S) (m : G.ProdFun) (hm : G.IsShareVector m) (R : V)
    (hR : Condensation.IsAllExit G R) :
    (∑ p : G.Production R, Real.negMulLog (G.diversityRows pool m R p)) +
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (Condensation.below G pool R p)
            =
      Real.log (∑ p : G.Production R, m R p * Condensation.below G pool R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) ∧
    Real.log (∑ p : G.Production R, m R p * Condensation.below G pool R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) ≤
      Real.log (∑ p : G.Production R, Condensation.below G pool R p) ∧
    (Real.log (∑ p : G.Production R, m R p * Condensation.below G pool R p) -
        ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (m R p) =
      Real.log (∑ p : G.Production R, Condensation.below G pool R p) ↔ ∀ p : G.Production R, m R p
          = 1) ∧
    Real.log (∑ p : G.Production R, Condensation.below G pool R p) -
        ((∑ p : G.Production R, Real.negMulLog (G.diversityRows pool m R p)) +
          ∑ p : G.Production R, G.diversityRows pool m R p * Real.log (Condensation.below G pool R
              p)) =
      ∑ p : G.Production R, G.diversityRows pool m R p *
        Real.log (G.diversityRows pool m R p /
          (Condensation.below G pool R p / ∑ q : G.Production R, Condensation.below G pool R q)) ∧
    ∀ Q : G.Production R → ℝ, (∀ p, 0 < Q p) → ∑ p, Q p = 1 →
      (∑ p, Real.negMulLog (Q p)) + ∑ p, Q p * Real.log (Condensation.below G pool R p) ≤
        (∑ p, Real.negMulLog (G.diversityRows pool G.equalShares R p)) +
          ∑ p, G.diversityRows pool G.equalShares R p * Real.log (Condensation.below G pool R p) ∧
      ((∑ p, Real.negMulLog (Q p)) + ∑ p, Q p * Real.log (Condensation.below G pool R p) =
          (∑ p, Real.negMulLog (G.diversityRows pool G.equalShares R p)) +
            ∑ p, G.diversityRows pool G.equalShares R p *
              Real.log (Condensation.below G pool R p) →
        ∀ p, Q p = G.diversityRows pool G.equalShares R p) :=
  ⟨G.rowEntropy_add_eq_of_isAllExit hG hpool hm hR,
    G.log_sum_mul_below_sub_le_of_isAllExit hG hpool hm hR,
    G.log_sum_mul_below_sub_eq_iff_of_isAllExit hG hpool hm hR,
    G.log_sum_below_sub_rowEntropy_add_eq hG hpool hm R,
    G.rowScore_le_equalShares_of_isAllExit hG hpool hR⟩

/-- **The log-diversity at an all-exit rule, at the Diversity field.** With the shares equal to one
at every rule strictly below `R`, the log-diversity of the cut law at `R` is the score `ln Σ_p m_p
b(p) − Σ_p P ln m_p`, with `b` the count below at the Diversity field. Here `G` is productive and
`m` a share vector. -/
theorem log_exportMap_diversityExportVector_eq_of_isAllExit (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsShareVector m) {R : V} (hR : Condensation.IsAllExit G R)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R → ∀ q : G.Production S, m S q = 1) :
    Real.log (G.exportMap m G.diversityExportVector R) =
      Real.log (∑ p : G.Production R, m R p * Condensation.below G G.diversityExportVector R p) -
        ∑ p : G.Production R, G.diversityRows G.diversityExportVector m R p * Real.log (m R p) := by
  have hpool : ∀ S, 0 < G.diversityExportVector S := G.diversityExportVector_pos
  have hg : ∀ p : G.Production R, G.stayGain G.diversityExportVector m R p = 0 := fun p => by
    rw [stayGain_apply, G.diversityProdCharge_eq_charge_of_isExit _ m (hR p),
      div_self (Condensation.charge_pos G _ hpool R p).ne', Real.log_one]
  have hz : ∑ S ∈ Condensation.component G R, G.diversityMean G.diversityExportVector m R S *
      Real.log (G.exportMap m G.diversityExportVector S) = 0 :=
    Finset.sum_eq_zero fun S hS => by
      rw [diversityMean_apply, Finset.sum_eq_zero fun p _ => by
        rw [G.mult_eq_zero_of_isAllExit hR p hS, Nat.cast_zero, mul_zero], zero_mul]
  have h := G.log_exportMap_eq_split hG hpool hm R
  rw [G.mismatch_diversityExportVector_eq_zero m R hbelow, hz,
    G.walkCount_diversityChargedLfp_eq_sum_mul_below hG hpool hm hR] at h
  simp only [hg, mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

/-- **The diversity at an all-exit rule is at most the count below.** With the shares equal to one
at every rule other than `R`, priced at the Diversity field, the diversity at `R` is at most `Σ_p
b(p)`, with equality iff `m ≡ 1` on `R`. Here `G` is productive and `m` a share vector. -/
theorem exportMap_diversityExportVector_le_of_isAllExit (hG : G.Productive)
    (m : G.ProdFun) (hm : G.IsShareVector m) (R : V) (hR : Condensation.IsAllExit G R)
    (hoff : ∀ S, S ≠ R → ∀ q : G.Production S, m S q = 1) :
    G.exportMap m G.diversityExportVector R ≤ ∑ p : G.Production R, Condensation.below G
        G.diversityExportVector R
        p ∧
    (G.exportMap m G.diversityExportVector R = ∑ p : G.Production R, Condensation.below G
        G.diversityExportVector
        R p ↔
      ∀ p : G.Production R, m R p = 1) := by
  have hpool : ∀ S, 0 < G.diversityExportVector S := G.diversityExportVector_pos
  have hlog := G.log_exportMap_diversityExportVector_eq_of_isAllExit hG hm hR
    fun S hS => hoff S fun h => Condensation.not_strictlyBelow_self G R (h ▸ hS)
  have hE := G.exportMap_pos m G.diversityExportVector R
  have hB : 0 < ∑ p : G.Production R, Condensation.below G G.diversityExportVector R p :=
    Finset.sum_pos (fun p _ => Condensation.below_pos G _ hpool R p) (by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; exact G.n_pos R)
  refine ⟨(Real.log_le_log_iff hE hB).1 ?_, ?_⟩
  · rw [hlog]; exact G.log_sum_mul_below_sub_le_of_isAllExit hG hpool hm hR
  · rw [← G.log_sum_mul_below_sub_eq_iff_of_isAllExit hG hpool hm hR, ← hlog]
    exact ⟨fun h => by rw [h], fun h => Real.log_injOn_pos hE hB h⟩

end Skeleton

end PricedGrammars
