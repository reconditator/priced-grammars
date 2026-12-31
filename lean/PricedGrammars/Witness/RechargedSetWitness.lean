/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Solver.ChargedBracketEnclosure

/-!
# A cheapened production set that no derivation applies, and a log-sum that is not monotone

The witness skeleton has rules `R0 … R3` (`Fin 4`), with productions in the order written:
`R0 → ⟨⟩ | ⟨R0,R1⟩ | ⟨R3,R3⟩`, `R1 → ⟨R0⟩ | ⟨R2,R1⟩ | ⟨⟩`,
`R2 → ⟨R1⟩ | ⟨R3⟩ | ⟨R0,R3⟩ | ⟨R2⟩`, `R3 → ⟨R0,R1⟩ | ⟨R3,R1⟩ | ⟨R1⟩` (one cyclic component, no
traversal surcharge). A base charge in decimals sits on every production, and the cheapened set
`{R0:⟨R0,R1⟩, R1:⟨⟩, R2:⟨R3⟩, R3:⟨R0,R1⟩}` is re-charged by a factor `e > 0` (`e = exp(−z)` for a
re-charge `z`). The module shows, at every re-charge, that the grammar is admissible at `R0` and
that the cheapened set is the production set of no derivation; and, at equal shares, it certifies
the sign pattern of the sum `L(z) = Σ ln P_z(q)` of the log-probabilities of the cheapened
productions and the fall of `P_z(⟨R3⟩|R2)` at the five re-charges `z = 0, 1, 2, 4, 8`.

So cheapening a set of productions need not raise the sum of their log-probabilities monotonically,
nor raise each cheapened production's probability (`RechargedSetWitness.chart_two_one_falls`).

## Main definitions

* `RechargedSetWitness.skeleton` — the four-rule skeleton.
* `RechargedSetWitness.IsCheapened` — membership in the cheapened production set.
* `RechargedSetWitness.chargeAt` — the base charge with the cheapened set multiplied by `e`.

## Main results

* `RechargedSetWitness.isAdmissibleGrammar` — at every factor `e > 0` the grammar is admissible
  at `R0` (every rule reachable from `R0`, productive, positive charge).
* `RechargedSetWitness.not_forall_mem_uses_iff_isCheapened` — no derivation, from any rule,
  applies exactly the cheapened productions: a derivation applying only cheapened productions
  never applies `R0 → ⟨R0,R1⟩`, which the set contains.
* `RechargedSetWitness.isAdmissibleGrammar_and_not_forall_uses` — both statements together, at
  the re-charges `e = exp(−z)`, `z ∈ ℝ`.
* `RechargedSetWitness.chart_bracket` — at equal shares, a subsolution at a positive factor
  `e_lo ≤ e` and a supersolution at a factor `e_hi ≥ e` bound every row of the chart at `e` by the
  bracket rows read at `e_hi` (below) and `e_lo` (above).
* `RechargedSetWitness.chart_rows_zero` … `RechargedSetWitness.chart_rows_eight` — rational
  bounds on the four cheapened rows of the chart at `z = 0, 1, 2, 4, 8`, at equal shares.
* `RechargedSetWitness.logSum_chart_not_monotone` — at equal shares,
  `L(0) < L(1) < L(2)`, `L(4) < L(2)`, `L(8) < L(4)`, `L(0) < L(4)` and `L(0) < L(8)`.
* `RechargedSetWitness.chart_two_one_falls` — at equal shares,
  `P_8(⟨R3⟩|R2) < P_4 < P_2 < P_1 < P_0`, although `R2 → ⟨R3⟩` is cheapened.
* `RechargedSetWitness.logSum_chart_values`, `RechargedSetWitness.chart_two_one_values` — the two
  sequences to two and to four decimals.

## Modeling decisions

The chart is `Skeleton.chart` at the charge `chargeAt e` and the equal shares: the pricing output at
the solved charges. No closed form of the solved charges of this cyclic grammar is used, so every
numerical statement is certified by a bracket: rational sub- and supersolutions of the charged
operator at rational factors `e_lo ≤ exp(−z) ≤ e_hi` (the bounds on `exp(−z)` come from the
nine-digit bounds on `exp 1`), carried to the charge `chargeAt (exp(−z))` by monotonicity of the
operator in the charge, then to the solve by the comparison of a subsolution with a supersolution,
then to the rows by the bracket enclosure of the pricing output. A comparison of two log-sums is
read as a comparison of the products of the row bounds. The productions are numbered in the order
written; a production of `R` is an element of `Fin 3` (`Fin 4` at `R2`).

## Scope

This is a labelled witness on one skeleton with one base charge: it exhibits a cheapened set that
is no derivation's production set and whose log-sum is not monotone in the re-charge, and it
claims nothing about other grammars. The numerical statements are read only at the five
re-charges `z = 0, 1, 2, 4, 8` and only at equal shares; the module does not claim monotonicity or
its failure between these points, nor any closed form of the solved charges.

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace RechargedSetWitness

open Skeleton

/-- The witness skeleton: `R0 → ⟨⟩ | ⟨R0,R1⟩ | ⟨R3,R3⟩`, `R1 → ⟨R0⟩ | ⟨R2,R1⟩ | ⟨⟩`,
`R2 → ⟨R1⟩ | ⟨R3⟩ | ⟨R0,R3⟩ | ⟨R2⟩`, `R3 → ⟨R0,R1⟩ | ⟨R3,R1⟩ | ⟨R1⟩`, productions numbered in
the order written. -/
abbrev skeleton : Skeleton (Fin 4) where
  Production := fun R => Fin (if R = 2 then 4 else 3)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    (match R.val, p.val with
      | 0, 1 => [0, 1] | 0, 2 => [3, 3]
      | 1, 0 => [0] | 1, 1 => [2, 1]
      | 2, 0 => [1] | 2, 1 => [3] | 2, 2 => [0, 3] | 2, 3 => [2]
      | 3, 0 => [0, 1] | 3, 1 => [3, 1] | 3, 2 => [1]
      | _, _ => ([] : List (Fin 4))).count S
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The cheapened production set of the witness, `{R0:⟨R0,R1⟩, R1:⟨⟩, R2:⟨R3⟩, R3:⟨R0,R1⟩}`. -/
abbrev IsCheapened (R : Fin 4) (p : skeleton.Production R) : Prop :=
  (R.val, p.val) ∈ [(0, 1), (1, 2), (2, 1), (3, 0)]

/-- The base charge of the witness, `(1.09, 5.97, 0.64)` at `R0`, `(3.01, 4.53, 1.25)` at `R1`,
`(0.175, 0.52, 0.17, 5.6)` at `R2` and `(0.51, 0.49, 1.56)` at `R3`, with every production of the
cheapened set multiplied by the factor `e`; the re-charge `z` is the factor `e = exp(−z)`. -/
noncomputable abbrev chargeAt (e : ℝ) : skeleton.ProdFun :=
  fun R p =>
    (if IsCheapened R p then e else 1) *
      (match R.val, p.val with
        | 0, 0 => 109 / 100 | 0, 1 => 597 / 100 | 0, 2 => 64 / 100
        | 1, 0 => 301 / 100 | 1, 1 => 453 / 100 | 1, 2 => 125 / 100
        | 2, 0 => 175 / 1000 | 2, 1 => 52 / 100 | 2, 2 => 17 / 100 | 2, 3 => 56 / 10
        | 3, 0 => 51 / 100 | 3, 1 => 49 / 100 | 3, 2 => 156 / 100
        | _, _ => 1)

/-- At a positive factor the charge of the witness is positive on every production. -/
lemma chargeAt_pos {e : ℝ} (he : 0 < e) : skeleton.IsPositiveCharge (chargeAt e) := by
  intro R p
  refine mul_pos (by split_ifs <;> positivity) ?_
  split <;> norm_num

/-- The charge of the witness is monotone in the factor. -/
lemma chargeAt_mono {e e' : ℝ} (h : e ≤ e') : chargeAt e ≤ chargeAt e' := by
  intro R p
  refine mul_le_mul_of_nonneg_right (by split_ifs <;> simp [h]) ?_
  split <;> norm_num

/-- The term of a production in the charged operator of the witness at the factor `e` and equal
shares, from its charge and its four reference counts. -/
lemma equalShares_mul_inv_prodCharge (e : ℝ) (y : Fin 4 → ℝ) {R : Fin 4}
    (p : skeleton.Production R) {c d : ℝ} (k₀ k₁ k₂ k₃ : ℕ) (hc : chargeAt e R p = c)
    (h₀ : skeleton.mult R p 0 = k₀) (h₁ : skeleton.mult R p 1 = k₁)
    (h₂ : skeleton.mult R p 2 = k₂) (h₃ : skeleton.mult R p 3 = k₃)
    (hd : c + (k₀ * y 0 + k₁ * y 1 + k₂ * y 2 + k₃ * y 3) = d) :
    skeleton.equalShares R p * (skeleton.prodCharge (chargeAt e) y p)⁻¹ = d⁻¹ := by
  rw [prodCharge, Fin.sum_univ_four, hc, h₀, h₁, h₂, h₃, hd]
  exact one_mul _

/-- **The charged operator of the witness at the factor `e` and equal shares**, written out at the
four rules. -/
lemma chargedPhiAtShares_eq (e : ℝ) (y : Fin 4 → ℝ) :
    skeleton.chargedPhiAtShares (chargeAt e) skeleton.equalShares y =
      ![3 / ((109 / 100)⁻¹ + (e * (597 / 100) + y 0 + y 1)⁻¹ + (64 / 100 + 2 * y 3)⁻¹),
        3 / ((301 / 100 + y 0)⁻¹ + (453 / 100 + y 2 + y 1)⁻¹ + (e * (125 / 100))⁻¹),
        4 / ((175 / 1000 + y 1)⁻¹ + (e * (52 / 100) + y 3)⁻¹ + (17 / 100 + y 0 + y 3)⁻¹ +
          (56 / 10 + y 2)⁻¹),
        3 / ((e * (51 / 100) + y 0 + y 1)⁻¹ + (49 / 100 + y 3 + y 1)⁻¹ +
          (156 / 100 + y 1)⁻¹)] := by
  have key := @equalShares_mul_inv_prodCharge e y
  funext R
  fin_cases R
  · refine congrArg (3 / ·) ((Fin.sum_univ_three _).trans (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_))
    · exact key (R := 0) (0 : Fin 3) (c := 1 * (109 / 100)) 0 0 0 0 rfl rfl rfl rfl rfl
        (by push_cast; ring)
    · exact key (R := 0) (1 : Fin 3) (c := e * (597 / 100)) 1 1 0 0 rfl rfl rfl rfl rfl
        (by push_cast; ring)
    · exact key (R := 0) (2 : Fin 3) (c := 1 * (64 / 100)) 0 0 0 2 rfl rfl rfl rfl rfl
        (by push_cast; ring)
  · refine congrArg (3 / ·) ((Fin.sum_univ_three _).trans (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_))
    · exact key (R := 1) (0 : Fin 3) (c := 1 * (301 / 100)) 1 0 0 0 rfl rfl rfl rfl rfl
        (by push_cast; ring)
    · exact key (R := 1) (1 : Fin 3) (c := 1 * (453 / 100)) 0 1 1 0 rfl rfl rfl rfl rfl
        (by push_cast; ring)
    · exact key (R := 1) (2 : Fin 3) (c := e * (125 / 100)) 0 0 0 0 rfl rfl rfl rfl rfl
        (by push_cast; ring)
  · refine congrArg (4 / ·) ((Fin.sum_univ_four _).trans
      (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_))
    · exact key (R := 2) (0 : Fin 4) (c := 1 * (175 / 1000)) 0 1 0 0 rfl rfl rfl rfl rfl
        (by push_cast; ring)
    · exact key (R := 2) (1 : Fin 4) (c := e * (52 / 100)) 0 0 0 1 rfl rfl rfl rfl rfl
        (by push_cast; ring)
    · exact key (R := 2) (2 : Fin 4) (c := 1 * (17 / 100)) 1 0 0 1 rfl rfl rfl rfl rfl
        (by push_cast; ring)
    · exact key (R := 2) (3 : Fin 4) (c := 1 * (56 / 10)) 0 0 1 0 rfl rfl rfl rfl rfl
        (by push_cast; ring)
  · refine congrArg (3 / ·) ((Fin.sum_univ_three _).trans (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_))
    · exact key (R := 3) (0 : Fin 3) (c := e * (51 / 100)) 1 1 0 0 rfl rfl rfl rfl rfl
        (by push_cast; ring)
    · exact key (R := 3) (1 : Fin 3) (c := 1 * (49 / 100)) 0 1 0 1 rfl rfl rfl rfl rfl
        (by push_cast; ring)
    · exact key (R := 3) (2 : Fin 3) (c := 1 * (156 / 100)) 0 1 0 0 rfl rfl rfl rfl rfl
        (by push_cast; ring)

/-- The charged operator of the witness at the factor `e` and equal shares, at `R0`. -/
lemma chargedPhiAtShares_rule_zero (e : ℝ) (y : Fin 4 → ℝ) :
    skeleton.chargedPhiAtShares (chargeAt e) skeleton.equalShares y 0 =
      3 / ((109 / 100)⁻¹ + (e * (597 / 100) + y 0 + y 1)⁻¹ + (64 / 100 + 2 * y 3)⁻¹) :=
  congrFun (chargedPhiAtShares_eq e y) 0

/-- The charged operator of the witness at the factor `e` and equal shares, at `R1`. -/
lemma chargedPhiAtShares_rule_one (e : ℝ) (y : Fin 4 → ℝ) :
    skeleton.chargedPhiAtShares (chargeAt e) skeleton.equalShares y 1 =
      3 / ((301 / 100 + y 0)⁻¹ + (453 / 100 + y 2 + y 1)⁻¹ + (e * (125 / 100))⁻¹) :=
  congrFun (chargedPhiAtShares_eq e y) 1

/-- The charged operator of the witness at the factor `e` and equal shares, at `R2`. -/
lemma chargedPhiAtShares_rule_two (e : ℝ) (y : Fin 4 → ℝ) :
    skeleton.chargedPhiAtShares (chargeAt e) skeleton.equalShares y 2 =
      4 / ((175 / 1000 + y 1)⁻¹ + (e * (52 / 100) + y 3)⁻¹ + (17 / 100 + y 0 + y 3)⁻¹ +
        (56 / 10 + y 2)⁻¹) :=
  congrFun (chargedPhiAtShares_eq e y) 2

/-- The charged operator of the witness at the factor `e` and equal shares, at `R3`. -/
lemma chargedPhiAtShares_rule_three (e : ℝ) (y : Fin 4 → ℝ) :
    skeleton.chargedPhiAtShares (chargeAt e) skeleton.equalShares y 3 =
      3 / ((e * (51 / 100) + y 0 + y 1)⁻¹ + (49 / 100 + y 3 + y 1)⁻¹ +
        (156 / 100 + y 1)⁻¹) :=
  congrFun (chargedPhiAtShares_eq e y) 3

/-- Every rule of the witness is productive. -/
lemma productive : skeleton.Productive := by
  have h1 : skeleton.IsProductive 1 :=
    IsProductive.step (G := skeleton) (R := 1) (2 : Fin 3) fun S h => by
      fin_cases S <;> simp at h
  intro R
  fin_cases R
  · exact IsProductive.step (G := skeleton) (R := 0) (0 : Fin 3) fun S h => by
      fin_cases S <;> simp at h
  · exact h1
  · exact IsProductive.step (G := skeleton) (R := 2) (0 : Fin 4) fun S h => by
      fin_cases S <;> simp_all
  · exact IsProductive.step (G := skeleton) (R := 3) (2 : Fin 3) fun S h => by
      fin_cases S <;> simp_all

/-- Every rule of the witness is reachable from `R0`. -/
lemma preconditioned : skeleton.IsPreconditioned 0 := by
  have h0 : skeleton.Reach 0 0 := CountFlow.UsedReaches.refl
  have h1 : skeleton.Reach 0 1 :=
    reach_of_reach_of_mult_ne_zero skeleton h0 (1 : Fin 3) (by simp)
  have h2 : skeleton.Reach 0 2 :=
    reach_of_reach_of_mult_ne_zero skeleton h1 (1 : Fin 3) (by simp)
  have h3 : skeleton.Reach 0 3 :=
    reach_of_reach_of_mult_ne_zero skeleton h0 (2 : Fin 3) (by simp)
  intro R
  fin_cases R
  exacts [h0, h1, h2, h3]

/-- **At every positive factor the witness is admissible at `R0`.** -/
theorem isAdmissibleGrammar {e : ℝ} (he : 0 < e) :
    skeleton.IsAdmissibleGrammar 0 (chargeAt e) :=
  ⟨preconditioned, productive, (chargeAt_pos he).isActiveCharge 0⟩

/-- A derivation of the witness applying only cheapened productions is not rooted at `R0` and never
applies `R0 → ⟨R0,R1⟩`: that production references `R0` again. -/
lemma ne_zero_and_not_mem_of_forall_isCheapened {R : Fin 4} (σ : skeleton.Derivation R) :
    (∀ u ∈ σ.uses, IsCheapened u.1 u.2) →
      R ≠ 0 ∧ (⟨0, (1 : Fin 3)⟩ : (T : Fin 4) × skeleton.Production T) ∉ σ.uses := by
  induction σ with
  | @node R p ch ih =>
    intro hall
    have hsub : ∀ S (i : Fin (skeleton.mult R p S)) u, u ∈ (ch S i).uses →
        u ∈ (Derivation.node p ch).uses := fun S i u hu => by
      rw [Derivation.uses_node]
      exact Multiset.mem_cons_of_mem
        (Multiset.mem_sum.mpr ⟨⟨S, i⟩, Finset.mem_univ _, hu⟩)
    have hch : ∀ S (i : Fin (skeleton.mult R p S)),
        S ≠ 0 ∧ (⟨0, (1 : Fin 3)⟩ : (T : Fin 4) × skeleton.Production T) ∉ (ch S i).uses :=
      fun S i => ih S i fun u hu => hall u (hsub S i u hu)
    have hR : R ≠ 0 := by
      rintro rfl
      have hp := hall ⟨0, p⟩ (by simp)
      have hp1 : p.val = 1 := by simpa using hp
      have hm : 0 < skeleton.mult 0 p 0 := by simp [hp1]
      exact (hch 0 ⟨0, hm⟩).1 rfl
    refine ⟨hR, fun hmem => ?_⟩
    rw [Derivation.uses_node, Multiset.mem_cons] at hmem
    rcases hmem with h | h
    · exact hR (congrArg Sigma.fst h).symm
    · obtain ⟨c, -, hc⟩ := Multiset.mem_sum.mp h
      exact (hch c.1 c.2).2 hc

/-- **The cheapened set is the production set of no derivation** of the witness, from any rule. -/
theorem not_forall_mem_uses_iff_isCheapened (R : Fin 4) (τ : skeleton.Derivation R) :
    ¬ ∀ T (q : skeleton.Production T),
      ((⟨T, q⟩ : (T : Fin 4) × skeleton.Production T) ∈ τ.uses ↔ IsCheapened T q) := by
  intro h
  exact (ne_zero_and_not_mem_of_forall_isCheapened τ fun u hu => (h u.1 u.2).1 hu).2
    ((h 0 (1 : Fin 3)).2 (by simp))

/-- Bounds on `exp(−k)` from the nine-digit bounds on `exp 1`. -/
lemma exp_neg_natCast_bounds (k : ℕ) :
    (2.7182818286 ^ k)⁻¹ ≤ Real.exp (-k) ∧ Real.exp (-k) ≤ (2.7182818283 ^ k)⁻¹ := by
  rw [Real.exp_neg, ← Real.exp_one_pow]
  have h0 : (0 : ℝ) < 2.7182818283 := by norm_num
  exact ⟨inv_anti₀ (pow_pos (Real.exp_pos 1) k) (pow_le_pow_left₀ (Real.exp_pos 1).le
      Real.exp_one_lt_d9.le k),
    inv_anti₀ (pow_pos h0 k) (pow_le_pow_left₀ h0.le Real.exp_one_gt_d9.le k)⟩

/-- Nonnegative numbers that satisfy the subsolution inequality rule by rule form a subsolution of
the charged operator of the witness at a factor `e` and equal shares. -/
lemma isSubsolution_vec {e a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h0 : a ≤ 3 / ((109 / 100)⁻¹ + (e * (597 / 100) + a + b)⁻¹ + (64 / 100 + 2 * d)⁻¹))
    (h1 : b ≤ 3 / ((301 / 100 + a)⁻¹ + (453 / 100 + c + b)⁻¹ + (e * (125 / 100))⁻¹))
    (h2 : c ≤ 4 / ((175 / 1000 + b)⁻¹ + (e * (52 / 100) + d)⁻¹ + (17 / 100 + a + d)⁻¹ +
        (56 / 10 + c)⁻¹))
    (h3 : d ≤ 3 / ((e * (51 / 100) + a + b)⁻¹ + (49 / 100 + d + b)⁻¹ + (156 / 100 + b)⁻¹)) :
    skeleton.IsSubsolution (chargeAt e) skeleton.equalShares ![a, b, c, d] := by
  refine ⟨fun R => by fin_cases R <;> assumption, fun R => ?_⟩
  fin_cases R
  · exact h0.trans_eq (chargedPhiAtShares_rule_zero e ![a, b, c, d]).symm
  · exact h1.trans_eq (chargedPhiAtShares_rule_one e ![a, b, c, d]).symm
  · exact h2.trans_eq (chargedPhiAtShares_rule_two e ![a, b, c, d]).symm
  · exact h3.trans_eq (chargedPhiAtShares_rule_three e ![a, b, c, d]).symm

/-- Nonnegative numbers that satisfy the supersolution inequality rule by rule form a supersolution
of the charged operator of the witness at a factor `e` and equal shares. -/
lemma isSupersolution_vec {e a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h0 : 3 / ((109 / 100)⁻¹ + (e * (597 / 100) + a + b)⁻¹ + (64 / 100 + 2 * d)⁻¹) ≤ a)
    (h1 : 3 / ((301 / 100 + a)⁻¹ + (453 / 100 + c + b)⁻¹ + (e * (125 / 100))⁻¹) ≤ b)
    (h2 : 4 / ((175 / 1000 + b)⁻¹ + (e * (52 / 100) + d)⁻¹ + (17 / 100 + a + d)⁻¹ +
        (56 / 10 + c)⁻¹) ≤ c)
    (h3 : 3 / ((e * (51 / 100) + a + b)⁻¹ + (49 / 100 + d + b)⁻¹ + (156 / 100 + b)⁻¹) ≤ d) :
    skeleton.IsSupersolution (chargeAt e) skeleton.equalShares ![a, b, c, d] := by
  refine ⟨fun R => by fin_cases R <;> assumption, fun R => ?_⟩
  fin_cases R
  · exact (chargedPhiAtShares_rule_zero e ![a, b, c, d]).trans_le h0
  · exact (chargedPhiAtShares_rule_one e ![a, b, c, d]).trans_le h1
  · exact (chargedPhiAtShares_rule_two e ![a, b, c, d]).trans_le h2
  · exact (chargedPhiAtShares_rule_three e ![a, b, c, d]).trans_le h3

/-- **A bracket at two factors encloses the chart.** On the witness at equal shares, a subsolution
at a positive factor `e_lo ≤ e` and a supersolution at a factor `e_hi ≥ e` bound every row of the
chart at `e` between the lower bracket row read at `e_hi` and the upper bracket row read at `e_lo`.
-/
theorem chart_bracket {e eLo eHi : ℝ} (hlo : 0 < eLo) (h1 : eLo ≤ e) (h2 : e ≤ eHi)
    {Γlo Γhi : Fin 4 → ℝ}
    (hsub : skeleton.IsSubsolution (chargeAt eLo) skeleton.equalShares Γlo)
    (hsup : skeleton.IsSupersolution (chargeAt eHi) skeleton.equalShares Γhi)
    (R : Fin 4) (p : skeleton.Production R) :
    skeleton.bracketLower (chargeAt eHi) skeleton.equalShares Γlo Γhi R p ≤
        skeleton.chart (chargeAt e) skeleton.equalShares R p ∧
      skeleton.chart (chargeAt e) skeleton.equalShares R p ≤
        skeleton.bracketUpper (chargeAt eLo) skeleton.equalShares Γlo Γhi R p := by
  have hγ := chargeAt_pos (hlo.trans_le h1)
  have hm : skeleton.IsUnnormalizedShares skeleton.equalShares := isShareVector_equalShares.1
  have hsub' := ChargedSolveBracket.isSubsolution_of_charge_le (chargeAt_pos hlo) hm
    (chargeAt_mono h1) hsub
  have hsup' := ChargedSolveBracket.isSupersolution_of_charge_le hγ hm (chargeAt_mono h2) hsup
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm
    productive
  have hl := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hsub'
    hfix.isSupersolution
  have hh := ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm
    hfix.isSubsolution hsup'
  have hn : (0 : ℝ) < skeleton.n R := Nat.cast_pos.mpr (skeleton.n_pos R)
  rw [chart_eq]
  constructor
  · refine le_trans ?_ (bracketLower_le_pricingOutput hγ hm hsub.1 hl hh R p)
    simp only [bracketLower_apply]
    exact div_le_div_of_nonneg_left (mul_nonneg (hm R p).le (hsub.1 R))
      (mul_pos hn (prodCharge_pos_of_pos_charge hγ hsup.1 p))
      (mul_le_mul_of_nonneg_left (prodCharge_mono_charge (chargeAt_mono h2) Γhi p) hn.le)
  · refine (pricingOutput_le_bracketUpper hγ hm hsub.1 hl hh R p).trans ?_
    simp only [bracketUpper_apply]
    exact div_le_div_of_nonneg_left (mul_nonneg (hm R p).le (hsup.1 R))
      (mul_pos hn (prodCharge_pos_of_pos_charge (chargeAt_pos hlo) hsub.1 p))
      (mul_le_mul_of_nonneg_left (prodCharge_mono_charge (chargeAt_mono h1) Γlo p) hn.le)

/-- On the witness at the factor `e`, the production charge of `R0 → ⟨R0,R1⟩`. -/
lemma prodCharge_zero_one (e : ℝ) (y : Fin 4 → ℝ) :
    skeleton.prodCharge (chargeAt e) y (R := 0) (1 : Fin 3) = e * (597 / 100) + y 0 + y 1 := by
  simp [prodCharge, Fin.sum_univ_succ]
  ring

/-- On the witness at the factor `e`, the production charge of `R1 → ⟨⟩`. -/
lemma prodCharge_one_two (e : ℝ) (y : Fin 4 → ℝ) :
    skeleton.prodCharge (chargeAt e) y (R := 1) (2 : Fin 3) = e * (125 / 100) := by
  simp [prodCharge]

/-- On the witness at the factor `e`, the production charge of `R2 → ⟨R3⟩`. -/
lemma prodCharge_two_one (e : ℝ) (y : Fin 4 → ℝ) :
    skeleton.prodCharge (chargeAt e) y (R := 2) (1 : Fin 4) = e * (52 / 100) + y 3 := by
  simp [prodCharge, Fin.sum_univ_succ]

/-- On the witness at the factor `e`, the production charge of `R3 → ⟨R0,R1⟩`. -/
lemma prodCharge_three_zero (e : ℝ) (y : Fin 4 → ℝ) :
    skeleton.prodCharge (chargeAt e) y (R := 3) (0 : Fin 3) = e * (51 / 100) + y 0 + y 1 := by
  simp [prodCharge, Fin.sum_univ_succ]
  ring

/-- Certified bounds on the four cheapened rows of the chart at the re-charge `z = 0` and equal
shares on the witness. -/
theorem chart_rows_zero :
    0.07964262 ≤
        skeleton.chart (chargeAt (Real.exp (-0))) skeleton.equalShares 0 (1 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-0))) skeleton.equalShares 0 (1 : Fin 3) ≤
        0.07964286 ∧
      0.7631862 ≤
        skeleton.chart (chargeAt (Real.exp (-0))) skeleton.equalShares 1 (2 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-0))) skeleton.equalShares 1 (2 : Fin 3) ≤
        0.7631878 ∧
      0.2237233 ≤
        skeleton.chart (chargeAt (Real.exp (-0))) skeleton.equalShares 2 (1 : Fin 4) ∧
      skeleton.chart (chargeAt (Real.exp (-0))) skeleton.equalShares 2 (1 : Fin 4) ≤
        0.2237243 ∧
      0.3286751 ≤
        skeleton.chart (chargeAt (Real.exp (-0))) skeleton.equalShares 3 (0 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-0))) skeleton.equalShares 3 (0 : Fin 3) ≤
        0.3286765 := by
  have hl : (1 : ℝ) ≤ Real.exp (-0) := by simp
  have hh : Real.exp (-0) ≤ 1 := by simp
  have hsub := isSubsolution_vec (e := 1)
    (a := 2.77266919) (b := 2.86194849)
    (c := 5.88730207) (d := 6.05876132) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsup := isSupersolution_vec (e := 1)
    (a := 2.77267475) (b := 2.86195423)
    (c := 5.88731385) (d := 6.05877345) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := chart_bracket (by norm_num) hl hh hsub hsup
  refine ⟨(hb 0 (1 : Fin 3)).1.trans' ?_, (hb 0 (1 : Fin 3)).2.trans ?_,
    (hb 1 (2 : Fin 3)).1.trans' ?_, (hb 1 (2 : Fin 3)).2.trans ?_,
    (hb 2 (1 : Fin 4)).1.trans' ?_, (hb 2 (1 : Fin 4)).2.trans ?_,
    (hb 3 (0 : Fin 3)).1.trans' ?_, (hb 3 (0 : Fin 3)).2.trans ?_⟩ <;>
    norm_num [bracketLower_apply, bracketUpper_apply, prodCharge_zero_one, prodCharge_one_two,
      prodCharge_two_one, prodCharge_three_zero, equalShares, unitCharge,
      show skeleton.n 0 = 3 from rfl, show skeleton.n 1 = 3 from rfl,
      show skeleton.n 2 = 4 from rfl, show skeleton.n 3 = 3 from rfl, Matrix.cons_val_two,
      Matrix.cons_val_three]

/-- Certified bounds on the four cheapened rows of the chart at the re-charge `z = 1` and equal
shares on the witness. -/
theorem chart_rows_one :
    0.1402735 ≤
        skeleton.chart (chargeAt (Real.exp (-1))) skeleton.equalShares 0 (1 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-1))) skeleton.equalShares 0 (1 : Fin 3) ≤
        0.1402741 ∧
      0.8809894 ≤
        skeleton.chart (chargeAt (Real.exp (-1))) skeleton.equalShares 1 (2 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-1))) skeleton.equalShares 1 (2 : Fin 3) ≤
        0.8809913 ∧
      0.2044338 ≤
        skeleton.chart (chargeAt (Real.exp (-1))) skeleton.equalShares 2 (1 : Fin 4) ∧
      skeleton.chart (chargeAt (Real.exp (-1))) skeleton.equalShares 2 (1 : Fin 4) ≤
        0.2044347 ∧
      0.3214279 ≤
        skeleton.chart (chargeAt (Real.exp (-1))) skeleton.equalShares 3 (0 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-1))) skeleton.equalShares 3 (0 : Fin 3) ≤
        0.3214292 := by
  have h := exp_neg_natCast_bounds 1
  simp only [Nat.cast_one] at h
  have hl : (0.36787944 : ℝ) ≤ Real.exp (-1) := le_trans (by norm_num) h.1
  have hh : Real.exp (-1) ≤ 0.36787945 := h.2.trans (by norm_num)
  have hsub := isSubsolution_vec (e := 0.36787944)
    (a := 2.47881411) (b := 1.2153672)
    (c := 3.21735344) (d := 3.74316365) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsup := isSupersolution_vec (e := 0.36787945)
    (a := 2.47881909) (b := 1.21536967)
    (c := 3.21735994) (d := 3.74317118) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := chart_bracket (by norm_num) hl hh hsub hsup
  refine ⟨(hb 0 (1 : Fin 3)).1.trans' ?_, (hb 0 (1 : Fin 3)).2.trans ?_,
    (hb 1 (2 : Fin 3)).1.trans' ?_, (hb 1 (2 : Fin 3)).2.trans ?_,
    (hb 2 (1 : Fin 4)).1.trans' ?_, (hb 2 (1 : Fin 4)).2.trans ?_,
    (hb 3 (0 : Fin 3)).1.trans' ?_, (hb 3 (0 : Fin 3)).2.trans ?_⟩ <;>
    norm_num [bracketLower_apply, bracketUpper_apply, prodCharge_zero_one, prodCharge_one_two,
      prodCharge_two_one, prodCharge_three_zero, equalShares, unitCharge,
      show skeleton.n 0 = 3 from rfl, show skeleton.n 1 = 3 from rfl,
      show skeleton.n 2 = 4 from rfl, show skeleton.n 3 = 3 from rfl, Matrix.cons_val_two,
      Matrix.cons_val_three]

/-- Certified bounds on the four cheapened rows of the chart at the re-charge `z = 2` and equal
shares on the witness. -/
theorem chart_rows_two :
    0.2096679 ≤
        skeleton.chart (chargeAt (Real.exp (-2))) skeleton.equalShares 0 (1 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-2))) skeleton.equalShares 0 (1 : Fin 3) ≤
        0.2096688 ∧
      0.9456822 ≤
        skeleton.chart (chargeAt (Real.exp (-2))) skeleton.equalShares 1 (2 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-2))) skeleton.equalShares 1 (2 : Fin 3) ≤
        0.9456844 ∧
      0.1649207 ≤
        skeleton.chart (chargeAt (Real.exp (-2))) skeleton.equalShares 2 (1 : Fin 4) ∧
      skeleton.chart (chargeAt (Real.exp (-2))) skeleton.equalShares 2 (1 : Fin 4) ≤
        0.1649215 ∧
      0.3231459 ≤
        skeleton.chart (chargeAt (Real.exp (-2))) skeleton.equalShares 3 (0 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-2))) skeleton.equalShares 3 (0 : Fin 3) ≤
        0.3231473 := by
  have h := exp_neg_natCast_bounds 2
  simp only [Nat.cast_ofNat] at h
  have hl : (0.13533528 : ℝ) ≤ Real.exp (-2) := le_trans (by norm_num) h.1
  have hh : Real.exp (-2) ≤ 0.13533529 := h.2.trans (by norm_num)
  have hsub := isSubsolution_vec (e := 0.13533528)
    (a := 2.18356222) (b := 0.479940706)
    (c := 1.7939405) (d := 2.64901737) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsup := isSupersolution_vec (e := 0.13533529)
    (a := 2.18356661) (b := 0.479941701)
    (c := 1.79394417) (d := 2.64902273) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := chart_bracket (by norm_num) hl hh hsub hsup
  refine ⟨(hb 0 (1 : Fin 3)).1.trans' ?_, (hb 0 (1 : Fin 3)).2.trans ?_,
    (hb 1 (2 : Fin 3)).1.trans' ?_, (hb 1 (2 : Fin 3)).2.trans ?_,
    (hb 2 (1 : Fin 4)).1.trans' ?_, (hb 2 (1 : Fin 4)).2.trans ?_,
    (hb 3 (0 : Fin 3)).1.trans' ?_, (hb 3 (0 : Fin 3)).2.trans ?_⟩ <;>
    norm_num [bracketLower_apply, bracketUpper_apply, prodCharge_zero_one, prodCharge_one_two,
      prodCharge_two_one, prodCharge_three_zero, equalShares, unitCharge,
      show skeleton.n 0 = 3 from rfl, show skeleton.n 1 = 3 from rfl,
      show skeleton.n 2 = 4 from rfl, show skeleton.n 3 = 3 from rfl, Matrix.cons_val_two,
      Matrix.cons_val_three]

/-- Certified bounds on the four cheapened rows of the chart at the re-charge `z = 4` and equal
shares on the witness. -/
theorem chart_rows_four :
    0.3039617 ≤
        skeleton.chart (chargeAt (Real.exp (-4))) skeleton.equalShares 0 (1 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-4))) skeleton.equalShares 0 (1 : Fin 3) ≤
        0.3039633 ∧
      0.9911038 ≤
        skeleton.chart (chargeAt (Real.exp (-4))) skeleton.equalShares 1 (2 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-4))) skeleton.equalShares 1 (2 : Fin 3) ≤
        0.9911166 ∧
      0.1011762 ≤
        skeleton.chart (chargeAt (Real.exp (-4))) skeleton.equalShares 2 (1 : Fin 4) ∧
      skeleton.chart (chargeAt (Real.exp (-4))) skeleton.equalShares 2 (1 : Fin 4) ≤
        0.1011769 ∧
      0.340498 ≤
        skeleton.chart (chargeAt (Real.exp (-4))) skeleton.equalShares 3 (0 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-4))) skeleton.equalShares 3 (0 : Fin 3) ≤
        0.3404998 := by
  have h := exp_neg_natCast_bounds 4
  simp only [Nat.cast_ofNat] at h
  have hl : (0.0183156 : ℝ) ≤ Real.exp (-4) := le_trans (by norm_num) h.1
  have hh : Real.exp (-4) ≤ 0.0183157 := h.2.trans (by norm_num)
  have hsub := isSubsolution_vec (e := 0.0183156)
    (a := 1.83611491) (b := 0.0680728498)
    (c := 0.794918528) (d := 1.95466349) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsup := isSupersolution_vec (e := 0.0183157)
    (a := 1.83611907) (b := 0.0680733545)
    (c := 0.794921151) (d := 1.95466812) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := chart_bracket (by norm_num) hl hh hsub hsup
  refine ⟨(hb 0 (1 : Fin 3)).1.trans' ?_, (hb 0 (1 : Fin 3)).2.trans ?_,
    (hb 1 (2 : Fin 3)).1.trans' ?_, (hb 1 (2 : Fin 3)).2.trans ?_,
    (hb 2 (1 : Fin 4)).1.trans' ?_, (hb 2 (1 : Fin 4)).2.trans ?_,
    (hb 3 (0 : Fin 3)).1.trans' ?_, (hb 3 (0 : Fin 3)).2.trans ?_⟩ <;>
    norm_num [bracketLower_apply, bracketUpper_apply, prodCharge_zero_one, prodCharge_one_two,
      prodCharge_two_one, prodCharge_three_zero, equalShares, unitCharge,
      show skeleton.n 0 = 3 from rfl, show skeleton.n 1 = 3 from rfl,
      show skeleton.n 2 = 4 from rfl, show skeleton.n 3 = 3 from rfl, Matrix.cons_val_two,
      Matrix.cons_val_three]

/-- Certified bounds on the four cheapened rows of the chart at the re-charge `z = 8` and equal
shares on the witness. -/
theorem chart_rows_eight :
    0.3327089 ≤
        skeleton.chart (chargeAt (Real.exp (-8))) skeleton.equalShares 0 (1 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-8))) skeleton.equalShares 0 (1 : Fin 3) ≤
        0.3327104 ∧
      0.999826 ≤
        skeleton.chart (chargeAt (Real.exp (-8))) skeleton.equalShares 1 (2 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-8))) skeleton.equalShares 1 (2 : Fin 3) ≤
        0.9998341 ∧
      0.08254752 ≤
        skeleton.chart (chargeAt (Real.exp (-8))) skeleton.equalShares 2 (1 : Fin 4) ∧
      skeleton.chart (chargeAt (Real.exp (-8))) skeleton.equalShares 2 (1 : Fin 4) ≤
        0.08254786 ∧
      0.3487014 ≤
        skeleton.chart (chargeAt (Real.exp (-8))) skeleton.equalShares 3 (0 : Fin 3) ∧
      skeleton.chart (chargeAt (Real.exp (-8))) skeleton.equalShares 3 (0 : Fin 3) ≤
        0.3487029 := by
  have h := exp_neg_natCast_bounds 8
  simp only [Nat.cast_ofNat] at h
  have hl : (0.000335462 : ℝ) ≤ Real.exp (-8) := le_trans (by norm_num) h.1
  have hh : Real.exp (-8) ≤ 0.000335463 := h.2.trans (by norm_num)
  have hsub := isSubsolution_vec (e := 0.000335462)
    (a := 1.73928981) (b := 0.00125776743)
    (c := 0.601327343) (d := 1.82097686) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsup := isSupersolution_vec (e := 0.000335463)
    (a := 1.73929331) (b := 0.0012577737)
    (c := 0.601328558) (d := 1.82098052) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := chart_bracket (by norm_num) hl hh hsub hsup
  refine ⟨(hb 0 (1 : Fin 3)).1.trans' ?_, (hb 0 (1 : Fin 3)).2.trans ?_,
    (hb 1 (2 : Fin 3)).1.trans' ?_, (hb 1 (2 : Fin 3)).2.trans ?_,
    (hb 2 (1 : Fin 4)).1.trans' ?_, (hb 2 (1 : Fin 4)).2.trans ?_,
    (hb 3 (0 : Fin 3)).1.trans' ?_, (hb 3 (0 : Fin 3)).2.trans ?_⟩ <;>
    norm_num [bracketLower_apply, bracketUpper_apply, prodCharge_zero_one, prodCharge_one_two,
      prodCharge_two_one, prodCharge_three_zero, equalShares, unitCharge,
      show skeleton.n 0 = 3 from rfl, show skeleton.n 1 = 3 from rfl,
      show skeleton.n 2 = 4 from rfl, show skeleton.n 3 = 3 from rfl, Matrix.cons_val_two,
      Matrix.cons_val_three]

/-- **The witness is admissible at `R0` at every re-charge, and the cheapened set is the production
set of no derivation.** -/
theorem isAdmissibleGrammar_and_not_forall_uses :
    (∀ z : ℝ, skeleton.IsAdmissibleGrammar 0 (chargeAt (Real.exp (-z)))) ∧
      ∀ R (τ : skeleton.Derivation R),
        ¬ ∀ T (q : skeleton.Production T),
          ((⟨T, q⟩ : (T : Fin 4) × skeleton.Production T) ∈ τ.uses ↔ IsCheapened T q) :=
  ⟨fun z => isAdmissibleGrammar (Real.exp_pos (-z)), not_forall_mem_uses_iff_isCheapened⟩

/-- **The log-sum over the cheapened set is not monotone in the re-charge.** On the witness at equal
shares, with `P_z` the chart at the re-charge `z`, `L(z) = Σ_q ln P_z(q)` over the four cheapened
productions satisfies `L(0) < L(1) < L(2)`, `L(4) < L(2)`, `L(8) < L(4)`, `L(0) < L(4)` and
`L(0) < L(8)`. -/
theorem logSum_chart_not_monotone :
    let L : ℝ → ℝ := fun z =>
      Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 0 (1 : Fin 3)) +
        Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 1 (2 : Fin 3)) +
        Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 2 (1 : Fin 4)) +
        Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 3 (0 : Fin 3))
    L 0 < L 1 ∧ L 1 < L 2 ∧ L 4 < L 2 ∧ L 8 < L 4 ∧ L 0 < L 4 ∧ L 0 < L 8 := by
  intro L
  have key : ∀ {x₁ x₂ x₃ x₄ u₁ u₂ u₃ u₄ l₁ l₂ l₃ l₄ y₁ y₂ y₃ y₄ : ℝ},
      0 < x₁ → x₁ ≤ u₁ → 0 < x₂ → x₂ ≤ u₂ → 0 < x₃ → x₃ ≤ u₃ → 0 < x₄ → x₄ ≤ u₄ →
      0 < l₁ → l₁ ≤ y₁ → 0 < l₂ → l₂ ≤ y₂ → 0 < l₃ → l₃ ≤ y₃ → 0 < l₄ → l₄ ≤ y₄ →
      u₁ * u₂ * u₃ * u₄ < l₁ * l₂ * l₃ * l₄ →
      Real.log x₁ + Real.log x₂ + Real.log x₃ + Real.log x₄ <
        Real.log y₁ + Real.log y₂ + Real.log y₃ + Real.log y₄ := by
    intro x₁ x₂ x₃ x₄ u₁ u₂ u₃ u₄ l₁ l₂ l₃ l₄ y₁ y₂ y₃ y₄ hx₁ hu₁ hx₂ hu₂ hx₃ hu₃ hx₄ hu₄
      hl₁ hy₁ hl₂ hy₂ hl₃ hy₃ hl₄ hy₄ h
    have hy₁' := hl₁.trans_le hy₁
    have hy₂' := hl₂.trans_le hy₂
    have hy₃' := hl₃.trans_le hy₃
    have hy₄' := hl₄.trans_le hy₄
    have hu₁' := hx₁.trans_le hu₁
    have hu₂' := hx₂.trans_le hu₂
    have hu₃' := hx₃.trans_le hu₃
    have hx : x₁ * x₂ * x₃ * x₄ ≤ u₁ * u₂ * u₃ * u₄ := by gcongr
    have hy : l₁ * l₂ * l₃ * l₄ ≤ y₁ * y₂ * y₃ * y₄ := by gcongr
    rw [← Real.log_mul hx₁.ne' hx₂.ne', ← Real.log_mul (by positivity) hx₃.ne',
      ← Real.log_mul (by positivity) hx₄.ne', ← Real.log_mul hy₁'.ne' hy₂'.ne',
      ← Real.log_mul (by positivity) hy₃'.ne', ← Real.log_mul (by positivity) hy₄'.ne']
    exact Real.log_lt_log (by positivity) (hx.trans_lt (h.trans_le hy))
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄⟩ := chart_rows_zero
  obtain ⟨c₁, d₁, c₂, d₂, c₃, d₃, c₄, d₄⟩ := chart_rows_one
  obtain ⟨e₁, f₁, e₂, f₂, e₃, f₃, e₄, f₄⟩ := chart_rows_two
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄⟩ := chart_rows_four
  obtain ⟨i₁, j₁, i₂, j₂, i₃, j₃, i₄, j₄⟩ := chart_rows_eight
  refine ⟨key (lt_of_lt_of_le (by norm_num) a₁) b₁ (lt_of_lt_of_le (by norm_num) a₂) b₂
      (lt_of_lt_of_le (by norm_num) a₃) b₃ (lt_of_lt_of_le (by norm_num) a₄) b₄
      (by norm_num) c₁ (by norm_num) c₂ (by norm_num) c₃ (by norm_num) c₄ (by norm_num),
    key (lt_of_lt_of_le (by norm_num) c₁) d₁ (lt_of_lt_of_le (by norm_num) c₂) d₂
      (lt_of_lt_of_le (by norm_num) c₃) d₃ (lt_of_lt_of_le (by norm_num) c₄) d₄
      (by norm_num) e₁ (by norm_num) e₂ (by norm_num) e₃ (by norm_num) e₄ (by norm_num),
    key (lt_of_lt_of_le (by norm_num) g₁) h₁ (lt_of_lt_of_le (by norm_num) g₂) h₂
      (lt_of_lt_of_le (by norm_num) g₃) h₃ (lt_of_lt_of_le (by norm_num) g₄) h₄
      (by norm_num) e₁ (by norm_num) e₂ (by norm_num) e₃ (by norm_num) e₄ (by norm_num),
    key (lt_of_lt_of_le (by norm_num) i₁) j₁ (lt_of_lt_of_le (by norm_num) i₂) j₂
      (lt_of_lt_of_le (by norm_num) i₃) j₃ (lt_of_lt_of_le (by norm_num) i₄) j₄
      (by norm_num) g₁ (by norm_num) g₂ (by norm_num) g₃ (by norm_num) g₄ (by norm_num),
    key (lt_of_lt_of_le (by norm_num) a₁) b₁ (lt_of_lt_of_le (by norm_num) a₂) b₂
      (lt_of_lt_of_le (by norm_num) a₃) b₃ (lt_of_lt_of_le (by norm_num) a₄) b₄
      (by norm_num) g₁ (by norm_num) g₂ (by norm_num) g₃ (by norm_num) g₄ (by norm_num),
    key (lt_of_lt_of_le (by norm_num) a₁) b₁ (lt_of_lt_of_le (by norm_num) a₂) b₂
      (lt_of_lt_of_le (by norm_num) a₃) b₃ (lt_of_lt_of_le (by norm_num) a₄) b₄
      (by norm_num) i₁ (by norm_num) i₂ (by norm_num) i₃ (by norm_num) i₄ (by norm_num)⟩

/-- **The cheapened `R2 → ⟨R3⟩` falls.** On the witness at equal shares, with `P_z` the chart at the
re-charge `z`, `P_z(⟨R3⟩|R2)` strictly decreases along `z = 0, 1, 2, 4, 8`. -/
theorem chart_two_one_falls :
    let P : ℝ → ℝ := fun z =>
      skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 2 (1 : Fin 4)
    P 1 < P 0 ∧ P 2 < P 1 ∧ P 4 < P 2 ∧ P 8 < P 4 := by
  intro P
  obtain ⟨-, -, -, -, a₃, -, -, -⟩ := chart_rows_zero
  obtain ⟨-, -, -, -, c₃, d₃, -, -⟩ := chart_rows_one
  obtain ⟨-, -, -, -, e₃, f₃, -, -⟩ := chart_rows_two
  obtain ⟨-, -, -, -, g₃, h₃, -, -⟩ := chart_rows_four
  obtain ⟨-, -, -, -, -, j₃, -, -⟩ := chart_rows_eight
  exact ⟨d₃.trans_lt (lt_of_lt_of_le (by norm_num) a₃),
    f₃.trans_lt (lt_of_lt_of_le (by norm_num) c₃),
    h₃.trans_lt (lt_of_lt_of_le (by norm_num) e₃),
    j₃.trans_lt (lt_of_lt_of_le (by norm_num) g₃)⟩

/-- A lower bound for a logarithm from a power of `2.7182818283`, a lower bound of `e`. -/
theorem neg_div_lt_log {x l : ℝ} {a b : ℕ} (hb : 0 < b) (hl : 0 < l) (hlx : l ≤ x)
    (h : 1 < 2.7182818283 ^ a * l ^ b) : -(a / b : ℝ) < Real.log x := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have h1 := Real.log_pos h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
  have h2 : Real.log 2.7182818283 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) Real.exp_one_gt_d9.le
  have h3 : (a : ℝ) * Real.log 2.7182818283 ≤ a := mul_le_of_le_one_right (Nat.cast_nonneg a) h2
  have h4 : -(a / b : ℝ) < Real.log l := by
    rw [neg_lt_iff_pos_add, ← mul_pos_iff_of_pos_right hb']
    have : (Real.log l + a / b) * b = b * Real.log l + a := by field_simp
    linarith
  exact h4.trans_le (Real.log_le_log hl hlx)

/-- An upper bound for a logarithm from a power of `2.7182818286`, an upper bound of `e`. -/
theorem log_lt_neg_div {x u : ℝ} {a b : ℕ} (hb : 0 < b) (hx : 0 < x) (hxu : x ≤ u)
    (h : 2.7182818286 ^ a * u ^ b < 1) : Real.log x < -(a / b : ℝ) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hu := hx.trans_le hxu
  have h1 := Real.log_neg (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
  have h2 : 1 ≤ Real.log 2.7182818286 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_d9.le
  have h3 : (a : ℝ) ≤ a * Real.log 2.7182818286 := le_mul_of_one_le_right (Nat.cast_nonneg a) h2
  have h4 : Real.log u < -(a / b : ℝ) := by
    rw [lt_neg_iff_add_neg]
    refine neg_of_mul_neg_left ?_ hb'.le
    have : (Real.log u + a / b) * b = b * Real.log u + a := by field_simp
    linarith
  exact (Real.log_le_log hx hxu).trans_lt h4

/-- **The log-sum over the cheapened set, to two decimals.** On the witness at equal shares, the sum
`L(z)` of the logarithms of the probabilities of the four cheapened productions at the re-charge `z`
is within `1/200` of `−5.41`, `−4.81`, `−4.55`, `−4.57`, `−4.65` at `z = 0, 1, 2, 4, 8`. -/
theorem logSum_chart_values :
    let L : ℝ → ℝ := fun z =>
      Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 0 (1 : Fin 3)) +
        Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 1 (2 : Fin 3)) +
        Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 2 (1 : Fin 4)) +
        Real.log (skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 3 (0 : Fin 3))
    |L 0 + 5.41| ≤ 1 / 200 ∧ |L 1 + 4.81| ≤ 1 / 200 ∧ |L 2 + 4.55| ≤ 1 / 200 ∧
      |L 4 + 4.57| ≤ 1 / 200 ∧ |L 8 + 4.65| ≤ 1 / 200 := by
  intro L
  have key : ∀ {x₁ x₂ x₃ x₄ u₁ u₂ u₃ u₄ l₁ l₂ l₃ l₄ : ℝ} (a b a' b' : ℕ),
      0 < b → 0 < b' → 0 < l₁ → l₁ ≤ x₁ → x₁ ≤ u₁ → 0 < l₂ → l₂ ≤ x₂ → x₂ ≤ u₂ →
      0 < l₃ → l₃ ≤ x₃ → x₃ ≤ u₃ →
      0 < l₄ → l₄ ≤ x₄ → x₄ ≤ u₄ →
      1 < 2.7182818283 ^ a * (l₁ * l₂ * l₃ * l₄) ^ b →
      2.7182818286 ^ a' * (u₁ * u₂ * u₃ * u₄) ^ b' < 1 →
      -(a / b : ℝ) < Real.log x₁ + Real.log x₂ + Real.log x₃ + Real.log x₄ ∧
        Real.log x₁ + Real.log x₂ + Real.log x₃ + Real.log x₄ < -(a' / b' : ℝ) := by
    intro x₁ x₂ x₃ x₄ u₁ u₂ u₃ u₄ l₁ l₂ l₃ l₄ a b a' b' hb hb' hl₁ h₁ k₁ hl₂ h₂ k₂ hl₃
      h₃ k₃ hl₄ h₄ k₄ hl hu
    have hx₁ := hl₁.trans_le h₁
    have hx₂ := hl₂.trans_le h₂
    have hx₃ := hl₃.trans_le h₃
    have hx₄ := hl₄.trans_le h₄
    have hu₁ := hx₁.trans_le k₁
    have hu₂ := hx₂.trans_le k₂
    have hu₃ := hx₃.trans_le k₃
    rw [← Real.log_mul hx₁.ne' hx₂.ne', ← Real.log_mul (by positivity) hx₃.ne',
      ← Real.log_mul (by positivity) hx₄.ne']
    exact ⟨neg_div_lt_log hb (by positivity) (by gcongr) hl,
      log_lt_neg_div hb' (by positivity) (by gcongr) hu⟩
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄⟩ := chart_rows_zero
  obtain ⟨c₁, d₁, c₂, d₂, c₃, d₃, c₄, d₄⟩ := chart_rows_one
  obtain ⟨e₁, f₁, e₂, f₂, e₃, f₃, e₄, f₄⟩ := chart_rows_two
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄⟩ := chart_rows_four
  obtain ⟨i₁, j₁, i₂, j₂, i₃, j₃, i₄, j₄⟩ := chart_rows_eight
  have z0 := key 92 17 119 22 (by norm_num) (by norm_num) (by norm_num)
    a₁ b₁ (by norm_num) a₂ b₂ (by norm_num) a₃ b₃
    (by norm_num) a₄ b₄ (by norm_num) (by norm_num)
  have z1 := key 130 27 77 16 (by norm_num) (by norm_num) (by norm_num)
    c₁ d₁ (by norm_num) c₂ d₂ (by norm_num) c₃ d₃
    (by norm_num) c₄ d₄ (by norm_num) (by norm_num)
  have z2 := key 132 29 50 11 (by norm_num) (by norm_num) (by norm_num)
    e₁ f₁ (by norm_num) e₂ f₂ (by norm_num) e₃ f₃
    (by norm_num) e₄ f₄ (by norm_num) (by norm_num)
  have z4 := key 32 7 105 23 (by norm_num) (by norm_num) (by norm_num)
    g₁ h₁ (by norm_num) g₂ h₂ (by norm_num) g₃ h₃
    (by norm_num) g₄ h₄ (by norm_num) (by norm_num)
  have z8 := key 93 20 79 17 (by norm_num) (by norm_num) (by norm_num)
    i₁ j₁ (by norm_num) i₂ j₂ (by norm_num) i₃ j₃
    (by norm_num) i₄ j₄ (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at z0 z1 z2 z4 z8
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩,
    abs_le.2 ⟨?_, ?_⟩⟩ <;> simp only [L] <;>
    linarith [z0.1, z0.2, z1.1, z1.2, z2.1, z2.2, z4.1, z4.2, z8.1, z8.2]

/-- **The probability of the cheapened `R2 → ⟨R3⟩`, to four decimals.** On the witness at equal
shares, at the re-charge `z`, it is within `1/20000` of `0.2237`, `0.2044`, `0.1649`, `0.1012`,
`0.0825` at `z = 0, 1, 2, 4, 8`. -/
theorem chart_two_one_values :
    let P : ℝ → ℝ := fun z =>
      skeleton.chart (chargeAt (Real.exp (-z))) skeleton.equalShares 2 (1 : Fin 4)
    |P 0 - 0.2237| ≤ 1 / 20000 ∧ |P 1 - 0.2044| ≤ 1 / 20000 ∧ |P 2 - 0.1649| ≤ 1 / 20000 ∧
      |P 4 - 0.1012| ≤ 1 / 20000 ∧ |P 8 - 0.0825| ≤ 1 / 20000 := by
  intro P
  obtain ⟨-, -, -, -, a₃, b₃, -, -⟩ := chart_rows_zero
  obtain ⟨-, -, -, -, c₃, d₃, -, -⟩ := chart_rows_one
  obtain ⟨-, -, -, -, e₃, f₃, -, -⟩ := chart_rows_two
  obtain ⟨-, -, -, -, g₃, h₃, -, -⟩ := chart_rows_four
  obtain ⟨-, -, -, -, i₃, j₃, -, -⟩ := chart_rows_eight
  simp only [P]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

end RechargedSetWitness

end PricedGrammars
