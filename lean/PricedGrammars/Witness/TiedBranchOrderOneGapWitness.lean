/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.OrderOneGap
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.SelfLoopCensus
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.Diversity.ComponentChargeGauge
import PricedGrammars.Diversity.DiversityFrozenCharge
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Witness.TiedBranchSizeWitness

/-!
# The order-one gap on a start choosing between a one-stay repeating rule and a two-stay one

On the three-rule grammar `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃`, at
rows `(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B` (any strictly positive start row),
the pressure is `𝒫(β) = max(β ln a, ln 2 + β ln(b/2))` at every order, for every `a, b ∈ (0, 1)`.
Its asymptotic slope is `max(ln a, ln(b/2))`, so the order-one gap is
`ln b − max(ln a, ln(b/2)) > 0` when `a < b` and `0` when `b ≤ a`.

The Diversity base of this grammar has the unit base's rows at `A` and `B` (the two cyclic
components `{A}` and `{B}` reference nothing outside themselves), so its rows have `b < a`.

With `B`'s exits reduced to one (`B → b₁⟨B⟩ | b₂⟨B⟩ | e`) the unit base's solved charges are
`√2` at `A` and `√3` at `B`, its rows `a = 1 − 1/√2 < b = 1 − 1/√3`, and the order-one gap is
positive.

Both cases of `Skeleton.orderOneGap_eq_zero_iff` are inhabited here: the rigid component `{A}`
turns at the rate `𝒫(1)` exactly when `b ≤ a`.

## Main results

* `TiedBranchGap.pressure_zero_eq_of_rows` — the pressure of the three-rule grammar at every
  proper, strictly positive, subcritical law with the rows above, for all `a, b ∈ (0, 1)`.
* `TiedBranchGap.orderOneGap_witness` — its order-one gap, by the sign of `b − a`.
* `TiedBranchGap.diversity_witness` — the Diversity base's rows on this grammar.
* `OneExitWitness.one_exit_witness` — the grammar with one exit at `B`: admissible, a cyclic
  component reachable, the unit base's rows with `a < b`, and a positive gap.

## Modeling decisions

* **The skeletons** are `TiedBranchWitness.skeleton` and `OneExitWitness.skeleton` (`S = 0`,
  `A = 1`, `B = 2`, productions numbered in the order written).
* **Bases are named by their rows**, which are pricing outputs (every proper, strictly positive,
  subcritical row assignment is the output of a priced grammar at every positive charge); the unit
  base is `chart unitCharge equalShares`, the Diversity base `G.diversityBase.rows`.
* **The gap is read off the two-piece pressure** by
  `Skeleton.orderOneGap_eq_of_pressure_eq_max` (in
  `PricedGrammars.DerivationLaw.Census.OrderOneGap`).

## Scope

Two concrete witness grammars, at rows of the form above (equal stays at `B`,
equal exits at `B`, the start row free).

This module is a witness: two hand-built grammars showing that both cases of
`Skeleton.orderOneGap_eq_zero_iff` occur (a zero order-one gap when `b ≤ a`, a positive one
when `a < b`); nothing here is a result about every admissible grammar.

## Tags

witness, pressure, asymptotic slope, order-one gap, unit base, Diversity base
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace TiedBranchGap

open Skeleton TiedBranchWitness

/-- **The pressure at every row pair.** On the three-rule grammar, at every proper, strictly
positive, subcritical law with rows `(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`,
`a, b ∈ (0, 1)`, the pressure from the start is `max(β ln a, ln 2 + β ln(b/2))`. -/
theorem pressure_zero_eq_of_rows {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hPsub : skeleton.IsSubcriticalLaw P)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3) (β : ℝ) :
    skeleton.pressure P 0 β =
      ((max (β * Real.log a) (Real.log 2 + β * Real.log (b / 2)) : ℝ) : EReal) := by
  obtain ⟨PG, -, hout⟩ := exists_pricedGrammar_charge_output skeleton_productive
    (γ := skeleton.unitCharge) (fun _ _ => one_pos) hPp hPpos hPsub
  have hA' : ∀ p, PG.output 1 p = if p.val = 0 then a else 1 - a := fun p => by rw [hout, hA]
  have hB' : ∀ p, PG.output 2 p = if p.val ≤ 1 then b / 2 else (1 - b) / 3 := fun p => by
    rw [hout, hB]
  have hθA' : 0 < 1 - a := by linarith
  have hθB : 0 < b / 2 := by linarith
  have hθB' : 0 < (1 - b) / 3 := by linarith
  have hq0 : 0 < PG.output 0 toOne := PG.output_pos 0 toOne
  have hq1 : 0 < PG.output 0 toTwo := PG.output_pos 0 toTwo
  have hne : ∀ x : ℝ, 0 < x → ENNReal.ofReal x ^ β ≠ 0 := fun x hx => by
    rw [ENNReal.ofReal_rpow_of_pos hx]
    exact ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos hx β)
  have hnt : ∀ x : ℝ, 0 < x → ENNReal.ofReal x ^ β ≠ ⊤ := fun x hx => by
    rw [ENNReal.ofReal_rpow_of_pos hx]
    exact ENNReal.ofReal_ne_top
  have hc₂ : (2 : ℝ≥0∞) * ENNReal.ofReal (b / 2) ^ β ≠ 0 :=
    mul_ne_zero (by norm_num) (hne _ hθB)
  have hc₂' : (2 : ℝ≥0∞) * ENNReal.ofReal (b / 2) ^ β ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (hnt _ hθB)
  have hd₂ : ENNReal.ofReal (PG.output 0 toTwo) ^ β * (3 * ENNReal.ofReal ((1 - b) / 3) ^ β)
      ≠ 0 := mul_ne_zero (hne _ hq1) (mul_ne_zero (by norm_num) (hne _ hθB'))
  have hd₂' : ENNReal.ofReal (PG.output 0 toTwo) ^ β * (3 * ENNReal.ofReal ((1 - b) / 3) ^ β)
      ≠ ⊤ := ENNReal.mul_ne_top (hnt _ hq1) (ENNReal.mul_ne_top (by norm_num) (hnt _ hθB'))
  have hlog₁ : ENNReal.log (ENNReal.ofReal a ^ β) = ((β * Real.log a : ℝ) : EReal) := by
    rw [ENNReal.log_rpow, ENNReal.log_ofReal_of_pos ha0, ← EReal.coe_mul]
  have hlog₂ : ENNReal.log ((2 : ℝ≥0∞) * ENNReal.ofReal (b / 2) ^ β)
      = ((Real.log 2 + β * Real.log (b / 2) : ℝ) : EReal) := by
    rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_ofReal_of_pos hθB,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.log_ofReal_of_pos (by norm_num),
      ← EReal.coe_mul, ← EReal.coe_add]
  rw [← hout, skeleton.pressure_eq PG.output 0 β,
    SelfLoopCensus.expGrowthSup_of_two_geometric (hne _ ha0) (hnt _ ha0)
      (mul_ne_zero (hne _ hq0) (hne _ hθA')) (ENNReal.mul_ne_top (hnt _ hq0) (hnt _ hθA'))
      hc₂ hc₂' hd₂ hd₂' (strataSum_zero_eq PG hA' hB' β),
    hlog₁, hlog₂, ← coe_max]

/-- **The order-one gap on the three-rule grammar.** At every proper, strictly positive,
subcritical law with rows `(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`,
`a, b ∈ (0, 1)`: when `a < b` the gap is `ln b − max(ln a, ln(b/2))`, positive; when `b ≤ a` it is
`0`. -/
theorem orderOneGap_witness :
    ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
      ∀ P : skeleton.ProdFun, skeleton.IsProperLaw P → skeleton.IsPositiveLaw P →
        skeleton.IsSubcriticalLaw P →
        (∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3) →
        (a < b → skeleton.orderOneGap P 0 =
            Real.log b - max (Real.log a) (Real.log (b / 2)) ∧
          0 < skeleton.orderOneGap P 0) ∧
        (b ≤ a → skeleton.orderOneGap P 0 = 0) := by
  intro a b ha0 ha1 hb0 hb1 P hPp hPpos hPsub hA hB
  have hgap := orderOneGap_eq_of_pressure_eq_max
    (pressure_zero_eq_of_rows ha0 ha1 hb0 hb1 hPp hPpos hPsub hA hB)
  have hb2 : Real.log 2 + Real.log (b / 2) = Real.log b := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    ring_nf
  rw [hb2] at hgap
  have hhalf : Real.log (b / 2) < Real.log b :=
    Real.log_lt_log (by positivity) (by linarith)
  refine ⟨fun hab => ?_, fun hba => ?_⟩
  · have hlog : Real.log a < Real.log b := Real.log_lt_log ha0 hab
    rw [max_eq_right hlog.le] at hgap
    refine ⟨hgap, ?_⟩
    rw [hgap, sub_pos]
    exact max_lt hlog hhalf
  · have hlog : Real.log b ≤ Real.log a := Real.log_le_log hb0 hba
    rw [hgap, max_eq_left hlog, max_eq_left (hhalf.le.trans hlog), sub_self]

/-- A rule of the three-rule grammar that references no other rule reaches only itself. -/
theorem reach_self_only {R S : Fin 3} (hR : ∀ (p : skeleton.Production R) (U : Fin 3), U ≠ R →
    skeleton.mult R p U = 0) (h : Condensation.ReachByStep skeleton R S) : S = R := by
  induction h with
  | single hrs =>
    obtain ⟨p, hp⟩ := hrs
    by_contra hne
    exact hp (hR p _ hne)
  | tail _ hts ih =>
    subst ih
    obtain ⟨p, hp⟩ := hts
    by_contra hne
    exact hp (hR p _ hne)

/-- The component of a rule of the three-rule grammar that references no other rule is
outside-uniform; it is the rule alone (`TiedBranchExponent.component_eq_self`). -/
theorem isOutsideUniform_component {R : Fin 3} (hR : ∀ (p : skeleton.Production R) (U : Fin 3), U ≠
    R →
    skeleton.mult R p U = 0) :
    Condensation.IsOutsideUniform skeleton (Condensation.component skeleton R) := by
  have hmem : ∀ S, S ∈ Condensation.component skeleton R ↔ S = R := fun S => by
    rw [Condensation.mem_component_iff]
    exact ⟨fun h => h.elim id fun h => reach_self_only hR h.1, Or.inl⟩
  intro T hT T' hT' p p' S hS
  obtain rfl := (hmem T).1 hT
  obtain rfl := (hmem T').1 hT'
  rw [hR p S fun h => hS ((hmem S).2 h), hR p' S fun h => hS ((hmem S).2 h)]

/-- The rule `A` of the three-rule grammar references nothing but itself. -/
theorem mult_one_ne (p : skeleton.Production 1) (U : Fin 3) (hU : U ≠ 1) : skeleton.mult 1 p U = 0
    := by
  rcases cover_one p with h | h <;> rw [Finset.mem_singleton.1 h]
  · rw [mult_stayOne, if_neg hU]
  · exact mult_exitOne U

/-- The rule `B` of the three-rule grammar references nothing but itself. -/
theorem mult_two_ne (p : skeleton.Production 2) (U : Fin 3) (hU : U ≠ 2) : skeleton.mult 2 p U = 0
    := by
  change (if _ then 1 else 0) = 0
  rw [if_neg]
  omega

/-- **The Diversity base on the three-rule grammar.** Its rows are proper, strictly positive and
subcritical; at `A` and `B` they are the unit base's (both cyclic components reference nothing
outside themselves); so they have the form `(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`
with `0 < b < a < 1`. -/
theorem diversity_witness :
    skeleton.IsProperLaw skeleton.diversityBase.rows ∧
      skeleton.IsPositiveLaw skeleton.diversityBase.rows ∧
      skeleton.IsSubcriticalLaw skeleton.diversityBase.rows ∧
      (∀ e : skeleton.Production 1, skeleton.diversityBase.rows 1 e =
        skeleton.chart skeleton.unitCharge skeleton.equalShares 1 e) ∧
      (∀ e : skeleton.Production 2, skeleton.diversityBase.rows 2 e =
        skeleton.chart skeleton.unitCharge skeleton.equalShares 2 e) ∧
      ∃ a b : ℝ, 0 < b ∧ b < a ∧ a < 1 ∧
        (∀ e : skeleton.Production 1,
          skeleton.diversityBase.rows 1 e = if e.val = 0 then a else 1 - a) ∧
        ∀ e : skeleton.Production 2,
          skeleton.diversityBase.rows 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3 := by
  obtain ⟨-, hp, hpos, hsub, -⟩ := diversityFrozen_contract skeleton skeleton_productive
    skeleton.equalShares isShareVector_equalShares
  have hrow : ∀ R : Fin 3, (∀ (p : skeleton.Production R) (U : Fin 3), U ≠ R →
      skeleton.mult R p U = 0) → ∀ e : skeleton.Production R, skeleton.diversityBase.rows R e =
        skeleton.chart skeleton.unitCharge skeleton.equalShares R e := fun R hR e => by
    rw [diversityBase_rows]
    exact diversityRows_eq_chart_unitCharge_of_outsideUniform skeleton skeleton_productive
      isShareVector_equalShares.1 (diversityExportVector_pos skeleton) R
      (isOutsideUniform_component hR) R (Condensation.mem_component_self skeleton R) e
  have h1 := hrow 1 mult_one_ne
  have h2 := hrow 2 mult_two_ne
  rw [← diversityBase_rows] at hp hpos hsub
  have hlt := TiedBranchSize.unitStayB_pos_lt
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have ha1 : 1 - 1 / Real.sqrt 2 < 1 := by
    have : 0 < 1 / Real.sqrt 2 := by positivity
    linarith
  exact ⟨hp, hpos, hsub, h1, h2, 1 - 1 / Real.sqrt 2, TiedBranchSize.unitStayB, hlt.1, hlt.2,
    ha1, fun e => by rw [h1, TiedBranchSize.chart_unit_one, sub_sub_cancel],
    fun e => by rw [h2, TiedBranchSize.chart_unit_two]⟩

end TiedBranchGap

namespace OneExitWitness

open Skeleton

/-! ### The skeleton with one exit at the two-stay rule -/

/-- **The one-exit grammar**, three rules: the start chooses between the second and the third; the
second repeats itself once or stops; the third repeats itself by either of two productions or stops
by one. -/
abbrev skeleton : Skeleton (Fin 3) where
  Production R := Fin (![2, 2, 3] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨ (R = 1 ∧ p.val = 0 ∧ S = 1) ∨
      (R = 2 ∧ p.val ≤ 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The production of the start rule of the one-exit grammar that reaches the repeating rule. -/
def toOne : skeleton.Production 0 := ⟨0, by norm_num⟩

/-- The production of the start rule of the one-exit grammar that reaches the two-stay rule. -/
def toTwo : skeleton.Production 0 := ⟨1, by norm_num⟩

/-- The repeating production of the second rule of the one-exit grammar. -/
def stayOne : skeleton.Production 1 := ⟨0, by norm_num⟩

/-- The terminating production of the second rule of the one-exit grammar. -/
def exitOne : skeleton.Production 1 := ⟨1, by norm_num⟩

/-- The first repeating production of the third rule of the one-exit grammar. -/
def stayTwoA : skeleton.Production 2 := ⟨0, by simp⟩

/-- The second repeating production of the third rule of the one-exit grammar. -/
def stayTwoB : skeleton.Production 2 := ⟨1, by simp⟩

/-- The terminating production of the third rule of the one-exit grammar. -/
def exitTwo : skeleton.Production 2 := ⟨2, by simp⟩

/-- The second rule of the one-exit grammar derives a finite tree. -/
theorem productive_one : skeleton.IsProductive 1 :=
  Skeleton.IsProductive.step (G := skeleton) (R := 1) exitOne fun _ h => absurd rfl h

/-- The third rule derives a finite tree. -/
theorem productive_two : skeleton.IsProductive 2 :=
  Skeleton.IsProductive.step (G := skeleton) (R := 2) exitTwo fun _ h => absurd rfl h

/-- Every rule of the one-exit grammar derives a finite tree. -/
theorem skeleton_productive : skeleton.Productive := by
  intro R
  fin_cases R
  · refine Skeleton.IsProductive.step (G := skeleton) (R := 0) toOne fun S h => ?_
    have hS : S = 1 := by
      by_contra hne
      exact h (by simp [toOne, hne])
    rw [hS]
    exact productive_one
  · exact productive_one
  · exact productive_two

/-- Every rule of the one-exit grammar is reachable from the start. -/
theorem skeleton_preconditioned : skeleton.IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl toOne trivial (by decide)
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl toTwo trivial (by decide)

/-- The start rule's first production in the one-exit grammar references the second rule once. -/
theorem mult_toOne (T : Fin 3) : skeleton.mult 0 toOne T = if T = 1 then 1 else 0 := by
  by_cases h : T = 1 <;> simp [toOne, h]

/-- The start rule's second production in the one-exit grammar references the third rule once. -/
theorem mult_toTwo (T : Fin 3) : skeleton.mult 0 toTwo T = if T = 2 then 1 else 0 := by
  by_cases h : T = 2 <;> simp [toTwo, h]

/-- The second rule's repeating production references it once, in the one-exit grammar. -/
theorem mult_stayOne (T : Fin 3) : skeleton.mult 1 stayOne T = if T = 1 then 1 else 0 := by
  by_cases h : T = 1 <;> simp [stayOne, h]

/-- The third rule's first repeating production references it once, in the one-exit grammar. -/
theorem mult_stayTwoA (T : Fin 3) : skeleton.mult 2 stayTwoA T = if T = 2 then 1 else 0 := by
  by_cases h : T = 2 <;> simp [stayTwoA, h]

/-- The third rule's second repeating production references it once, in the one-exit grammar. -/
theorem mult_stayTwoB (T : Fin 3) : skeleton.mult 2 stayTwoB T = if T = 2 then 1 else 0 := by
  by_cases h : T = 2 <;> simp [stayTwoB, h]

/-- **The start of the one-exit grammar reaches a cyclic component**: the second rule references
itself. -/
theorem not_isAcyclicBelow_zero : ¬ Condensation.IsAcyclicBelow skeleton 0 := fun h =>
  (h 1 ((Condensation.mem_downClosure skeleton 0 1).2 (Or.inr (Relation.TransGen.single
    ⟨toOne, by rw [mult_toOne]; decide⟩)))).2 ⟨stayOne, by rw [mult_stayOne]; decide⟩

/-- The second rule's productions in the one-exit grammar are its repeating one and its terminating
one. -/
theorem cover_one (p : skeleton.Production 1) :
    p ∈ ({stayOne} : Finset (skeleton.Production 1)) ∨ p ∈ ({exitOne} : Finset (skeleton.Production
        1)) := by
  have h : p.val < 2 := p.isLt
  rcases (by omega : p.val = 0 ∨ p.val = 1) with h0 | h0
  · exact Or.inl (Finset.mem_singleton.2 (Fin.ext h0))
  · exact Or.inr (Finset.mem_singleton.2 (Fin.ext h0))

/-- The third rule's productions in the one-exit grammar are its two repeating ones and its
terminating one. -/
theorem cover_two (p : skeleton.Production 2) :
    p ∈ ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)) ∨
      p ∈ ({exitTwo} : Finset (skeleton.Production 2)) := by
  have h : p.val < 3 := p.isLt
  rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2) with h0 | h0 | h0
  · refine Or.inl ?_
    rw [Fin.ext h0 (b := stayTwoA)]
    exact Finset.mem_insert_self _ _
  · refine Or.inl ?_
    rw [Fin.ext h0 (b := stayTwoB)]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · exact Or.inr (Finset.mem_singleton.2 (Fin.ext h0))

/-- A sum over the start rule's productions in the one-exit grammar is the first term plus the
second. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : skeleton.Production 0 → M) :
    ∑ p, f p = f toOne + f toTwo :=
  Fin.sum_univ_two f

/-- A sum over the second rule's productions in the one-exit grammar is its repeating term plus its
terminating term. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : skeleton.Production 1 → M) :
    ∑ p, f p = f stayOne + f exitOne :=
  Fin.sum_univ_two f

/-- A sum over the third rule's productions in the one-exit grammar is its three terms. -/
theorem sum_production_two {M : Type*} [AddCommMonoid M] (f : skeleton.Production 2 → M) :
    ∑ p, f p = f stayTwoA + f stayTwoB + f exitTwo :=
  Fin.sum_univ_three f

/-! ### The census and the pressure at the prescribed rows -/

section Rows

variable {a b : ℝ} {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
  (hPpos : skeleton.IsPositiveLaw P) (hPsub : skeleton.IsSubcriticalLaw P)
  (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
  (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else 1 - b)

include hPp hPpos hPsub hA hB in
/-- **The census of the start rule** at rows `(a, 1 − a)` and `(b/2, b/2, 1 − b)`. Here `P` is
proper, strictly positive and subcritical. -/
theorem strataSum_zero_eq (β : ℝ) (n : ℕ) :
    skeleton.strataSum P 0 (n + 2) β
      = (ENNReal.ofReal a ^ β) ^ n *
          (ENNReal.ofReal (P 0 toOne) ^ β * ENNReal.ofReal (1 - a) ^ β)
        + (2 * ENNReal.ofReal (b / 2) ^ β) ^ n *
          (ENNReal.ofReal (P 0 toTwo) ^ β * ENNReal.ofReal (1 - b) ^ β) := by
  have hQ := isDrawnRows_of_laws hPp hPpos hPsub
  have h1 : skeleton.strataSum P 1 (n + 1) β
      = (ENNReal.ofReal a ^ β) ^ n * ENNReal.ofReal (1 - a) ^ β := by
    rw [SelfLoopCensus.strataSum_eq P (Skeleton.isProperLaw_of_isDrawnRows hQ).1 β
      ({stayOne} : Finset (skeleton.Production 1)) ({exitOne} : Finset (skeleton.Production 1))
      (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact mult_stayOne)
      (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact fun _ => rfl) cover_one n,
      Finset.sum_singleton, Finset.sum_singleton, hA, hA]
    norm_num [stayOne, exitOne]
  have h2 : skeleton.strataSum P 2 (n + 1) β
      = (2 * ENNReal.ofReal (b / 2) ^ β) ^ n * ENNReal.ofReal (1 - b) ^ β := by
    rw [SelfLoopCensus.strataSum_eq P (Skeleton.isProperLaw_of_isDrawnRows hQ).1 β
      ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)) ({exitTwo} : Finset
          (skeleton.Production 2))
      (fun p hp => by
        rcases Finset.mem_insert.1 hp with h | h
        · rw [h]; exact mult_stayTwoA
        · rw [Finset.mem_singleton.1 h]; exact mult_stayTwoB)
      (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact fun _ => rfl) cover_two n,
      Finset.sum_pair (by decide : stayTwoA ≠ stayTwoB), Finset.sum_singleton, hB, hB, hB]
    norm_num [stayTwoA, stayTwoB, exitTwo, two_mul]
  rw [SelfLoopCensus.strataSum_root_split P hPp.1 β
      (by omega : 1 ≤ n + 2), sum_production_zero,
    SelfLoopCensus.tsum_offspring_single mult_toOne P β (n + 2 - 1),
    SelfLoopCensus.tsum_offspring_single mult_toTwo P β (n + 2 - 1),
    show n + 2 - 1 = n + 1 from rfl, h1, h2]
  ring

include hPp hPpos hPsub hA hB in
/-- **The pressure of the start rule** at rows `(a, 1 − a)` and `(b/2, b/2, 1 − b)`, `a, b ∈ (0,
1)`: `max(β ln a, ln 2 + β ln(b/2))`. Here `P` is proper, strictly positive and subcritical. -/
theorem pressure_zero_eq (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (β : ℝ) :
    skeleton.pressure P 0 β =
      ((max (β * Real.log a) (Real.log 2 + β * Real.log (b / 2)) : ℝ) : EReal) := by
  have hθA' : 0 < 1 - a := by linarith
  have hθB : 0 < b / 2 := by linarith
  have hθB' : 0 < 1 - b := by linarith
  have hq0 : 0 < P 0 toOne := hPpos 0 toOne
  have hq1 : 0 < P 0 toTwo := hPpos 0 toTwo
  have hne : ∀ x : ℝ, 0 < x → ENNReal.ofReal x ^ β ≠ 0 := fun x hx => by
    rw [ENNReal.ofReal_rpow_of_pos hx]
    exact ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos hx β)
  have hnt : ∀ x : ℝ, 0 < x → ENNReal.ofReal x ^ β ≠ ⊤ := fun x hx => by
    rw [ENNReal.ofReal_rpow_of_pos hx]
    exact ENNReal.ofReal_ne_top
  have hc₂ : (2 : ℝ≥0∞) * ENNReal.ofReal (b / 2) ^ β ≠ 0 :=
    mul_ne_zero (by norm_num) (hne _ hθB)
  have hc₂' : (2 : ℝ≥0∞) * ENNReal.ofReal (b / 2) ^ β ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (hnt _ hθB)
  have hlog₁ : ENNReal.log (ENNReal.ofReal a ^ β) = ((β * Real.log a : ℝ) : EReal) := by
    rw [ENNReal.log_rpow, ENNReal.log_ofReal_of_pos ha0, ← EReal.coe_mul]
  have hlog₂ : ENNReal.log ((2 : ℝ≥0∞) * ENNReal.ofReal (b / 2) ^ β)
      = ((Real.log 2 + β * Real.log (b / 2) : ℝ) : EReal) := by
    rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_ofReal_of_pos hθB,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.log_ofReal_of_pos (by norm_num),
      ← EReal.coe_mul, ← EReal.coe_add]
  rw [skeleton.pressure_eq P 0 β,
    SelfLoopCensus.expGrowthSup_of_two_geometric (hne _ ha0) (hnt _ ha0)
      (mul_ne_zero (hne _ hq0) (hne _ hθA')) (ENNReal.mul_ne_top (hnt _ hq0) (hnt _ hθA'))
      hc₂ hc₂' (mul_ne_zero (hne _ hq1) (hne _ hθB'))
      (ENNReal.mul_ne_top (hnt _ hq1) (hnt _ hθB'))
      (strataSum_zero_eq hPp hPpos hPsub hA hB β),
    hlog₁, hlog₂, ← TiedBranchWitness.coe_max]

end Rows

/-! ### The unit base -/

/-- The solved charges of the unit base: `√2` at the repeating rule, `√3` at the two-stay
rule, their harmonic combination at the start. -/
noncomputable def unitSolvedCharge : Fin 3 → ℝ :=
  ![2 / (1 / (1 + Real.sqrt 2) + 1 / (1 + Real.sqrt 3)), Real.sqrt 2, Real.sqrt 3]

/-- The conditional mean of a production of the one-exit grammar referencing one rule once. -/
theorem prodCharge_single {R T : Fin 3} {p : skeleton.Production R} (γ : skeleton.ProdFun)
    (x : Fin 3 → ℝ) (h : ∀ S, skeleton.mult R p S = if S = T then 1 else 0) :
    skeleton.prodCharge γ x p = γ R p + x T := by
  rw [prodCharge, Finset.sum_congr rfl fun S _ => by rw [h S]]
  simp

/-- The conditional mean of a production of the one-exit grammar referencing nothing. -/
theorem prodCharge_none {R : Fin 3} {p : skeleton.Production R} (γ : skeleton.ProdFun)
    (x : Fin 3 → ℝ) (h : ∀ S, skeleton.mult R p S = 0) :
    skeleton.prodCharge γ x p = γ R p := by
  rw [prodCharge, Finset.sum_congr rfl fun S _ => by rw [h S]]
  simp

/-- **The unit base's solved charges** on the one-exit grammar: `√2` at `A`, `√3` at `B`. -/
theorem chargedLfp_unit :
    skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares = unitSolvedCharge := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 three_pos
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    (fun _ _ => one_pos) ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · change 0 ≤ 2 / (1 / (1 + Real.sqrt 2) + 1 / (1 + Real.sqrt 3))
      positivity
    · exact Real.sqrt_nonneg 2
    · exact Real.sqrt_nonneg 3
  · fin_cases R
    · change skeleton.chargedPhiAtShares _ _ unitSolvedCharge 0 = unitSolvedCharge 0
      have hn : skeleton.n 0 = 2 := rfl
      rw [chargedPhiAtShares, hn, sum_production_zero,
        prodCharge_single _ _ mult_toOne, prodCharge_single _ _ mult_toTwo]
      simp [unitSolvedCharge]
    · change skeleton.chargedPhiAtShares _ _ unitSolvedCharge 1 = Real.sqrt 2
      have hn : skeleton.n 1 = 2 := rfl
      rw [chargedPhiAtShares, hn, sum_production_one,
        prodCharge_single _ _ mult_stayOne,
        prodCharge_none _ _ (fun _ => rfl : ∀ S, skeleton.mult 1 exitOne S = 0)]
      simp only [unitSolvedCharge,
        Nat.cast_ofNat, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, inv_one]
      field_simp
      nlinarith
    · change skeleton.chargedPhiAtShares _ _ unitSolvedCharge 2 = Real.sqrt 3
      have hn : skeleton.n 2 = 3 := rfl
      rw [chargedPhiAtShares, hn, sum_production_two,
        prodCharge_single _ _ mult_stayTwoA, prodCharge_single _ _ mult_stayTwoB,
        prodCharge_none _ _ (fun _ => rfl : ∀ S, skeleton.mult 2 exitTwo S = 0)]
      simp only [unitSolvedCharge,
        Nat.cast_ofNat, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul, inv_one]
      field_simp
      nlinarith

/-- The unit base's row entry on the one-exit grammar: the rule's solved charge over the production
count times the solved charge through the production. -/
theorem chart_unit_apply (R : Fin 3) (p : skeleton.Production R) :
    skeleton.chart skeleton.unitCharge skeleton.equalShares R p =
      unitSolvedCharge R / ((skeleton.n R : ℝ)
          * skeleton.prodCharge skeleton.unitCharge unitSolvedCharge p) := by
  rw [chart_eq, chargedLfp_unit, pricingOutput_apply,
    show skeleton.equalShares R p = 1 from rfl, one_mul]

/-- **The unit base's row at `A`** of the one-exit grammar: stay `1 − 1/√2`, stop `1/√2`. -/
theorem chart_unit_one (e : skeleton.Production 1) :
    skeleton.chart skeleton.unitCharge skeleton.equalShares 1 e =
      if e.val = 0 then 1 - 1 / Real.sqrt 2 else 1 - (1 - 1 / Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hn : skeleton.n 1 = 2 := rfl
  rcases cover_one e with h | h <;> rw [Finset.mem_singleton.1 h, chart_unit_apply, hn]
  · rw [prodCharge_single _ _ mult_stayOne,
      if_pos (show (stayOne : skeleton.Production 1).val = 0 from rfl)]
    simp only [unitSolvedCharge, Skeleton.unitCharge, Nat.cast_ofNat, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    field_simp
    nlinarith
  · rw [prodCharge_none _ _ (fun _ => rfl : ∀ S, skeleton.mult 1 exitOne S = 0),
      if_neg (show (exitOne : skeleton.Production 1).val ≠ 0 by decide)]
    simp only [unitSolvedCharge, Skeleton.unitCharge, Nat.cast_ofNat, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    field_simp
    rw [h2]
    ring

/-- **The unit base's row at `B`** of the one-exit grammar: each stay `b/2`, the stop `1 − b`, with
`b = 1 − 1/√3`. -/
theorem chart_unit_two (e : skeleton.Production 2) :
    skeleton.chart skeleton.unitCharge skeleton.equalShares 2 e =
      if e.val ≤ 1 then (1 - 1 / Real.sqrt 3) / 2 else 1 - (1 - 1 / Real.sqrt 3) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 three_pos
  rw [chart_unit_apply, show skeleton.n 2 = 3 from rfl]
  have hstay : ∀ q : skeleton.Production 2, (∀ S, skeleton.mult 2 q S = if S = 2 then 1 else 0) →
      q.val ≤ 1 → unitSolvedCharge 2 / ((3 : ℕ)
          * skeleton.prodCharge skeleton.unitCharge unitSolvedCharge q) =
        if q.val ≤ 1 then (1 - 1 / Real.sqrt 3) / 2 else 1 - (1 - 1 / Real.sqrt 3) := by
    intro q hq hv
    rw [prodCharge_single _ _ hq, if_pos hv]
    simp only [unitSolvedCharge, Skeleton.unitCharge, Nat.cast_ofNat, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    field_simp
    nlinarith
  rcases cover_two e with h | h
  · rcases Finset.mem_insert.1 h with h | h
    · rw [h]; exact hstay _ mult_stayTwoA (by decide)
    · rw [Finset.mem_singleton.1 h]; exact hstay _ mult_stayTwoB (by decide)
  · rw [Finset.mem_singleton.1 h,
      prodCharge_none _ _ (fun _ => rfl : ∀ S, skeleton.mult 2 exitTwo S = 0),
      if_neg (show ¬ (exitTwo : skeleton.Production 2).val ≤ 1 by decide)]
    simp only [unitSolvedCharge, Skeleton.unitCharge, Nat.cast_ofNat, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    field_simp
    nlinarith

/-- **One exit at the two-stay rule: the unit base has a positive order-one gap.** The one-exit
grammar is admissible at the start (productive, every rule reachable), a cyclic component is
reachable from the start, the unit base is proper, strictly positive and subcritical with rows
`(a, 1 − a)` at `A` and `(b/2, b/2, 1 − b)` at `B`, `0 < a < b < 1`, and its order-one gap is
positive. -/
theorem one_exit_witness :
    skeleton.Productive ∧ skeleton.IsPreconditioned 0 ∧
    ¬ Condensation.IsAcyclicBelow skeleton 0 ∧
      skeleton.IsProperLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
      skeleton.IsPositiveLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
      skeleton.IsSubcriticalLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
      (∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
        (∀ e : skeleton.Production 1,
          skeleton.chart skeleton.unitCharge skeleton.equalShares 1 e =
            if e.val = 0 then a else 1 - a) ∧
        ∀ e : skeleton.Production 2,
          skeleton.chart skeleton.unitCharge skeleton.equalShares 2 e =
            if e.val ≤ 1 then b / 2 else 1 - b) ∧
      0 < skeleton.orderOneGap (skeleton.chart skeleton.unitCharge skeleton.equalShares) 0 := by
  obtain ⟨hp, hpos, hsub⟩ := ChargedChartBijection.chart_mem skeleton_productive
    (γ := skeleton.unitCharge) (fun _ _ => one_pos) isShareVector_equalShares
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.2 three_pos
  have h23 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h21 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set a := 1 - 1 / Real.sqrt 2 with hadef
  set b := 1 - 1 / Real.sqrt 3 with hbdef
  have ha0 : 0 < a := by
    rw [hadef, sub_pos, div_lt_one h2p]
    exact h21
  have hab : a < b := by
    rw [hadef, hbdef]
    have := one_div_lt_one_div_of_lt h2p h23
    linarith
  have hb1 : b < 1 := by
    have : 0 < 1 / Real.sqrt 3 := by positivity
    linarith
  have hA : ∀ e : skeleton.Production 1,
      skeleton.chart skeleton.unitCharge skeleton.equalShares 1 e =
        if e.val = 0 then a else 1 - a := chart_unit_one
  have hB : ∀ e : skeleton.Production 2,
      skeleton.chart skeleton.unitCharge skeleton.equalShares 2 e =
        if e.val ≤ 1 then b / 2 else 1 - b := chart_unit_two
  refine ⟨skeleton_productive, skeleton_preconditioned, not_isAcyclicBelow_zero,
    hp, hpos, hsub, ⟨a, b, ha0, hab, hb1, hA, hB⟩, ?_⟩
  have hgap := orderOneGap_eq_of_pressure_eq_max
    (pressure_zero_eq hp hpos hsub hA hB ha0 (hab.trans hb1) (ha0.trans hab) hb1)
  have hb0 : 0 < b := ha0.trans hab
  have hb2 : Real.log 2 + Real.log (b / 2) = Real.log b := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    ring_nf
  have hhalf : Real.log (b / 2) < Real.log b := Real.log_lt_log (by positivity) (by linarith)
  have hlog : Real.log a < Real.log b := Real.log_lt_log ha0 hab
  rw [hgap, hb2, max_eq_right hlog.le, sub_pos]
  exact max_lt hlog hhalf

end OneExitWitness

end PricedGrammars
