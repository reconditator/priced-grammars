/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
public import PricedGrammars.Sweep.Ramp.SizeCapStages
public import PricedGrammars.Witness.TwoSelfLoopSolvedChargeWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Sweep.Ramp.SizeCapContract
import PricedGrammars.Sweep.Ramp.SizeCapExponent
import PricedGrammars.Sweep.SizeCutDiscovery
import PricedGrammars.Sweep.StageCheckpoints

/-!
# A non-rigid reach that still forces linear size

The three-rule grammar `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃` has a
two-stay cyclic component at `B` (two ways round, so exponentially many derivations of each size),
yet when `A`'s stay outweighs `B`'s two stays together (`a > b` in the rows `(a, 1 − a)` at `A` and
`(b/2, b/2, (1 − b)/3 ×3)` at `B`) almost all the mass of each size sits on `A`'s one derivation of
that size: `P(|τ| = n, τ visits B) ≤ C (b/a)^n P(|τ| = n)` for one constant `C`. Every law agreeing
with the base within each size inherits the same bound, so the sweep (`CappedRamp.stageLaws`, at
every ratio cap and over every repeat measure, at a budget `δ ∈ (0, 4/5)`) cannot discover through
`B`: beyond a fixed size its stage laws put mass at most `δ/4` on `B`, and the size cut for the
`A`-derivations (one per size) forces some stage law used by the checkpoint `N_{j+1}` to have
expected size at least `(1 − 5δ/4)² N_{j+1}/4 − C`.

The unit base (the pricing at the unit charge and equal shares) is such a base: its solved
charges are `√2` at `A` and `√15/3` at `B` (the solved-charge vector
`NonDegeneracyWitness.twoSelfLoopSolvedCharge` of the grammar with two cyclic components, reused),
giving `a = 1 − 1/√2` and `b = 2(√15/3)/(5(1 + √15/3)) < a`.

## Main results

* `TiedBranchSize.chargedLfp_unit`, `TiedBranchSize.chart_unit_one`,
  `TiedBranchSize.chart_unit_two` — the unit base's solved charges and rows.
* `TiedBranchSize.chainOne`, `TiedBranchSize.eq_chainOne` — the derivations of `A` are the
  chains `A^k ε`; `TiedBranchSize.aDeriv` — `S` entering `A`.
* `TiedBranchSize.two_le_nodeCount_and_eq_aDeriv`, `TiedBranchSize.card_noVisit_le_one` — a
  derivation from `S` never visiting `B` is `aDeriv`: at most one per size.
* `TiedBranchSize.not_isAcyclicBelow_zero` — `S` reaches a cyclic component.
* `TiedBranchSize.measure_visits_le` — `P(|τ| = n, τ visits B) ≤ C (b/a)^n P(|τ| = n)` at every
  base with rows `(a, b)`, `b < a`.
* `TiedBranchSize.budget_size` — the budget forces expected size
  `(1 − 5δ/4)² N_{j+1}/4 − C` by each checkpoint, at every ratio cap and repeat measure.
* `TiedBranchSize.tied_branch_size_witness` — the witness assembled.

## Modeling decisions

* **The skeleton is the `TiedBranchWitness.skeleton`** (`S = 0`, `A = 1`, `B = 2`).
* **Pricing coordinates.** The unit base is `chart unitCharge equalShares`; its rows are computed
  from its solved charges (the from-zero solve of the harmonic-mean fixed point). The bases
  of the budget clause are named by their rows, which are pricing outputs.

## Scope

The witness is one grammar and the rows of the form above (equal stays at `B`, equal exits at `B`;
the start row free). The bound on `B`'s share of each size and its transfer hold at every such
base with `b < a`; the budget clause holds for every ratio cap, every repeat measure (the exact
measure `Ramp.exactMeasure`, whose reading is the run's expected repeat fraction, among them),
every `δ ∈ (0, 4/5)`, `η > 0` and clock with slack, with one constant `C` uniform in the
checkpoint.

## Tags

witness, two-stay cyclic component, one derivation per size, budget, expected size
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal

namespace PricedGrammars

namespace TiedBranchSize

open Skeleton TiedBranchWitness DerivationLaw

/-! ### The unit base -/

open NonDegeneracyWitness (solvedChargeA solvedChargeB solvedChargeS twoSelfLoopSolvedCharge
    solvedChargeB_pos solvedChargeS_pos solvedChargeB_sq)

/-- The stay row of `B` at the unit base of the three-rule grammar (both stays together). -/
noncomputable def unitStayB : ℝ := 2 * solvedChargeB / (5 * (1 + solvedChargeB))

/-- The conditional mean of a production of the three-rule grammar referencing one rule once. -/
theorem prodCharge_single {R T : Fin 3} {p : skeleton.Production R} (γ : skeleton.ProdFun)
    (x : Fin 3 → ℝ) (h : ∀ S, skeleton.mult R p S = if S = T then 1 else 0) :
    skeleton.prodCharge γ x p = γ R p + x T := by
  rw [prodCharge, Finset.sum_congr rfl fun S _ => by rw [h S]]
  simp

/-- The conditional mean of a production of the three-rule grammar referencing nothing. -/
theorem prodCharge_none {R : Fin 3} {p : skeleton.Production R} (γ : skeleton.ProdFun)
    (x : Fin 3 → ℝ) (h : ∀ S, skeleton.mult R p S = 0) :
    skeleton.prodCharge γ x p = γ R p := by
  rw [prodCharge, Finset.sum_congr rfl fun S _ => by rw [h S]]
  simp

/-- **The unit base's solved charges** on the three-rule grammar: `√2` at `A`, `√15/3` at `B`. -/
theorem chargedLfp_unit :
    skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares
        = twoSelfLoopSolvedCharge := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    (fun _ _ => one_pos) ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · exact solvedChargeS_pos.le
    · exact Real.sqrt_nonneg 2
    · exact solvedChargeB_pos.le
  · have hB := solvedChargeB_pos
    have hB2 : solvedChargeB ^ 2 = 5 / 3 := by linarith [solvedChargeB_sq]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    fin_cases R
    · change skeleton.chargedPhiAtShares _ _ twoSelfLoopSolvedCharge 0 = solvedChargeS
      have hn : skeleton.n 0 = 2 := rfl
      rw [chargedPhiAtShares, hn, sum_production_zero,
        prodCharge_single _ _ mult_toOne, prodCharge_single _ _ mult_toTwo]
      simp [twoSelfLoopSolvedCharge, solvedChargeS]
    · change skeleton.chargedPhiAtShares _ _ twoSelfLoopSolvedCharge 1 = Real.sqrt 2
      have hn : skeleton.n 1 = 2 := rfl
      rw [chargedPhiAtShares, hn, sum_production_one,
        prodCharge_single _ _ mult_stayOne, prodCharge_none _ _ mult_exitOne]
      simp only [twoSelfLoopSolvedCharge, solvedChargeA, Nat.cast_ofNat,
          Matrix.cons_val_one, Matrix.cons_val_zero,
        one_mul, inv_one]
      have hne : (1 + Real.sqrt 2) ≠ 0 := by positivity
      field_simp
      nlinarith
    · change skeleton.chargedPhiAtShares _ _ twoSelfLoopSolvedCharge 2 = solvedChargeB
      have hn : skeleton.n 2 = 5 := rfl
      rw [chargedPhiAtShares, hn, sum_production_two,
        prodCharge_single _ _ mult_stayTwoA, prodCharge_single _ _ mult_stayTwoB,
        prodCharge_none _ _ mult_exitTwoA, prodCharge_none _ _ mult_exitTwoB,
        prodCharge_none _ _ mult_exitTwoC]
      simp only [twoSelfLoopSolvedCharge, Nat.cast_ofNat, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, one_mul, inv_one]
      have hne : (1 + solvedChargeB) ≠ 0 := by positivity
      field_simp
      nlinarith

/-- The unit base's row entry on the three-rule grammar: share one, times the rule's solved charge,
over the production count times the solved charge through the production. -/
theorem chart_unit_apply (R : Fin 3) (p : skeleton.Production R) :
    skeleton.chart skeleton.unitCharge skeleton.equalShares R p =
      twoSelfLoopSolvedCharge R / ((skeleton.n R : ℝ)
          * skeleton.prodCharge skeleton.unitCharge twoSelfLoopSolvedCharge p) := by
  rw [chart_eq, chargedLfp_unit, pricingOutput_apply,
    show skeleton.equalShares R p = 1 from rfl, one_mul]

/-- **The unit base's row at `A`** of the three-rule grammar: stay `1 − 1/√2`, stop `1/√2`. -/
theorem chart_unit_one (e : skeleton.Production 1) :
    skeleton.chart skeleton.unitCharge skeleton.equalShares 1 e =
      if e.val = 0 then 1 - 1 / Real.sqrt 2 else 1 / Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hn : skeleton.n 1 = 2 := rfl
  rcases cover_one e with h | h <;> rw [Finset.mem_singleton.1 h, chart_unit_apply, hn]
  · rw [prodCharge_single _ _ mult_stayOne, Skeleton.unitCharge,
      if_pos (show (stayOne : skeleton.Production 1).val = 0 from rfl)]
    simp only [twoSelfLoopSolvedCharge, solvedChargeA, Nat.cast_ofNat,
        Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    nlinarith
  · rw [prodCharge_none _ _ mult_exitOne, Skeleton.unitCharge,
      if_neg (show (exitOne : skeleton.Production 1).val ≠ 0 by decide)]
    simp only [twoSelfLoopSolvedCharge, solvedChargeA, Nat.cast_ofNat,
        Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    exact h2

/-- **The unit base's row at `B`** of the three-rule grammar: each stay `b/2`, each stop
`(1 − b)/3`, with `b = 2(√15/3)/(5(1 + √15/3))`. -/
theorem chart_unit_two (e : skeleton.Production 2) :
    skeleton.chart skeleton.unitCharge skeleton.equalShares 2 e =
      if e.val ≤ 1 then unitStayB / 2 else (1 - unitStayB) / 3 := by
  have hB := solvedChargeB_pos
  have hB2 : solvedChargeB ^ 2 = 5 / 3 := by linarith [solvedChargeB_sq]
  rw [chart_unit_apply, show skeleton.n 2 = 5 from rfl]
  rcases cover_two e with h | h
  · rcases Finset.mem_insert.1 h with h | h
    · rw [h, prodCharge_single _ _ mult_stayTwoA, if_pos (by decide)]
      simp only [twoSelfLoopSolvedCharge, Skeleton.unitCharge, unitStayB, Nat.cast_ofNat,
        Matrix.cons_val_two,        Matrix.tail_cons, Matrix.head_cons]
      field_simp
    · rw [Finset.mem_singleton.1 h, prodCharge_single _ _ mult_stayTwoB, if_pos (by decide)]
      simp only [twoSelfLoopSolvedCharge, Skeleton.unitCharge, unitStayB, Nat.cast_ofNat,
        Matrix.cons_val_two,        Matrix.tail_cons, Matrix.head_cons]
      field_simp
  · have hexit : ∀ q : skeleton.Production 2, (∀ S, skeleton.mult 2 q S = 0) → 2 ≤ q.val →
        twoSelfLoopSolvedCharge 2 / ((5 : ℕ)
            * skeleton.prodCharge skeleton.unitCharge twoSelfLoopSolvedCharge q) =
          if q.val ≤ 1 then unitStayB / 2 else (1 - unitStayB) / 3 := by
      intro q hq hv
      rw [prodCharge_none _ _ hq, if_neg (by omega)]
      simp only [twoSelfLoopSolvedCharge, Skeleton.unitCharge, unitStayB, Nat.cast_ofNat,
        Matrix.cons_val_two,        Matrix.tail_cons, Matrix.head_cons]
      field_simp
      nlinarith
    rcases Finset.mem_insert.1 h with h | h
    · rw [h]; exact hexit _ mult_exitTwoA (by decide)
    rcases Finset.mem_insert.1 h with h | h
    · rw [h]; exact hexit _ mult_exitTwoB (by decide)
    · rw [Finset.mem_singleton.1 h]; exact hexit _ mult_exitTwoC (by decide)

/-- **`B`'s stays together carry less probability than `A`'s stay**: `0 < b < 1 − 1/√2` at the unit
base of the three-rule grammar. -/
theorem unitStayB_pos_lt : 0 < unitStayB ∧ unitStayB < 1 - 1 / Real.sqrt 2 := by
  have hB := solvedChargeB_pos
  have hB2 : solvedChargeB ^ 2 = 5 / 3 := by linarith [solvedChargeB_sq]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  refine ⟨by unfold unitStayB; positivity, ?_⟩
  have hBlt : solvedChargeB < 1.3 := by nlinarith
  have h2gt : 1.4 < Real.sqrt 2 := by nlinarith
  unfold unitStayB
  rw [div_lt_iff₀ (by positivity), sub_mul, one_div, inv_mul_eq_div, lt_sub_iff_add_lt,
    ← lt_sub_iff_add_lt', div_lt_iff₀ h2p]
  nlinarith

/-! ### The derivations -/

/-- The stay of `A` in the three-rule grammar references no rule other than `A`. -/
theorem stayOne_ne {U : Fin 3} (hU : U ≠ 1) : skeleton.mult 1 stayOne U = 0 := by
  rw [mult_stayOne, if_neg hU]

/-- The production `S → ⟨A⟩` of the three-rule grammar references no rule other than `A`. -/
theorem toOne_ne {U : Fin 3} (hU : U ≠ 1) : skeleton.mult 0 toOne U = 0 := by
  rw [mult_toOne, if_neg hU]

/-- The production `S → ⟨B⟩` of the three-rule grammar references no rule other than `B`. -/
theorem toTwo_ne {U : Fin 3} (hU : U ≠ 2) : skeleton.mult 0 toTwo U = 0 := by
  rw [mult_toTwo, if_neg hU]

/-- **The derivation of `A` that stays `k` times** and stops, in the three-rule grammar. -/
def chainOne : ℕ → skeleton.Derivation 1
  | 0 => childlessDeriv exitOne mult_exitOne
  | k + 1 => singleChildDeriv stayOne (fun _ hU => stayOne_ne hU) (chainOne k)

/-- **`S` entering `A`, which stays `k` times** and stops, in the three-rule grammar. -/
def aDeriv (k : ℕ) : skeleton.Derivation 0 :=
  singleChildDeriv toOne (fun _ hU => toOne_ne hU) (chainOne k)

/-- The labels of a single-child derivation of the three-rule grammar: its rule, then its child's
labels. -/
theorem labels_singleChildDeriv {R S : Fin 3} (p : skeleton.Production R)
    (h : ∀ U, U ≠ S → skeleton.mult R p U = 0) (hS : skeleton.mult R p S = 1)
    (σ : skeleton.Derivation S) : (singleChildDeriv p h σ).labels = R ::ₘ σ.labels := by
  rw [singleChildDeriv, Derivation.labels_node, Fintype.sum_eq_single ⟨S, ⟨0, by omega⟩⟩
    fun c hc => absurd (eq_single_occurrence h hS c) hc]
  simp

/-- The labels of a childless derivation of the three-rule grammar: its rule alone. -/
theorem labels_childlessDeriv {R : Fin 3} (p : skeleton.Production R) (h : ∀ U, skeleton.mult R p U
    = 0) :
    (childlessDeriv p h).labels = {R} := by
  have : IsEmpty (Σ U, Fin (skeleton.mult R p U)) := ⟨fun c => Fin.elim0 (Fin.cast (h c.1) c.2)⟩
  rw [childlessDeriv, Derivation.labels_node, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

/-- The rule of a derivation of the three-rule grammar is among its labels. -/
theorem mem_labels_self {R : Fin 3} (τ : skeleton.Derivation R) : R ∈ τ.labels := by
  cases τ with
  | node p ch => rw [Derivation.labels_node]; exact Multiset.mem_cons_self R _

/-- The chain of `A` in the three-rule grammar stays `k` times: size `k + 1`. -/
theorem nodeCount_chainOne : ∀ k, nodeCount (chainOne k) = k + 1
  | 0 => nodeCount_childlessDeriv _ _
  | k + 1 => by
    rw [chainOne, nodeCount_singleChildDeriv _ _ (by rw [mult_stayOne]; rfl), nodeCount_chainOne k]
    ring

/-- The likelihood of the chain of `A` in the three-rule grammar: the stay row to the `k`, times the
stop row. -/
theorem prob_chainOne (Q : skeleton.ProdFun) :
    ∀ k, (chainOne k).prob Q = Q 1 stayOne ^ k * Q 1 exitOne
  | 0 => by rw [chainOne, prob_childlessDeriv, pow_zero, one_mul]
  | k + 1 => by
    rw [chainOne, prob_singleChildDeriv _ _ _ (by rw [mult_stayOne]; rfl), prob_chainOne Q k]
    ring

/-- The chain of `A` in the three-rule grammar never visits `B`. -/
theorem visitCount_chainOne : ∀ k, (chainOne k).visitCount 2 = 0
  | 0 => by
    rw [Derivation.visitCount, chainOne, labels_childlessDeriv]
    decide
  | k + 1 => by
    have h := visitCount_chainOne k
    rw [Derivation.visitCount] at h ⊢
    rw [chainOne, labels_singleChildDeriv _ _ (by rw [mult_stayOne]; rfl),
      Multiset.count_cons_of_ne (by decide), h]

/-- **Every derivation of `A` in the three-rule grammar is a chain**, determined by its size. -/
theorem eq_chainOne (σ : skeleton.Derivation 1) : σ = chainOne (nodeCount σ - 1) := by
  induction hn : nodeCount σ using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    cases σ with
    | node p ch =>
      rcases cover_one p with hp | hp <;> obtain rfl := Finset.mem_singleton.1 hp
      · rw [node_eq_singleChildDeriv (S := 1) stayOne (fun _ hU => stayOne_ne hU)
          (by rw [mult_stayOne]; rfl) ch] at hn ⊢
        rw [nodeCount_singleChildDeriv _ _ (by rw [mult_stayOne]; rfl)] at hn
        have h1 := one_le_nodeCount (ch 1 ⟨0, by decide⟩)
        have hc := ih _ (by omega) (ch 1 ⟨0, by decide⟩) rfl
        rw [show n - 1 = (nodeCount (ch 1 ⟨0, by decide⟩) - 1) + 1 by omega, chainOne]
        exact congrArg _ hc
      · rw [node_eq_childlessDeriv exitOne mult_exitOne ch] at hn ⊢
        rw [nodeCount_childlessDeriv] at hn
        subst hn
        rfl

/-- `S` entering `A` that stays `k` times, in the three-rule grammar: size `k + 2`. -/
theorem nodeCount_aDeriv (k : ℕ) : nodeCount (aDeriv k) = k + 2 := by
  rw [aDeriv, nodeCount_singleChildDeriv _ _ (by rw [mult_toOne]; rfl), nodeCount_chainOne]
  ring

/-- The likelihood of `S` entering `A` that stays `k` times, in the three-rule grammar. -/
theorem prob_aDeriv (Q : skeleton.ProdFun) (k : ℕ) :
    (aDeriv k).prob Q = Q 0 toOne * (Q 1 stayOne ^ k * Q 1 exitOne) := by
  rw [aDeriv, prob_singleChildDeriv _ _ _ (by rw [mult_toOne]; rfl), prob_chainOne]

/-- `S` entering `A` never visits `B`, in the three-rule grammar. -/
theorem visitCount_aDeriv (k : ℕ) : (aDeriv k).visitCount 2 = 0 := by
  have h := visitCount_chainOne k
  rw [Derivation.visitCount] at h ⊢
  rw [aDeriv, labels_singleChildDeriv _ _ (by rw [mult_toOne]; rfl),
    Multiset.count_cons_of_ne (by decide), h]

/-- **Every derivation from `S` in the three-rule grammar has size at least two**, and one never
visiting `B` is `S` entering `A`: `aDeriv (|τ| − 2)`. -/
theorem two_le_nodeCount_and_eq_aDeriv (τ : skeleton.Derivation 0) :
    2 ≤ nodeCount τ ∧ (τ.visitCount 2 = 0 → τ = aDeriv (nodeCount τ - 2)) := by
  cases τ with
  | node p ch =>
    have hp : p = toOne ∨ p = toTwo := by
      have : p.val < 2 := p.isLt
      rcases (by omega : p.val = 0 ∨ p.val = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hp with rfl | rfl
    · rw [node_eq_singleChildDeriv (S := 1) toOne (fun _ hU => toOne_ne hU)
        (by rw [mult_toOne]; rfl) ch]
      set σ := ch 1 ⟨0, by decide⟩
      have h1 := one_le_nodeCount σ
      rw [nodeCount_singleChildDeriv _ _ (by rw [mult_toOne]; rfl)]
      refine ⟨by omega, fun _ => ?_⟩
      calc singleChildDeriv toOne (fun _ hU => toOne_ne hU) σ = aDeriv (nodeCount σ - 1) :=
            congrArg (singleChildDeriv toOne _) (eq_chainOne σ)
        _ = aDeriv (1 + nodeCount σ - 2) := congrArg aDeriv (by omega)
    · rw [node_eq_singleChildDeriv (S := 2) toTwo (fun _ hU => toTwo_ne hU)
        (by rw [mult_toTwo]; rfl) ch]
      set ρ := ch 2 ⟨0, by decide⟩
      have h1 := one_le_nodeCount ρ
      rw [nodeCount_singleChildDeriv _ _ (by rw [mult_toTwo]; rfl)]
      refine ⟨by omega, fun h => absurd h ?_⟩
      rw [Derivation.visitCount, labels_singleChildDeriv _ _ (by rw [mult_toTwo]; rfl),
        Multiset.count_cons_of_ne (by decide)]
      exact (Multiset.count_pos.2 (mem_labels_self ρ)).ne'

/-- **At most one derivation of each size from `S` in the three-rule grammar never visits `B`.** -/
theorem card_noVisit_le_one (n : ℕ) :
    Nat.card {τ : skeleton.Derivation 0 // nodeCount τ = n ∧ τ.visitCount 2 = 0} ≤ 1 := by
  have hsub : Subsingleton {τ : skeleton.Derivation 0 // nodeCount τ = n ∧
      τ.visitCount 2 = 0} := ⟨fun x y => Subtype.ext (by
    rw [(two_le_nodeCount_and_eq_aDeriv x.1).2 x.2.2, (two_le_nodeCount_and_eq_aDeriv y.1).2 y.2.2,
      x.2.1, y.2.1])⟩
  exact Finite.card_le_one_iff_subsingleton.2 hsub

/-- **`S` reaches a cyclic component** in the three-rule grammar: `A` references itself. -/
theorem not_isAcyclicBelow_zero : ¬ Condensation.IsAcyclicBelow skeleton 0 := fun h =>
  (h 1 ((Condensation.mem_downClosure skeleton 0 1).2 (Or.inr (Relation.TransGen.single
    ⟨toOne, by rw [mult_toOne]; decide⟩)))).2 ⟨stayOne, by rw [mult_stayOne]; decide⟩

/-! ### `B`'s share of each size -/

section Share

variable {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
  {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
  (hPsub : skeleton.IsSubcriticalLaw P)
  (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
  (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3)
  (Pm : ProbabilityMeasure (skeleton.Derivation 0))
  (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)

include ha0 hb0 hPpos hPsub hA hB hPm in
/-- **The mass of the sizes `k + 2` visiting `B`** is `P(S → ⟨B⟩)·b^k·(1 − b)`, and that of `A`'s
derivation of the size is `P(S → ⟨A⟩)·a^k·(1 − a)`. Here `P` is proper, strictly positive and
subcritical, and `a` and `b` are positive. At `A` the stay has probability `a` and the exit `1 − a`,
and at `B` each of the two stays has `b/2` and each of the three exits `(1 − b)/3`. -/
theorem measure_visits_eq (k : ℕ) :
    (Pm : Measure (skeleton.Derivation 0))
        {τ | nodeCount τ = k + 2 ∧ 0 < τ.visitCount 2} =
      ENNReal.ofReal (P 0 toTwo * (b ^ k * (1 - b))) ∧
    (Pm : Measure (skeleton.Derivation 0)) {aDeriv k} =
      ENNReal.ofReal (P 0 toOne * (a ^ k * (1 - a))) := by
  obtain ⟨Pg, -, hout⟩ := exists_pricedGrammar_charge_output skeleton_productive
    (γ := skeleton.unitCharge) (fun _ _ => one_pos) hPp hPpos hPsub
  have hA' : ∀ p, Pg.output 1 p = if p.val = 0 then a else 1 - a := fun p => by
    rw [hout]; exact hA p
  have hB' : ∀ p, Pg.output 2 p = if p.val ≤ 1 then b / 2 else (1 - b) / 3 := fun p => by
    rw [hout]; exact hB p
  have hq1 : 0 ≤ P 0 toOne := (hPpos 0 toOne).le
  have hq2 : 0 ≤ P 0 toTwo := (hPpos 0 toTwo).le
  have hstay : P 1 stayOne = a := by rw [hA]; rfl
  have hexit : P 1 exitOne = 1 - a := by rw [hA]; rfl
  have hsingle : (Pm : Measure (skeleton.Derivation 0)) {aDeriv k} =
      ENNReal.ofReal (P 0 toOne * (a ^ k * (1 - a))) := by
    rw [hPm, RootConditioning.derivationMeasure_singleton skeleton hPp hPsub, prob_aDeriv, hstay,
        hexit]
  refine ⟨?_, hsingle⟩
  have htot := SizeEquipartition.derivationMeasure_nodeCount_eq hPp hPsub 0 (k + 2)
  rw [← hPm, ← hout, strataSum_zero_eq Pg hA' hB' 1 k, hout] at htot
  simp only [ENNReal.rpow_one] at htot
  have hsplit : {τ : skeleton.Derivation 0 | nodeCount τ = k + 2} =
      {τ | nodeCount τ = k + 2 ∧ 0 < τ.visitCount 2} ∪ {aDeriv k} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro h
      by_cases hv : 0 < τ.visitCount 2
      · exact Or.inl ⟨h, hv⟩
      · refine Or.inr ?_
        rw [(two_le_nodeCount_and_eq_aDeriv τ).2 (Nat.eq_zero_of_not_pos hv), h]
        rfl
    · rintro (h | rfl)
      · exact h.1
      · exact nodeCount_aDeriv k
  have hdisj : Disjoint {τ : skeleton.Derivation 0 | nodeCount τ = k + 2 ∧ 0 < τ.visitCount 2}
      {aDeriv k} := Set.disjoint_singleton_right.2 fun h => by
    rw [Set.mem_ofPred_eq, visitCount_aDeriv] at h
    exact lt_irrefl 0 h.2
  rw [hsplit, measure_union hdisj (measurableSet_singleton _), hsingle] at htot
  have hAeq : ENNReal.ofReal (P 0 toOne * (a ^ k * (1 - a))) =
      ENNReal.ofReal a ^ k * (ENNReal.ofReal (P 0 toOne) * ENNReal.ofReal (1 - a)) := by
    rw [← ENNReal.ofReal_pow ha0.le, ← ENNReal.ofReal_mul hq1, ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have hBeq : (2 * ENNReal.ofReal (b / 2)) ^ k *
      (ENNReal.ofReal (P 0 toTwo) * (3 * ENNReal.ofReal ((1 - b) / 3))) =
      ENNReal.ofReal (P 0 toTwo * (b ^ k * (1 - b))) := by
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (b / 2) = ENNReal.ofReal b := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    have h3 : (3 : ℝ≥0∞) * ENNReal.ofReal ((1 - b) / 3) = ENNReal.ofReal (1 - b) := by
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [h2, h3, ← ENNReal.ofReal_pow hb0.le, ← ENNReal.ofReal_mul hq2,
      ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  rw [← hAeq, hBeq, add_comm (ENNReal.ofReal _)] at htot
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 htot

include ha0 ha1 hb0 hb1 hPpos hPsub hA hB hPm in
/-- **Almost every derivation of a size is `A`'s one derivation**: `P(|τ| = n, τ visits B) ≤ C
(b/a)^n P(|τ| = n)`, one `C ≥ 0` for all `n`. Here `P` is proper, strictly positive and subcritical,
`0 < a < 1` and `0 < b < 1`. At `A` the stay has probability `a` and the exit `1 − a`, and at `B`
each of the two stays has `b/2` and each of the three exits `(1 − b)/3`. -/
theorem measure_visits_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = n ∧ 0 < τ.visitCount 2} ≤
        ENNReal.ofReal (C * (b / a) ^ n) *
          (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = n} := by
  have hq1 : 0 < P 0 toOne := hPpos 0 toOne
  have hq2 : 0 < P 0 toTwo := hPpos 0 toTwo
  refine ⟨P 0 toTwo * (1 - b) * a ^ 2 / (P 0 toOne * (1 - a) * b ^ 2),
    div_nonneg (by nlinarith [mul_pos hq2 (sub_pos.2 hb1)]) (by
      have := mul_pos (mul_pos hq1 (sub_pos.2 ha1)) (pow_pos hb0 2); exact this.le), fun n => ?_⟩
  by_cases hn : n < 2
  · have hempty : {τ : skeleton.Derivation 0 | nodeCount τ = n ∧ 0 < τ.visitCount 2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun τ h => by
        have := (two_le_nodeCount_and_eq_aDeriv τ).1
        have := h.1
        omega
    rw [hempty, measure_empty]
    exact bot_le
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨hvis, hsingle⟩ := measure_visits_eq ha0 hb0 hPp hPpos hPsub hA hB Pm hPm k
  rw [hvis]
  calc ENNReal.ofReal (P 0 toTwo * (b ^ k * (1 - b)))
      = ENNReal.ofReal (P 0 toTwo * (1 - b) * a ^ 2 / (P 0 toOne * (1 - a) * b ^ 2) *
          (b / a) ^ (k + 2)) * ENNReal.ofReal (P 0 toOne * (a ^ k * (1 - a))) := by
        rw [← ENNReal.ofReal_mul (by
          have := mul_pos (mul_pos hq1 (sub_pos.2 ha1)) (pow_pos hb0 2)
          positivity)]
        congr 1
        have ha : a ≠ 0 := ha0.ne'
        have hb : b ≠ 0 := hb0.ne'
        have h1a : 1 - a ≠ 0 := (sub_pos.2 ha1).ne'
        rw [div_pow, pow_add, pow_add]
        field_simp
    _ ≤ _ := by
        rw [← hsingle]
        gcongr
        intro τ h
        rw [Set.mem_singleton_iff.1 h]
        exact nodeCount_aDeriv k

end Share

end TiedBranchSize

namespace TiedBranchSize

open Skeleton TiedBranchWitness DerivationLaw

/-! ### The budget forces linear size -/

/-- **The budget forces linear size on the witness.** At every base with rows `(a, b)`, `0 < b < a <
1`, along the sweep `CappedRamp.stageLaws` at any ratio cap and over any repeat measure (`δ ∈ (0,
4/5)`, `η > 0`, any clock with slack), at every checkpoint `N_{j+1}` some stage law used by then has
expected size at least `(1 − 5δ/4)² N_{j+1}/4 − C`, one `C` for all checkpoints. Here `P` is proper,
strictly positive and subcritical. -/
theorem budget_size {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hba : b < a) {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hPsub : skeleton.IsSubcriticalLaw P)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    (Cap : CappedRamp.RatioCap.{0} (skeleton.Derivation 0))
    (R : RepeatMeasure (skeleton.Derivation 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ45 : δ < 4 / 5) {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ) :
    ∃ C : ℝ, ∀ j : ℕ, ∃ i < N (j + 1),
      ENNReal.ofReal ((1 - 5 * δ / 4) ^ 2 * N (j + 1) / 4 - C) ≤
        ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(CappedRamp.stageLaws Cap Pm nodeCount R δ η N
          (StageClock.stageOf N i) : Measure (skeleton.Derivation 0)) := by
  classical
  obtain ⟨C, hC0, hratio⟩ := measure_visits_le ha0 ha1 hb0 hb1 hPp hPpos hPsub hA hB Pm hPm
  set ρ : ℝ := b / a with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hb0.le ha0.le
  have hρ1 : ρ < 1 := (div_lt_one ha0).2 hba
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (4 * (C + 1)) by positivity) hρ1
  have hCm : C * ρ ^ (m + 1) ≤ δ / 4 := by
    have h1 : ρ ^ (m + 1) ≤ ρ ^ m := pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ m)
    have h2 : (C + 1) * ρ ^ m < δ / 4 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C + 1))] at hm
      nlinarith
    have h3 : 0 ≤ ρ ^ m := pow_nonneg hρ0 m
    nlinarith [mul_le_mul_of_nonneg_left h1 hC0]
  set S : Set (skeleton.Derivation 0) := {τ | τ.visitCount 2 = 0} with hS
  have hinj : Set.InjOn nodeCount S := fun x hx y hy hxy => by
    rw [(two_le_nodeCount_and_eq_aDeriv x).2 hx, (two_le_nodeCount_and_eq_aDeriv y).2 hy, hxy]
  have hpos : ∀ τ ∈ S, 1 ≤ nodeCount τ := fun τ _ => one_le_nodeCount τ
  have hfin : {τ | τ ∉ S ∧ nodeCount τ ≤ m}.Finite :=
    ((Set.finite_coe_iff (s := {τ : skeleton.Derivation 0 |
      nodeCount τ ∈ Finset.range (m + 1)})).1
      (DerivationSizeCount.instFiniteDerivMem skeleton 0 (Finset.range (m + 1)) :)).subset
      fun τ h => Finset.mem_range.2 (Nat.lt_succ_of_le h.2)
  set K : ℝ := ({τ | τ ∉ S ∧ nodeCount τ ≤ m}.ncard : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨K / 2, fun j => ?_⟩
  have hNpos : 0 < N (j + 1) := hN.one_le (j + 1)
  refine SizeCutDiscovery.exists_ofReal_le_of_forall_le hNpos _ fun ℓ hℓ hall => ?_
  have hℓ1 : 1 ≤ ℓ := by
    have h1 := (one_le_lintegral_nodeCount _).trans (hall 0 hNpos)
    exact ENNReal.one_le_ofReal.1 h1
  have hrate := (CappedRamp.stageLaws_discovery_rate_of_derivations skeleton_productive hPp hPpos
    hPsub Cap Pm hPm R not_isAcyclicBelow_zero hN hδ (by linarith) hη).1 j
  have hsw := ratioCap_isBudgetedSweep_of_derivations skeleton_productive hPp hPpos hPsub Cap Pm
    hPm R not_isAcyclicBelow_zero hN hδ hη
  have htail : ∀ i < N (j + 1),
      (CappedRamp.stageLaws Cap Pm nodeCount R δ η N (StageClock.stageOf N i) :
        Measure (skeleton.Derivation 0)) {τ | τ ∉ S ∧ m < nodeCount τ} ≤
        ENNReal.ofReal (δ / 4) := by
    intro i _
    have hmem := ClassInvariantLaw.IsMember.of_truncatedSize
      (hsw.isMember (StageClock.stageOf N i))
    have hcls := ClassInvariantLaw.IsMember.measure_class_inter_le hmem {τ | 0 < τ.visitCount 2}
      (fun n => ENNReal.ofReal (C * ρ ^ n)) hratio
    have ht := ClassInvariantLaw.measure_tail_le _ nodeCount {τ | 0 < τ.visitCount 2} hC0 hρ0
      hρ1.le hcls m
    have hset : {τ : skeleton.Derivation 0 | τ ∉ S ∧ m < nodeCount τ} =
        {τ | τ ∈ {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2} ∧ m < nodeCount τ} := by
      ext τ
      simp [hS, Nat.pos_iff_ne_zero]
    rw [hset]
    exact ht.trans (ENNReal.ofReal_le_ofReal hCm)
  set M : ℝ := ((N (j + 1) : ℕ) : ℝ) with hMdef
  have hM : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hNpos
  have hMℓ : 0 < M * ℓ := by positivity
  have hx : 0 < Real.sqrt (M * ℓ) := Real.sqrt_pos.2 hMℓ
  have hU := SizeCutDiscovery.integral_distinctCountUpto_le_sizeCut nodeCount S hinj hpos m
    hfin N (CappedRamp.stageLaws Cap Pm nodeCount R δ η N) (N (j + 1)) hx hℓ
    (by positivity : (0 : ℝ) ≤ δ / 4) hall htail
  rw [← hMdef, show M * ℓ / Real.sqrt (M * ℓ) = Real.sqrt (M * ℓ) from Real.div_sqrt] at hU
  set y := Real.sqrt (M * ℓ) with hy
  have hy2 : y ^ 2 = M * ℓ := Real.sq_sqrt hMℓ.le
  have hbound : (1 - 5 * δ / 4) * M - K ≤ 2 * y := by
    have := hrate.trans hU
    rw [← hK] at this
    nlinarith
  set c : ℝ := 1 - 5 * δ / 4 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by rw [hc]; linarith
  have hcK : c * K ≤ K := by nlinarith
  by_cases hcase : c * M - K ≤ 0
  · have : c * (c * M) ≤ c * K := mul_le_mul_of_nonneg_left (by linarith) hc0.le
    nlinarith
  · push Not at hcase
    have hsq : (c * M - K) ^ 2 ≤ (2 * y) ^ 2 := pow_le_pow_left₀ hcase.le hbound 2
    have h4 : (c ^ 2 * M - 2 * c * K) * M ≤ (4 * ℓ) * M := by nlinarith
    have h5 := le_of_mul_le_mul_right h4 (by linarith)
    nlinarith

/-- **A non-rigid reach alone does not force sublinear size: the witness.** On the three-rule
grammar with the two-stay cyclic component at `B`: the unit base is proper, strictly positive and
subcritical, with rows `(1 − 1/√2, 1/√2)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B` for some
`0 < b < 1 − 1/√2`; at most one derivation of each size never visits `B`; and at every proper,
strictly positive, subcritical base with rows `(a, b)`, `0 < b < a < 1`,
`P(|τ| = n, τ visits B) ≤ C (b/a)^n P(|τ| = n)` and along the sweep at every budget `δ ∈ (0, 4/5)`,
tolerance `η > 0` and clock with slack, at every ratio cap and over every repeat measure, some stage
law used by each checkpoint `N_{j+1}` has expected size at least `(1 − 5δ/4)² N_{j+1}/4 − C`. -/
theorem tied_branch_size_witness :
    (skeleton.IsProperLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
      skeleton.IsPositiveLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
      skeleton.IsSubcriticalLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
      (∀ e : skeleton.Production 1,
        skeleton.chart skeleton.unitCharge skeleton.equalShares 1 e =
          if e.val = 0 then 1 - 1 / Real.sqrt 2 else 1 / Real.sqrt 2) ∧
      ∃ b : ℝ, 0 < b ∧ b < 1 - 1 / Real.sqrt 2 ∧
        ∀ e : skeleton.Production 2,
          skeleton.chart skeleton.unitCharge skeleton.equalShares 2 e =
            if e.val ≤ 1 then b / 2 else (1 - b) / 3) ∧
    (∀ n : ℕ, Nat.card {τ : skeleton.Derivation 0 //
        nodeCount τ = n ∧ τ.visitCount 2 = 0} ≤ 1) ∧
    ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → b < a →
      ∀ (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P),
        skeleton.IsPositiveLaw P → skeleton.IsSubcriticalLaw P →
        (∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3) →
      ∀ Pm : ProbabilityMeasure (skeleton.Derivation 0),
        (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0 →
      (∃ C : ℝ, ∀ n : ℕ,
        (Pm : Measure (skeleton.Derivation 0))
            {τ | nodeCount τ = n ∧ 0 < τ.visitCount 2} ≤
          ENNReal.ofReal (C * (b / a) ^ n) *
            (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = n}) ∧
      ∀ (Cap : CappedRamp.RatioCap.{0} (skeleton.Derivation 0))
        (R : RepeatMeasure (skeleton.Derivation 0)),
      ∀ δ : ℝ, 0 < δ → δ < 4 / 5 → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
        ∃ C : ℝ, ∀ j : ℕ, ∃ i < N (j + 1),
          ENNReal.ofReal ((1 - 5 * δ / 4) ^ 2 * N (j + 1) / 4 - C) ≤
            ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(CappedRamp.stageLaws Cap Pm nodeCount R δ η N
              (StageClock.stageOf N i) : Measure (skeleton.Derivation 0)) := by
  obtain ⟨hp, hpos, hsub⟩ := ChargedChartBijection.chart_mem skeleton_productive
    (γ := skeleton.unitCharge) (fun _ _ => one_pos) isShareVector_equalShares
  refine ⟨⟨hp, hpos, hsub, chart_unit_one, unitStayB, unitStayB_pos_lt.1, unitStayB_pos_lt.2,
    chart_unit_two⟩, card_noVisit_le_one, fun a b ha0 ha1 hb0 hb1 hba P hPp hPpos hPsub hA hB Pm
    hPm => ⟨?_, fun Cap R δ hδ hδ45 η hη N σ hN =>
      budget_size ha0 ha1 hb0 hb1 hba hPp hPpos hPsub hA hB Pm hPm Cap R hδ hδ45 hη hN⟩⟩
  obtain ⟨C, -, hC⟩ := measure_visits_le ha0 ha1 hb0 hb1 hPp hPpos hPsub hA hB Pm hPm
  exact ⟨C, hC⟩

end TiedBranchSize

end PricedGrammars
