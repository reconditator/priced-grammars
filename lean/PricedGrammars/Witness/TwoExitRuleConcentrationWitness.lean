/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.StructureChange.ReplicatingAnnotation
public import PricedGrammars.Sweep.Laps.ForcedStaySegments
public import PricedGrammars.Witness.CoarsestMergeWitnesses
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.DerivationLaw.BranchingProcess.OffspringProductPairGraph
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# A cycle with two exit rules on which the minimum concentrates mass

The witness grammar is the two-rule cycle `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y`
(`CoarsestMergeWitness.start`, rules `A = 0`, `B = 1`, productions `0` the reference and `1` the
terminal one). Both rules are exit rules of the one cyclic component `{A, B}`. The decorated
skeleton's rows of a law of this grammar are computed at the derivations needed: a copy with a
positive count takes a forced stay, passing the count one lower to the other rule, and a spent copy
draws by the law.

So forcing a minimum can give one derivation more mass than the base law gives any derivation
(`Laps.TwoExitRuleWitness.concentration_witness`); the grammar is also read by
`TwoExitRuleCollisionWitness`.

## Main definitions

* `Laps.TwoExitRuleWitness.refProduction`, `Laps.TwoExitRuleWitness.stopProduction` — the reference
  and the terminal production of a rule.
* `Laps.TwoExitRuleWitness.stopDeriv`, `Laps.TwoExitRuleWitness.refStop` — the
  derivations `x` / `y` of one rule, and `a B y` from `A`.
* `Laps.TwoExitRuleWitness.occB`, `Laps.TwoExitRuleWitness.spentLabel` — the one child
  occurrence of `A → a⟨B⟩`, and the label `(0, false)`.

## Main results

* `Laps.TwoExitRuleWitness.isSubcriticalLaw_rows_start` — at EVERY setting the decorated
  skeleton's rows of a proper law whose two reference productions have probability below one are
  subcritical (a test vector growing with the count).
* `Laps.TwoExitRuleWitness.forcedLaw_refStop` — at a setting with minimum one and width one on
  the cycle, for such a law, the forced law from `A` gives `a B y` the probability of `B → y`.
* `Laps.TwoExitRuleWitness.concentration_witness` — for a proper law with `P(a B | A) = 1/2` and
  `P(b A | B) = 1/10`: the cycle is the one cyclic component, both rules are exit rules, the forced
  law at minimum one and width one (switch off) gives some derivation mass `9/10` (it is `a B y`,
  `Laps.TwoExitRuleWitness.forcedLaw_refStop`), and the base law gives every derivation from `A`
  mass at most `1/2`.

## Modeling decisions

* The grammar is the `CoarsestMergeWitness.start`, whose productions are `Fin 2`;
  `refProduction` and `stopProduction` name them as productions of a rule.
* The forced law is `Laps.DecoratedSkeleton.forcedLaw`; its point mass is computed as the sum over
  the labelled derivations forgetting to the derivation (`DecoratedSkeleton.forcedLaw_singleton`),
  which needs the subcriticality of the decorated skeleton's rows, proved here for this grammar.
* The base law is read through `Skeleton.derivationMeasure` at the given rows; its
  subcriticality comes from the two reference probabilities being below one.

## Scope

Everything here is about this one grammar, as a witness grammar showing that the minimum of a
setting can concentrate mass on a derivation beyond the base's largest derivation mass. Only the
masses stated are computed; nothing is claimed about other derivations or other settings beyond the
subcriticality of the rows.

## Tags

witness, decorated law, forced law, exit rule, concentration
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars
namespace Laps
namespace TwoExitRuleWitness
open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation DerivationNodes
open CoarsestMergeWitness (start)

/-- The reference production `R → ⟨other rule⟩` of a rule of the witness. -/
def refProduction (R : Fin 2) : start.Production R := (0 : Fin 2)

/-- The terminal production of a rule of the witness. -/
def stopProduction (R : Fin 2) : start.Production R := (1 : Fin 2)

theorem production_cases {R : Fin 2} (p : start.Production R) : p = refProduction R ∨ p
    = stopProduction R := by
  change Fin 2 at p
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem refProduction_ne_stopProduction (R : Fin 2) : refProduction R ≠ stopProduction R := by
  change (0 : Fin 2) ≠ 1
  decide

/-- Summing over the two productions of a rule of the witness. -/
theorem sum_production {M : Type*} [AddCommMonoid M] (R : Fin 2) (f : start.Production R → M) :
    ∑ p, f p = f (refProduction R) + f (stopProduction R) :=
  Fin.sum_univ_two f

theorem mult_start_zero (R : Fin 2) : start.mult R (refProduction R) (R + 1) = 1 := by
  change (if (0 : Fin 2).val = 0 ∧ R + 1 ≠ R then 1 else 0) = 1
  fin_cases R <;> decide

theorem mult_start_one (R S : Fin 2) : start.mult R (stopProduction R) S = 0 := by
  change (if (1 : Fin 2).val = 0 ∧ S ≠ R then 1 else 0) = 0
  simp

theorem refs_start {R S : Fin 2} (h : S ≠ R) : Refs start R S :=
  ⟨refProduction R, by
    change (if (0 : Fin 2).val = 0 ∧ S ≠ R then 1 else 0) ≠ 0
    simp [h]⟩

theorem component_start (R : Fin 2) : component start R = Finset.univ := by
  ext S
  simp only [Finset.mem_univ, iff_true, mem_component_iff]
  by_cases h : S = R
  · exact Or.inl h
  · exact Or.inr ⟨Relation.TransGen.single (refs_start h),
      Relation.TransGen.single (refs_start (Ne.symm h))⟩

theorem not_isAcyclicComponent_start (R : Fin 2) : ¬ IsAcyclicComponent start R := by
  intro h
  have h1 := h.1
  rw [component_start] at h1
  have : (Finset.univ : Finset (Fin 2)).card = ({R} : Finset (Fin 2)).card := by rw [h1]
  simp at this

theorem cycComponents_start : cycComponents start = {Finset.univ} := by
  ext C
  rw [mem_cycComponents, Finset.mem_singleton]
  constructor
  · rintro ⟨R, -, rfl⟩
    exact component_start R
  · rintro rfl
    exact ⟨0, not_isAcyclicComponent_start 0, component_start 0⟩

theorem isStay_iff (R : Fin 2) (p : start.Production R) : IsStay start R p ↔ p = refProduction R
    := by
  constructor
  · rintro ⟨S, -, h⟩
    rcases production_cases p with hp | hp
    · exact hp
    · subst hp
      exact absurd (mult_start_one R S) h
  · rintro rfl
    refine ⟨R + 1, by rw [component_start]; exact Finset.mem_univ _, ?_⟩
    change (if (0 : Fin 2).val = 0 ∧ R + 1 ≠ R then 1 else 0) ≠ 0
    fin_cases R <;> decide

theorem isCyclicExitRule_start (R : Fin 2) : IsCyclicExitRule start R :=
  ⟨not_isAcyclicComponent_start R, ⟨stopProduction R, fun h =>
    refProduction_ne_stopProduction R ((isStay_iff R _).1 h).symm⟩⟩

/-- The sum of a function of the rules over the references of a production of the witness reads the
other rule alone. -/
theorem sum_mult_start (R : Fin 2) (p : start.Production R) (x : Fin 2 → ℝ) :
    ∑ S, (start.mult R p S : ℝ) * x S = (start.mult R p (R + 1) : ℝ) * x (R + 1) := by
  rw [Fin.sum_univ_two]
  change Fin 2 at p
  change ((if p.val = 0 ∧ (0 : Fin 2) ≠ R then 1 else 0 : ℕ) : ℝ) * x 0 +
      ((if p.val = 0 ∧ (1 : Fin 2) ≠ R then 1 else 0 : ℕ) : ℝ) * x 1 =
      ((if p.val = 0 ∧ R + 1 ≠ R then 1 else 0 : ℕ) : ℝ) * x (R + 1)
  fin_cases p <;> fin_cases R <;> simp

theorem sum_P_start {P : start.ProdFun} (hPp : start.IsProperLaw P) (R : Fin 2) :
    P R (refProduction R) + P R (stopProduction R) = 1 := by
  have h := hPp.2 R
  rw [← h]
  exact (sum_production R (P R)).symm

theorem isSubcriticalLaw_start {P : start.ProdFun} (hPp : start.IsProperLaw P)
    (h0 : P 0 (refProduction 0) < 1) (h1 : P 1 (refProduction 1) < 1) : start.IsSubcriticalLaw P
        := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt hPp.1 (d := fun _ => 1) (fun _ => one_pos)
    fun R => ?_
  rw [Skeleton.mulVec_meanMatrix_apply]
  rw [sum_production R, sum_mult_start R (refProduction R), sum_mult_start R (stopProduction R),
      mult_start_zero,
    mult_start_one, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_one, mul_one, mul_one]
  fin_cases R
  · exact h0
  · exact h1

theorem prob_le_half {P : start.ProdFun} (hPp : start.IsProperLaw P)
    (hA : P 0 (refProduction 0) = 1 / 2) (τ : start.Derivation 0) : τ.prob P ≤ 1 / 2 := by
  cases τ with
  | node p ch =>
    rw [Derivation.prob_node]
    have hle : ∏ c : Σ S, Fin (start.mult 0 p S), (ch c.1 c.2).prob P ≤ 1 :=
      Finset.prod_le_one (fun c _ => Derivation.prob_nonneg hPp.1 _)
        (fun c _ => EntropyLedger.prob_le_one hPp _)
    refine (mul_le_of_le_one_right (hPp.1 0 p) hle).trans ?_
    have hs := sum_P_start hPp 0
    rcases production_cases p with rfl | rfl
    · exact hA.le
    · linarith

/-- A copy of a rule of the witness carrying a nonzero row has, below a positive count, children of
smaller count, and below count `0`, children of count `0`. -/
theorem sum_mult_rows_le (σ : DecoratedSkeleton start) {P : start.ProdFun} (R : Fin 2) (j : σ.Label)
    (e : σ.replicate.Production ⟨R, j⟩) (he : σ.rows P ⟨R, j⟩ e ≠ 0) :
    ∑ y, (σ.replicate.mult ⟨R, j⟩ e y : ℝ) * ((y.2.1 : ℕ) + 1 : ℝ) ≤
      if (j.1 : ℕ) = 0 then ∑ y, (σ.replicate.mult ⟨R, j⟩ e y : ℝ) * 1
      else ∑ y, (σ.replicate.mult ⟨R, j⟩ e y : ℝ) * (j.1 : ℕ) := by
  have hall : σ.Allowed ⟨R, j⟩ e := by
    by_contra h
    exact he (DecoratedSkeleton.rows_eq_zero_of_not_allowed P h)
  obtain ⟨p, c⟩ := e
  have hocc : ∀ y : Σ _ : Fin 2, σ.Label, σ.replicate.mult ⟨R, j⟩ ⟨p, c⟩ y ≠ 0 →
      ∃ i : Fin (start.mult R p y.1), c ⟨y.1, i⟩ = y.2 := by
    rintro ⟨S, k⟩ hy
    have hy' : (Finset.univ.filter fun i : Fin (start.mult R p S) => c ⟨S, i⟩ = k).card ≠ 0 := hy
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.mp hy'
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hmem : ∀ S : Fin 2, S ∈ component start R := fun S => by
      rw [component_start]; exact Finset.mem_univ S
  split_ifs with hj
  · refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : σ.replicate.mult ⟨R, j⟩ ⟨p, c⟩ y = 0
    · simp [hy]
    · obtain ⟨i, hi⟩ := hocc y hy
      have h0 := DecoratedSkeleton.count_eq_zero_of_allowed_of_spent hall
          (not_isAcyclicComponent_start R) hj
        (o := ⟨y.1, i⟩) (hmem _)
      change ((c ⟨y.1, i⟩).1 : ℕ) = 0 at h0
      rw [hi] at h0
      rw [h0]
      simp
  · refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : σ.replicate.mult ⟨R, j⟩ ⟨p, c⟩ y = 0
    · simp [hy]
    · obtain ⟨i, hi⟩ := hocc y hy
      have hlt := DecoratedSkeleton.count_lt_of_allowed_of_isCyclicExitRule hall
          (isCyclicExitRule_start R) hj
        (o := ⟨y.1, i⟩) (hmem _)
      change ((c ⟨y.1, i⟩).1 : ℕ) < j.1 at hlt
      rw [hi] at hlt
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have : ((y.2.1 : ℕ) : ℝ) + 1 ≤ ((j.1 : ℕ) : ℝ) := by exact_mod_cast hlt
      exact this

/-- **The decorated skeleton's rows of the witness are subcritical**, at every setting, for a proper
law whose reference productions have probability below one. -/
theorem isSubcriticalLaw_rows_start (σ : DecoratedSkeleton start) {P : start.ProdFun}
    (hPp : start.IsProperLaw P) (h0 : ∀ R : Fin 2, P R (refProduction R) < 1) :
    σ.replicate.IsSubcriticalLaw (σ.rows P) := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (DecoratedSkeleton.rows_nonneg hPp.1)
    (d := fun y => ((y.2.1 : ℕ) : ℝ) + 1) (fun _ => by positivity) fun x => ?_
  obtain ⟨R, j⟩ := x
  rw [Skeleton.mulVec_meanMatrix_apply]
  have hsum1 : ∑ e, σ.rows P ⟨R, j⟩ e = 1 := (DecoratedSkeleton.isProperLaw_rows hPp.1).2 _
  have hbase : ∀ (e : σ.replicate.Production ⟨R, j⟩) (b : ℝ),
      ∑ y, (σ.replicate.mult ⟨R, j⟩ e y : ℝ) * b = (start.mult R e.1 (R + 1) : ℝ) * b := by
    rintro ⟨p, c⟩ b
    have := ReplicatingLaw.sum_replicateGraph_mult_mul (G := start) (Φ := fun _ => σ.Label) j p c
      (fun _ => b)
    refine this.trans ?_
    exact sum_mult_start R p (fun _ => b)
  have hterm : ∀ e : σ.replicate.Production ⟨R, j⟩,
      σ.rows P ⟨R, j⟩ e * ∑ y, (σ.replicate.mult ⟨R, j⟩ e y : ℝ) * ((y.2.1 : ℕ) + 1 : ℝ) ≤
        σ.rows P ⟨R, j⟩ e * (if (j.1 : ℕ) = 0 then (start.mult R e.1 (R + 1) : ℝ)
          else ((j.1 : ℕ) : ℝ)) := by
    intro e
    by_cases he : σ.rows P ⟨R, j⟩ e = 0
    · simp [he]
    refine mul_le_mul_of_nonneg_left ((sum_mult_rows_le σ R j e he).trans ?_)
      (DecoratedSkeleton.rows_nonneg hPp.1 _ _)
    have hm1 : (start.mult R e.1 (R + 1) : ℝ) ≤ 1 := by
      rcases production_cases e.1 with h | h
      · rw [h, mult_start_zero]; simp
      · rw [h, mult_start_one]; simp
    split_ifs with hj
    · rw [hbase, mul_one]
    · rw [hbase]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hm1
  refine lt_of_le_of_lt (Finset.sum_le_sum fun e _ => hterm e) ?_
  split_ifs with hj
  · -- spent copy: the reference production carries `P R 0`
    have hkept : σ.keptSet R j = Finset.univ := by
      have hc : σ.keptCandidates R j = Finset.univ := by
        unfold DecoratedSkeleton.keptCandidates
        rw [if_neg (fun h => h.2.1 hj), if_neg (fun h => not_isAcyclicComponent_start R h.1)]
      rw [DecoratedSkeleton.keptSet_eq_ite_keptCandidates]
      rw [hc, if_pos ⟨(0 : Fin 2), Finset.mem_univ _⟩]
    have hP1 : ∑ q : start.Production R, P R q = 1 :=
      hPp.2 R
    have hsplit : ∑ e : σ.replicate.Production ⟨R, j⟩,
        σ.rows P ⟨R, j⟩ e * (start.mult R e.1 (R + 1) : ℝ) = P R (refProduction R) := by
      rw [show (∑ e : σ.replicate.Production ⟨R, j⟩,
          σ.rows P ⟨R, j⟩ e * (start.mult R e.1 (R + 1) : ℝ)) =
          ∑ p : start.Production R, ∑ c : ValueTuple start (fun _ => σ.Label) p,
            σ.rows P ⟨R, j⟩ ⟨p, c⟩ * (start.mult R p (R + 1) : ℝ) from
        Fintype.sum_sigma _]
      simp only [DecoratedSkeleton.rows, hkept, keepRow_univ hP1, mul_comm _ (start.mult R _ _ : ℝ),
        ← Finset.mul_sum, DecoratedSkeleton.sum_labelFactor, mul_one]
      rw [sum_production R, mult_start_zero, mult_start_one]
      simp
    simp only [hj, Nat.cast_zero, zero_add]
    rw [hsplit]
    exact h0 R
  · rw [← Finset.sum_mul, hsum1, one_mul]
    linarith

/-- The derivation `y` (or `x`): a rule of the witness applying its terminal production. -/
def stopDeriv (S : Fin 2) : start.Derivation S :=
  .node (stopProduction S) fun T k => (Fin.cast (mult_start_one S T) k).elim0

/-- The derivation `a B y` of the witness: `A` applies its reference, `B` its terminal
production. -/
def refStop : start.Derivation 0 :=
  .node (refProduction 0) fun S _ => stopDeriv S

/-- The one child occurrence of the reference production of `A` in the witness. -/
def occB : Σ S : Fin 2, Fin (start.mult 0 (refProduction 0) S) :=
  ⟨1, ⟨0, by rw [show start.mult 0 (refProduction 0) 1 = 1 by decide]; exact one_pos⟩⟩

theorem eq_occB (o : Σ S : Fin 2, Fin (start.mult 0 (refProduction 0) S)) : o = occB := by
  rcases o with ⟨S, i⟩
  obtain rfl | rfl : S = 0 ∨ S = 1 := by fin_cases S <;> simp
  · exact (Fin.cast (show start.mult 0 (refProduction 0) 0 = 0 by decide) i).elim0
  · have hi : (i : ℕ) = 0 := by
      have := i.isLt
      have h1 : start.mult 0 (refProduction 0) 1 = 1 := by decide
      omega
    unfold occB
    congr 1
    exact Fin.ext hi

variable (σ : DecoratedSkeleton start)

/-- The spent label `(0, false)` of a setting of the witness. -/
def spentLabel : σ.Label := (⟨0, Nat.succ_pos _⟩, false)

/-- The relabelling of a terminal derivation of the witness does not read the values. -/
theorem annotateWith_stopDeriv (S : Fin 2) (φ φ' : Node (stopDeriv S) → σ.Label) (l : σ.Label) :
    annotateWith (Φ := fun _ => σ.Label) (stopDeriv S) φ l =
      annotateWith (Φ := fun _ => σ.Label) (stopDeriv S) φ' l := by
  revert φ φ'
  unfold stopDeriv
  intro φ φ'
  refine node_eq_of_childValues (Φ := fun _ => σ.Label)
    (funext fun o => (Fin.cast (mult_start_one S o.1) o.2).elim0)
    fun T i => ?_
  exact (Fin.cast (mult_start_one S T) i).elim0

theorem prob_annotateWith_stopDeriv {P : start.ProdFun} (hPp : start.IsProperLaw P) (S : Fin 2)
    (φ : Node (stopDeriv S) → σ.Label) (l : σ.Label) (hl : (l.1 : ℕ) = 0) :
    (annotateWith (Φ := fun _ => σ.Label) (stopDeriv S) φ l).prob (σ.rows P) = P S (stopProduction
        S) := by
  have hE : IsEmpty (Σ T : Fin 2, Fin (start.mult S (stopProduction S) T)) :=
    OffspringProduct.pairOffspringOneEmpty S
  revert φ
  unfold stopDeriv
  intro φ
  simp only [annotateWith]
  refine (Derivation.prob_node _ _ _).trans ?_
  have hE' : IsEmpty (Σ y : (Σ _ : Fin 2, σ.Label),
      Fin (σ.replicate.mult ⟨S, l⟩ ⟨(stopProduction S), childValues φ⟩ y)) :=
    ⟨fun c => isEmptyElim ((occEquiv (Φ := fun _ => σ.Label) l (childValues φ)).symm c)⟩
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have hc : σ.keptCandidates S l = Finset.univ := by
    unfold DecoratedSkeleton.keptCandidates
    rw [if_neg (fun h => h.2.1 hl), if_neg (fun h => not_isAcyclicComponent_start S h.1)]
  have hk : σ.keptSet S l = Finset.univ := by
    rw [DecoratedSkeleton.keptSet_eq_ite_keptCandidates]
    rw [hc, if_pos ⟨(0 : Fin 2), Finset.mem_univ _⟩]
  have hP1 : ∑ q : start.Production S, P S q = 1 :=
    hPp.2 S
  have hlf : σ.labelFactor S l (stopProduction S) (childValues φ) = 1 := by
    have h := σ.sum_labelFactor S l (stopProduction S)
    have hsub : ∀ c : ValueTuple start (fun _ => σ.Label) (stopProduction S),
        c = childValues φ := fun c => funext fun o => (Fin.cast (mult_start_one S o.1) o.2).elim0
    rwa [Fintype.sum_eq_single (childValues φ) (fun c hc => absurd (hsub c) hc)] at h
  have hkr : keepRow (P S) (σ.keptSet S l) (stopProduction S) = P S (stopProduction S) :=
    (congrArg (fun A => keepRow (P S) A (stopProduction S)) hk).trans (keepRow_univ hP1 _)
  change keepRow (P S) (σ.keptSet S l) (stopProduction S) *
    σ.labelFactor S l (stopProduction S) (childValues φ) = P S (stopProduction S)
  rw [hkr, hlf, mul_one]

theorem stayRow_start (P : start.ProdFun) (R : Fin 2) : stayRow start P R (refProduction R) = 1
    := by
  classical
  have hset : (Finset.univ.filter fun q => IsStay start R q) = {refProduction R} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact isStay_iff R q
  unfold stayRow
  rw [hset]
  unfold keepRow
  rw [if_pos (Finset.mem_singleton_self _), Finset.sum_singleton]
  split_ifs with h
  · simp
  · exact div_self h

/-- At a copy of `A` in the witness with a positive count the row of the reference production sends
the child `B` to the count one lower, with bit `false`. -/
theorem rows_refStop_root (P : start.ProdFun) (v : σ.Label) (hv : (v.1 : ℕ) ≠ 0)
    (c : ValueTuple start (fun _ => σ.Label) (refProduction 0)) :
    σ.rows P ⟨0, v⟩ ⟨refProduction 0, c⟩ = labelWindow false ((v.1 : ℕ) - 1) 1 (c occB) := by
  classical
  refine (DecoratedSkeleton.rows_apply_of_isCyclicExitRule σ P (isCyclicExitRule_start 0) hv
      (refProduction 0) c).trans
      ?_
  rw [stayRow_start, one_mul]
  have huniv : (Finset.univ : Finset (Σ S : Fin 2, Fin (start.mult 0 (refProduction 0) S))) =
      {occB} := by
    ext o
    simp [eq_occB o]
  have hdes : σ.IsDesignable 0 v occB :=
    Or.inr ⟨not_isAcyclicComponent_start 0, hv, by rw [component_start]; exact Finset.mem_univ _⟩
  have hdset : σ.designations 0 v (refProduction 0) = {some occB} := by
    unfold DecoratedSkeleton.designations
    have hf : (Finset.univ.filter fun o : Σ S : Fin 2, Fin (start.mult 0 (refProduction 0) S) =>
        σ.IsDesignable 0 v o) = {occB} := by
      rw [huniv]
      ext o
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hdes⟩⟩
    rw [hf, if_pos (Finset.singleton_nonempty _), Finset.image_singleton]
  unfold DecoratedSkeleton.labelFactor
  rw [hdset, Finset.card_singleton, Finset.sum_singleton, huniv, Finset.prod_singleton]
  simp only [Nat.cast_one, inv_one, one_mul]
  unfold DecoratedSkeleton.occFactor DecoratedSkeleton.target
  rw [if_neg (not_isAcyclicComponent_start 0),
    if_pos (by rw [component_start]; exact Finset.mem_univ _),
    if_neg hv, if_pos rfl, if_pos (isCyclicExitRule_start 0).2]

theorem prob_annotateWith_refStop {P : start.ProdFun} (hPp : start.IsProperLaw P)
    (ψ : Node refStop → σ.Label) (v : σ.Label) (hv : (v.1 : ℕ) = 1) :
    (annotateWith (Φ := fun _ => σ.Label) refStop ψ v).prob (σ.rows P) =
      labelWindow false 0 1 (childValues (Φ := fun _ => σ.Label) ψ occB) * P 1 (stopProduction 1)
          := by
  revert ψ
  unfold refStop
  intro ψ
  simp only [annotateWith]
  refine (Derivation.prob_node _ _ _).trans ?_
  rw [rows_refStop_root σ P v (by omega), hv]
  by_cases h0 : labelWindow false (1 - 1) 1 (childValues (Φ := fun _ => σ.Label) ψ occB) = 0
  · rw [h0, zero_mul, zero_mul]
  have hl := (labelWindow_ne_zero_iff _ _ _ _).mp h0
  have hl0 : ((childValues (Φ := fun _ => σ.Label) ψ occB).1 : ℕ) = 0 := by omega
  congr 1
  rw [← Equiv.prod_comp (occEquiv (Φ := fun _ => σ.Label) v (childValues ψ)),
    Fintype.prod_eq_single occB (fun o h => absurd (eq_occB o) h)]
  exact prob_annotateWith_stopDeriv σ hPp _ _ _ hl0

theorem annotateWith_refStop_congr (ψ ψ' : Node refStop → σ.Label) (v : σ.Label)
    (h : childValues (Φ := fun _ => σ.Label) ψ occB = childValues (Φ := fun _ => σ.Label) ψ' occB) :
    annotateWith (Φ := fun _ => σ.Label) refStop ψ v =
      annotateWith (Φ := fun _ => σ.Label) refStop ψ' v := by
  revert ψ ψ'
  unfold refStop
  intro ψ ψ' h
  simp only [annotateWith]
  refine node_eq_of_childValues (Φ := fun _ => σ.Label)
    (funext fun o => (eq_occB o).symm ▸ h) fun S i => ?_
  exact annotateWith_stopDeriv σ S _ _ _

theorem labelWindow_spentLabel : labelWindow false 0 1 (spentLabel σ) = 1 := by
  unfold labelWindow spentLabel
  rw [if_pos ⟨rfl, le_rfl, by simp⟩]
  simp

theorem eq_spentLabel {l : σ.Label} (h : labelWindow false 0 1 l ≠ 0) : l = spentLabel σ := by
  have hl := (labelWindow_ne_zero_iff _ _ _ _).mp h
  unfold spentLabel
  exact Prod.ext (Fin.ext (show (l.1 : ℕ) = 0 by omega)) hl.1

open Classical in
/-- From a copy of `A` with count one, the labelled derivations forgetting to `a B y` carry, in
total, the probability of `B → y`. Here `P` is a proper law of the witness. -/
theorem tsum_refStop {P : start.ProdFun} (hPp : start.IsProperLaw P) (v : σ.Label)
    (hv : (v.1 : ℕ) = 1) :
    ∑' u : σ.replicate.Derivation ⟨0, v⟩,
      (if (eraseValues u : start.Derivation 0) = refStop then
        ENNReal.ofReal (u.prob (σ.rows P)) else 0) = ENNReal.ofReal (P 1 (stopProduction 1)) := by
  set u₀ : σ.replicate.Derivation ⟨0, v⟩ :=
    annotateWith (Φ := fun _ => σ.Label) refStop (fun _ => spentLabel σ) v with hu₀
  have hkey : ∀ u : σ.replicate.Derivation ⟨0, v⟩, (eraseValues u : start.Derivation 0) =
      refStop →
        ∃ ψ : Node refStop → σ.Label, u = annotateWith (Φ := fun _ => σ.Label) refStop ψ v := by
    intro u h
    have key : ∀ (w : start.Derivation 0) (φ : Node w → σ.Label), w = refStop →
        annotateWith (Φ := fun _ => σ.Label) w φ v = u →
        ∃ ψ : Node refStop → σ.Label, u = annotateWith (Φ := fun _ => σ.Label) refStop ψ v := by
      rintro w φ rfl h'
      exact ⟨φ, h'.symm⟩
    exact key _ _ h (annotateWith_eraseValues u)
  rw [tsum_eq_single u₀]
  · rw [hu₀, if_pos (eraseValues_annotateWith (Φ := fun _ => σ.Label) refStop _ v),
      prob_annotateWith_refStop σ hPp _ v hv]
    unfold childValues
    rw [labelWindow_spentLabel, one_mul]
  · intro u hu
    split_ifs with h
    · obtain ⟨ψ, rfl⟩ := hkey u h
      rw [prob_annotateWith_refStop σ hPp _ v hv]
      by_cases h0 : labelWindow false 0 1 (childValues (Φ := fun _ => σ.Label) ψ occB) = 0
      · rw [h0, zero_mul, ENNReal.ofReal_zero]
      · exact absurd (annotateWith_refStop_congr σ ψ (fun _ => spentLabel σ) v
          (eq_spentLabel σ h0)) hu
    · rfl

/-- At a setting with minimum `m` and width `W` on the cycle, the start `A` of the witness draws its
count uniformly from `m, …, m + W − 1`, with bit `false`. -/
theorem startLaw_start {m W : ℕ} (hmin : ∀ C, σ.minimum C = m) (hwid : ∀ C, σ.width C = W)
    (v : σ.Label) : σ.startLaw 0 v = labelWindow false m W v := by
  unfold DecoratedSkeleton.startLaw DecoratedSkeleton.entryFactor DecoratedSkeleton.entryMin
      DecoratedSkeleton.entryWidth
  rw [if_neg (not_isAcyclicComponent_start 0), dif_neg (not_isAcyclicComponent_start 0),
    dif_neg (not_isAcyclicComponent_start 0), hmin, hwid]

/-- **The forced mass of `a B y`**: at a setting with minimum and width one on the cycle, for a
proper law whose reference productions have probability below one, the forced law of the witness
from `A` gives `a B y` the probability of `B → y`. -/
theorem forcedLaw_refStop (hmin : ∀ C, σ.minimum C = 1) (hwid : ∀ C, σ.width C = 1)
    {P : start.ProdFun} (hPp : start.IsProperLaw P) (h0 : ∀ R : Fin 2, P R (refProduction R) < 1) :
    σ.forcedLaw P hPp 0 {refStop} = ENNReal.ofReal (P 1 (stopProduction 1)) := by
  classical
  have C₀ : start.CycComponent :=
    ⟨Finset.univ, by rw [cycComponents_start]; exact Finset.mem_singleton_self _⟩
  have hb : 1 < σ.bound + 1 := by
    have := σ.minimum_add_width_le C₀
    rw [hmin, hwid] at this
    omega
  set v₁ : σ.Label := (⟨1, hb⟩, false) with hv₁
  rw [DecoratedSkeleton.forcedLaw_singleton hPp (isSubcriticalLaw_rows_start σ hPp h0),
    Finset.sum_eq_single v₁]
  · rw [startLaw_start σ hmin hwid, tsum_refStop σ hPp v₁ rfl]
    have : labelWindow false 1 1 v₁ = 1 := by
      unfold labelWindow
      rw [if_pos ⟨rfl, le_rfl, by simp [hv₁]⟩]
      simp
    rw [this, ENNReal.ofReal_one, one_mul]
  · intro v _ hv
    rw [startLaw_start σ hmin hwid]
    have hz : labelWindow false 1 1 v = 0 := by
      by_contra h
      have hl := (labelWindow_ne_zero_iff _ _ _ _).mp h
      exact hv (Prod.ext (Fin.ext (show (v.1 : ℕ) = 1 by omega)) hl.1)
    rw [hz, ENNReal.ofReal_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The minimum can concentrate mass** (a witness). On the two-rule cycle `A → a⟨B⟩ | x`,
`B → b⟨A⟩ | y` (`CoarsestMergeWitness.start`, `A = 0`, `B = 1`), at a proper law with
`P(a B | A) = 1/2` and `P(b A | B) = 1/10`: the cycle `{A, B}` is the only cyclic component and both
rules are exit rules; at the setting with minimum one and width one on the cycle (switch off) the
forced law from `A` gives some derivation mass `9/10` (it is `a B y`, `forcedLaw_refStop`); under
the base law every derivation from `A` has mass at most `1/2`. -/
theorem concentration_witness (P : start.ProdFun) (hPp : start.IsProperLaw P)
    (hA : P 0 (refProduction 0) = 1 / 2) (hB : P 1 (refProduction 1) = 1 / 10) :
    cycComponents start = {Finset.univ} ∧ (∀ R, IsCyclicExitRule start R) ∧
    (∃ τ : start.Derivation 0,
      (⟨fun _ => 1, fun _ => 1, fun _ => Nat.one_pos, false⟩ : DecoratedSkeleton start).forcedLaw P
          hPp 0
        {τ} = ENNReal.ofReal (9 / 10)) ∧
    ∀ τ : start.Derivation 0, start.derivationMeasure P hPp 0 {τ} ≤ ENNReal.ofReal (1 / 2) := by
  have h0 : ∀ R : Fin 2, P R (refProduction R) < 1 := by
    intro R
    fin_cases R
    · change P 0 (refProduction 0) < 1
      rw [hA]; norm_num
    · change P 1 (refProduction 1) < 1
      rw [hB]; norm_num
  refine ⟨cycComponents_start, isCyclicExitRule_start, ⟨refStop, ?_⟩, fun τ => ?_⟩
  · rw [forcedLaw_refStop _ (fun _ => rfl) (fun _ => rfl) hPp h0]
    have hs : P 1 (refProduction 1) + P 1 (stopProduction 1) = 1 := sum_P_start hPp 1
    congr 1
    linarith
  · rw [RootConditioning.derivationMeasure_singleton _ hPp (isSubcriticalLaw_start hPp (h0 0) (h0
        1))]
    exact ENNReal.ofReal_le_ofReal (prob_le_half hPp hA τ)

end TwoExitRuleWitness
end Laps
end PricedGrammars
