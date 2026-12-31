/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableHiddenChargeLevelWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Countable.ComponentLocalExtinction
import PricedGrammars.Countable.LocalSurvival

/-!
# What the level of local survival needs

Local survival at a rule is recursively enumerable at laws that finish with positive probability
from every rule and have an irreducible mean matrix. Here is a family for each hypothesis on which
it is `Π⁰₂`-complete. A path calls the rule `o` once at every event, and nothing comes back from
`o`: the mean matrix is reducible, and `o` is met again and again exactly when there are infinitely
many events. A path returns to its start with probability one half at every event, and has no end:
no rule finishes, and the start is met again and again under the same condition.

## Main results

* `LocalSurvivalLevelWitness.exists_isPiComplete_hasLocalSurvival_productive` — on productive
  skeletons at strictly positive laws, with reducible mean matrices, local survival is
  `Π⁰₂`-complete.
* `LocalSurvivalLevelWitness.exists_isPiComplete_hasLocalSurvival_isIrreducible` — at strictly
  positive laws with irreducible mean matrices, where no rule is productive, local survival is
  `Π⁰₂`-complete, and so is survival at the start read from the start itself.
* `le_avoidanceVector` — a vector at most one that lies below its image under the tree system with a
  set killed lies below the avoidance vector of the set.

## Modeling decisions

* On the path over a rule the pass at the start also calls `o`, so that the start reaches every rule
  at every event sequence.
* The leaks `2^{-(t+2)}` add up to less than one, so the path goes on for ever with positive
  probability.

## Scope

* The positive statements are in `PricedGrammars.Countable.LocalRateLevels`. No level is claimed for
  local survival in general.

## Tags

witness, countable skeleton, local survival, irreducible mean matrix, arithmetical hierarchy
-/

@[expose] public section

noncomputable section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- A vector with values at most one that vanishes on `A` and lies below its image under the tree
system elsewhere lies below the avoidance vector of `A`. -/
theorem le_avoidanceVector {V : Type*} {G : CountableSkeleton V}
    (Q : ∀ R, G.Production R → ℝ≥0∞) {A : Set V} {z : V → ℝ≥0∞} (h1 : z ≤ 1)
    (hz : z ≤ G.avoidanceMap Q A z) : z ≤ G.avoidanceVector Q A := by
  refine le_iInf fun n ↦ ?_
  induction n with
  | zero => exact h1
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hz.trans ((G.avoidanceMap Q A).monotone ih)

namespace LocalSurvivalLevelWitness

open HiddenChargeWitness

/-! ### The path over a rule -/

/-- **The path over a rule**: `R_t → b | ⟨R_{t+1}⟩`, with one more reference `⟨o⟩` on the pass at
`t = 0` and at every event `t`, and `o → b | b'`. The rule `o` is `none` and `R_t` is `some t`; the
pass is the production `true`. -/
def pathOver (ev : ℕ → Bool) : CountableSkeleton (Option ℕ) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R p := bif p then R.elim 0 fun t ↦ Finsupp.single (some (t + 1)) 1 +
    (bif decide (t = 0) || ev t then Finsupp.single none 1 else 0) else 0

/-- The law of the path: `R_t` stops with probability `2^{-(t+2)}`, and `o` is fair. -/
def pathRows (R : Option ℕ) (p : Bool) : ℝ≥0∞ :=
  R.elim 2⁻¹ fun t ↦ bif p then ((1 - stopShare t : ℝ≥0) : ℝ≥0∞) else stopShare t

theorem stopShare_add (t : ℕ) :
    (stopShare t : ℝ≥0∞) + ((1 - stopShare t : ℝ≥0) : ℝ≥0∞) = 1 := by
  have h : stopShare t ≤ 1 := (tailShare_lt_one (Sum.inr (Sum.inl (0, t)))).le
  rw [← ENNReal.coe_add, add_tsub_cancel_of_le h, ENNReal.coe_one]

theorem passShare_pos (t : ℕ) : 0 < ((1 - stopShare t : ℝ≥0) : ℝ≥0∞) :=
  ENNReal.coe_pos.2 (tsub_pos_of_lt (tailShare_lt_one (Sum.inr (Sum.inl (0, t)))))

theorem tsum_pathRows (R : Option ℕ) : ∑' p, pathRows R p = 1 := by
  rw [tsum_bool]
  rcases R with _ | t
  · exact ENNReal.inv_two_add_inv_two
  · exact stopShare_add t

variable {ev : ℕ → Bool}

variable (ev) in
/-- The law on the path over a rule: `R_t` stops with probability `2^{-(t+2)}` and passes with the
rest, and the two productions of `o` have probability `1/2` each. -/
def pathLaw : (pathOver ev).ProperLaw where
  productionLaw R := (⟨pathRows R, ENNReal.summable.hasSum_iff.2 (tsum_pathRows R)⟩ : PMF Bool)

theorem isPositiveLaw_pathLaw : IsPositiveLaw (pathLaw ev) := by
  rintro (_ | t) (_ | _)
  · exact (by simp : (0 : ℝ≥0∞) < 2⁻¹)
  · exact (by simp : (0 : ℝ≥0∞) < 2⁻¹)
  · exact ENNReal.coe_pos.2 (stopShare_pos t)
  · exact passShare_pos t

theorem productive_pathOver : (pathOver ev).Productive := fun _ ↦
  .step (false : Bool) fun _ h ↦ absurd rfl h

theorem reach_pathOver : ∀ R, (pathOver ev).Reach (some 0) R := by
  rintro (_ | t)
  · exact Relation.ReflTransGen.single ⟨(true : Bool), by simp [pathOver]⟩
  · induction t with
    | zero => exact Relation.ReflTransGen.refl
    | succ t ih => exact ih.tail ⟨(true : Bool), by simp [pathOver]⟩

theorem generatingMap_path_none (z : Option ℕ → ℝ≥0∞) :
    (pathOver ev).generatingMap (pathLaw ev).rows z none = 1 := by
  rw [generatingMap_apply]
  refine (tsum_bool _).trans ?_
  change (2⁻¹ : ℝ≥0∞) * (0 : Option ℕ →₀ ℕ).prod (fun S k ↦ z S ^ k) +
    2⁻¹ * (0 : Option ℕ →₀ ℕ).prod (fun S k ↦ z S ^ k) = 1
  rw [Finsupp.prod_zero_index, mul_one, ENNReal.inv_two_add_inv_two]

theorem generatingMap_path_some (z : Option ℕ → ℝ≥0∞) (t : ℕ) :
    (pathOver ev).generatingMap (pathLaw ev).rows z (some t) =
      stopShare t + ((1 - stopShare t : ℝ≥0) : ℝ≥0∞) *
        (z (some (t + 1)) * bif decide (t = 0) || ev t then z none else 1) := by
  rw [generatingMap_apply]
  refine (tsum_bool _).trans ?_
  change (stopShare t : ℝ≥0∞) * (0 : Option ℕ →₀ ℕ).prod (fun S k ↦ z S ^ k) +
    ((1 - stopShare t : ℝ≥0) : ℝ≥0∞) * (Finsupp.single (some (t + 1)) 1 +
      (bif decide (t = 0) || ev t then Finsupp.single none 1 else 0)).prod (fun S k ↦ z S ^ k) = _
  rw [Finsupp.prod_zero_index, mul_one, Finsupp.prod_add_index' (by simp)
    (fun _ _ _ ↦ pow_add _ _ _), Finsupp.prod_single_index (by simp), pow_one]
  cases decide (t = 0) || ev t <;> simp

/-- The bound `2^{-(t+1)}` on the chance of leaving the path from `R_t` on: if `a ≤ 2^{-(t+2)}`, the
stop probability at `R_t` plus `a` is at most `2^{-(t+1)}`. -/
theorem stopShare_add_le (t : ℕ) (a : ℝ≥0∞) (ha : a ≤ 2⁻¹ ^ (t + 2)) :
    (stopShare t : ℝ≥0∞) + a ≤ 2⁻¹ ^ (t + 1) := by
  have h : (stopShare t : ℝ≥0∞) = 2⁻¹ ^ (t + 2) := by
    rw [← ofFracCode_stopCode, stopCode, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_pow_half,
      pow_add, mul_comm]
    congr 1
    rw [ENNReal.ofFracCode_some, ← ENNReal.inv_pow]
    norm_num
  calc _ ≤ (2⁻¹ : ℝ≥0∞) ^ (t + 2) + 2⁻¹ ^ (t + 2) := add_le_add h.le ha
    _ = 2⁻¹ ^ (t + 1) := by
      rw [pow_succ _ (t + 1), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- **On the path over the rule `o` local survival at `o` says that there are infinitely many
events.** Here the law is `pathLaw`, at any sequence of events. -/
theorem hasLocalSurvival_pathOver_iff :
    (pathOver ev).HasLocalSurvival (pathLaw ev).rows none ↔ {t | ev t = true}.Infinite := by
  set v := (pathOver ev).avoidanceVector (pathLaw ev).rows {none} with hv
  have hv0 : v none = 0 := avoidanceVector_of_mem _ rfl
  have hv1 : ∀ R, v R ≤ 1 := avoidanceVector_le_one _ _
  have hvs : ∀ t, v (some t) = stopShare t + ((1 - stopShare t : ℝ≥0) : ℝ≥0∞) *
      (v (some (t + 1)) * bif decide (t = 0) || ev t then v none else 1) := fun t ↦ by
    rw [← generatingMap_path_some]
    refine (congrFun (avoidanceMap_avoidanceVector (pathLaw ev) {none}) (some t)).symm.trans ?_
    rw [avoidanceMap_apply, if_neg (by simp)]
  constructor
  · intro h
    by_contra hfin
    obtain ⟨N, hN⟩ := (Set.not_infinite.1 hfin).bddAbove
    obtain ⟨R, hR⟩ := h
    refine hR.ne ?_
    have hfix := generatingMap_localExtinctionProb (pathLaw ev) ({none} : Set (Option ℕ))
    set x := (pathOver ev).localExtinctionProb (pathLaw ev).rows {none}
    have hx0 : x none = 1 := (congrFun hfix none).symm.trans (generatingMap_path_none _)
    have hxs : ∀ t, x (some (t + 1)) = 1 → x (some t) = 1 := fun t ht ↦ by
      refine (congrFun hfix (some t)).symm.trans ((generatingMap_path_some _ t).trans ?_)
      rw [ht, hx0]
      cases decide (t = 0) || ev t <;> simpa using stopShare_add t
    have hlate : ∀ t, N < t → x (some t) = 1 := fun t ht ↦ by
      refine le_antisymm (localExtinctionProb_le_one _ _ _) ?_
      refine le_trans (le_of_eq ?_) (avoidanceVector_le_localExtinctionProb _ _ _)
      refine (avoidanceVector_eq_one_of_not_reach (pathLaw ev) fun hr ↦ ?_).symm
      have h : ∀ R, (pathOver ev).Reach (some t) R → ∃ s, R = some s ∧ t ≤ s := fun R hr ↦ by
        induction hr with
        | refl => exact ⟨t, rfl, le_rfl⟩
        | tail _ h ih =>
          obtain ⟨s, rfl, hs⟩ := ih
          obtain ⟨p, hp⟩ := h
          have hs' : (decide (s = 0) || ev s) = false := by
            rw [Bool.or_eq_false_iff]
            refine ⟨by simp; omega, Bool.eq_false_iff.2 fun h ↦ ?_⟩
            exact absurd (hN h) (by omega)
          rcases p with _ | _
          · exact absurd rfl hp
          · change (Finsupp.single (some (s + 1)) 1 + (bif decide (s = 0) || ev s then
              Finsupp.single none 1 else 0) : Option ℕ →₀ ℕ) _ ≠ 0 at hp
            rw [hs', cond_false, add_zero, Finsupp.single_apply] at hp
            split_ifs at hp with h'
            · exact ⟨s + 1, h'.symm, by omega⟩
            · exact absurd rfl hp
      obtain ⟨s, hs, -⟩ := h _ hr
      exact absurd hs (by simp)
    have hall : ∀ d t, N < t + d → x (some t) = 1 := fun d ↦ by
      induction d with
      | zero => exact fun t ht ↦ hlate t ht
      | succ d ih => exact fun t ht ↦ hxs t (ih (t + 1) (by omega))
    rcases R with _ | t
    · exact hx0
    · exact hall (N + 1) t (by omega)
  · intro hinf
    have hvb : ∀ d t, ev (t + d) = true → v (some t) ≤ 2⁻¹ ^ (t + 1) := fun d ↦ by
      induction d with
      | zero =>
        intro t ht
        rw [hvs, show ev t = true from ht, Bool.or_true, cond_true, hv0]
        exact stopShare_add_le t _ (by simp)
      | succ d ih =>
        intro t ht
        rw [hvs]
        refine stopShare_add_le t _ ((mul_le_of_le_one_left' (by
          rw [← stopShare_add t]; exact le_add_self)).trans ((mul_le_of_le_one_right' ?_).trans
            (ih (t + 1) (by rwa [show t + 1 + d = t + (d + 1) by omega]))))
        cases decide (t = 0) || ev t
        · exact le_rfl
        · exact hv1 none
    let z : Option ℕ → ℝ≥0∞ := fun R ↦ R.elim 1 fun t ↦ 2⁻¹ ^ (t + 1)
    have hz : (pathOver ev).generatingMap (pathLaw ev).rows z ≤ z := by
      rintro (_ | t)
      · exact (generatingMap_path_none z).le
      · rw [generatingMap_path_some]
        refine stopShare_add_le t _ ((mul_le_of_le_one_left' (by
          rw [← stopShare_add t]; exact le_add_self)).trans (mul_le_of_le_one_right' ?_))
        cases decide (t = 0) || ev t <;> exact le_rfl
    have hvz : v ≤ z := by
      rintro (_ | t)
      · exact hv1 none
      · obtain ⟨s, hs, hts⟩ := hinf.exists_gt t
        exact hvb (s - t) t (by rwa [Nat.add_sub_cancel' hts.le])
    refine ⟨some 0, (localExtinctionProb_le_of_generatingMap_le _ _ hz hvz (some 0)).trans_lt ?_⟩
    change (2⁻¹ : ℝ≥0∞) ^ (0 + 1) < 1
    simp

variable {α : Type*} [Primcodable α]

/-- The path over a rule, presented computably for a computable family of event sequences. -/
def pathPresentation {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    ComputablePresentation fun a ↦ pathOver (ev a) where
  refLists a R := [[], Option.casesOn R [] fun t ↦
    some (t + 1) :: bif decide (t = 0) || ev a t then [none] else []]
  computable_rows := by
    have h1 : Computable fun y : (α × Option ℕ) × ℕ ↦
        bif decide (y.2 = 0) || ev y.1.1 y.2 then ([none] : List (Option ℕ)) else [] :=
      Computable.cond (Primrec.or.to_comp.comp (Primrec.eq.decide.to_comp.comp Computable.snd
        (Computable.const 0)) (hev.comp (Computable.fst.comp Computable.fst) Computable.snd))
          (Computable.const _) (Computable.const _)
    have h2 : Computable fun y : (α × Option ℕ) × ℕ ↦ some (y.2 + 1) :: bif decide (y.2 = 0) ||
        ev y.1.1 y.2 then ([none] : List (Option ℕ)) else [] :=
      Computable.list_cons.comp (Computable.option_some.comp
        (Computable.succ.comp Computable.snd)) h1
    exact (Computable.list_cons.comp (Computable.const []) (Computable.list_cons.comp
      (Computable.option_casesOn Computable.snd (Computable.const []) h2.to₂)
        (Computable.const []))).to₂
  prodEquiv _ _ := finTwoEquiv.symm
  mult_eq a R b := by
    rcases b with _ | _
    · rfl
    · rcases R with _ | t
      · rfl
      · change _ = ((some (t + 1) :: bif decide (t = 0) || ev a t then [none] else []).map
          fun S ↦ Finsupp.single S 1).sum
        change Finsupp.single (some (t + 1)) 1 + (bif decide (t = 0) || ev a t then
          Finsupp.single none 1 else 0) = _
        cases decide (t = 0) || ev a t <;> simp

/-- The code of the law of the path. -/
def pathCode (y : Option ℕ × ℕ) : FracCode :=
  Option.casesOn y.1 (some (1, 1)) fun t ↦ bif decide (y.2 = 0) then stopCode t else passCode t

theorem computable_pathCode : Computable pathCode := by
  have h : Computable fun z : (Option ℕ × ℕ) × ℕ ↦
      bif decide (z.1.2 = 0) then stopCode z.2 else passCode z.2 :=
    Computable.cond (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst)
      (Computable.const 0)) (computable_stopCode.comp Computable.snd)
        (computable_passCode.comp Computable.snd)
  exact Computable.option_casesOn Computable.fst (Computable.const _) h.to₂

theorem isComputableRow_pathLaw {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    (pathPresentation hev).IsComputableRow fun a ↦ (pathLaw (ev a)).rows := by
  refine ⟨fun _ ↦ pathCode, (computable_pathCode.comp Computable.snd).to₂, fun a R p ↦ ?_⟩
  rcases R with _ | t
  · have h : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
      simp [ENNReal.ofFracCode_some, one_add_one_eq_two]
    exact h.symm
  · rcases p with _ | _
    · exact (ofFracCode_stopCode t).symm
    · exact (ofFracCode_passCode t).symm

/-- Nothing is referenced from the rule `o`, so the mean matrix is reducible. Here the skeleton is
the path over the rule `o` and the law is `pathLaw`, at any sequence of events. -/
theorem not_isIrreducible_pathLaw {ev : ℕ → Bool} :
    ¬((pathOver ev).meanMatrix (pathLaw ev).rows).IsIrreducible := by
  intro h
  obtain ⟨S, ⟨p, hp⟩, -⟩ := Relation.TransGen.head'_iff.1
    ((isIrreducible_meanMatrix_iff isPositiveLaw_pathLaw).1 h none none)
  cases p <;> exact hp rfl

/-- **With a reducible mean matrix local survival can be `Π⁰₂`-complete**: on a family of productive
skeletons in a computable presentation, with two productions at every rule, whose start reaches
every rule, at strictly positive proper laws with computable rows. -/
theorem exists_isPiComplete_hasLocalSurvival_productive :
    ∃ (G : Code → CountableSkeleton.{0, 0} (Option ℕ)) (P : ComputablePresentation G)
      (Q : ∀ c, (G c).ProperLaw), (∀ c R, (G c).Reach (some 0) R) ∧ (∀ c, (G c).Productive) ∧
      (∀ c, IsPositiveLaw (Q c)) ∧ (∀ c, ¬((G c).meanMatrix (Q c).rows).IsIrreducible) ∧
      P.IsComputableRow (fun c ↦ (Q c).rows) ∧
      IsPiComplete 2 fun c ↦ (G c).HasLocalSurvival (Q c).rows none := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  exact ⟨fun c ↦ pathOver (ev c), pathPresentation hev, fun c ↦ pathLaw (ev c),
    fun _ ↦ reach_pathOver, fun _ ↦ productive_pathOver, fun _ ↦ isPositiveLaw_pathLaw,
    fun c ↦ not_isIrreducible_pathLaw, isComputableRow_pathLaw hev,
    isPiComplete_of_iff_infinite he fun c ↦ hasLocalSurvival_pathOver_iff⟩

/-! ### The path with returns and no end -/

/-- **The path with returns**: `R_t → ⟨R_0⟩ | ⟨R_{t+1}⟩`. No rule is productive. The pass is the
production `true`. -/
def returnPath : CountableSkeleton ℕ where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult t p := Finsupp.single (bif p then t + 1 else 0) 1

/-- The return probability: one half at an event, `2^{-(t+2)}` at any other stage. -/
def returnShare (ev : ℕ → Bool) (t : ℕ) : ℝ≥0 := bif ev t then 2⁻¹ else stopShare t

theorem returnShare_pos (t : ℕ) : 0 < returnShare ev t := by
  unfold returnShare
  cases ev t
  · exact stopShare_pos t
  · simp

theorem returnShare_le (t : ℕ) : returnShare ev t ≤ 2⁻¹ := by
  unfold returnShare
  cases ev t
  · exact tailShare_le (Sum.inr (Sum.inl (0, t)))
  · exact le_rfl

theorem returnShare_lt_one (t : ℕ) : returnShare ev t < 1 :=
  (returnShare_le t).trans_lt (by rw [← NNReal.coe_lt_coe]; norm_num)

theorem returnShare_add (t : ℕ) :
    (returnShare ev t : ℝ≥0∞) + ((1 - returnShare ev t : ℝ≥0) : ℝ≥0∞) = 1 := by
  rw [← ENNReal.coe_add, add_tsub_cancel_of_le (returnShare_lt_one t).le, ENNReal.coe_one]

variable (ev) in
/-- The law on the path with returns `R_t → ⟨R_0⟩ | ⟨R_{t+1}⟩`: `R_t` returns with probability one
half at an event `t` and `2^{-(t+2)}` at any other stage, and passes with the rest. -/
def returnLaw : returnPath.ProperLaw where
  productionLaw t := (⟨fun p : Bool ↦ bif p then ((1 - returnShare ev t : ℝ≥0) : ℝ≥0∞) else
    returnShare ev t, ENNReal.summable.hasSum_iff.2 (by
      rw [tsum_bool]; exact returnShare_add t)⟩ : PMF Bool)

theorem isPositiveLaw_returnLaw : IsPositiveLaw (returnLaw ev) := by
  rintro t (_ | _)
  · exact ENNReal.coe_pos.2 (returnShare_pos t)
  · exact ENNReal.coe_pos.2 (tsub_pos_of_lt (returnShare_lt_one t))

theorem refs_returnPath (t : ℕ) : returnPath.Refs t 0 ∧ returnPath.Refs t (t + 1) :=
  ⟨⟨(false : Bool), by simp [returnPath]⟩, ⟨(true : Bool), by simp [returnPath]⟩⟩

theorem reach_returnPath (R S : ℕ) : returnPath.Reach R S := by
  refine Relation.ReflTransGen.head (refs_returnPath R).1 ?_
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ S ih => exact ih.tail (refs_returnPath S).2

theorem isIrreducible_returnLaw : (returnPath.meanMatrix (returnLaw ev).rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff isPositiveLaw_returnLaw).2 fun R S ↦
    Relation.TransGen.head' (refs_returnPath R).1 (reach_returnPath 0 S)

theorem generatingMap_returnPath (z : ℕ → ℝ≥0∞) (t : ℕ) :
    returnPath.generatingMap (returnLaw ev).rows z t = returnShare ev t * z 0 +
      ((1 - returnShare ev t : ℝ≥0) : ℝ≥0∞) * z (t + 1) := by
  rw [generatingMap_apply]
  refine (tsum_bool _).trans ?_
  change (returnShare ev t : ℝ≥0∞) * (Finsupp.single 0 1).prod (fun S k ↦ z S ^ k) +
    ((1 - returnShare ev t : ℝ≥0) : ℝ≥0∞) * (Finsupp.single (t + 1) 1).prod (fun S k ↦ z S ^ k) = _
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one]

/-- With infinitely many events the start `R_0` is met at arbitrarily late generations almost
surely, from every rule. Here the law is `returnLaw`, on the path with returns. -/
theorem localExtinctionProb_returnPath_of_infinite (h : {t | ev t = true}.Infinite) (t : ℕ) :
    returnPath.localExtinctionProb (returnLaw ev).rows {0} t = 0 := by
  set v := returnPath.avoidanceVector (returnLaw ev).rows {0} with hv
  have hv0 : v 0 = 0 := avoidanceVector_of_mem _ rfl
  have hvs : ∀ t, v (t + 1) = ((1 - returnShare ev (t + 1) : ℝ≥0) : ℝ≥0∞) * v (t + 2) := fun t ↦ by
    refine (congrFun (avoidanceMap_avoidanceVector (returnLaw ev) {0}) (t + 1)).symm.trans ?_
    rw [avoidanceMap_apply, if_neg (by simp), generatingMap_returnPath, ← hv, hv0, mul_zero,
      zero_add]
  have hle : ∀ t, v (t + 1) ≤ v (t + 2) := fun t ↦ by
    rw [hvs]
    exact mul_le_of_le_one_left' (by rw [← returnShare_add (ev := ev) (t + 1)]; exact le_add_self)
  have hmono : ∀ s t, v (t + 1) ≤ v (t + s + 1) := fun s ↦ by
    induction s with
    | zero => exact fun t ↦ le_rfl
    | succ s ih => exact fun t ↦ (ih t).trans (hle _)
  have hpow : ∀ k t, v (t + 1) ≤ 2⁻¹ ^ k := fun k ↦ by
    induction k with
    | zero => exact fun t ↦ by rw [pow_zero]; exact avoidanceVector_le_one _ _ _
    | succ k ih =>
      intro t
      obtain ⟨s, hs, hts⟩ := h.exists_gt t
      obtain ⟨d, rfl⟩ : ∃ d, s = t + d + 1 := ⟨s - t - 1, by omega⟩
      refine (hmono d t).trans ((hvs _).trans_le ?_)
      rw [pow_succ']
      refine mul_le_mul' (le_of_eq ?_) (ih _)
      have : returnShare ev (t + d + 1) = 2⁻¹ := by
        unfold returnShare; rw [show ev (t + d + 1) = true from hs, cond_true]
      rw [this]
      exact coe_one_sub_half
  have hzero : v ≤ 0 := by
    rintro (_ | t)
    · exact hv0.le
    · exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (by simp : (2⁻¹ : ℝ≥0∞) < 1)) fun k ↦ hpow k t
  refine le_antisymm (localExtinctionProb_le_of_generatingMap_le _ _ (z := 0) (fun t ↦ ?_)
    hzero t) bot_le
  rw [generatingMap_returnPath]
  simp

/-- With finitely many events the start `R_0` is met in finitely many generations almost surely,
from every rule. Here the law is `returnLaw`, on the path with returns. -/
theorem localExtinctionProb_returnPath_of_finite (h : {t | ev t = true}.Finite) (t : ℕ) :
    returnPath.localExtinctionProb (returnLaw ev).rows {0} t = 1 := by
  obtain ⟨N, hN⟩ := h.bddAbove
  have hfix := generatingMap_localExtinctionProb (returnLaw ev) ({0} : Set ℕ)
  have hle := localExtinctionProb_le_one (returnLaw ev) ({0} : Set ℕ)
  have hav := avoidanceVector_le_localExtinctionProb (returnLaw ev).rows ({0} : Set ℕ)
  set x := returnPath.localExtinctionProb (returnLaw ev).rows {0}
  have hstep : ∀ t, x t = x 0 → x (t + 1) = x 0 := fun t ht ↦ by
    have h1 := (congrFun hfix t).symm.trans (generatingMap_returnPath x t)
    have hx0 : x 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle 0)
    have h2 : (returnShare ev t : ℝ≥0∞) * x 0 + ((1 - returnShare ev t : ℝ≥0) : ℝ≥0∞) * x 0 =
        returnShare ev t * x 0 + ((1 - returnShare ev t : ℝ≥0) : ℝ≥0∞) * x (t + 1) := by
      rw [← add_mul, returnShare_add, one_mul, ← ht]
      rwa [ht] at h1 ⊢
    have h3 := (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hx0)).1 h2
    exact ((ENNReal.mul_right_inj (ENNReal.coe_pos.2 (tsub_pos_of_lt
      (returnShare_lt_one t))).ne' ENNReal.coe_ne_top).1 h3).symm
  have hconst : ∀ t, x t = x 0 := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => exact hstep t ih
  let z : ℕ → ℝ≥0∞ := fun t ↦ if N < t then 1 - 2⁻¹ ^ (t + 1) else 0
  have hz : z ≤ returnPath.avoidanceVector (returnLaw ev).rows {0} := by
    refine le_avoidanceVector _ (fun t ↦ ?_) fun t ↦ ?_
    · simp only [z]
      split_ifs
      · exact tsub_le_self
      · exact bot_le
    · by_cases ht : N < t
      · rw [avoidanceMap_apply, if_neg (by simp; omega), generatingMap_returnPath]
        refine le_trans ?_ le_add_self
        have hev : ev t = false := Bool.eq_false_iff.2 fun h ↦ absurd (hN h) (by omega)
        have hr : returnShare ev t = stopShare t := by
          unfold returnShare; rw [hev, cond_false]
        simp only [z]
        rw [if_pos ht, if_pos (by omega), hr, tsub_le_iff_right]
        have h1 : ((1 - stopShare t : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
          rw [← stopShare_add t]; exact le_add_self
        calc (1 : ℝ≥0∞) = stopShare t + ((1 - stopShare t : ℝ≥0) : ℝ≥0∞) *
              ((1 - 2⁻¹ ^ (t + 2)) + 2⁻¹ ^ (t + 2)) := by
              rw [tsub_add_cancel_of_le (pow_le_one₀ (by simp) (by simp)), mul_one, stopShare_add]
          _ ≤ stopShare t + (((1 - stopShare t : ℝ≥0) : ℝ≥0∞) * (1 - 2⁻¹ ^ (t + 2)) +
              2⁻¹ ^ (t + 2)) := by
              rw [mul_add]
              exact add_le_add_right (add_le_add_right (mul_le_of_le_one_left' h1) _) _
          _ ≤ _ := by
              rw [add_left_comm]
              exact add_le_add_right (stopShare_add_le t _ le_rfl) _
      · simp only [z, if_neg ht]
        exact bot_le
  have hx1 : 1 ≤ x 0 := by
    have ht : Filter.Tendsto (fun k : ℕ ↦ x 0 + 2⁻¹ ^ k) Filter.atTop (nhds (x 0 + 0)) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)).const_add _
    rw [add_zero] at ht
    refine ge_of_tendsto ht (Filter.eventually_atTop.2 ⟨N + 2, fun k hk ↦ ?_⟩)
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [← tsub_le_iff_right, ← hconst t]
    refine le_trans (le_of_eq ?_) ((hz t).trans (hav t))
    simp only [z]
    rw [if_pos (by omega)]
  rw [hconst t]
  exact le_antisymm (hle 0) hx1

theorem hasLocalSurvival_returnPath_iff :
    returnPath.HasLocalSurvival (returnLaw ev).rows 0 ↔ {t | ev t = true}.Infinite := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun h ↦ ⟨0, ?_⟩⟩
  · by_contra hfin
    rw [localExtinctionProb_returnPath_of_finite (Set.not_infinite.1 hfin)] at hR
    exact lt_irrefl _ hR
  · rw [localExtinctionProb_returnPath_of_infinite h]
    exact zero_lt_one

theorem localExtinctionProb_returnPath_lt_one_iff :
    returnPath.localExtinctionProb (returnLaw ev).rows {0} 0 < 1 ↔
      {t | ev t = true}.Infinite := by
  refine ⟨fun h ↦ hasLocalSurvival_returnPath_iff.1 ⟨0, h⟩, fun h ↦ ?_⟩
  rw [localExtinctionProb_returnPath_of_infinite h]
  exact zero_lt_one

variable (α) in
/-- The path with returns, presented computably. -/
def returnPathPresentation : ComputablePresentation fun _ : α ↦ returnPath where
  refLists _ t := [[0], [t + 1]]
  computable_rows := (Computable.list_cons.comp (Computable.const [0]) (Computable.list_cons.comp
    (Computable.list_cons.comp (Computable.succ.comp Computable.snd) (Computable.const []))
      (Computable.const []))).to₂
  prodEquiv _ _ := finTwoEquiv.symm
  mult_eq _ t b := by
    rcases b with _ | _
    · change Finsupp.single 0 1 = ([0].map fun S ↦ Finsupp.single S 1).sum
      simp
    · change Finsupp.single (t + 1) 1 = ([t + 1].map fun S ↦ Finsupp.single S 1).sum
      simp

theorem isComputableRow_returnLaw {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    (returnPathPresentation α).IsComputableRow fun a ↦ (returnLaw (ev a)).rows := by
  have ht : Computable fun y : α × (ℕ × ℕ) ↦ y.2.1 := Computable.fst.comp Computable.snd
  refine ⟨fun a y ↦ bif ev a y.1 then some (1, 1) else
    bif decide (y.2 = 0) then stopCode y.1 else passCode y.1,
    (Computable.cond (hev.comp Computable.fst ht) (Computable.const _) (Computable.cond
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
        (computable_stopCode.comp ht) (computable_passCode.comp ht))).to₂, fun a t p ↦ ?_⟩
  have h : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
    simp [ENNReal.ofFracCode_some, one_add_one_eq_two]
  rcases p with _ | _
  · change ((returnShare (ev a) t : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofFracCode (bif ev a t then some (1, 1) else stopCode t)
    unfold returnShare
    cases ev a t
    · exact (ofFracCode_stopCode t).symm
    · rw [cond_true, cond_true, h]; simp
  · change ((1 - returnShare (ev a) t : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofFracCode (bif ev a t then some (1, 1) else passCode t)
    unfold returnShare
    cases ev a t
    · exact (ofFracCode_passCode t).symm
    · rw [cond_true, cond_true, h]; exact coe_one_sub_half

/-- Every production of the path with returns references a rule, so no rule has a finite derivation.
-/
theorem not_isProductive_returnPath (R : ℕ) : ¬returnPath.IsProductive R := by
  intro h
  induction h with
  | @step t p _ ih =>
    exact ih (bif p then t + 1 else 0) (by
      change Finsupp.single (bif p then t + 1 else 0) 1 (bif p then t + 1 else 0) ≠ 0
      rw [Finsupp.single_eq_same]; exact one_ne_zero)

/-- **Where no rule can finish local survival can be `Π⁰₂`-complete**: on the path with returns, one
skeleton with two productions at every rule and one reference in each, at strictly positive proper
laws with computable rows and irreducible mean matrices, read at `R_0` from some rule and from `R_0`
itself.
-/
theorem exists_isPiComplete_hasLocalSurvival_isIrreducible :
    ∃ Q : Code → returnPath.ProperLaw, (∀ R S, returnPath.Reach R S) ∧
      (∀ R, ¬returnPath.IsProductive R) ∧
      (∀ c, IsPositiveLaw (Q c)) ∧ (∀ c, (returnPath.meanMatrix (Q c).rows).IsIrreducible) ∧
      (returnPathPresentation Code).IsComputableRow (fun c ↦ (Q c).rows) ∧
      IsPiComplete 2 (fun c ↦ returnPath.HasLocalSurvival (Q c).rows 0) ∧
      IsPiComplete 2 fun c ↦ returnPath.localExtinctionProb (Q c).rows {0} 0 < 1 := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  exact ⟨fun c ↦ returnLaw (ev c), reach_returnPath, not_isProductive_returnPath,
    fun _ ↦ isPositiveLaw_returnLaw, fun _ ↦ isIrreducible_returnLaw, isComputableRow_returnLaw hev,
    isPiComplete_of_iff_infinite he fun c ↦ hasLocalSurvival_returnPath_iff,
    isPiComplete_of_iff_infinite he fun c ↦ localExtinctionProb_returnPath_lt_one_iff⟩

end LocalSurvivalLevelWitness

end CountableSkeleton

end PricedGrammars
