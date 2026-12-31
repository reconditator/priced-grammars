/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOfRows
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairStart
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FiniteRuleFloor

/-!
# A law on the returnable pairs that is no chain's pair law, and chains with one pair law

Three sets of steps that show what the pair law of a chain determines and what it does not.

## Main results

* `RecursiveMarkovChain.TwoLoopsWitness.law_ne_pairProb` — on the returnable pairs of `e → e
  | x₁ | x₂`, a strictly positive finishing law that shares price at every positive charge and
  that is the pair law of no chain with the same steps.
* `RecursiveMarkovChain.ForkWitness.pairLaw_eq_and_returnProb_ne` — two chains with the same steps
  and the same pair law, both returning with probability one, whose return probabilities differ: the
  outlet row at the start is needed beside the pair law.
* `RecursiveMarkovChain.ReturnProbOneNeededWitness.pairLaw_eq_and_returnProb_eq_and_transition_ne` —
  two chains that do not return with probability one, with the same steps, pair law and outlet row
  at the start, and different rows: return with probability one is needed to read the chain back.

## Modeling decisions

* The chains have no calls; the failures are already there.

## Scope

Explicit chains on three and four vertices.

## Tags

recursive Markov chain, returnable pair, pair law, share profile, return with probability one,
witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

/-! ### A law on the returnable pairs that is the pair law of no chain -/

namespace TwoLoopsWitness

/-- The rows of the chain `e → e | x₁ | x₂` with `e = 0`, `x₁ = 1`, `x₂ = 2`, at the probabilities
`1/2`, `1/4`, `1/4`. -/
def rows : Rows (Fin 3) Unit where
  routine _ := ()
  kind := ![.ordinary, .outlet, .outlet]
  row := ![![1 / 2, 1 / 4, 1 / 4], ![0, 1, 0], ![0, 0, 1]]
  inlet _ := 0
  returnVertex _ _ := 0
  sum_row v := by
    apply NNReal.eq
    fin_cases v
    · simp only [Fin.zero_eta, Fin.sum_univ_three, Matrix.cons_val]
      norm_num
    all_goals simp [Fin.sum_univ_three]
  row_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

/-- The chain `e → e | x₁ | x₂`. -/
abbrev loop : RecursiveMarkovChain (Fin 3) Unit := rows.program

theorem canReturnBy_iff {v x : Fin 3} : loop.CanReturnBy v x ↔ x ≠ 0 ∧ (v = 0 ∨ v = x) := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      exact absurd h.kind (by decide)
    refine ⟨hx, or_iff_not_imp_left.2 fun hv => ?_⟩
    have hk : loop.kind v = .outlet := by
      change ![VertexKind.ordinary, .outlet, .outlet] v = _
      fin_cases v
      · exact absurd rfl hv
      · rfl
      · rfl
    exact ((canReturnBy_outlet_iff hk).1 h).symm
  · rintro ⟨hx, rfl | rfl⟩
    · have hk : loop.kind x = .outlet := by
        change ![VertexKind.ordinary, .outlet, .outlet] x = _
        fin_cases x
        · exact absurd rfl hx
        · rfl
        · rfl
      refine .ordinary rfl ?_ (.outlet hk)
      rw [Rows.program_transition]
      fin_cases x
      · exact absurd rfl hx
      · simp [rows]
      · simp [rows]
    · refine .outlet ?_
      change ![VertexKind.ordinary, .outlet, .outlet] v = _
      fin_cases v
      · exact absurd rfl hx
      · rfl
      · rfl

theorem isReturnStep_iff {x : Fin 3} (hx : x ≠ 0) {s : Option (Fin 3)} :
    loop.IsReturnStep 0 x s ↔ s = some 0 ∨ s = some x := by
  cases s with
  | none =>
    refine ⟨fun h => absurd (show loop.kind 0 = .outlet from h) (by
      change ¬VertexKind.ordinary = VertexKind.outlet; decide), ?_⟩
    rintro (h | h) <;> cases h
  | some w =>
    have hk : loop.kind 0 = .ordinary := rfl
    simp only [IsReturnStep, hk, true_and, canReturnBy_iff, Option.some.injEq, reduceCtorEq,
      false_and, or_false]
    refine ⟨fun h => h.2.2, fun h => ⟨?_, hx, h⟩⟩
    rw [Rows.program_transition]
    fin_cases w <;> simp [rows]

/-- The probability of the loop at the pair `(e, x)` under the law `law` of the chain
`e → e | x₁ | x₂`: `1/2` at `x₁`, `1/3` at `x₂`. -/
def loopProb (x : Fin 3) : ℝ≥0 := if x = 1 then 1 / 2 else 1 / 3

/-- The probability of the step to the outlet at the pair `(e, x)` under the law `law` of the chain
`e → e | x₁ | x₂`: `1/2` at `x₁`, `2/3` at `x₂`. -/
def outletProb (x : Fin 3) : ℝ≥0 := if x = 1 then 1 / 2 else 2 / 3

theorem loopProb_add_outletProb (x : Fin 3) : loopProb x + outletProb x = 1 := by
  apply NNReal.eq
  unfold loopProb outletProb
  split_ifs <;> norm_num

/-- The row of the law `law` of the chain `e → e | x₁ | x₂` at a returnable pair, on the names of
the productions. -/
def lawRow (v x : Fin 3) (s : Option (Fin 3)) : ℝ≥0 :=
  if v = 0 then (if s = some 0 then loopProb x else if s = some x then outletProb x else 0)
  else if s = none then 1 else 0

/-- A sum over the productions at a returnable pair, weighted by the row of the law `law` of the
chain `e → e | x₁ | x₂`. -/
theorem tsum_lawRow (r : loop.ReturnPair) (F : Option (Fin 3) → ℝ≥0∞) :
    ∑' p : loop.returnPairSkeleton.Production r, (lawRow r.1.1 r.1.2 p.1 : ℝ≥0∞) * F p.1 =
      if r.1.1 = 0 then loopProb r.1.2 * F (some 0) + outletProb r.1.2 * F (some r.1.2)
      else F none := by
  obtain ⟨⟨v, x⟩, hr⟩ := r
  obtain ⟨hx, hv⟩ := canReturnBy_iff.1 hr
  dsimp only at hx hv ⊢
  have hF : ∀ s, (lawRow v x s : ℝ≥0∞) * F s ≠ 0 → loop.IsReturnStep v x s := by
    intro s hs
    have h1 : lawRow v x s ≠ 0 := fun h0 => hs (by simp [h0])
    by_cases h0 : v = 0
    · subst h0
      rw [isReturnStep_iff hx]
      by_contra h
      rw [not_or] at h
      exact h1 (by simp [lawRow, h.1, h.2])
    · cases s with
      | none => exact (canReturnBy_iff.2 ⟨hx, hv⟩ |>.kind |> fun h => (hv.resolve_left h0) ▸ h)
      | some w => exact absurd (by simp [lawRow, h0]) h1
  refine (tsum_returnPairSkeleton_production ⟨(v, x), hr⟩
    (fun s => (lawRow v x s : ℝ≥0∞) * F s) hF).trans ?_
  rw [tsum_fintype, Fin.sum_univ_three]
  by_cases h0 : v = 0
  · subst h0
    fin_cases x
    · exact absurd rfl hx
    · simp [lawRow]
    · simp [lawRow]
  · simp [lawRow, h0]

/-- **The law `law`** on the returnable pairs of the chain `e → e | x₁ | x₂`: at `(e, x₁)` the loop
and the step to the outlet have probability `1/2`; at `(e, x₂)` the loop has probability `1/3` and
the step to the outlet `2/3`. -/
def law : loop.returnPairSkeleton.ProperLaw where
  productionLaw r := ⟨fun p => lawRow r.1.1 r.1.2 p.1, by
    rw [ENNReal.summable.hasSum_iff]
    have h := tsum_lawRow r fun _ => 1
    simp only [mul_one] at h
    rw [h]
    split_ifs
    · exact_mod_cast loopProb_add_outletProb r.1.2
    · rfl⟩

theorem law_rows (r : loop.ReturnPair) (p : loop.returnPairSkeleton.Production r) :
    law.rows r p = lawRow r.1.1 r.1.2 p.1 := rfl

theorem isPositiveLaw_law : IsPositiveLaw law := by
  rintro ⟨⟨v, x⟩, hr⟩ ⟨s, hs⟩
  obtain ⟨hx, hv⟩ := canReturnBy_iff.1 hr
  change (0 : ℝ≥0∞) < (lawRow v x s : ℝ≥0∞)
  rw [ENNReal.coe_pos]
  dsimp only at hx hv hs
  by_cases h0 : v = 0
  · subst h0
    have h1 : 0 < loopProb x := by unfold loopProb; split_ifs <;> positivity
    have h2 : 0 < outletProb x := by unfold outletProb; split_ifs <;> positivity
    rcases (isReturnStep_iff hx).1 hs with rfl | rfl
    · simpa [lawRow] using h1
    · simpa [lawRow, hx] using h2
  · have hk : loop.kind v = .outlet := by
      rw [hv.resolve_left h0]; exact hr.kind
    cases s with
    | none => simp [lawRow, h0]
    | some w => simp [IsReturnStep, hk] at hs

/-- The law `law` on the returnable pairs of the chain `e → e | x₁ | x₂` has finite expected charge
at every charge. -/
theorem hasFiniteExpectedCharge_law (γ : ∀ r, loop.returnPairSkeleton.Production r → ℝ≥0) :
    loop.returnPairSkeleton.HasFiniteExpectedCharge γ law.rows := by
  classical
  let _ : ∀ r : loop.ReturnPair, Finite (loop.returnPairSkeleton.Production r) := fun r =>
    inferInstanceAs (Finite {s : Option (Fin 3) // loop.IsReturnStep r.1.1 r.1.2 s})
  let _ : Finite loop.ReturnPair :=
    inferInstanceAs (Finite {q : Fin 3 × Fin 3 // loop.CanReturnBy q.1 q.2})
  obtain ⟨C, hC⟩ := (Set.finite_range fun q : Σ r, loop.returnPairSkeleton.Production r =>
    γ q.1 q.2).bddAbove
  have hC' : ∀ r p, γ r p ≤ C := fun r p => hC ⟨⟨r, p⟩, rfl⟩
  let f : Fin 3 × Fin 3 → ℝ≥0 := fun q => if q.1 = 0 then 3 * C else C
  have hle : loop.returnPairSkeleton.expectedCharge γ law.rows ≤ fun r => (f r.1 : ℝ≥0∞) := by
    refine NonnegKernel.potential_le_of_le _ fun r => ?_
    have h1 := affine_apply law.rows γ (fun q => (f q : ℝ≥0∞)) r
    refine (Pi.add_apply _ _ _).le.trans (h1.le.trans ?_)
    let F : Option (Fin 3) → ℝ≥0∞ := fun s =>
      C + (loop.returnMult r.1.1 r.1.2 s).sum fun q k => k * (f q : ℝ≥0∞)
    refine le_trans (ENNReal.tsum_le_tsum fun p => mul_le_mul_right (add_le_add_left
      (ENNReal.coe_le_coe.2 (hC' r p)) _) _) ((tsum_lawRow r F).le.trans ?_)
    obtain ⟨⟨v, x⟩, hr⟩ := r
    obtain ⟨hx, hv⟩ := canReturnBy_iff.1 hr
    dsimp only at hx hv ⊢
    split_ifs with h0
    · subst h0
      have hF : ∀ w, F (some w) = C + f (w, x) := fun w => by
        change (C : ℝ≥0∞) + (loop.returnMult 0 x (some w)).sum
          (fun q k => k * (f q : ℝ≥0∞)) = _
        rw [sum_mult_ordinary (𝔠 := loop) (v := 0) rfl fun q => (f q : ℝ≥0∞)]
      rw [hF, hF]
      have h2 : f (0, x) = 3 * C := if_pos rfl
      have h3 : f (x, x) = C := if_neg hx
      rw [h2, h3]
      norm_cast
      rw [← NNReal.coe_le_coe]
      have hC0 : (0 : ℝ) ≤ C := C.2
      unfold loopProb outletProb
      push_cast
      split_ifs <;> push_cast <;> nlinarith
    · have h2 : f (v, x) = C := if_neg h0
      have h3 : F none = C := by simp [F, returnMult]
      rw [h2, h3]
  exact fun r => ne_top_of_le_ne_top ENNReal.coe_ne_top (hle r)

/-- **A law on the returnable pairs that is the pair law of no chain**: on the skeleton of the
returnable pairs of `e → e | x₁ | x₂` the law `law` is strictly positive and finishes, at every
charge with a floor at every pair some share profile prices it, and it is the pair law of no chain
with these steps, whether or not the chain returns with probability one. -/
theorem law_ne_pairProb :
    IsPositiveLaw law ∧ loop.returnPairSkeleton.IsFinishing law.rows ∧
      (∀ γ, loop.returnPairSkeleton.HasPerRuleChargeFloor γ →
        ∃ sp, loop.returnPairSkeleton.IsShareProfile sp ∧
          loop.returnPairSkeleton.chart γ sp = law.rows) ∧
      ∀ 𝔡 : RecursiveMarkovChain (Fin 3) Unit, SameSteps loop 𝔡 →
        ¬∀ v x (hx : loop.CanReturnBy v x) s (hs : loop.IsReturnStep v x s),
          law.rows ⟨(v, x), hx⟩ (returnStep hx s hs) = 𝔡.pairProb v x s := by
  have hsp : ∀ γ, loop.returnPairSkeleton.HasPerRuleChargeFloor γ →
      ∃ sp, loop.returnPairSkeleton.IsShareProfile sp ∧
        loop.returnPairSkeleton.chart γ sp = law.rows := fun γ hγ => by
    obtain ⟨sp, h1, h2⟩ := (bijOn_chart_returnPairSkeleton_of_finite hγ).surjOn
      ⟨law, ⟨isPositiveLaw_law, hasFiniteExpectedCharge_law γ⟩, rfl⟩
    exact ⟨sp, h1, h2⟩
  refine ⟨isPositiveLaw_law, ?_, hsp, fun 𝔡 hS h => ?_⟩
  · have hγ : loop.returnPairSkeleton.HasPerRuleChargeFloor fun _ _ => 1 :=
      fun _ => ⟨1, one_pos, fun _ => le_rfl⟩
    obtain ⟨sp, h1, h2⟩ := hsp _ hγ
    rw [← h2]
    exact (safe_pricing_finishing_of_hasPerRuleChargeFloor productive_returnPairSkeleton h1
      hγ).2.2.2.2
  · have key : ∀ x, x ≠ 0 → (loopProb x : ℝ≥0∞) = 𝔡.transition 0 0 := by
      intro x hx
      have hr : loop.CanReturnBy 0 x := canReturnBy_iff.2 ⟨hx, Or.inl rfl⟩
      have h1 := h 0 x hr (some 0) ((isReturnStep_iff hx).2 (Or.inl rfl))
      have h2 : 𝔡.pairProb 0 x (some 0) = loopProb x := by
        rw [← h1, law_rows]; simp [returnStep, lawRow]
      have h3 := pairProb_ordinary_mul (𝔠 := 𝔡) (v := 0) (hS.kind ▸ rfl) 0 x
      rw [h2] at h3
      exact (ENNReal.mul_left_inj (returnProb_ne_zero_iff.2 (hS.canReturnBy hr))
        (returnProb_ne_top _ _)).1 h3
    have h1 := (key 1 (by decide)).trans (key 2 (by decide)).symm
    rw [ENNReal.coe_inj] at h1
    have h2 := congrArg NNReal.toReal h1
    rw [loopProb, loopProb, if_pos rfl, if_neg (by decide)] at h2
    norm_num at h2

end TwoLoopsWitness

/-! ### Two chains with one pair law -/

namespace ForkWitness

/-- The rows of the chain `a → x₁ | x₂` with `a = 0`, `x₁ = 1`, `x₂ = 2`, at the probabilities `p`
and `1 - p`. -/
def rows (p : ℝ≥0) (hp : p ≤ 1) : Rows (Fin 3) Unit where
  routine _ := ()
  kind := ![.ordinary, .outlet, .outlet]
  row := ![![0, p, 1 - p], ![0, 1, 0], ![0, 0, 1]]
  inlet _ := 0
  returnVertex _ _ := 0
  sum_row v := by
    fin_cases v
    · simpa [Fin.sum_univ_three] using add_tsub_cancel_of_le hp
    all_goals simp [Fin.sum_univ_three]
  row_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

/-- The chain `a → x₁ | x₂` at `p = 1/2`. -/
abbrev half : RecursiveMarkovChain (Fin 3) Unit := (rows (1 / 2) (by norm_num)).program

/-- The chain `a → x₁ | x₂` at `p = 1/3`. -/
abbrev third : RecursiveMarkovChain (Fin 3) Unit :=
  (rows (1 / 3) (by rw [← NNReal.coe_le_coe]; norm_num)).program

theorem ret_zero (p : ℝ≥0) (hp : p ≤ 1) : (rows p hp).ret 0 1 = p := by
  rw [Rows.ret_ordinary _ rfl, Fin.sum_univ_three, Rows.ret_outlet (v := 1) _ rfl,
    Rows.ret_outlet (v := 2) _ rfl]
  simp [rows]

theorem tsum_returnProb (p : ℝ≥0) (hp : p ≤ 1) :
    ∑' x, (rows p hp).program.returnProb 0 x = 1 := by
  rw [Rows.tsum_returnProb_eq_ofReal, Fin.sum_univ_three, ret_zero,
    Rows.ret_eq_zero_of_kind (x := 0) _ (by change ¬VertexKind.ordinary = _; decide)]
  rw [show (rows p hp).ret 0 2 = 1 - p by
    rw [Rows.ret_ordinary _ rfl, Fin.sum_univ_three, Rows.ret_outlet (v := 1) _ rfl,
      Rows.ret_outlet (v := 2) _ rfl]
    simp [rows, NNReal.coe_sub hp]]
  simp

theorem sameSteps : SameSteps half third := by
  refine ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun v hv w => ?_⟩
  have h1 : (1 : ℝ≥0) - 2⁻¹ ≠ 0 := (tsub_pos_of_lt (by
    rw [← NNReal.coe_lt_coe]; norm_num)).ne'
  have h2 : (1 : ℝ≥0) - 3⁻¹ ≠ 0 := (tsub_pos_of_lt (by
    rw [← NNReal.coe_lt_coe]; norm_num)).ne'
  rw [Rows.program_transition, Rows.program_transition, ENNReal.coe_ne_zero, ENNReal.coe_ne_zero]
  fin_cases v
  · fin_cases w <;> simp [rows, h1, h2]
  · exact absurd hv (by change ¬VertexKind.outlet = _; decide)
  · exact absurd hv (by change ¬VertexKind.outlet = _; decide)

/-- At every returnable pair of `a → x₁ | x₂` there is at most one production. -/
theorem eq_of_isReturnStep {p : ℝ≥0} {hp : p ≤ 1} {v x : Fin 3} {s s' : Option (Fin 3)}
    (hs : (rows p hp).program.IsReturnStep v x s) (hs' : (rows p hp).program.IsReturnStep v x s') :
    s' = s := by
  have key : ∀ s, (rows p hp).program.IsReturnStep v x s → s = if v = 0 then some x else none := by
    intro s hs
    cases s with
    | none =>
      have h0 : ![VertexKind.ordinary, .outlet, .outlet] v = .outlet := hs
      have hv : v ≠ 0 := by rintro rfl; exact absurd h0 (by decide)
      rw [if_neg hv]
    | some w =>
      rcases hs with ⟨hk, ht, hx⟩ | ⟨hk, -⟩
      · have h0 : ![VertexKind.ordinary, .outlet, .outlet] v = .ordinary := hk
        have hv : v = 0 := by fin_cases v <;> first | rfl | exact absurd h0 (by decide)
        subst hv
        have hw : w ≠ 0 := by
          rintro rfl
          exact ht (by simp [Rows.program_transition, rows])
        have hkw : (rows p hp).program.kind w = .outlet := by
          change ![VertexKind.ordinary, .outlet, .outlet] w = _
          fin_cases w <;> first | rfl | exact absurd rfl hw
        rw [if_pos rfl, (canReturnBy_outlet_iff hkw).1 hx]
      · have h0 : ![VertexKind.ordinary, .outlet, .outlet] v = .call := hk
        fin_cases v <;> exact absurd h0 (by decide)
  rw [key s hs, key s' hs']

/-- **The pair law alone does not determine the chain**: the chains `a → x₁ | x₂` at the rows
`(1/2, 1/2)` and `(1/3, 2/3)` have the same steps, return with probability one from `a`, and have
the same pair law; their return probabilities by `x₁` differ.
-/
theorem pairLaw_eq_and_returnProb_ne :
    SameSteps half third ∧
      (∑' x, half.returnProb 0 x = 1 ∧ ∑' x, third.returnProb 0 x = 1) ∧
      (∀ v x s, half.CanReturnBy v x → half.IsReturnStep v x s →
        half.pairProb v x s = third.pairProb v x s) ∧
      half.returnProb 0 1 ≠ third.returnProb 0 1 := by
  refine ⟨sameSteps, ⟨tsum_returnProb _ _, tsum_returnProb _ _⟩, fun v x s hx hs => ?_, fun h => ?_⟩
  · rw [pairProb_eq_one_of_unique hx hs fun s' hs' => eq_of_isReturnStep hs hs',
      pairProb_eq_one_of_unique (sameSteps.canReturnBy hx) (sameSteps.isReturnStep_iff.1 hs)
        fun s' hs' => eq_of_isReturnStep (sameSteps.isReturnStep_iff.1 hs) hs']
  · have h1 := congrArg ENNReal.toReal h
    change (rows _ _).ret 0 1 = (rows _ _).ret 0 1 at h1
    rw [ret_zero, ret_zero] at h1
    norm_num at h1

end ForkWitness

namespace ReturnProbOneNeededWitness

/-- The rows of the chain `a → b | t`, `b → x | t`, `t → t`, with `a = 0`, `b = 1`, `t = 2`,
`x = 3`, at `P(a → b) = p` and `P(b → x) = q`. -/
def rows (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1) : Rows (Fin 4) Unit where
  routine _ := ()
  kind := ![.ordinary, .ordinary, .ordinary, .outlet]
  row := ![![0, p, 1 - p, 0], ![0, 0, 1 - q, q], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  inlet _ := 0
  returnVertex _ _ := 0
  sum_row v := by
    fin_cases v
    · simpa [Fin.sum_univ_four] using add_tsub_cancel_of_le hp
    · simpa [Fin.sum_univ_four] using tsub_add_cancel_of_le hq
    all_goals simp [Fin.sum_univ_four]
  row_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

theorem third_le : (1 / 3 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num

/-- The chain `a → b | t`, `b → x | t`, `t → t` at `(1/2, 1/3)`. -/
abbrev first : RecursiveMarkovChain (Fin 4) Unit :=
  (rows (1 / 2) (1 / 3) one_half_lt_one.le third_le).program

/-- The chain `a → b | t`, `b → x | t`, `t → t` at `(1/3, 1/2)`. -/
abbrev second : RecursiveMarkovChain (Fin 4) Unit :=
  (rows (1 / 3) (1 / 2) third_le one_half_lt_one.le).program

variable {p q : ℝ≥0} {hp : p ≤ 1} {hq : q ≤ 1}

theorem ret_two : (rows p q hp hq).ret 2 3 = 0 := by
  refine le_antisymm (((rows p q hp hq).ret_le (u := fun v x => if x = 3 ∧ v ≠ 2 then 1 else 0)
    (fun v x => by split_ifs <;> norm_num) (fun v hv x => ?_) (fun x hx => ?_)
    (fun c hc x => ?_) 2 3).trans_eq (by simp)) (Rows.ret_nonneg _ _ _)
  · by_cases hx : x = 3
    · subst hx
      fin_cases v
      · simpa [Fin.sum_univ_four, rows] using hp
      · simpa [Fin.sum_univ_four, rows] using hq
      · simp [Fin.sum_univ_four, rows]
      · simp [Fin.sum_univ_four, rows]
    · simp [hx]
  · have h0 : ![VertexKind.ordinary, .ordinary, .ordinary, .outlet] x = .outlet := hx
    have : x = 3 := by fin_cases x <;> first | rfl | exact absurd h0 (by decide)
    subst this
    simp
  · have h0 : ![VertexKind.ordinary, .ordinary, .ordinary, .outlet] c = .call := hc
    fin_cases c <;> exact absurd h0 (by decide)

theorem ret_one : (rows p q hp hq).ret 1 3 = q := by
  rw [Rows.ret_ordinary _ rfl, Fin.sum_univ_four, ret_two, Rows.ret_outlet (v := 3) _ rfl]
  simp [rows]

theorem ret_zero : (rows p q hp hq).ret 0 3 = p * q := by
  rw [Rows.ret_ordinary _ rfl, Fin.sum_univ_four, ret_two, ret_one,
    Rows.ret_outlet (v := 3) _ rfl]
  simp [rows]

theorem row_ne_zero_iff (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0)
    (v w : Fin 4) : (rows p q hp hq).row v w ≠ 0 ↔
      (v = 0 ∧ (w = 1 ∨ w = 2)) ∨ (v = 1 ∧ (w = 2 ∨ w = 3)) ∨ (v = 2 ∧ w = 2) ∨
        (v = 3 ∧ w = 3) := by
  fin_cases v <;> fin_cases w <;> simp [rows, hp0, hp1, hq0, hq1]

theorem sameSteps_of_ne_zero {p' q' : ℝ≥0} {hp' : p' ≤ 1} {hq' : q' ≤ 1} (hp0 : p ≠ 0)
    (hp1 : 1 - p ≠ 0) (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0) (hp0' : p' ≠ 0) (hp1' : 1 - p' ≠ 0)
    (hq0' : q' ≠ 0) (hq1' : 1 - q' ≠ 0) :
    SameSteps (rows p q hp hq).program (rows p' q' hp' hq').program := by
  refine ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun v _ w => ?_⟩
  rw [Rows.program_transition, Rows.program_transition, ENNReal.coe_ne_zero, ENNReal.coe_ne_zero,
    row_ne_zero_iff hp0 hp1 hq0 hq1, row_ne_zero_iff hp0' hp1' hq0' hq1']

theorem sameSteps : SameSteps first second := by
  have h1 : (1 : ℝ≥0) - 1 / 2 ≠ 0 := (tsub_pos_of_lt (by
    rw [← NNReal.coe_lt_coe]; norm_num)).ne'
  have h2 : (1 : ℝ≥0) - 1 / 3 ≠ 0 := (tsub_pos_of_lt (by
    rw [← NNReal.coe_lt_coe]; norm_num)).ne'
  exact sameSteps_of_ne_zero (by simp) h1 (by simp) h2 (by simp) h2 (by simp) h1

theorem eq_three_of_canReturnBy {v x : Fin 4} (h : (rows p q hp hq).program.CanReturnBy v x) :
    x = 3 := by
  have h0 : ![VertexKind.ordinary, .ordinary, .ordinary, .outlet] x = .outlet := h.kind
  fin_cases x <;> first | rfl | exact absurd h0 (by decide)

theorem not_canReturnBy_two : ¬(rows p q hp hq).program.CanReturnBy 2 3 := fun h =>
  returnProb_ne_zero_iff.2 h (by rw [← Rows.ofReal_ret, ret_two, ENNReal.ofReal_zero])

/-- At every returnable pair of the chain `a → b | t`, `b → x | t`, `t → t` there is at most one
production. -/
theorem eq_of_isReturnStep {v x : Fin 4} {s s' : Option (Fin 4)}
    (hs : (rows p q hp hq).program.IsReturnStep v x s)
    (hs' : (rows p q hp hq).program.IsReturnStep v x s') : s' = s := by
  have key : ∀ s, (rows p q hp hq).program.IsReturnStep v x s →
      s = if v = 0 then some 1 else if v = 1 then some 3 else none := by
    intro s hs
    cases s with
    | none =>
      have h0 : ![VertexKind.ordinary, .ordinary, .ordinary, .outlet] v = .outlet := hs
      fin_cases v <;> first | rfl | exact absurd h0 (by decide)
    | some w =>
      rcases hs with ⟨hk, ht, hx⟩ | ⟨hk, -⟩
      · have h0 : ![VertexKind.ordinary, .ordinary, .ordinary, .outlet] v = .ordinary := hk
        have hx3 := eq_three_of_canReturnBy hx
        subst hx3
        have hw : w ≠ 2 := by
          rintro rfl
          exact not_canReturnBy_two hx
        rw [Rows.program_transition, ENNReal.coe_ne_zero] at ht
        fin_cases v
        · fin_cases w <;> first | rfl | exact absurd rfl hw | simp [rows] at ht
        · fin_cases w <;> first | rfl | exact absurd rfl hw | simp [rows] at ht
        · fin_cases w <;> first | exact absurd rfl hw | simp [rows] at ht
        · exact absurd h0 (by decide)
      · have h0 : ![VertexKind.ordinary, .ordinary, .ordinary, .outlet] v = .call := hk
        fin_cases v <;> exact absurd h0 (by decide)
  rw [key s hs, key s' hs']

/-- **Return with probability one is needed for the start row to determine the chain**: the chains
`a → b | t`, `b → x | t`, `t → t` at `(1/2, 1/3)` and at `(1/3, 1/2)` have the same steps, the same
pair law and the same return probability `1/6` at the start, and differ in the row of `a`. -/
theorem pairLaw_eq_and_returnProb_eq_and_transition_ne :
    SameSteps first second ∧
      (∀ v x s, first.CanReturnBy v x → first.IsReturnStep v x s →
        first.pairProb v x s = second.pairProb v x s) ∧
      (∀ x, first.returnProb 0 x = second.returnProb 0 x) ∧
      first.returnProb 0 3 = ENNReal.ofReal (1 / 6) ∧ first.transition 0 ≠ second.transition 0 := by
  have h6 : ∀ {p q : ℝ≥0} {hp : p ≤ 1} {hq : q ≤ 1}, (p * q : ℝ) = 1 / 6 →
      (rows p q hp hq).program.returnProb 0 3 = ENNReal.ofReal (1 / 6) := fun h => by
    rw [← Rows.ofReal_ret, ret_zero, h]
  refine ⟨sameSteps, fun v x s hx hs => ?_, fun x => ?_, h6 (by norm_num), fun h => ?_⟩
  · rw [pairProb_eq_one_of_unique hx hs fun s' hs' => eq_of_isReturnStep hs hs',
      pairProb_eq_one_of_unique (sameSteps.canReturnBy hx) (sameSteps.isReturnStep_iff.1 hs)
        fun s' hs' => eq_of_isReturnStep (sameSteps.isReturnStep_iff.1 hs) hs']
  · by_cases hx : x = 3
    · subst hx
      exact (h6 (by norm_num)).trans (h6 (by norm_num)).symm
    · rw [returnProb_eq_zero fun h => hx (eq_three_of_canReturnBy h),
        returnProb_eq_zero fun h => hx (eq_three_of_canReturnBy h)]
  · have h1 := congrArg (fun P : PMF (Fin 4) => P 1) h
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) at h1
    rw [ENNReal.coe_inj] at h1
    have h2 := congrArg NNReal.toReal h1
    norm_num at h2

end ReturnProbOneNeededWitness

end RecursiveMarkovChain

end PricedGrammars
