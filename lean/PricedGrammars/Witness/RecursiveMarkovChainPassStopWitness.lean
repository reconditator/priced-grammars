/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainAvoidedVisits
public import PricedGrammars.Countable.RecursiveMarkovChainReturnVisits
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint

/-!
# Where a charge floor is needed, and where return with probability one is needed

Two chains on infinitely many vertices, in which each vertex stops at the one outlet or passes to
the next vertex, and a chain of one vertex that steps to itself. They show that three theorems on
recursive Markov chains fail without a hypothesis: a floor of the charge over all vertices, finitely
many vertices, return with probability one.

## Main results

* `RecursiveMarkovChain.PassStopWitness.exists_not_priced` — a chain with one outlet that returns
  with probability one at finite expected charge, at a positive charge with a floor at every
  returnable pair, whose pair law no share profile prices.
* `RecursiveMarkovChain.PassStopWitness.exists_certificate_not_returning` — a chain with one outlet
  that satisfies the inequalities of the certificate of return with probability one, at a positive
  charge with a floor at every vertex, and returns with probability at most one half from its first
  vertex.
* `RecursiveMarkovChain.PassStopWitness.exists_unitReturnTable_not_returning` — a chain with one
  outlet that returns with probability at most one half from its first vertex and has a unit return
  table whose matrix of the visits has no cycle.
* `RecursiveMarkovChain.PassStopWitness.returningCharge_ne_potential` — a vertex that steps to
  itself: the expected charge of the returning runs is zero and the potential of the charge of a
  step is infinite.
* `RecursiveMarkovChain.PassStopWitness.visitPaths_ne` — there the probability of ever visiting no
  vertex is zero, and one minus the return probabilities of the chain, no vertex being made a trap,
  is one.

## Modeling decisions

* The two chains with one outlet are one family, `passStopProgram q`: the vertex `n` stops, that
  is steps to the outlet, with the probability `q n`, and passes to the vertex `n + 1` otherwise.
* The charges are charges of the steps. In the first chain the pass of the vertex `n` is charged
  `8 ^ (-n)` and everything else one half; in the second the vertex `n` is charged `2 ^ (-(n + 1))`
  at every step.

## Scope

The first two witnesses show that a floor of the charge over all vertices cannot be replaced by a
floor at every vertex, and the third that the criterion by a unit return table is one for finitely
many vertices; whether a weaker condition than a floor is enough is not treated.

## Tags

recursive Markov chain, charge floor, certificate, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

open CountableSkeleton

namespace RecursiveMarkovChain

namespace PassStopWitness

variable {q : ℕ → ℝ≥0∞}

/-- **The pass/stop program**: the vertex `n` steps to the outlet with the probability `q n` and to
the vertex `n + 1` otherwise. -/
def passStopProgram (q : ℕ → ℝ≥0∞) (hq : ∀ n, q n ≤ 1) : RecursiveMarkovChain (Option ℕ) Unit where
  routine _ := ()
  kind v := match v with
    | none => .outlet
    | some _ => .ordinary
  transition v := match v with
    | none => PMF.pure none
    | some n => (PMF.ofFintype (fun b : Bool => if b then 1 - q n else q n)
      (by rw [Fintype.sum_bool]; exact tsub_add_cancel_of_le (hq n))).map
      fun b => if b then some (n + 1) else none
  inlet v := v
  returnVertex v _ := v
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

variable {hq : ∀ n, q n ≤ 1}

theorem transition_some (n : ℕ) (w : Option ℕ) : (passStopProgram q hq).transition (some n) w =
    (if w = some (n + 1) then 1 - q n else 0) + (if w = none then q n else 0) := by
  change (PMF.map _ _) w = _
  rw [PMF.map_apply, tsum_bool, add_comm]
  simp

theorem tsum_transition (n : ℕ) (f : Option ℕ → ℝ≥0∞) :
    ∑' w, (passStopProgram q hq).transition (some n) w * f w =
      (1 - q n) * f (some (n + 1)) + q n * f none := by
  simp only [transition_some, add_mul, ite_mul, zero_mul]
  rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]

theorem mem_outlets_iff {r : Unit} {x : Option ℕ} : x ∈ (passStopProgram q hq).outlets r ↔ x = none
    := by
  cases x <;> simp [passStopProgram]

theorem canReturnBy (h0 : ∀ n, q n ≠ 0) (v : Option ℕ) : (passStopProgram q hq).CanReturnBy v none
    := by
  cases v with
  | none => exact .outlet rfl
  | some n =>
    refine .ordinary rfl (w := none) ?_ (.outlet rfl)
    rw [transition_some]; simpa using h0 n

theorem eq_none_of_canReturnBy {v x : Option ℕ} (h : (passStopProgram q hq).CanReturnBy v x) : x =
    none := by
  cases x with
  | none => rfl
  | some n => exact absurd h.kind (by simp [passStopProgram])

theorem tsum_returnProb (v : Option ℕ) :
    ∑' x, (passStopProgram q hq).returnProb v x = (passStopProgram q hq).returnProb v none :=
  tsum_eq_single none fun _ hx => returnProb_eq_zero fun h => hx (eq_none_of_canReturnBy h)

theorem returnProb_some (n : ℕ) : (passStopProgram q hq).returnProb (some n) none =
    (1 - q n) * (passStopProgram q hq).returnProb (some (n + 1)) none + q n := by
  rw [returnProb_ordinary rfl, tsum_transition, returnProb_outlet (v := none) rfl, if_pos rfl,
    mul_one]

/-! ### The chain that no share profile prices -/

/-- The pass/stop program that stops with probability one half at every vertex. -/
def half : RecursiveMarkovChain (Option ℕ) Unit := passStopProgram (fun _ => 2⁻¹) fun _ => by simp

/-- The charge `halfCharge` of the program `half`: `8 ^ (-n)` at the pass of the vertex `n`, one
half at every other step. -/
def halfCharge (v : Option ℕ) (p : half.vertexSkeleton.Production v) : ℝ≥0 :=
  match v, p.1 with
  | some n, some _ => 8⁻¹ ^ n
  | _, _ => 2⁻¹

theorem two_inv_add_mul {a : ℝ≥0∞} (k : ℕ) (ha : 1 - 2⁻¹ ^ k ≤ a) :
    1 - 2⁻¹ ^ (k + 1) ≤ 2⁻¹ * a + 2⁻¹ := by
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right ha _) _)
  rw [ENNReal.mul_sub fun _ _ => by simp, mul_one, tsub_le_iff_right, pow_succ', add_right_comm]
  rw [tsub_add_cancel_of_le (mul_le_of_le_one_right' (pow_le_one₀ (by simp) (by simp)))]
  exact ENNReal.inv_two_add_inv_two.ge

theorem one_le_of_rec {a : ℕ → ℝ≥0∞} (ha : ∀ n, 2⁻¹ * a (n + 1) + 2⁻¹ ≤ a n) (n : ℕ) :
    1 ≤ a n := by
  have h : ∀ k n, 1 - (2⁻¹ : ℝ≥0∞) ^ k ≤ a n := fun k => by
    induction k with
    | zero => intro n; simp
    | succ k ih => exact fun n => (two_inv_add_mul k (ih (n + 1))).trans (ha n)
  have ht : Filter.Tendsto (fun k : ℕ => 1 - (2⁻¹ : ℝ≥0∞) ^ k) Filter.atTop (nhds (1 - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)) (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at ht
  exact le_of_tendsto' ht fun k => h k n

theorem half_returnProb (v : Option ℕ) : half.returnProb v none = 1 := by
  cases v with
  | none => rw [returnProb_outlet (v := none) rfl, if_pos rfl]
  | some n =>
    refine le_antisymm (returnProb_le_one _ _)
      (one_le_of_rec (a := fun n => half.returnProb (some n) none) (fun n => ?_) n)
    refine le_of_eq ((returnProb_some (hq := fun _ => by simp) n).trans ?_).symm
    rw [ENNReal.one_sub_inv_two]
    rfl

theorem half_returns (v : Option ℕ) : ∑' x, half.returnProb v x = 1 :=
  (tsum_returnProb v).trans (half_returnProb v)

theorem half_canReturnBy (v : Option ℕ) : half.CanReturnBy v none := canReturnBy (by simp) v

theorem floor_le_halfCharge (v : Option ℕ) (p : half.vertexSkeleton.Production v) :
    (v.elim 2⁻¹ fun n => min 2⁻¹ (8⁻¹ ^ n) : ℝ≥0) ≤ halfCharge v p := by
  obtain ⟨w, hw⟩ := p
  cases v with
  | none => exact le_rfl
  | some n =>
    cases w with
    | none => exact min_le_left _ _
    | some m => exact min_le_right _ _

theorem halfCharge_le_one (v : Option ℕ) (p : half.vertexSkeleton.Production v) :
    halfCharge v p ≤ 1 := by
  unfold halfCharge
  split
  · exact pow_le_one₀ (by simp) (inv_le_one_of_one_le₀ (by norm_num))
  · exact inv_le_one_of_one_le₀ (by norm_num)

theorem returningCharge_half_ne_top (v : Option ℕ) :
    half.returningCharge (half.pairCharge halfCharge) v ≠ ⊤ := by
  rw [returningCharge_eq_potential half_returns]
  refine ne_top_of_le_ne_top (b := (3 : ℝ≥0∞)) (by simp)
    (((NonnegKernel.potential_le_of_le (y := fun v => v.elim 1 fun _ => (3 : ℝ≥0∞)) _ ?_) v).trans
      ?_)
  · intro v
    refine (add_le_add_left (chargePerNode_vertexLaw_le (halfCharge_le_one v)) _).trans ?_
    cases v with
    | none => rw [visitKernel_smul_outlet (𝔠 := half) rfl]; simp
    | some n =>
      rw [visitKernel_smul_ordinary (𝔠 := half) rfl]
      refine (congrArg _ (tsum_transition (hq := fun _ => by simp) n _)).trans_le ?_
      simp only [Option.elim, ENNReal.one_sub_inv_two, mul_one, ENNReal.coe_one]
      have h3 : (2⁻¹ : ℝ≥0∞) * 3 + 2⁻¹ = 2 := by
        rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, mul_add, mul_one, add_assoc,
          ENNReal.inv_two_add_inv_two, ENNReal.inv_mul_cancel (by simp) (by simp)]
        norm_num
      rw [h3]; norm_num
  · cases v <;> simp

/-- The pair of the vertex `v` and the outlet in the program `half`. -/
def pairOf (v : Option ℕ) : half.ReturnPair := ⟨(v, none), half_canReturnBy v⟩

theorem eq_pairOf (r : half.ReturnPair) : r = pairOf r.1.1 := by
  obtain ⟨⟨v, x⟩, h⟩ := r
  obtain rfl := eq_none_of_canReturnBy h
  rfl

theorem isReturnStep_some (n : ℕ) (s : Option (Option ℕ)) :
    half.IsReturnStep (some n) none s ↔ s = some (some (n + 1)) ∨ s = some none := by
  cases s with
  | none => simp [IsReturnStep, half, passStopProgram]
  | some w =>
    have h1 : half.transition (some n) w ≠ 0 ↔ w = some (n + 1) ∨ w = none := by
      rw [half, transition_some]
      rcases eq_or_ne w (some (n + 1)) with rfl | h
      · simp
      · rcases eq_or_ne w none with rfl | h' <;> simp_all
    simp only [IsReturnStep, h1, half_canReturnBy, Option.some.injEq, and_true]
    simp [half, passStopProgram]

/-- The pass at the vertex `n` of the program `half`. -/
def passStep (n : ℕ) : half.returnPairSkeleton.Production (pairOf (some n)) :=
  ⟨some (some (n + 1)), (isReturnStep_some n _).2 (Or.inl rfl)⟩

/-- The stop at the vertex `n` of the program `half`. -/
def stopStep (n : ℕ) : half.returnPairSkeleton.Production (pairOf (some n)) :=
  ⟨some none, (isReturnStep_some n _).2 (Or.inr rfl)⟩

/-- The production at the outlet of the program `half`. -/
def outStep : half.returnPairSkeleton.Production (pairOf none) := ⟨none, rfl⟩

/-- The two productions at the vertex `n` of the program `half`. -/
def stepEquiv (n : ℕ) : Bool ≃ half.returnPairSkeleton.Production (pairOf (some n)) :=
  Equiv.ofBijective (fun b => if b then passStep n else stopStep n) <| by
    constructor
    · intro b b' h
      have h' := congrArg Subtype.val h
      cases b <;> cases b' <;> first
        | rfl
        | exact absurd h' (by simp [passStep, stopStep])
    · rintro ⟨s, hs⟩
      rcases (isReturnStep_some n s).1 hs with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩

theorem tsum_step (n : ℕ) (f : half.returnPairSkeleton.Production (pairOf (some n)) → ℝ≥0∞) :
    ∑' p, f p = f (passStep n) + f (stopStep n) := by
  rw [← (stepEquiv n).tsum_eq, tsum_bool, add_comm]
  rfl

theorem eq_outStep (p : half.returnPairSkeleton.Production (pairOf none)) : p = outStep := by
  obtain ⟨s, hs⟩ := p
  cases s with
  | none => rfl
  | some w => simp [IsReturnStep, pairOf, half, passStopProgram] at hs

theorem tsum_out (f : half.returnPairSkeleton.Production (pairOf none) → ℝ≥0∞) :
    ∑' p, f p = f outStep :=
  tsum_eq_single outStep fun p hp => absurd (eq_outStep p) hp

theorem pairCharge_pos (r : half.ReturnPair) (p : half.returnPairSkeleton.Production r) :
    0 < half.pairCharge halfCharge r p := by
  obtain ⟨q, hq⟩ := exists_pairCharge_eq halfCharge r p
  rw [hq]; unfold halfCharge
  split <;> positivity

theorem finite_productions : half.returnPairSkeleton.HasFiniteProductions := fun r => by
  rw [eq_pairOf r]
  cases r.1.1 with
  | none => exact ⟨⟨fun _ => (0 : Fin 1), fun _ => outStep, fun p => (eq_outStep p).symm,
      fun _ => Subsingleton.elim _ _⟩⟩
  | some n => exact Finite.of_equiv _ (stepEquiv n)

theorem pairLaw_step (n : ℕ) (p : half.returnPairSkeleton.Production (pairOf (some n))) :
    half.pairLaw.rows (pairOf (some n)) p = 2⁻¹ := by
  have h1 : ∀ (w : Option ℕ) (hs : half.IsReturnStep (some n) none (some w)),
      half.pairLaw.rows (pairOf (some n)) ⟨some w, hs⟩ = half.transition (some n) w := by
    intro w hs
    refine (pairLaw_rows_ordinary (𝔠 := half) rfl (half_canReturnBy _) hs).trans ?_
    rw [half_returnProb, half_returnProb, mul_one, div_one]
  obtain ⟨b, rfl⟩ := (stepEquiv n).surjective p
  cases b
  · refine (h1 none _).trans ?_
    rw [half, transition_some]; simp
  · refine (h1 (some (n + 1)) _).trans ?_
    rw [half, transition_some]; simp

theorem prodCharge_step (x : half.ReturnPair → ℝ≥0∞) (n : ℕ) {w : Option ℕ}
    (p : half.returnPairSkeleton.Production (pairOf (some n))) (hp : p.1 = some w) :
    half.returnPairSkeleton.prodCharge (half.pairCharge halfCharge) x p =
      (if w = none then 2⁻¹ else 8⁻¹ ^ n : ℝ≥0) + x (pairOf w) := by
  classical
  rw [prodCharge_eq_tsum]
  have hm : ∀ S : half.ReturnPair, half.returnPairSkeleton.mult (pairOf (some n)) p S =
      if S = pairOf w then 1 else 0 := fun S => by
    change half.returnMult (some n) none p.1 S.1 = _
    rw [hp, returnMult_ordinary rfl, Finsupp.single_apply]
    exact if_congr ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]; rfl⟩ rfl rfl
  rw [tsum_eq_single (pairOf w) fun S hS => by rw [hm, if_neg hS, Nat.cast_zero, zero_mul], hm,
    if_pos rfl, Nat.cast_one, one_mul]
  congr 2
  obtain ⟨s, hs⟩ := p
  obtain rfl : s = some w := hp
  cases w <;> rfl

theorem prodCharge_pass (x : half.ReturnPair → ℝ≥0∞) (n : ℕ) :
    half.returnPairSkeleton.prodCharge (half.pairCharge halfCharge) x (passStep n) =
      (8⁻¹ : ℝ≥0) ^ n + x (pairOf (some (n + 1))) := by
  refine (prodCharge_step x n _ rfl).trans ?_
  rw [if_neg (by simp), ENNReal.coe_pow]

theorem prodCharge_stop (x : half.ReturnPair → ℝ≥0∞) (n : ℕ) :
    half.returnPairSkeleton.prodCharge (half.pairCharge halfCharge) x (stopStep n) =
      2⁻¹ + x (pairOf none) := by
  refine (prodCharge_step x n _ rfl).trans ?_
  rw [if_pos rfl, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]

theorem prodCharge_out (x : half.ReturnPair → ℝ≥0∞) :
    half.returnPairSkeleton.prodCharge (half.pairCharge halfCharge) x outStep = 2⁻¹ := by
  rw [prodCharge_eq_tsum, ENNReal.tsum_eq_zero.2 fun S => ?_, add_zero]
  · change (((2⁻¹ : ℝ≥0)) : ℝ≥0∞) = 2⁻¹
    rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  · have : half.returnPairSkeleton.mult (pairOf none) outStep S = 0 := by
      change half.returnMult none none none S.1 = 0
      rfl
    rw [this, Nat.cast_zero, zero_mul]

/-- **No share profile prices the pair law of the program `half`** at the charge `halfCharge`. -/
theorem chart_ne_pairLaw {sp : ∀ r, half.returnPairSkeleton.Production r → ℝ≥0∞}
    (hsp : half.returnPairSkeleton.IsShareProfile sp) :
    half.returnPairSkeleton.chart (half.pairCharge halfCharge) sp ≠ half.pairLaw.rows := by
  intro hc
  set X := half.returnPairSkeleton.chargedLfp (half.pairCharge halfCharge) sp with hX
  have hs : half.returnPairSkeleton.IsSolvedCharge (half.pairCharge halfCharge) sp X :=
    isSolvedCharge_chargedLfp productive_returnPairSkeleton hsp.1
      (hasPositiveRuleFloor_of_hasFiniteProductions finite_productions pairCharge_pos
        fun r p => (hsp.1 r p).2)
  have hrow : ∀ r p, sp r p * X r / half.returnPairSkeleton.prodCharge
      (half.pairCharge halfCharge) X p = half.pairLaw.rows r p := fun r p =>
    congrFun (congrFun hc r) p
  have hO : X (pairOf none) = 2⁻¹ := by
    have h := congrFun hs.fixed (pairOf none)
    rw [chargedPhiAtShares_apply, tsum_out, prodCharge_out] at h
    have h1 : sp (pairOf none) outStep = 1 := (tsum_out _).symm.trans (hsp.2 (pairOf none))
    rw [h1, one_div, inv_inv] at h
    exact h.symm
  have hp : ∀ n, sp _ (passStep n) * X (pairOf (some n)) =
      2⁻¹ * ((8⁻¹ : ℝ≥0) ^ n + X (pairOf (some (n + 1)))) := fun n => by
    have h := hrow _ (passStep n)
    rw [pairLaw_step, prodCharge_pass] at h
    rw [← h, ENNReal.div_mul_cancel (by simp) (ENNReal.add_ne_top.2 ⟨by simp, hs.ne_top _⟩)]
  have ht : ∀ n, sp _ (stopStep n) * X (pairOf (some n)) = 2⁻¹ := fun n => by
    have h := hrow _ (stopStep n)
    rwa [pairLaw_step, prodCharge_stop, hO, ENNReal.inv_two_add_inv_two, div_one] at h
  have hone : ∀ n, sp _ (passStep n) + sp _ (stopStep n) = 1 := fun n =>
    (tsum_step n _).symm.trans (hsp.2 (pairOf (some n)))
  have h1 : ∀ n, 1 ≤ X (pairOf (some n)) := one_le_of_rec fun n => by
    calc 2⁻¹ * X (pairOf (some (n + 1))) + 2⁻¹
        ≤ sp _ (passStep n) * X (pairOf (some n)) + sp _ (stopStep n) * X (pairOf (some n)) := by
          rw [hp, ht]; gcongr; exact le_add_self
      _ = X (pairOf (some n)) := by rw [← add_mul, hone, one_mul]
  have hhalf : ∀ n, 2⁻¹ ≤ sp _ (passStep n) := fun n => by
    have h2 : sp _ (stopStep n) ≤ 2⁻¹ := (le_mul_of_one_le_right' (h1 n)).trans_eq (ht n)
    by_contra hlt
    have := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) h2) (not_le.1 hlt) h2
    rw [hone, ENNReal.inv_two_add_inv_two] at this
    exact lt_irrefl _ this
  let Y : half.ReturnPair → ℝ≥0∞ := fun r => r.1.1.elim 2⁻¹ fun n => 3 * (8⁻¹ : ℝ≥0) ^ n
  have hY : half.returnPairSkeleton.IsSupersolution (half.pairCharge halfCharge) sp Y := by
    intro r
    rw [eq_pairOf r]
    cases r.1.1 with
    | none =>
      rw [chargedPhiAtShares_apply, tsum_out, prodCharge_out,
        (tsum_out _).symm.trans (hsp.2 (pairOf none)), one_div, inv_inv]
      exact le_rfl
    | some n =>
      rw [chargedPhiAtShares_apply, tsum_step, prodCharge_pass]
      change _ ≤ 3 * ((8⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n
      have e : ((8⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n + Y (pairOf (some (n + 1))) =
          ((11 / 8 * 8⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := by
        change ((8⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n + 3 * ((8⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (n + 1) = _
        rw [show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num]
        norm_cast
        rw [pow_succ]; ring
      rw [e]
      refine (ENNReal.inv_le_inv.2 (le_self_add)).trans ?_
      refine (ENNReal.inv_le_inv.2 (ENNReal.div_le_div_right (hhalf n) _)).trans ?_
      rw [ENNReal.inv_div (Or.inl ENNReal.coe_ne_top) (Or.inl (by simp)), ENNReal.div_eq_inv_mul,
        inv_inv]
      rw [show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num,
        show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num]
      norm_cast
      rw [← mul_assoc]
      gcongr
      norm_num [← NNReal.coe_le_coe]
  have h3 := (h1 1).trans (chargedLfp_le_of_isSupersolution hY (pairOf (some 1)))
  change 1 ≤ 3 * ((8⁻¹ : ℝ≥0) : ℝ≥0∞) ^ 1 at h3
  rw [pow_one, show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num] at h3
  norm_cast at h3
  norm_num [← NNReal.coe_le_coe] at h3

/-- **A floor at every vertex is not enough for the shares to reach a chain**: a chain with one
outlet that returns with probability one, at a charge of its steps that is positive, has a floor at
every returnable pair and gives finite expected charge from every vertex, whose pair law is priced
by no share profile. -/
theorem exists_not_priced : ∃ (𝔠 : RecursiveMarkovChain (Option ℕ) Unit)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0), 𝔠.AtMostOneOutlet ∧
      (∀ v p, 0 < γ v p) ∧ 𝔠.returnPairSkeleton.HasPerRuleChargeFloor (𝔠.pairCharge γ) ∧
      (∀ v, ∑' x, 𝔠.returnProb v x = 1) ∧ (∀ v, 𝔠.returningCharge (𝔠.pairCharge γ) v ≠ ⊤) ∧
      ∀ sp, 𝔠.returnPairSkeleton.IsShareProfile sp →
        𝔠.returnPairSkeleton.chart (𝔠.pairCharge γ) sp ≠ 𝔠.pairLaw.rows :=
  ⟨half, halfCharge, fun _ _ hx _ hy => (mem_outlets_iff.1 hx).trans (mem_outlets_iff.1 hy).symm,
    fun v p => by unfold halfCharge; split <;> positivity,
    fun r => ⟨r.1.1.elim 2⁻¹ fun n => min 2⁻¹ (8⁻¹ ^ n), by cases r.1.1 <;> simp, fun p => by
      obtain ⟨q, hq⟩ := exists_pairCharge_eq halfCharge r p
      rw [hq]
      exact floor_le_halfCharge _ q⟩,
    half_returns, returningCharge_half_ne_top, fun _ h => chart_ne_pairLaw h⟩

/-! ### The certificate without a floor -/

/-- The pass/stop program that stops at the vertex `n` with the probability `2 ^ (-(n + 2))`. -/
def leak : RecursiveMarkovChain (Option ℕ) Unit :=
  passStopProgram (fun n => 2⁻¹ ^ (n + 2)) fun _ => pow_le_one₀ (by simp) (by simp)

/-- The charge `leakCharge` of the program `leak`: `2 ^ (-(n + 1))` at every step of the vertex `n`,
one at the outlet. -/
def leakCharge (v : Option ℕ) (_ : leak.vertexSkeleton.Production v) : ℝ≥0 :=
  v.elim 1 fun n => 2⁻¹ ^ (n + 1)

/-- A super-solution of the system of equations of the program `leak`. -/
def leakTable (v x : Option ℕ) : ℝ≥0∞ :=
  if x = none then v.elim 1 fun n => 2⁻¹ ^ (n + 1) else 0

theorem isReturnSupersolution_leakTable : leak.IsReturnSupersolution leakTable where
  ordinary v hv x hx := by
    obtain rfl := mem_outlets_iff.1 hx
    cases v with
    | none => simp [leak, passStopProgram] at hv
    | some n =>
      refine (tsum_transition n _).trans_le ?_
      simp only [leakTable, if_true, Option.elim, mul_one]
      calc (1 - (2⁻¹ : ℝ≥0∞) ^ (n + 2)) * 2⁻¹ ^ (n + 1 + 1) + 2⁻¹ ^ (n + 2)
          ≤ 1 * 2⁻¹ ^ (n + 1 + 1) + 2⁻¹ ^ (n + 1 + 1) := by gcongr; exact tsub_le_self
        _ = 2⁻¹ ^ (n + 1) := by rw [one_mul, ENNReal.inv_two_pow_add_one_add_self]
  outlet x hx := by
    cases x with
    | none => simp [leakTable]
    | some n => simp [leak, passStopProgram] at hx
  call c hc := by cases c <;> simp [leak, passStopProgram] at hc

/-- **The certificate needs a floor over all vertices**: a chain with one outlet, at a charge of
its steps that is positive with a floor at every vertex, with a finite super-solution and a finite
solution of the inequalities of the certificate, that returns with probability at most one half from
the vertex zero. -/
theorem exists_certificate_not_returning : ∃ (𝔠 : RecursiveMarkovChain (Option ℕ) Unit)
    (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) (u : Option ℕ → Option ℕ → ℝ≥0∞)
    (y : Option ℕ → ℝ≥0∞), 𝔠.AtMostOneOutlet ∧ (∀ v p, 0 < γ v p) ∧
      𝔠.vertexSkeleton.HasPerRuleChargeFloor γ ∧ 𝔠.IsReturnSupersolution u ∧ (∀ v x, u v x ≠ ⊤) ∧
      (∀ v, y v ≠ ⊤) ∧ 𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows + 𝔠.visitKernel u • y ≤ y ∧
      ∑' x, 𝔠.returnProb (some 0) x ≤ 2⁻¹ := by
  have hpos : ∀ v p, 0 < leakCharge v p := fun v p => by cases v <;> simp [leakCharge]
  refine ⟨leak, leakCharge, leakTable, fun v => v.elim 1 fun n => 2 * 2⁻¹ ^ n,
    fun _ _ hx _ hy => (mem_outlets_iff.1 hx).trans (mem_outlets_iff.1 hy).symm,
    hpos, fun v => ⟨v.elim 1 fun n => 2⁻¹ ^ (n + 1), by cases v <;> simp, fun _ => le_rfl⟩,
    isReturnSupersolution_leakTable, fun v x => ?_, fun v => ?_, fun v => ?_, ?_⟩
  · unfold leakTable
    split_ifs
    · cases v <;> simp
    · simp
  · cases v
    · simp
    · exact ENNReal.mul_ne_top (by simp) (by simp)
  · refine (add_le_add_left (chargePerNode_vertexLaw_le fun p => le_rfl) _).trans ?_
    cases v with
    | none => rw [visitKernel_smul_outlet (𝔠 := leak) rfl]; simp
    | some n =>
      rw [visitKernel_smul_ordinary (𝔠 := leak) rfl]
      refine (congrArg _ (tsum_transition n _)).trans_le ?_
      simp only [Option.elim, mul_one]
      calc (((2⁻¹ : ℝ≥0) ^ (n + 1) : ℝ≥0) : ℝ≥0∞) +
            ((1 - (2⁻¹ : ℝ≥0∞) ^ (n + 2)) * (2 * 2⁻¹ ^ (n + 1)) + 2⁻¹ ^ (n + 2))
          ≤ 2⁻¹ ^ (n + 1) + (1 * (2 * 2⁻¹ ^ (n + 1)) + 2⁻¹ ^ (n + 1)) := by
            rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
            exact add_le_add le_rfl (add_le_add (mul_le_mul_left tsub_le_self _)
              (pow_le_pow_of_le_one (by simp) (by simp) (by omega)))
        _ = 2 * (2⁻¹ ^ (n + 1) + 2⁻¹ ^ (n + 1)) := by ring
        _ = 2 * 2⁻¹ ^ n := by rw [ENNReal.inv_two_pow_add_one_add_self]
  · refine (tsum_returnProb (0 : ℕ)).trans_le
      ((isReturnSupersolution_leakTable.returnProb_le_of_canReturnBy
        (canReturnBy (by simp) _)).trans ?_)
    simp [leakTable]

/-- The table of the pass/stop program with unit rows: one at the outlet. -/
def unitTable (_ x : Option ℕ) : ℝ≥0∞ := if x = none then 1 else 0

/-- The number of a vertex of the pass/stop program, infinite at the outlet. -/
def rank (v : Option ℕ) : ℕ∞ := v.elim ⊤ fun n => n

theorem visitKernel_pow_ne_zero {q : ℕ → ℝ≥0∞} {hq : ∀ n, q n ≤ 1} {t : Option ℕ → Option ℕ → ℝ≥0∞}
    (k : ℕ) (v w : Option ℕ) (h : ((passStopProgram q hq).visitKernel t ^ (k + 1)) v w ≠ 0) :
    rank v < rank w := by
  have h1 : ∀ v w, (passStopProgram q hq).visitKernel t v w ≠ 0 → rank v < rank w := by
    intro v w h
    cases v with
    | none => exact absurd rfl h
    | some n =>
      change (passStopProgram q hq).transition (some n) w ≠ 0 at h
      rw [transition_some] at h
      cases w with
      | none => exact ENat.natCast_lt_top n
      | some m =>
        obtain rfl : m = n + 1 := by by_contra hm; simp [hm] at h
        exact (Nat.cast_lt (α := ℕ∞)).2 (Nat.lt_succ_self n)
  induction k generalizing v with
  | zero => rw [zero_add, pow_one] at h; exact h1 v w h
  | succ k ih =>
    rw [pow_succ', NonnegKernel.mul_apply] at h
    obtain ⟨u, hu⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 h)
    exact (h1 v u (left_ne_zero_of_mul hu)).trans (ih u (right_ne_zero_of_mul hu))

/-- **The criterion needs finitely many vertices**: a chain with one outlet that returns with
probability at most one half from the vertex zero, with a unit return table at which no power of the
matrix of the visits has an entry on the diagonal. -/
theorem exists_unitReturnTable_not_returning : ∃ (𝔠 : RecursiveMarkovChain (Option ℕ) Unit)
    (t : Option ℕ → Option ℕ → ℝ≥0∞), 𝔠.AtMostOneOutlet ∧ 𝔠.IsUnitReturnTable t ∧
      (∀ v k, (𝔠.visitKernel t ^ (k + 1)) v v = 0) ∧
      ∑' x, 𝔠.returnProb (some 0) x ≤ 2⁻¹ := by
  refine ⟨leak, unitTable,
    fun _ _ hx _ hy => (mem_outlets_iff.1 hx).trans (mem_outlets_iff.1 hy).symm,
    { isReturnSolution := ⟨?_, ?_, ?_, ?_⟩, canReturnBy := ?_, tsum_eq := ?_ }, ?_, ?_⟩
  · intro v hv x hx
    obtain rfl := mem_outlets_iff.1 hx
    simp only [unitTable, if_true, mul_one]
    exact (PMF.tsum_coe _).symm
  · intro x hx
    cases x with
    | none => rfl
    | some n => simp [leak, passStopProgram] at hx
  · intro x _ y _ hy
    obtain rfl := mem_outlets_iff.1 ‹y ∈ _›
    cases x with
    | none => exact absurd rfl hy
    | some n => simp_all [leak, passStopProgram]
  · intro c hc
    cases c <;> simp [leak, passStopProgram] at hc
  · intro v x h
    obtain rfl : x = none := by by_contra hx; exact h (if_neg hx)
    exact canReturnBy (by simp) v
  · intro v
    exact (tsum_eq_single none fun _ hx => if_neg hx).trans (if_pos rfl)
  · intro v k
    by_contra h
    exact lt_irrefl _ (visitKernel_pow_ne_zero k v v h)
  · refine (tsum_returnProb (0 : ℕ)).trans_le
      ((isReturnSupersolution_leakTable.returnProb_le_of_canReturnBy
        (canReturnBy (by simp) _)).trans ?_)
    simp [leakTable]

/-! ### Where return with probability one is needed -/

/-- One vertex that steps to itself. -/
def loop : RecursiveMarkovChain Unit Unit where
  routine _ := ()
  kind _ := .ordinary
  transition _ := PMF.pure ()
  inlet v := v
  returnVertex v _ := v
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

/-- **The potential needs return with probability one**: at the vertex that steps to itself and the
charge one, the expected charge of the returning runs is zero and the potential of the charge of a
step infinite. -/
theorem returningCharge_ne_potential :
    loop.returningCharge (loop.pairCharge fun _ _ => 1) () = 0 ∧
      (loop.visitKernel loop.returnProb).potential
        (loop.vertexSkeleton.chargePerNode (fun _ _ => 1) loop.vertexLaw.rows) () = ⊤ := by
  constructor
  · refine ENNReal.tsum_eq_zero.2 fun x => absurd x.2.kind ?_
    simp [loop]
  · set P := (loop.visitKernel loop.returnProb).potential
      (loop.vertexSkeleton.chargePerNode (fun _ _ => 1) loop.vertexLaw.rows) with hP
    have h := congrFun (NonnegKernel.potential_eq (loop.visitKernel loop.returnProb)
      (loop.vertexSkeleton.chargePerNode (fun _ _ => 1) loop.vertexLaw.rows)) ()
    have hd : loop.vertexSkeleton.chargePerNode (fun _ _ => 1) loop.vertexLaw.rows () = 1 :=
      congrFun (chargePerNode_unitCharge loop.vertexLaw) ()
    rw [← hP, Pi.add_apply, visitKernel_smul_ordinary (𝔠 := loop) rfl, tsum_fintype,
      Fintype.sum_unique, hd] at h
    by_contra hne
    have h1 : loop.transition () default = 1 := by simp [loop]
    rw [h1, one_mul] at h
    exact (ENNReal.lt_add_right hne one_ne_zero).ne (h.trans (add_comm _ _))

/-- **The probability of ever visiting needs return with probability one**: at the vertex that steps
to itself and the empty set of vertices, the probability of ever visiting the set is zero, and one
minus the return probabilities of the chain, with the vertices of the empty set made traps, is one.
-/
theorem visitPaths_ne : loop.stackRun () (visitPaths ∅) = 0 ∧
    1 - ∑' x, (loop.withTraps ∅).returnProb () x = 1 := by
  constructor
  · rw [show visitPaths (∅ : Set Unit) = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h, _⟩ => h, MeasureTheory.measure_empty]
  · rw [ENNReal.tsum_eq_zero.2 fun x => returnProb_eq_zero fun h => ?_, tsub_zero]
    exact absurd h.kind (by simp [withTraps, loop])

end PassStopWitness

end RecursiveMarkovChain

end PricedGrammars

end
