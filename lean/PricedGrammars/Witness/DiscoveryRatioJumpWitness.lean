/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Set.Finite.List
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.Probability.DiscoveryEndpoint
import PricedGrammars.DerivationLaw.Census.CountingExponentLimsup
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.PricedDiscoveryLaw
import PricedGrammars.DerivationLaw.Census.SelfLoopCensus
import PricedGrammars.DerivationLaw.Census.StratumRecursion

/-!
# Without regular variation the occupancy ratio need not converge

Draw derivations independently from a priced grammar and let `U(N)` be the number of distinct
derivations among the first `N` draws and `ν(N)` the counting function, the number of derivations of
probability at least `1/N`. At proper drawn rows with a reachable cyclic component and a positive
census growth rate, where `ν` is regularly varying with index the discovery exponent `β*` in
`(0, 1)`, `U(N)/ν(N)` tends to `Γ(1 − β*)` almost surely
(`PricedDiscoveryLaw.ae_tendsto_distinctCountUpto_div_countingFunctionReal`). This module shows that
regular variation cannot be dropped from that statement, on the one-rule skeleton
`SlopeGapWitness.skeleton`, `A → a⟨A⟩ | b⟨A⟩ | e` (productions `0`, `1` repeat the rule, `2`
terminates it, no traversal surcharge).

At the unit charge and shares `(9/8, 9/8, 3/4)` the solved charge is `2` and the output is
`(1/4, 1/4, 1/2)`. A derivation with `j` repeating steps has probability `(1/4)^j · 1/2`, and
there are `2^j` of them, so `ν` is constant on the levels `[2 · 4^m, 2 · 4^(m+1))`, where it is
`2^(m+1) − 1`, and it roughly doubles at each level boundary. Since `U` grows by at most one per
draw and almost surely stays above a fixed multiple of `ν`, the ratio `U/ν` drops by a fixed
factor at every boundary and cannot converge.

## Main definitions

* `DiscoveryRatioJump.word` — the derivation spelled by a word over the two repeating
  productions; it enumerates the derivations bijectively.

## Main results

* `DiscoveryRatioJump.discovery_ratio_jump_witness` — on `SlopeGapWitness.skeleton` at the unit
  charge and shares `(9/8, 9/8, 3/4)`: the pricing exists, the grammar is admissible, and at every
  such pricing the output is `(1/4, 1/4, 1/2)`, the solved charge `2`, the census growth rate
  is positive, a cyclic component is reachable, the discovery exponent is `1/2`, the counting
  function is not regularly varying, the derivation law is a probability measure, and almost
  surely `U(N)/ν(N)` has no finite limit.
* `DiscoveryRatioJump.ae_not_tendsto_div` — the almost-sure absence of a finite limit, at the
  rows `(1/4, 1/4, 1/2)`.
* `DiscoveryRatioJump.nu_prob_add_one`, `DiscoveryRatioJump.nu_prob_bounds`,
  `DiscoveryRatioJump.frequently_nu_prob_jump` — the counting function at rows
  `(1/4, 1/4, 1/2)`: its value on each level, the bounds `ν(N) ≤ 2√N`, `√N ≤ 3 ν(N)` for
  `N ≥ 2`, and the jumps `ν(N) ≤ ν(N + 1)/2` for infinitely many `N`.
* `DiscoveryRatioJump.pressure_eq`, `DiscoveryRatioJump.discoveryExponent_eq`,
  `DiscoveryRatioJump.censusGrowth_pos` — at the rows `(1/4, 1/4, 1/2)` the pressure is
  `(1 − 2β) log 2`, the discovery exponent `1/2`, and the census growth rate is positive.

## Modeling decisions

* **A labelled witness.** The grammar is one hand-built skeleton, the `SlopeGapWitness.skeleton`; it
  is used only to show that a hypothesis cannot be dropped. The
  shares are written as a literal at each use.
* **The law is the pricing output.** The rows `(1/4, 1/4, 1/2)` enter only as the output of the
  pricing at the unit charge and the shares `(9/8, 9/8, 3/4)` (`output_eq`); the lemmas stated at
  rows `Q` assume `Q` equals those values, which makes `Q` the output of that pricing
  (`isDrawnRows_of_rows`).
* **`U` and `ν`.** `U(N)` is `Occupancy.distinctCountUpto N`, `ν` the guarded real
  counting function `Skeleton.countingFunctionReal`; "no finite limit" is
  `¬ ∃ L : ℝ, Tendsto … (𝓝 L)`.
* **Words.** A derivation of the skeleton is a chain of repeating steps closed by the terminating
  production, so it is spelled by a word over two letters (`word`); the counting function is
  then a count of words by size.
* **Two general lemmas come from other modules.** The deterministic core (a numerator growing by
  at most one per step and eventually above a positive multiple of the denominator has no finite
  ratio limit when the denominator infinitely often jumps by a fixed factor) is
  `DiscoveryRatioJump.not_tendsto_div_of_jumps` of `CountingExponentLimsup`; the one-step growth
  bound of the distinct count is `ProbabilityTheory.Occupancy.distinctCountUpto_succ_le` of
  `AlmostSureExponent`. Both are stated for arbitrary sequences and samples.

## Scope

* Everything here is about one grammar at one charge and one share vector: it is a witness that
  regular variation cannot be dropped from the ratio limit, not a statement about other grammars.
* Only the absence of a finite limit is proved; the limit points of `U(N)/ν(N)` are not
  identified, and no rate is given.

## Tags

occupancy, counting function, regular variation, discovery, witness
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

namespace PricedGrammars

namespace DiscoveryRatioJump

open Skeleton SlopeGapWitness

/-! ### The pricing -/

/-- On `A → a⟨A⟩ | b⟨A⟩ | e` at the unit charge and shares `(9/8, 9/8, 3/4)` the solved charge `2`
is a fixed point. -/
theorem isNonnegFixedPoint_two :
    skeleton.IsNonnegFixedPoint skeleton.unitCharge
      (fun (_ : Unit) (p : Fin 3) => if p.val ≤ 1 then (9 / 8 : ℝ) else 3 / 4) (fun _ => 2) := by
  refine ⟨fun _ => by norm_num, fun R => ?_⟩
  rw [chargedPhiAtShares_apply, skeleton_n, Fin.sum_univ_three]
  simp [prodCharge, unitCharge]
  norm_num

/-- The shares `(9/8, 9/8, 3/4)` are a share vector of `A → a⟨A⟩ | b⟨A⟩ | e`. -/
theorem shares_isShareVector :
    skeleton.IsShareVector
      (fun (_ : Unit) (p : Fin 3) => if p.val ≤ 1 then (9 / 8 : ℝ) else 3 / 4) := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · dsimp only; split <;> norm_num
  · rw [Fin.sum_univ_three, skeleton_n]; simp; norm_num

/-- **The pricing of `A → a⟨A⟩ | b⟨A⟩ | e` exists** at the unit charge and shares `(9/8, 9/8, 3/4)`.
-/
theorem exists_pricedGrammar : ∃ P : skeleton.PricedGrammar, P.charge = skeleton.unitCharge ∧
    P.shares = fun (_ : Unit) (p : Fin 3) => if p.val ≤ 1 then (9 / 8 : ℝ) else 3 / 4 :=
  ⟨⟨skeleton.unitCharge, fun (_ : Unit) (p : Fin 3) => if p.val ≤ 1 then (9 / 8 : ℝ) else 3 / 4,
    fun _ => 2, fun _ _ => one_pos, shares_isShareVector, isNonnegFixedPoint_two⟩, rfl, rfl⟩

/-- **The solved charge of every pricing of `A → a⟨A⟩ | b⟨A⟩ | e` at the unit charge and shares
`(9/8, 9/8, 3/4)` is `2`.** -/
theorem solvedCharge_eq (P : skeleton.PricedGrammar) (hc : P.charge = skeleton.unitCharge)
    (hs : P.shares = fun (_ : Unit) (p : Fin 3) => if p.val ≤ 1 then (9 / 8 : ℝ) else 3 / 4) :
    P.solvedCharge = fun _ => 2 := by
  have h := P.isFixedPoint
  rw [hc, hs] at h
  exact ChargedSolveDynamics.isNonnegFixedPoint_unique (fun _ _ => one_pos)
    shares_isShareVector.1 h isNonnegFixedPoint_two

/-- **The output of every pricing of `A → a⟨A⟩ | b⟨A⟩ | e` at the unit charge and shares
`(9/8, 9/8, 3/4)` is `(1/4, 1/4, 1/2)`.** -/
theorem output_eq (P : skeleton.PricedGrammar) (hc : P.charge = skeleton.unitCharge)
    (hs : P.shares = fun (_ : Unit) (p : Fin 3) => if p.val ≤ 1 then (9 / 8 : ℝ) else 3 / 4)
    (p : Fin 3) : P.output () p = if p.val ≤ 1 then 1 / 4 else 1 / 2 := by
  rw [PricedGrammar.output_eq, pricingOutput_apply, hc, hs, solvedCharge_eq P hc hs, skeleton_n]
  fin_cases p <;> simp [prodCharge, unitCharge] <;> norm_num

/-- **The rows `(1/4, 1/4, 1/2)` are the output of a pricing**, at the unit charge and the shares
`(9/8, 9/8, 3/4)`. Here the grammar is `A → a⟨A⟩ | b⟨A⟩ | e`. -/
theorem isDrawnRows_of_rows {Q : skeleton.ProdFun}
    (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) :
    Skeleton.IsDrawnRows skeleton Q := by
  obtain ⟨P, hc, hs⟩ := exists_pricedGrammar
  exact Or.inl ⟨P, funext fun _ => funext fun p => (output_eq P hc hs p).trans (hQ p).symm⟩

/-! ### The derivations, enumerated by words -/

/-- **The derivation of `A → a⟨A⟩ | b⟨A⟩ | e` spelled by a word.** A word over the two repeating
productions lists the repeating productions applied from the root down; the derivation ends with the
terminating production. -/
def word : List (Fin 2) → skeleton.Derivation ()
  | [] => .node 2 fun _ i => i.elim0
  | a :: l => .node a.castSucc fun _ _ => word l

/-- Distinct words spell distinct derivations of `A → a⟨A⟩ | b⟨A⟩ | e`. -/
theorem word_injective : Function.Injective word := by
  intro l l' h
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons b l' =>
      simp only [word, Derivation.node.injEq] at h
      exact absurd h.1 (by fin_cases b <;> decide)
  | cons a l ih =>
    cases l' with
    | nil =>
      simp only [word, Derivation.node.injEq] at h
      exact absurd h.1 (by fin_cases a <;> decide)
    | cons b l' =>
      simp only [word, Derivation.node.injEq] at h
      obtain ⟨hab, hch⟩ := h
      have hab' : a = b := Fin.castSucc_injective _ hab
      subst hab'
      have := congrFun (congrFun (eq_of_heq hch) ())
        ⟨0, show 0 < (if a.val ≤ 1 then 1 else 0) by rw [if_pos (by omega)]; exact one_pos⟩
      rw [ih this]

/-- Every derivation of `A → a⟨A⟩ | b⟨A⟩ | e` is spelled by a word (the form with the start left
free, for the induction on derivations). -/
theorem word_surjective_aux : ∀ {R : Unit} (τ : skeleton.Derivation R),
    ∃ l, HEq (word l) τ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    cases R
    by_cases hp : p.val ≤ 1
    · obtain ⟨l, hl⟩ := ih () ⟨0, by simp [hp]⟩
      refine ⟨⟨p.val, by omega⟩ :: l, ?_⟩
      simp only [word]
      rw [heq_iff_eq]
      congr 1
      funext S i
      have hi : i = ⟨0, by simp [hp]⟩ := Fin.ext (by
        have h : i.val < (if p.val ≤ 1 then 1 else 0) := i.isLt
        rw [if_pos hp] at h
        change i.val = 0
        omega)
      subst hi
      exact eq_of_heq hl
    · have hp2 : p = 2 := Fin.ext (by have := p.isLt; simp only [not_le] at hp; simp; omega)
      subst hp2
      refine ⟨[], ?_⟩
      rw [heq_iff_eq]
      simp only [word]
      congr 1
      funext S i
      exact i.elim0

/-- **Every derivation of `A → a⟨A⟩ | b⟨A⟩ | e` is spelled by a word.** -/
theorem word_surjective : Function.Surjective word := fun τ => by
  obtain ⟨l, hl⟩ := word_surjective_aux τ
  exact ⟨l, eq_of_heq hl⟩

/-- **The probability of a derivation of `A → a⟨A⟩ | b⟨A⟩ | e` with `j` repeating steps is
`(1/4)^j · 1/2`** at rows `(1/4, 1/4, 1/2)`. -/
theorem prob_word {Q : skeleton.ProdFun}
    (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) (l : List (Fin 2)) :
    (word l).prob Q = (1 / 4 : ℝ) ^ l.length * (1 / 2) := by
  induction l with
  | nil =>
    rw [word, Derivation.prob_node, hQ]
    have := SelfLoopCensus.isEmpty_offspring (G := skeleton) (R := ()) (p := 2)
      (fun T => exit_mem (by simp) T)
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    simp
  | cons a l ih =>
    rw [word, Derivation.prob_node, hQ]
    rw [Finset.prod_congr rfl (g := fun _ => (1 / 4 : ℝ) ^ l.length * (1 / 2))
      (fun c _ => by obtain ⟨S, i⟩ := c; cases S; exact ih), Finset.prod_const,
      Finset.card_univ, SelfLoopCensus.card_offspring_eq_one (S := ())
        (fun T => stay_mem (p := a.castSucc) (by fin_cases a <;> decide) T)]
    have ha : (a.castSucc : Fin 3).val ≤ 1 := by simp; omega
    rw [if_pos ha, List.length_cons, pow_succ]
    ring

/-! ### The counting function -/

/-- There are `2^k` words of size `k` over two letters. -/
theorem ncard_length_eq (k : ℕ) : {l : List (Fin 2) | l.length = k}.ncard = 2 ^ k := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card (List.Vector (Fin 2) k) = _
  rw [Nat.card_eq_fintype_card, card_vector, Fintype.card_fin]

/-- There are `2^(m+1) − 1` words of length at most `m` over two letters. -/
theorem ncard_length_le (m : ℕ) :
    {l : List (Fin 2) | l.length ≤ m}.ncard + 1 = 2 ^ (m + 1) := by
  induction m with
  | zero =>
    have : {l : List (Fin 2) | l.length ≤ 0} = {l | l.length = 0} := by
      ext l; simp
    rw [this, ncard_length_eq]
    rfl
  | succ m ih =>
    have hU : {l : List (Fin 2) | l.length ≤ m + 1} =
        {l | l.length ≤ m} ∪ {l | l.length = m + 1} := by
      ext l; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
    have hD : Disjoint {l : List (Fin 2) | l.length ≤ m} {l | l.length = m + 1} :=
      Set.disjoint_left.2 fun l h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega
    rw [hU, Set.ncard_union_eq hD (List.finite_length_le _ _) (List.finite_length_eq _ _),
      ncard_length_eq, pow_succ 2 (m + 1)]
    omega

/-- At rows `(1/4, 1/4, 1/2)` the counting function at a positive horizon `x` counts the words `l`
with `2 · 4^|l| ≤ x`. Here the grammar is `A → a⟨A⟩ | b⟨A⟩ | e`. -/
theorem nu_prob_eq {Q : skeleton.ProdFun}
    (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.Occupancy.nu (fun τ : skeleton.Derivation () => τ.prob Q) x =
      {l : List (Fin 2) | 2 * (4 : ℝ) ^ l.length ≤ x}.ncard := by
  have hset : ProbabilityTheory.Occupancy.heavySet (fun τ : skeleton.Derivation () => τ.prob Q) x =
      word '' {l : List (Fin 2) | 2 * (4 : ℝ) ^ l.length ≤ x} := by
    ext τ
    obtain ⟨l, rfl⟩ := word_surjective τ
    rw [ProbabilityTheory.Occupancy.mem_heavySet_iff, word_injective.mem_set_image,
        Set.mem_ofPred_eq,
      prob_word hQ]
    have h4 : (0 : ℝ) < 4 ^ l.length := by positivity
    rw [show (1 / 4 : ℝ) ^ l.length * (1 / 2) = 1 / (2 * 4 ^ l.length) by
      rw [one_div_pow]; field_simp]
    exact one_div_le_one_div hx (by positivity)
  rw [ProbabilityTheory.Occupancy.nu, hset, Set.ncard_image_of_injective _ word_injective]

/-- **The counting function on a level.** At rows `(1/4, 1/4, 1/2)`, between the horizons `2 · 4^m`
(included) and `2 · 4^(m+1)` (excluded), the counting function is `2^(m+1) − 1`. Here the grammar is
`A → a⟨A⟩ | b⟨A⟩ | e`. -/
theorem nu_prob_add_one {Q : skeleton.ProdFun}
    (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) {x : ℝ} (m : ℕ)
    (hlo : 2 * (4 : ℝ) ^ m ≤ x) (hhi : x < 2 * (4 : ℝ) ^ (m + 1)) :
    ((ProbabilityTheory.Occupancy.nu (fun τ : skeleton.Derivation () => τ.prob Q) x : ℕ) : ℝ) + 1 =
      2 ^ (m + 1) := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have hset : {l : List (Fin 2) | 2 * (4 : ℝ) ^ l.length ≤ x} = {l | l.length ≤ m} := by
    ext l
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hl
      have : (4 : ℝ) ^ (m + 1) ≤ 4 ^ l.length := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · intro h
      have : (4 : ℝ) ^ l.length ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) h
      linarith
  rw [nu_prob_eq hQ hx, hset]
  exact_mod_cast ncard_length_le m

/-- Every integer `N ≥ 2` lies on a level `[2 · 4^m, 2 · 4^(m+1))`. -/
theorem exists_level {N : ℕ} (hN : 2 ≤ N) : ∃ m : ℕ, 2 * 4 ^ m ≤ N ∧ N < 2 * 4 ^ (m + 1) := by
  refine ⟨Nat.log 4 (N / 2), ?_, ?_⟩
  · have := Nat.pow_log_le_self 4 (show N / 2 ≠ 0 by omega)
    omega
  · have := Nat.lt_pow_succ_log_self (show 1 < 4 by norm_num) (N / 2)
    omega

/-- **The counting function is of order `√N`.** At rows `(1/4, 1/4, 1/2)` and every integer horizon
`N ≥ 2`, `ν(N) ≤ 2√N` and `√N ≤ 3 ν(N)`. Here the grammar is `A → a⟨A⟩ | b⟨A⟩ | e`. -/
theorem nu_prob_bounds {Q : skeleton.ProdFun}
    (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) {N : ℕ} (hN : 2 ≤ N) :
    ((ProbabilityTheory.Occupancy.nu (fun τ : skeleton.Derivation () => τ.prob Q) N : ℕ) : ℝ) ≤
        2 * √(N : ℝ) ∧
      √(N : ℝ) ≤ 3 * ((ProbabilityTheory.Occupancy.nu (fun τ : skeleton.Derivation () => τ.prob Q) N
          :
        ℕ) : ℝ) := by
  obtain ⟨m, hlo, hhi⟩ := exists_level hN
  have hlo' : 2 * (4 : ℝ) ^ m ≤ N := by exact_mod_cast hlo
  have hhi' : (N : ℝ) < 2 * (4 : ℝ) ^ (m + 1) := by exact_mod_cast hhi
  have hv := nu_prob_add_one hQ m hlo' hhi'
  set v := ((ProbabilityTheory.Occupancy.nu (fun τ : skeleton.Derivation () => τ.prob Q) N : ℕ) : ℝ)
  have ht2 : ((2 : ℝ) ^ m) ^ 2 = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have ht1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have h4 : (4 : ℝ) ^ (m + 1) = 4 * 4 ^ m := by ring
  constructor
  · have hle : (2 : ℝ) ^ m ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  · have hs : √(N : ℝ) ≤ 3 * 2 ^ m := by
      calc √(N : ℝ) ≤ √((3 * 2 ^ m) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 3 * 2 ^ m := Real.sqrt_sq (by positivity)
    linarith

/-- **The counting function jumps.** At rows `(1/4, 1/4, 1/2)`, for infinitely many `N`,
`ν(N) ≤ ν(N + 1) / 2`: the horizon `2 · 4^(m+1)` admits all `2^(m+1)` derivations with `m + 1`
repeating steps at once. Here the grammar is `A → a⟨A⟩ | b⟨A⟩ | e`. -/
theorem frequently_nu_prob_jump {Q : skeleton.ProdFun}
    (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) :
    ∃ᶠ N : ℕ in atTop,
      ((ProbabilityTheory.Occupancy.nu (fun τ : skeleton.Derivation () => τ.prob Q) N : ℕ) : ℝ) ≤
        1 / 2 * ((ProbabilityTheory.Occupancy.nu (fun τ : skeleton.Derivation () => τ.prob Q)
          ((N + 1 : ℕ) : ℝ) : ℕ) : ℝ) := by
  rw [Nat.frequently_atTop_iff_infinite]
  refine Set.infinite_of_forall_exists_gt fun a => ⟨2 * 4 ^ (a + 1) - 1, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    have h1 : 1 ≤ 4 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hcast : (((2 * 4 ^ (a + 1) - 1 : ℕ)) : ℝ) = 2 * 4 ^ (a + 1) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast' : (((2 * 4 ^ (a + 1) - 1 + 1 : ℕ)) : ℝ) = 2 * 4 ^ (a + 1) := by
      rw [Nat.sub_add_cancel (by omega)]; push_cast; ring
    have h4 : (1 : ℝ) ≤ 4 ^ a := one_le_pow₀ (by norm_num)
    have hA := nu_prob_add_one hQ (x := ((2 * 4 ^ (a + 1) - 1 : ℕ) : ℝ)) a
      (by rw [hcast, pow_succ]; linarith) (by rw [hcast]; linarith)
    have hB := nu_prob_add_one hQ (x := ((2 * 4 ^ (a + 1) - 1 + 1 : ℕ) : ℝ)) (a + 1)
      (by rw [hcast']) (by
        rw [hcast', pow_succ 4 (a + 1)]
        nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) (a + 1)])
    rw [pow_succ 2 (a + 1)] at hB
    linarith
  · have := Nat.lt_pow_self (show 1 < 4 by norm_num) (n := a + 1)
    omega

/-! ### The occupancy ratio -/

/-- **Almost surely the ratio of the distinct count to the counting function has no finite limit**
when derivations of `A → a⟨A⟩ | b⟨A⟩ | e` are drawn at the rows `(1/4, 1/4, 1/2)`. -/
theorem ae_not_tendsto_div {Q : skeleton.ProdFun}
    (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2)
    (hQp : skeleton.IsProperLaw Q) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => skeleton.derivationMeasure Q hQp ()),
      ¬ ∃ L : ℝ, Tendsto (fun N : ℕ =>
          ProbabilityTheory.Occupancy.distinctCountUpto N ω / skeleton.countingFunctionReal Q () N)
        atTop (𝓝 L) := by
  have hD := isDrawnRows_of_rows hQ
  have hprob := BatchCollision.isProbabilityMeasure_derivationMeasure hD hQp ()
  set μ := skeleton.derivationMeasure Q hQp () with hμ
  set c : ℝ := (1 - Real.exp (-1)) / 3 with hc
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hc0 : 0 < c := by rw [hc]; linarith
  have hgrow : ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ (1 / 2 : ℝ) ≤
      ∫ x, ((ProbabilityTheory.Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => μ)
          := by
    intro N hN
    rcases eq_or_lt_of_le hN with h | h
    · subst h
      have := ProbabilityTheory.Occupancy.one_le_integral_distinctCount μ (N := 1) le_rfl
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      linarith
    · rw [← ProbabilityTheory.Occupancy.integral_distinctCountUpto (fun _ : ℕ => μ) N]
      have h1 := CountingExponentLimsup.mul_countingFunction_le_integral hD hQp
        () hN
      have h2 := (nu_prob_bounds hQ (show 2 ≤ N by omega)).2
      rw [← Real.sqrt_eq_rpow]
      rw [countingFunction_eq] at h1
      refine le_trans ?_ h1
      rw [hc]
      nlinarith
  have hfl := ProbabilityTheory.Occupancy.ae_eventually_distinctCountUpto_floor (fun _ : ℕ => μ) hc0
    (by norm_num : (0 : ℝ) < 1 / 2) hgrow
  filter_upwards [hfl] with ω hω
  set c' := c / 2 / (2 : ℝ) ^ (1 / 2 : ℝ) with hc'
  have hc'0 : 0 < c' := by positivity
  refine not_tendsto_div_of_jumps (a := c' / 2) (θ := 1 / 2) (by positivity) (by norm_num)
    (fun N => ProbabilityTheory.Occupancy.distinctCountUpto_nonneg N ω)
    (fun N => ProbabilityTheory.Occupancy.distinctCountUpto_succ_le N ω) ?_ ?_ ?_
  · refine tendsto_atTop_mono' atTop hω ?_
    exact ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hc'0
  · filter_upwards [hω, eventually_ge_atTop 2] with N hN hN2
    have hb := nu_prob_bounds hQ hN2
    rw [countingFunctionReal_eq, ProbabilityTheory.Occupancy.nuR_of_pos (by positivity)]
    rw [← Real.sqrt_eq_rpow] at hN
    have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by positivity)
    constructor
    · nlinarith
    · linarith
  · refine ((frequently_nu_prob_jump hQ).and_eventually (eventually_ge_atTop 1)).mono ?_
    rintro N ⟨h, hN⟩
    rw [countingFunctionReal_eq, countingFunctionReal_eq, ProbabilityTheory.Occupancy.nuR_of_pos
      (by positivity), ProbabilityTheory.Occupancy.nuR_of_pos (by positivity)]
    exact h

/-! ### The pressure -/

/-- **The pressure** at the rows `(1/4, 1/4, 1/2)` is `(1 − 2β) log 2`. Here the grammar is
`A → a⟨A⟩ | b⟨A⟩ | e`. -/
theorem pressure_eq {Q : skeleton.ProdFun}
    (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) (β : ℝ) :
    skeleton.pressure Q () β = (((1 - 2 * β) * Real.log 2 : ℝ) : EReal) := by
  have h0 : Q () 0 = 1 / 4 := by rw [hQ]; norm_num
  have h1 : Q () 1 = 1 / 4 := by rw [hQ]; norm_num
  have h2 : Q () 2 = 1 / 2 := by rw [hQ]; norm_num
  have hq : (0 : ℝ) < (1 / 4 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
  have hA : (∑ p ∈ ({0, 1} : Finset (skeleton.Production ())), ENNReal.ofReal (Q () p) ^ β)
      = ENNReal.ofReal (2 * (1 / 4 : ℝ) ^ β) := by
    rw [Finset.sum_pair (by decide : (0 : skeleton.Production ()) ≠ 1), h0, h1,
      ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_add hq.le hq.le, two_mul]
  have hB : (∑ p ∈ ({2} : Finset (skeleton.Production ())), ENNReal.ofReal (Q () p) ^ β)
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ β) := by
    rw [Finset.sum_singleton, h2, ENNReal.ofReal_rpow_of_pos (by norm_num)]
  have hpos : (0 : ℝ) < 2 * (1 / 4 : ℝ) ^ β := by positivity
  have hBpos : (0 : ℝ) < (1 / 2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
  have hD := isDrawnRows_of_rows hQ
  rw [SelfLoopCensus.pressure_eq_log Q (Skeleton.isProperLaw_of_isDrawnRows hD).1 β
      ({0, 1} : Finset (skeleton.Production ())) ({2} : Finset (skeleton.Production ()))
      (fun p hp => stay_mem hp) (fun p hp => exit_mem hp) cover
      (by rw [hA]; exact ENNReal.ofReal_ne_zero_iff.2 hpos)
      (by rw [hA]; exact ENNReal.ofReal_ne_top)
      (by rw [hB]; exact ENNReal.ofReal_ne_zero_iff.2 hBpos)
      (by rw [hB]; exact ENNReal.ofReal_ne_top), hA, ENNReal.log_ofReal_of_pos hpos]
  congr 1
  rw [Real.log_mul (by norm_num) hq.ne', Real.log_rpow (by norm_num),
    show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- **The discovery exponent** at the rows `(1/4, 1/4, 1/2)` is `1/2`. Here the grammar is
`A → a⟨A⟩ | b⟨A⟩ | e`. -/
theorem discoveryExponent_eq {Q : skeleton.ProdFun}
    (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) :
    skeleton.discoveryExponent Q () = 1 / 2 := by
  rw [discoveryExponent_eq_sInf_pressure_neg (isDrawnRows_of_rows hQ)]
  have hset : {β : ℝ | 0 ≤ β ∧ skeleton.pressure Q () β < 0} = Set.Ioi (1 / 2) := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, pressure_eq hQ, EReal.coe_neg']
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    constructor
    · rintro ⟨-, h⟩
      by_contra hb
      exact absurd h (not_lt.2 (mul_nonneg (by linarith) hl.le))
    · intro hb
      exact ⟨by linarith, mul_neg_of_neg_of_pos (by linarith) hl⟩
  rw [hset, csInf_Ioi]

/-- **The census grows** at the rows `(1/4, 1/4, 1/2)`: its growth rate is positive. Here the
grammar is `A → a⟨A⟩ | b⟨A⟩ | e`. -/
theorem censusGrowth_pos {Q : skeleton.ProdFun}
    (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) :
    0 < skeleton.censusGrowth Q () := by
  rw [censusGrowth_eq, pressure_eq hQ, EReal.coe_pos]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-! ### The witness -/

/-- **Without regular variation the occupancy ratio need not converge.** On
`A → a⟨A⟩ | b⟨A⟩ | e` with the unit charge and shares `(9/8, 9/8, 3/4)` the pricing exists and
the grammar is admissible; at every such pricing the output is `(1/4, 1/4, 1/2)`, the solved
charge `2`, the census grows, a cyclic component is reachable, the discovery exponent is `1/2`,
the counting function is not regularly varying, the derivation law is a probability measure, and
almost surely the distinct count over the counting function has no finite limit. -/
theorem discovery_ratio_jump_witness :
    (∃ P : skeleton.PricedGrammar, P.charge = skeleton.unitCharge ∧
      P.shares = fun (_ : Unit) (p : Fin 3) => if p.val ≤ 1 then 9 / 8 else 3 / 4) ∧
    skeleton.IsAdmissibleGrammar () skeleton.unitCharge ∧
    ∀ P : skeleton.PricedGrammar, P.charge = skeleton.unitCharge →
      P.shares = (fun (_ : Unit) (p : Fin 3) => if p.val ≤ 1 then 9 / 8 else 3 / 4) →
      (∀ p : Fin 3, P.output () p = if p.val ≤ 1 then 1 / 4 else 1 / 2) ∧ P.solvedCharge () = 2 ∧
      0 < P.censusGrowth () ∧ ¬ Condensation.IsAcyclicBelow skeleton () ∧
      P.discoveryExponent () = 1 / 2 ∧ ¬ P.CountingRegularlyVarying () ∧
      IsProbabilityMeasure (P.derivationMeasure ()) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P.derivationMeasure ()),
        ¬ ∃ L : ℝ, Tendsto (fun N : ℕ =>
            ProbabilityTheory.Occupancy.distinctCountUpto N ω / P.countingFunctionReal () N)
          atTop (𝓝 L) := by
  refine ⟨exists_pricedGrammar, ⟨fun R => by cases R; exact .refl,
    skeleton_productive, IsPositiveCharge.isActiveCharge (fun _ _ => one_pos) ()⟩, ?_⟩
  intro P hc hs
  have hQ := output_eq P hc hs
  have hD : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩
  have hQp := P.output_isProperLaw
  have hprob := BatchCollision.isProbabilityMeasure_derivationMeasure hD hQp ()
  have hne : Nonempty ((R : Unit) × skeleton.Production R) := ⟨⟨(), 0⟩⟩
  have hb := censusGrowth_pos hQ
  have hcyc := not_isAcyclicBelow_of_censusGrowth_pos hD hb
  have hno := ae_not_tendsto_div hQ hQp
  rw [PricedGrammar.derivationMeasure_eq]
  refine ⟨hQ, congrFun (solvedCharge_eq P hc hs) (), hb, hcyc, discoveryExponent_eq hQ,
    fun hRV => ?_, hprob, hno⟩
  have h1 := PricedDiscoveryLaw.ae_tendsto_distinctCountUpto_div_countingFunctionReal
    hD hQp () hb hcyc hRV
  obtain ⟨ω, hω1, hω2⟩ := (h1.and hno).exists
  exact hω2 ⟨_, hω1⟩

end DiscoveryRatioJump

end PricedGrammars
