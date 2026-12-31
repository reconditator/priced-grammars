/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.FiniteRuleFloor
public import PricedGrammars.Countable.PricedLawUnderFloor
public import PricedGrammars.Countable.RecursiveMarkovChainEveryOutlet
public import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.CutTableDerivations
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.RecursiveMarkovChainConditionedTotals

/-!
# A returning chain that no share profile at every outlet prices

A recursive Markov chain on eight vertices in two routines, given with its own rows. Routine `A`
(`true`) holds the ordinary vertex `a = 0`, which steps to the call vertex `c = 1` with `9/10` and
to its outlet `x_A = 4` with `1/10`, and the call vertices `e₁ = 2`, `e₂ = 3`, which call `a`.
Routine `B` (`false`) holds the ordinary vertex `b = 5`, which steps to its outlets `x₁ = 6` with
`9/10` and `x₂ = 7` with `1/10`. The call `c` calls `b` and continues at `x_A` after `x₁` and at
`e₁` after `x₂`; `e₁` continues at `e₂` and `e₂` at `x_A`.

Run as a recursive program, a call of `a` makes two further calls of `a` with probability
`9/100` (through `c` and `x₂`) and none otherwise, so the return probability `q` from `a` solves
`q = 91/100 + (9/100)·q²`, whose roots are `1` and `91/9`: the chain returns with probability one,
and it makes `244/41` expected visits. The vertex skeleton at every outlet
(`RecursiveMarkovChain.everyOutletSkeleton`) prices the call `c` with both continuations, the
production `⟨b⟩⟨x_A⟩⟨e₁⟩`; there a call of `a` makes `9/5` further calls of `a` on average, so the
chain's own law has infinite expected size, and no share profile charts it.

## Main definitions

* `RecursiveMarkovChain.EveryOutletWitness.chain` — the chain.
* `RecursiveMarkovChain.EveryOutletWitness.finiteReturns` — every call of it has finitely many
  returnable outlets.
* `RecursiveMarkovChain.EveryOutletWitness.lawEvery` — its own law on the vertex skeleton at every
  outlet (its vertex law, read there).

## Main results

* `RecursiveMarkovChain.EveryOutletWitness.returns_not_priced` — no return from `a` has
  probability zero, the return probabilities from `a` sum to one, the expected visits from `a`
  are `244/41`; on the vertex skeleton at every outlet the chain's own law has infinite expected
  size from `a`; and at every charge with a per-rule floor and every share profile there, the
  chart is not the chain's own law, and the chain read from the priced law has other rows.
* `RecursiveMarkovChain.EveryOutletWitness.outcomeTotal_equations`,
  `RecursiveMarkovChain.EveryOutletWitness.outcomeTotal_zero` — the equations of the return
  probabilities and `ot(a, x_A) = 1`.
* `RecursiveMarkovChain.EveryOutletWitness.expectedSize_outletConditionedLaw_zero`,
  `RecursiveMarkovChain.EveryOutletWitness.visits_zero` — the chain conditioned on its outlet has
  expected size `244/41` from `(a, x_A)`, and so the run makes `244/41` expected visits.
* `RecursiveMarkovChain.EveryOutletWitness.productive_everyOutlet`,
  `RecursiveMarkovChain.EveryOutletWitness.expectedSize_lawEvery_zero`,
  `RecursiveMarkovChain.EveryOutletWitness.chart_ne_lawEvery`,
  `RecursiveMarkovChain.EveryOutletWitness.ofVertexLaw_pricedLaw_transition_ne` — the skeleton at
  every outlet is productive; the chain's own law has infinite expected size there; at no charge
  with a per-rule floor does a share profile chart it or a priced law give the chain's rows.

## Modeling decisions

* The vertices are `Fin 8` and the routines `Bool`. Here the chain's own rows are the law that
  is read: the returning and the visits are statements on this chain, and the pricing enters only
  through the chart and the priced law on the skeleton at every outlet.
* Returning is read on the outcome skeleton (`RecursiveMarkovChain.outcomeTotal`,
  `RecursiveMarkovChain.outcomeProb`); the expected visits are the total over the finite
  derivations of the outcome table of their mass times their number of nodes, as in
  `RecursiveMarkovChain.pricedLaw_everyOutlet_returns`, computed through the chain conditioned on
  its outlet
  (`RecursiveMarkovChain.outletConditionedLaw_expectedCharge_tsum`).
* The chain's own law on the skeleton at every outlet is its vertex law read there; the two
  skeletons have the same productions.

## Scope

* A witness: one chain, beside the statement that every share profile at every outlet prices a
  returning program, `PricedGrammars.RecursiveMarkovChain.pricedLaw_everyOutlet_returns`. Every
  hypothesis of that statement holds here: every call has finitely many returnable outlets
  (`RecursiveMarkovChain.EveryOutletWitness.finiteReturns`), the vertex skeleton at every outlet
  is productive (`RecursiveMarkovChain.EveryOutletWitness.productive_everyOutlet`), and the charges
  of the headline have a per-rule floor, hence a floor. What that statement does not give is the
  converse: the chain returns from `a` with probability one at `244/41` expected visits (the first
  three clauses of `RecursiveMarkovChain.EveryOutletWitness.returns_not_priced`), yet no share
  profile at every outlet has its own law as the chart, and no priced law read into the chain
  gives its rows (the last clause). On the skeleton at every outlet its own law has infinite
  expected size (`RecursiveMarkovChain.EveryOutletWitness.expectedSize_lawEvery_zero`).
* Charges with a per-rule floor only (on these finitely many vertices every strictly positive
  charge has one).
* Values are stated from `a` only.

## Tags

witness, recursive Markov chain, every outlet, share profile, chart, returning, expected visits
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace EveryOutletWitness

open CountableSkeleton

/-- The kinds of the eight-vertex chain: `a = 0` and `b = 5` ordinary; `c = 1`, `e₁ = 2`, `e₂ = 3`
call vertices; `x_A = 4`, `x₁ = 6`, `x₂ = 7` outlets. -/
def kindOf : Fin 8 → VertexKind :=
  ![.ordinary, .call, .call, .call, .outlet, .ordinary, .outlet, .outlet]

/-- The routines of the eight-vertex chain: `A` (`true`) for the vertices `0` to `4`, `B` (`false`)
for `5`, `6`, `7`. -/
def routineOf (v : Fin 8) : Bool := decide (v.val < 5)

/-- The row of `a` in the eight-vertex chain: `9/10` to `c`, `1/10` to `x_A`. -/
def rowA : PMF (Fin 8) :=
  PMF.ofFintype (fun v => ((![0, 9 / 10, 0, 0, 1 / 10, 0, 0, 0] : Fin 8 → ℝ≥0) v : ℝ≥0∞))
    (by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_cast
      norm_num)

/-- The row of `b` in the eight-vertex chain: `9/10` to `x₁`, `1/10` to `x₂`. -/
def rowB : PMF (Fin 8) :=
  PMF.ofFintype (fun v => ((![0, 0, 0, 0, 0, 0, 9 / 10, 1 / 10] : Fin 8 → ℝ≥0) v : ℝ≥0∞))
    (by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_cast
      norm_num)

/-- **The eight-vertex chain**: `a` steps to `c` with `9/10` and to `x_A` with `1/10`; `b` steps to
`x₁` with `9/10` and to `x₂` with `1/10`; `c` calls `b` and continues at `x_A` after `x₁` and at
`e₁` after `x₂`; `e₁` calls `a` and continues at `e₂`; `e₂` calls `a` and continues at `x_A`. -/
def chain : RecursiveMarkovChain (Fin 8) Bool where
  routine := routineOf
  kind := kindOf
  transition v := if v = 5 then rowB else rowA
  inlet v := if v = 1 then 5 else 0
  returnVertex c x := if c = 1 then (if x = 6 then 4 else 2) else if c = 2 then 3 else 4
  transition_routine v hv v' h := by
    fin_cases v <;> simp [kindOf] at hv <;> fin_cases v' <;>
      first | decide | simp [rowA, rowB] at h
  returnVertex_routine := by decide

theorem forall_fin_eight {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ v, P v := by
  intro v
  fin_cases v <;> assumption

theorem outlets_true {x : Fin 8} : x ∈ chain.outlets true ↔ x = 4 := by
  change kindOf x = .outlet ∧ routineOf x = true ↔ _
  fin_cases x <;> decide

theorem outlets_false {x : Fin 8} : x ∈ chain.outlets false ↔ x = 6 ∨ x = 7 := by
  change kindOf x = .outlet ∧ routineOf x = false ↔ _
  fin_cases x <;> decide

theorem transition_zero (w : Fin 8) :
    chain.transition 0 w = ((![0, 9 / 10, 0, 0, 1 / 10, 0, 0, 0] : Fin 8 → ℝ≥0) w : ℝ≥0∞) :=
  rfl

theorem transition_five (w : Fin 8) :
    chain.transition 5 w = ((![0, 0, 0, 0, 0, 0, 9 / 10, 1 / 10] : Fin 8 → ℝ≥0) w : ℝ≥0∞) :=
  rfl

theorem sum_transition_zero (F : Fin 8 → ℝ≥0∞) :
    ∑ w, chain.transition 0 w * F w =
      ((9 / 10 : ℝ≥0) : ℝ≥0∞) * F 1 + ((1 / 10 : ℝ≥0) : ℝ≥0∞) * F 4 := by
  simp [Fin.sum_univ_succ, transition_zero]

theorem sum_transition_five (F : Fin 8 → ℝ≥0∞) :
    ∑ w, chain.transition 5 w * F w =
      ((9 / 10 : ℝ≥0) : ℝ≥0∞) * F 6 + ((1 / 10 : ℝ≥0) : ℝ≥0∞) * F 7 := by
  simp [Fin.sum_univ_succ, transition_five]

theorem mem_outlets_true : (4 : Fin 8) ∈ chain.outlets true := outlets_true.2 rfl

theorem mem_outlets_false {x : Fin 8} (hx : x = 6 ∨ x = 7) : x ∈ chain.outlets false :=
  outlets_false.2 hx

/-- A sum over the outlets of routine `A` of the eight-vertex chain is the value at `x_A`. -/
theorem tsum_outlets_true (f : Fin 8 → ℝ≥0∞) : ∑' x : chain.outlets true, f x = f 4 := by
  rw [tsum_subtype (chain.outlets true) f, tsum_eq_single 4]
  · exact Set.indicator_of_mem mem_outlets_true f
  · intro x hx
    exact Set.indicator_of_notMem (fun h => hx (outlets_true.1 h)) f

/-- A sum over the outlets of routine `B` of the eight-vertex chain is the sum at `x₁` and `x₂`. -/
theorem tsum_outlets_false (f : Fin 8 → ℝ≥0∞) :
    ∑' x : chain.outlets false, f x = f 6 + f 7 := by
  rw [tsum_subtype (chain.outlets false) f, tsum_fintype, ← Finset.sum_subset
    (Finset.subset_univ {6, 7}), Finset.sum_pair (by decide),
    Set.indicator_of_mem (mem_outlets_false (Or.inl rfl)),
    Set.indicator_of_mem (mem_outlets_false (Or.inr rfl))]
  intro x _ hx
  exact Set.indicator_of_notMem (fun h => hx (by
    rcases outlets_false.1 h with rfl | rfl <;> simp)) f

/-! ### The chain returns with probability one -/

/-- **The return probabilities of the eight-vertex chain**: with `q := ot(a, x_A)`,
`ot(b, x₁) = 9/10`, `ot(b, x₂) = 1/10`, `ot(e₂, x_A) = q`, `ot(e₁, x_A) = q²`,
`ot(c, x_A) = 9/10 + (1/10)·q²` and `q = (9/10)·(9/10 + (1/10)·q²) + 1/10`. -/
theorem outcomeTotal_equations :
    chain.outcomeTotal (chain.pair 5 (some 6)) = ((9 / 10 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 5 (some 7)) = ((1 / 10 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 3 (some 4)) = chain.outcomeTotal (chain.pair 0 (some 4)) ∧
    chain.outcomeTotal (chain.pair 2 (some 4)) = chain.outcomeTotal (chain.pair 0 (some 4)) ^ 2 ∧
    chain.outcomeTotal (chain.pair 1 (some 4)) = ((9 / 10 : ℝ≥0) : ℝ≥0∞) +
      ((1 / 10 : ℝ≥0) : ℝ≥0∞) * chain.outcomeTotal (chain.pair 0 (some 4)) ^ 2 ∧
    chain.outcomeTotal (chain.pair 0 (some 4)) = ((9 / 10 : ℝ≥0) : ℝ≥0∞) *
      (((9 / 10 : ℝ≥0) : ℝ≥0∞) + ((1 / 10 : ℝ≥0) : ℝ≥0∞) *
        chain.outcomeTotal (chain.pair 0 (some 4)) ^ 2) + ((1 / 10 : ℝ≥0) : ℝ≥0∞) := by
  have p44 : chain.outcomeTotal (chain.pair 4 (some 4)) = 1 := outcomeTotal_pair_self rfl
  have p66 : chain.outcomeTotal (chain.pair 6 (some 6)) = 1 := outcomeTotal_pair_self rfl
  have p77 : chain.outcomeTotal (chain.pair 7 (some 7)) = 1 := outcomeTotal_pair_self rfl
  have p76 : chain.outcomeTotal (chain.pair 7 (some 6)) = 0 :=
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl)
      (by rw [pair_fst, pair_snd_some (mem_outlets_false (Or.inl rfl))]; decide)
  have p67 : chain.outcomeTotal (chain.pair 6 (some 7)) = 0 :=
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl)
      (by rw [pair_fst, pair_snd_some (mem_outlets_false (Or.inr rfl))]; decide)
  have p56 : chain.outcomeTotal (chain.pair 5 (some 6)) = ((9 / 10 : ℝ≥0) : ℝ≥0∞) := by
    rw [outcomeTotal_pair_ordinary rfl (mem_outlets_false (Or.inl rfl)), tsum_fintype,
      sum_transition_five, p66, p76, mul_one, mul_zero, add_zero]
  have p57 : chain.outcomeTotal (chain.pair 5 (some 7)) = ((1 / 10 : ℝ≥0) : ℝ≥0∞) := by
    rw [outcomeTotal_pair_ordinary rfl (mem_outlets_false (Or.inr rfl)), tsum_fintype,
      sum_transition_five, p77, p67, mul_one, mul_zero, zero_add]
  have p34 : chain.outcomeTotal (chain.pair 3 (some 4)) =
      chain.outcomeTotal (chain.pair 0 (some 4)) := by
    rw [outcomeTotal_pair_call rfl mem_outlets_true]
    refine (tsum_outlets_true fun y => chain.outcomeTotal (chain.pair (chain.inlet 3) (some y)) *
      chain.outcomeTotal (chain.pair (chain.returnVertex 3 y) (some 4))).trans ?_
    exact (congrArg _ p44).trans (mul_one _)
  have p24 : chain.outcomeTotal (chain.pair 2 (some 4)) =
      chain.outcomeTotal (chain.pair 0 (some 4)) ^ 2 := by
    rw [outcomeTotal_pair_call rfl mem_outlets_true]
    refine (tsum_outlets_true fun y => chain.outcomeTotal (chain.pair (chain.inlet 2) (some y)) *
      chain.outcomeTotal (chain.pair (chain.returnVertex 2 y) (some 4))).trans ?_
    exact (congrArg _ p34).trans (sq _).symm
  have p14 : chain.outcomeTotal (chain.pair 1 (some 4)) = ((9 / 10 : ℝ≥0) : ℝ≥0∞) +
      ((1 / 10 : ℝ≥0) : ℝ≥0∞) * chain.outcomeTotal (chain.pair 0 (some 4)) ^ 2 := by
    rw [outcomeTotal_pair_call rfl mem_outlets_true]
    refine (tsum_outlets_false fun y => chain.outcomeTotal (chain.pair (chain.inlet 1) (some y)) *
      chain.outcomeTotal (chain.pair (chain.returnVertex 1 y) (some 4))).trans ?_
    change chain.outcomeTotal (chain.pair 5 (some 6)) * chain.outcomeTotal (chain.pair 4 (some 4)) +
      chain.outcomeTotal (chain.pair 5 (some 7)) * chain.outcomeTotal (chain.pair 2 (some 4)) = _
    rw [p56, p57, p44, p24, mul_one]
  refine ⟨p56, p57, p34, p24, p14, ?_⟩
  conv_lhs => rw [outcomeTotal_pair_ordinary rfl mem_outlets_true, tsum_fintype,
    sum_transition_zero, p14, p44, mul_one]

/-- **The eight-vertex chain returns from `a` with probability one**: `q = ot(a, x_A)` solves
`q = 91/100 + (9/100)·q²`, whose roots are `1` and `91/9`, and `q ≤ 1`. -/
theorem outcomeTotal_zero : chain.outcomeTotal (chain.pair 0 (some 4)) = 1 := by
  have hle : chain.outcomeTotal (chain.pair 0 (some 4)) ≤ 1 :=
    outcomeTotal_pair_le_one mem_outlets_true
  have heq := outcomeTotal_equations.2.2.2.2.2
  generalize chain.outcomeTotal (chain.pair 0 (some 4)) = t at hle heq ⊢
  lift t to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hle
  norm_cast at hle heq ⊢
  apply NNReal.eq
  have h1 := congrArg NNReal.toReal heq
  have h2 : (t : ℝ) ≤ 1 := by exact_mod_cast hle
  push_cast at h1 ⊢
  nlinarith

/-- **No return has probability zero** from `a` in the eight-vertex chain. -/
theorem outcomeProb_zero_none : chain.outcomeProb (chain.pair 0 none) = 0 := by
  rw [outcomeProb_pair_none]
  refine (congrArg (1 - ·) ((tsum_outlets_true fun y =>
    chain.outcomeTotal (chain.pair 0 (some y))).trans outcomeTotal_zero)).trans ?_
  exact tsub_self 1

/-! ### The vertex skeleton at every outlet -/

/-- Every call of the eight-vertex chain has finitely many returnable outlets. -/
theorem finiteReturns : chain.FiniteReturns := fun _ _ => Set.toFinite _

theorem canReturnBy_five_iff {x : Fin 8} : chain.CanReturnBy 5 x ↔ x = 6 ∨ x = 7 := by
  refine ⟨fun h => outlets_false.1 (mem_outlets_of_canReturnBy h), fun h => ?_⟩
  refine .ordinary rfl ?_ (.outlet (by rcases h with rfl | rfl <;> rfl))
  rw [transition_five]
  rcases h with rfl | rfl <;> simp

theorem canReturnBy_zero_iff {x : Fin 8} : chain.CanReturnBy 0 x ↔ x = 4 := by
  refine ⟨fun h => outlets_true.1 (mem_outlets_of_canReturnBy h), fun h => ?_⟩
  subst h
  refine .ordinary rfl ?_ (.outlet rfl)
  rw [transition_zero]
  simp

/-- The references of `c` in the eight-vertex chain at every outlet: `⟨b⟩⟨x_A⟩⟨e₁⟩` (both outlets of
`b` are returnable). -/
theorem everyOutletMult_one :
    chain.everyOutletMult finiteReturns 1 1 =
      Finsupp.single 5 1 + (Finsupp.single 4 1 + Finsupp.single 2 1) := by
  have hk : chain.kind 1 = .call := rfl
  have hs : (finiteReturns 1 hk).toFinset = {6, 7} := by
    ext x
    rw [Set.Finite.mem_toFinset]
    exact canReturnBy_five_iff.trans (by simp)
  rw [everyOutletMult, dif_pos hk, hs, Finset.sum_pair (by decide)]
  rfl

/-- The references of `e₁` in the eight-vertex chain at every outlet: `⟨a⟩⟨e₂⟩`. -/
theorem everyOutletMult_two :
    chain.everyOutletMult finiteReturns 2 2 = Finsupp.single 0 1 + Finsupp.single 3 1 := by
  have hk : chain.kind 2 = .call := rfl
  have hs : (finiteReturns 2 hk).toFinset = {4} := by
    ext x
    rw [Set.Finite.mem_toFinset]
    exact canReturnBy_zero_iff.trans (by simp)
  rw [everyOutletMult, dif_pos hk, hs, Finset.sum_singleton]
  rfl

/-- The references of `e₂` in the eight-vertex chain at every outlet: `⟨a⟩⟨x_A⟩`. -/
theorem everyOutletMult_three :
    chain.everyOutletMult finiteReturns 3 3 = Finsupp.single 0 1 + Finsupp.single 4 1 := by
  have hk : chain.kind 3 = .call := rfl
  have hs : (finiteReturns 3 hk).toFinset = {4} := by
    ext x
    rw [Set.Finite.mem_toFinset]
    exact canReturnBy_zero_iff.trans (by simp)
  rw [everyOutletMult, dif_pos hk, hs, Finset.sum_singleton]
  rfl

/-- **The eight-vertex chain's own law on the vertex skeleton at every outlet**: the vertex law of
the chain read there (the two skeletons have the same productions): the rows of `a` and `b`, and
probability one at the single production of every other vertex. -/
def lawEvery : (chain.everyOutletSkeleton finiteReturns).ProperLaw :=
  ⟨chain.vertexLaw.productionLaw⟩

theorem lawEvery_rows (v : Fin 8) (p : (chain.everyOutletSkeleton finiteReturns).Production v) :
    lawEvery.rows v p = chain.vertexRow v p := rfl

theorem sum_mult_mul_three (a b c : Fin 8) (Y : Fin 8 → ℝ≥0∞) :
    ∑ S ∈ (Finsupp.single a 1 + (Finsupp.single b 1 + Finsupp.single c 1) : Fin 8 →₀ ℕ).support,
      (((Finsupp.single a 1 + (Finsupp.single b 1 + Finsupp.single c 1) : Fin 8 →₀ ℕ) S : ℕ) :
        ℝ≥0∞) * Y S = Y a + (Y b + Y c) := by
  change (Finsupp.single a 1 + (Finsupp.single b 1 + Finsupp.single c 1) : Fin 8 →₀ ℕ).sum
    (fun S k => (k : ℝ≥0∞) * Y S) = _
  rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ => by push_cast; ring),
    Finsupp.sum_add_index' (by simp) (fun _ _ _ => by push_cast; ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  simp

/-- The mean step of the eight-vertex chain's own law at every outlet at a vertex that is not
ordinary: its single production, of probability one. -/
theorem meanMatrix_lawEvery_of_ne_ordinary {v : Fin 8} (hv : chain.kind v ≠ .ordinary)
    (y : Fin 8 → ℝ≥0∞) :
    ((chain.everyOutletSkeleton finiteReturns).meanMatrix lawEvery.rows • y) v =
      ∑ S ∈ (chain.everyOutletMult finiteReturns v v).support,
        ((chain.everyOutletMult finiteReturns v v S : ℕ) : ℝ≥0∞) * y S := by
  rw [meanMatrix_smul_apply]
  refine (tsum_eq_single (β := (chain.everyOutletSkeleton finiteReturns).Production v)
    ⟨v, Or.inr ⟨hv, rfl⟩⟩ ?_).trans ?_
  · rintro ⟨w, hw⟩ hne
    exfalso
    rcases hw with hw | ⟨_, rfl⟩
    · exact hv hw.1
    · exact hne rfl
  · rw [show lawEvery.rows v ⟨v, Or.inr ⟨hv, rfl⟩⟩ = 1 from if_neg hv, one_mul]
    rfl

/-- The mean step of the eight-vertex chain's own law at every outlet from `a` is at least its step
to `c`. -/
theorem le_meanMatrix_lawEvery_zero (y : Fin 8 → ℝ≥0∞) :
    ((9 / 10 : ℝ≥0) : ℝ≥0∞) * y 1 ≤
      ((chain.everyOutletSkeleton finiteReturns).meanMatrix lawEvery.rows • y) 0 := by
  rw [meanMatrix_smul_apply]
  have hstep : chain.IsVertexStep 0 1 := Or.inl ⟨rfl, by rw [transition_zero]; simp⟩
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum
    (⟨1, hstep⟩ : (chain.everyOutletSkeleton finiteReturns).Production 0))
  rw [show lawEvery.rows 0 ⟨1, hstep⟩ = ((9 / 10 : ℝ≥0) : ℝ≥0∞) from rfl,
    show (chain.everyOutletSkeleton finiteReturns).mult 0 ⟨1, hstep⟩ = Finsupp.single 1 1 from rfl,
    sum_mult_mul_single]

/-- **The eight-vertex chain's own law at every outlet has infinite expected size from `a`**: the
expected size `E` solves `E(a) ≥ 1 + (9/10)·(2 + 2·E(a))`, since a call of `c` is priced with both
continuations, and the mean number of calls of `a` per `a` is `9/5`. -/
theorem expectedSize_lawEvery_zero :
    (chain.everyOutletSkeleton finiteReturns).expectedSize lawEvery.rows 0 = ⊤ := by
  set E := (chain.everyOutletSkeleton finiteReturns).expectedSize lawEvery.rows with hE
  have hfix : ∀ v, E v = 1 + ((chain.everyOutletSkeleton finiteReturns).meanMatrix
      lawEvery.rows • E) v := fun v => congrFun (NonnegKernel.potential_eq _ 1) v
  have e1 : E 1 = 1 + (E 5 + (E 4 + E 2)) := by
    rw [hfix, meanMatrix_lawEvery_of_ne_ordinary (by decide), everyOutletMult_one,
      sum_mult_mul_three]
  have e2 : E 2 = 1 + (E 0 + E 3) := by
    rw [hfix, meanMatrix_lawEvery_of_ne_ordinary (by decide), everyOutletMult_two,
      sum_mult_mul_single_add_single]
  have e3 : E 3 = 1 + (E 0 + E 4) := by
    rw [hfix, meanMatrix_lawEvery_of_ne_ordinary (by decide), everyOutletMult_three,
      sum_mult_mul_single_add_single]
  have h2 : 2 + 2 * E 0 ≤ E 1 := by
    calc 2 + 2 * E 0 = 1 + (E 0 + (1 + E 0)) := by ring
      _ ≤ 1 + (E 0 + (1 + (E 0 + E 4))) := by gcongr; exact le_self_add
      _ = E 2 := by rw [e2, e3]
      _ ≤ E 1 := by rw [e1]; exact le_add_left (le_add_left (le_add_left le_rfl))
  have key : 1 + ((9 / 10 : ℝ≥0) : ℝ≥0∞) * (2 + 2 * E 0) ≤ E 0 := by
    calc 1 + ((9 / 10 : ℝ≥0) : ℝ≥0∞) * (2 + 2 * E 0) ≤ 1 + ((9 / 10 : ℝ≥0) : ℝ≥0∞) * E 1 := by
          gcongr
      _ ≤ E 0 := by rw [hfix 0]; gcongr; exact le_meanMatrix_lawEvery_zero E
  by_contra hne
  generalize E 0 = t at key hne
  lift t to ℝ≥0 using hne
  norm_cast at key
  have hr := (NNReal.coe_le_coe.2 key)
  push_cast at hr
  linarith [NNReal.coe_nonneg t]

theorem eq_of_single_add_three {a b c S : Fin 8}
    (h : (Finsupp.single a 1 + (Finsupp.single b 1 + Finsupp.single c 1) : Fin 8 →₀ ℕ) S ≠ 0) :
    S = a ∨ S = b ∨ S = c := by
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h
  by_contra hne
  simp only [not_or] at hne
  simp [Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2] at h

theorem eq_of_single_add_two {a b S : Fin 8}
    (h : (Finsupp.single a 1 + Finsupp.single b 1 : Fin 8 →₀ ℕ) S ≠ 0) : S = a ∨ S = b := by
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h
  by_contra hne
  simp only [not_or] at hne
  simp [Ne.symm hne.1, Ne.symm hne.2] at h

/-- **The vertex skeleton at every outlet of the eight-vertex chain is productive.** -/
theorem productive_everyOutlet : (chain.everyOutletSkeleton finiteReturns).Productive := by
  have hout : ∀ x : Fin 8, kindOf x = .outlet →
      (chain.everyOutletSkeleton finiteReturns).IsProductive x :=
    fun x hx => .step ⟨x, Or.inr ⟨by rw [show chain.kind x = kindOf x from rfl, hx]; decide, rfl⟩⟩
      fun S hS => by
        have hk : chain.kind x = .outlet := hx
        change chain.everyOutletMult finiteReturns x x S ≠ 0 at hS
        rw [everyOutletMult, dif_neg (by rw [hk]; decide)] at hS
        simp [vertexMult, hk] at hS
  have h4 := hout 4 rfl
  have h6 := hout 6 rfl
  have h7 := hout 7 rfl
  have h0 : (chain.everyOutletSkeleton finiteReturns).IsProductive 0 :=
    .step ⟨4, Or.inl ⟨rfl, by rw [transition_zero]; simp⟩⟩ fun S hS => by
      change (Finsupp.single (4 : Fin 8) 1 : Fin 8 →₀ ℕ) S ≠ 0 at hS
      rw [((Finsupp.single_apply_ne_zero).1 hS).1]
      exact h4
  have h5 : (chain.everyOutletSkeleton finiteReturns).IsProductive 5 :=
    .step ⟨6, Or.inl ⟨rfl, by rw [transition_five]; simp⟩⟩ fun S hS => by
      change (Finsupp.single (6 : Fin 8) 1 : Fin 8 →₀ ℕ) S ≠ 0 at hS
      rw [((Finsupp.single_apply_ne_zero).1 hS).1]
      exact h6
  have h3 : (chain.everyOutletSkeleton finiteReturns).IsProductive 3 :=
    .step ⟨3, Or.inr ⟨by decide, rfl⟩⟩ fun S hS => by
      change chain.everyOutletMult finiteReturns 3 3 S ≠ 0 at hS
      rw [everyOutletMult_three] at hS
      rcases eq_of_single_add_two hS with rfl | rfl
      · exact h0
      · exact h4
  have h2 : (chain.everyOutletSkeleton finiteReturns).IsProductive 2 :=
    .step ⟨2, Or.inr ⟨by decide, rfl⟩⟩ fun S hS => by
      change chain.everyOutletMult finiteReturns 2 2 S ≠ 0 at hS
      rw [everyOutletMult_two] at hS
      rcases eq_of_single_add_two hS with rfl | rfl
      · exact h0
      · exact h3
  have h1 : (chain.everyOutletSkeleton finiteReturns).IsProductive 1 :=
    .step ⟨1, Or.inr ⟨by decide, rfl⟩⟩ fun S hS => by
      change chain.everyOutletMult finiteReturns 1 1 S ≠ 0 at hS
      rw [everyOutletMult_one] at hS
      rcases eq_of_single_add_three hS with rfl | rfl | rfl
      · exact h5
      · exact h4
      · exact h2
  intro R
  fin_cases R <;> assumption

/-- **No share profile at every outlet charts the eight-vertex chain's own law**: at every charge
with a per-rule floor, no share profile has that law as its pricing output. The expected size of
that law from `a` is infinite
(`RecursiveMarkovChain.EveryOutletWitness.expectedSize_lawEvery_zero`). -/
theorem chart_ne_lawEvery {γ : ∀ v, (chain.everyOutletSkeleton finiteReturns).Production v → ℝ≥0}
    (hfl : (chain.everyOutletSkeleton finiteReturns).HasPerRuleChargeFloor γ)
    {sp : ∀ v, (chain.everyOutletSkeleton finiteReturns).Production v → ℝ≥0∞}
    (hsp : (chain.everyOutletSkeleton finiteReturns).IsShareProfile sp) :
    (chain.everyOutletSkeleton finiteReturns).chart γ sp ≠ lawEvery.rows := fun h =>
  (hasFiniteExpectedSize_of_chart_eq hfl.hasChargeFloor_of_finite (fun R => (hsp.2 R).le) h) 0
    expectedSize_lawEvery_zero

/-- A law on the vertex skeleton at every outlet of the eight-vertex chain gives probability one to
the single production of a vertex that is not ordinary. -/
theorem rows_eq_one_of_ne_ordinary (Q : (chain.everyOutletSkeleton finiteReturns).ProperLaw)
    {v : Fin 8} (hv : chain.kind v ≠ .ordinary)
    (p : (chain.everyOutletSkeleton finiteReturns).Production v) : Q.rows v p = 1 := by
  have hsum := Q.tsum_rows v
  rw [tsum_eq_single p] at hsum
  · exact hsum
  · rintro ⟨w, hw⟩ hne
    exfalso
    rcases hw with hw | ⟨_, rfl⟩
    · exact hv hw.1
    · rcases p.2 with hp | ⟨_, hp⟩
      · exact hv hp.1
      · exact hne (Subtype.ext hp.symm)

/-- **No share profile at every outlet prices the eight-vertex chain's rows**: at every charge with
a per-rule floor and every share profile on the vertex skeleton at every outlet, the chain read from
the priced law has rows other than the chain's. -/
theorem ofVertexLaw_pricedLaw_transition_ne
    {γ : ∀ v, (chain.everyOutletSkeleton finiteReturns).Production v → ℝ≥0}
    (hfl : (chain.everyOutletSkeleton finiteReturns).HasPerRuleChargeFloor γ)
    {sp : ∀ v, (chain.everyOutletSkeleton finiteReturns).Production v → ℝ≥0∞}
    (hsp : (chain.everyOutletSkeleton finiteReturns).IsShareProfile sp) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor productive_everyOutlet hsp
      hfl.hasChargeFloor_of_finite
    (chain.ofVertexLaw (everyOutletLawToVertex chain finiteReturns h.pricedLaw)).transition ≠
      chain.transition := by
  intro h heq
  refine chart_ne_lawEvery hfl hsp ?_
  rw [chart, ← h.pricedLaw_rows]
  funext v p
  by_cases hv : chain.kind v = .ordinary
  · rw [← everyOutletLawToVertex_rows finiteReturns h.pricedLaw v p,
      ← ofVertexLaw_transition_ordinary _ hv p, heq, lawEvery_rows]
    exact (if_pos hv).symm
  · rw [rows_eq_one_of_ne_ordinary _ hv, rows_eq_one_of_ne_ordinary _ hv]

/-! ### The expected visits of the chain -/

theorem mem_outlets_routine_A {v : Fin 8} (hv : routineOf v = true) :
    (4 : Fin 8) ∈ chain.outlets (chain.routine v) := by
  rw [show chain.routine v = true from hv]
  exact mem_outlets_true

theorem mem_outlets_routine_B {v x : Fin 8} (hv : routineOf v = false) (hx : x = 6 ∨ x = 7) :
    x ∈ chain.outlets (chain.routine v) := by
  rw [show chain.routine v = false from hv]
  exact mem_outlets_false hx

theorem mem_outlets_inlet_iff {c : Fin 8} (hc : c = 1) (o : Option (Fin 8)) {x : Fin 8} :
    x ∈ chain.outlets (chain.routine (chain.inlet (chain.pair c o).1.1)) ↔ x = 6 ∨ x = 7 := by
  rw [pair_fst, hc]
  exact outlets_false

theorem mem_outlets_inlet_iff_A {c : Fin 8} (hc : c = 2 ∨ c = 3) (o : Option (Fin 8)) {x : Fin 8} :
    x ∈ chain.outlets (chain.routine (chain.inlet (chain.pair c o).1.1)) ↔ x = 4 := by
  rw [pair_fst]
  rcases hc with rfl | rfl <;> exact outlets_true

theorem sum_ite_outlets_one (o : Option (Fin 8))
    [∀ x, Decidable (x ∈ chain.outlets (chain.routine (chain.inlet (chain.pair 1 o).1.1)))]
    (F : Fin 8 → ℝ≥0∞) :
    ∑ x, (if x ∈ chain.outlets (chain.routine (chain.inlet (chain.pair 1 o).1.1)) then 1 else 0) *
      F x = F 6 + F 7 := by
  rw [Fintype.sum_eq_add 6 7 (by decide) fun x hx => ?_,
    if_pos ((mem_outlets_inlet_iff rfl o).2 (Or.inl rfl)),
    if_pos ((mem_outlets_inlet_iff rfl o).2 (Or.inr rfl)), one_mul, one_mul]
  rw [if_neg fun h => by rcases (mem_outlets_inlet_iff rfl o).1 h with h' | h' <;> simp_all,
    zero_mul]

theorem sum_ite_outlets_A {c : Fin 8} (hc : c = 2 ∨ c = 3) (o : Option (Fin 8))
    [∀ x, Decidable (x ∈ chain.outlets (chain.routine (chain.inlet (chain.pair c o).1.1)))]
    (F : Fin 8 → ℝ≥0∞) :
    ∑ x, (if x ∈ chain.outlets (chain.routine (chain.inlet (chain.pair c o).1.1)) then 1 else 0) *
      F x = F 4 := by
  rw [Fintype.sum_eq_single 4 fun x hx => ?_, if_pos ((mem_outlets_inlet_iff_A hc o).2 rfl),
    one_mul]
  rw [if_neg fun h => hx ((mem_outlets_inlet_iff_A hc o).1 h), zero_mul]

/-- The tree totals of the outcome table at the pairs of the outlet part. Here the chain is the
eight-vertex chain. -/
theorem outcomeTotal_table :
    chain.outcomeTotal (chain.pair 0 (some 4)) = 1 ∧
    chain.outcomeTotal (chain.pair 1 (some 4)) = 1 ∧
    chain.outcomeTotal (chain.pair 2 (some 4)) = 1 ∧
    chain.outcomeTotal (chain.pair 3 (some 4)) = 1 ∧
    chain.outcomeTotal (chain.pair 4 (some 4)) = 1 ∧
    chain.outcomeTotal (chain.pair 5 (some 6)) = ((9 / 10 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 5 (some 7)) = ((1 / 10 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 6 (some 6)) = 1 ∧
    chain.outcomeTotal (chain.pair 7 (some 7)) = 1 ∧
    chain.outcomeTotal (chain.pair 6 (some 7)) = 0 ∧
    chain.outcomeTotal (chain.pair 7 (some 6)) = 0 := by
  obtain ⟨p56, p57, p34, p24, p14, -⟩ := outcomeTotal_equations
  have p04 := outcomeTotal_zero
  refine ⟨p04, ?_, by rw [p24, p04, one_pow], by rw [p34, p04], outcomeTotal_pair_self rfl, p56,
    p57, outcomeTotal_pair_self rfl, outcomeTotal_pair_self rfl,
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl)
      (by rw [pair_fst, pair_snd_some (mem_outlets_false (Or.inr rfl))]; decide),
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl)
      (by rw [pair_fst, pair_snd_some (mem_outlets_false (Or.inl rfl))]; decide)⟩
  rw [p14, p04, one_pow, mul_one, ← ENNReal.coe_add]
  norm_num

/-- The conditioned mean matrix at `(a, x_A)`. Here the chain is the eight-vertex chain. -/
theorem kernel_zero (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 0 (some 4)) =
      ((9 / 10 : ℝ≥0) : ℝ≥0∞) * Y (chain.pair 1 (some 4)) +
        ((1 / 10 : ℝ≥0) : ℝ≥0∞) * Y (chain.pair 4 (some 4)) := by
  obtain ⟨h0, h1, -, -, h4, -⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_ordinary _ _ (by rw [pair_fst]; rfl), tsum_fintype]
  simp only [pair_fst, pair_snd_some (mem_outlets_routine_A (v := 0) rfl), h0, div_one,
    mul_assoc]
  rw [sum_transition_zero, h1, h4, one_mul, one_mul]

/-- The conditioned mean matrix at `(c, x_A)`. Here the chain is the eight-vertex chain. -/
theorem kernel_one (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 1 (some 4)) =
      ((9 / 10 : ℝ≥0) : ℝ≥0∞) * (Y (chain.pair 5 (some 6)) + Y (chain.pair 4 (some 4))) +
        ((1 / 10 : ℝ≥0) : ℝ≥0∞) * (Y (chain.pair 5 (some 7)) + Y (chain.pair 2 (some 4))) := by
  obtain ⟨-, h1, h2, -, h4, h56, h57, -⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_call _ _ (by rw [pair_fst]; rfl)
    (by rw [pair_snd_some (mem_outlets_routine_A (v := 1) rfl)]; simp), tsum_fintype]
  simp only [mul_div_assoc, mul_assoc]
  rw [sum_ite_outlets_one]
  simp only [pair_fst, pair_snd_some (mem_outlets_routine_A (v := 1) rfl), h1, div_one,
    show chain.inlet 1 = 5 from rfl, show chain.returnVertex 1 6 = 4 from rfl,
    show chain.returnVertex 1 7 = 2 from rfl, h56, h57, h4, h2, one_mul]

/-- The conditioned mean matrix at `(e₁, x_A)`. Here the chain is the eight-vertex chain. -/
theorem kernel_two (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 2 (some 4)) = Y (chain.pair 0 (some 4)) + Y (chain.pair 3 (some 4)) := by
  obtain ⟨h0, -, h2, h3, -⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_call _ _ (by rw [pair_fst]; rfl)
    (by rw [pair_snd_some (mem_outlets_routine_A (v := 2) rfl)]; simp), tsum_fintype]
  simp only [mul_div_assoc, mul_assoc]
  rw [sum_ite_outlets_A (Or.inl rfl)]
  simp only [pair_fst, pair_snd_some (mem_outlets_routine_A (v := 2) rfl), h2, div_one,
    show chain.inlet 2 = 0 from rfl, show chain.returnVertex 2 4 = 3 from rfl, h0, h3, one_mul]

/-- The conditioned mean matrix at `(e₂, x_A)`. Here the chain is the eight-vertex chain. -/
theorem kernel_three (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 3 (some 4)) = Y (chain.pair 0 (some 4)) + Y (chain.pair 4 (some 4)) := by
  obtain ⟨h0, -, -, h3, h4, -⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_call _ _ (by rw [pair_fst]; rfl)
    (by rw [pair_snd_some (mem_outlets_routine_A (v := 3) rfl)]; simp), tsum_fintype]
  simp only [mul_div_assoc, mul_assoc]
  rw [sum_ite_outlets_A (Or.inr rfl)]
  simp only [pair_fst, pair_snd_some (mem_outlets_routine_A (v := 3) rfl), h3, div_one,
    show chain.inlet 3 = 0 from rfl, show chain.returnVertex 3 4 = 4 from rfl, h0, h4, one_mul]

/-- The conditioned mean matrix at `(b, x₁)`. -/
theorem kernel_five_six (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 5 (some 6)) = Y (chain.pair 6 (some 6)) := by
  obtain ⟨-, -, -, -, -, h56, -, h66, -, -, h76⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_ordinary _ _ (by rw [pair_fst]; rfl), tsum_fintype]
  simp only [pair_fst, pair_snd_some (mem_outlets_routine_B (v := 5) rfl (Or.inl rfl)), h56,
    mul_div_assoc, mul_assoc]
  rw [sum_transition_five, h66, h76, ENNReal.zero_div, zero_mul, mul_zero, add_zero, ← mul_assoc,
    ENNReal.mul_div_cancel (by simp) ENNReal.coe_ne_top, one_mul]

/-- The conditioned mean matrix at `(b, x₂)`. Here the chain is the eight-vertex chain. -/
theorem kernel_five_seven (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 5 (some 7)) = Y (chain.pair 7 (some 7)) := by
  obtain ⟨-, -, -, -, -, -, h57, -, h77, h67, -⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_ordinary _ _ (by rw [pair_fst]; rfl), tsum_fintype]
  simp only [pair_fst, pair_snd_some (mem_outlets_routine_B (v := 5) rfl (Or.inr rfl)), h57,
    mul_div_assoc, mul_assoc]
  rw [sum_transition_five, h77, h67, ENNReal.zero_div, zero_mul, mul_zero, zero_add, ← mul_assoc,
    ENNReal.mul_div_cancel (by simp) ENNReal.coe_ne_top, one_mul]

/-- Every pair of positive tree total of the eight-vertex chain is one of these: `(v, x_A)` for
`v ∈ {a, c, e₁, e₂, x_A}`, `(b, x₁)`, `(b, x₂)`, `(x₁, x₁)` and `(x₂, x₂)`. -/
theorem mem_positive_pairs {R : chain.OutcomePair} (hpos : 0 < chain.outcomeTotal R) :
    R = chain.pair 0 (some 4) ∨ R = chain.pair 1 (some 4) ∨ R = chain.pair 2 (some 4) ∨
      R = chain.pair 3 (some 4) ∨ R = chain.pair 4 (some 4) ∨ R = chain.pair 5 (some 6) ∨
      R = chain.pair 5 (some 7) ∨ R = chain.pair 6 (some 6) ∨ R = chain.pair 7 (some 7) := by
  obtain ⟨⟨v, o⟩, ho⟩ := R
  obtain ⟨-, -, -, -, -, -, -, -, -, h67, h76⟩ := outcomeTotal_table
  cases o with
  | none => exact absurd (outcomeTotal_noReturn rfl) (ne_of_gt hpos)
  | some x =>
    have hR : (⟨(v, some x), ho⟩ : chain.OutcomePair) = chain.pair v (some x) :=
      (pair_of_isOutcome ho).symm
    rw [hR] at hpos ⊢
    have hx : x ∈ chain.outlets (routineOf v) := ho
    match v with
    | 0 => rw [outlets_true.1 hx]; exact Or.inl rfl
    | 1 => rw [outlets_true.1 hx]; exact Or.inr (Or.inl rfl)
    | 2 => rw [outlets_true.1 hx]; exact Or.inr (Or.inr (Or.inl rfl))
    | 3 => rw [outlets_true.1 hx]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => rw [outlets_true.1 hx]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 5 =>
      rcases outlets_false.1 hx with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | 6 =>
      rcases outlets_false.1 hx with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact absurd h67 (ne_of_gt hpos)
    | 7 =>
      rcases outlets_false.1 hx with rfl | rfl
      · exact absurd h76 (ne_of_gt hpos)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- The candidate expected sizes of the eight-vertex chain conditioned on its outlet: `244/41`,
`221/41`, `611/41`, `326/41`, `1` at `(a, c, e₁, e₂, x_A)` with `x_A`; `2` at `(b, x₁)` and
`(b, x₂)`; one at `(x₁, x₁)` and `(x₂, x₂)`; zero elsewhere. -/
def sizeTable : Fin 8 → Option (Fin 8) → ℝ≥0
  | v, some 4 => ![244 / 41, 221 / 41, 611 / 41, 326 / 41, 1, 0, 0, 0] v
  | v, some 6 => ![0, 0, 0, 0, 0, 2, 1, 0] v
  | v, some 7 => ![0, 0, 0, 0, 0, 2, 0, 1] v
  | _, _ => 0

theorem sizeTable_pair (v x : Fin 8) (h : chain.IsOutcome v (some x)) :
    sizeTable (chain.pair v (some x)).1.1 (chain.pair v (some x)).1.2 = sizeTable v (some x) := by
  rw [pair_of_isOutcome h]

/-- The mean matrix of the eight-vertex chain conditioned on its outlet is the conditioned mean
matrix on the whole outcome skeleton. -/
theorem meanMatrix_outletConditionedLaw_smul (Y : chain.OutcomePair → ℝ≥0∞)
    (R : {R | 0 < chain.outcomeTotal R}) :
    ((chain.outcomeSkeleton.componentSkeleton {R | 0 < chain.outcomeTotal R}).meanMatrix
        chain.outletConditionedLaw.rows • fun S => Y S.1) R =
      (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        R.1 :=
  meanMatrix_tableConditionedLawOn_smul _ _ Y R

/-- The table is a supersolution of `size = 1 + M·size`, so it bounds the expected sizes of the
eight-vertex chain conditioned on its outlet. -/
theorem expectedSize_le_sizeTable :
    (chain.outcomeSkeleton.componentSkeleton {R | 0 < chain.outcomeTotal R}).expectedSize
        chain.outletConditionedLaw.rows ≤
      fun R => ((sizeTable R.1.1.1 R.1.1.2 : ℝ≥0) : ℝ≥0∞) := by
  refine NonnegKernel.potential_le_of_le _ fun R => ?_
  rw [Pi.add_apply, Pi.one_apply,
    meanMatrix_outletConditionedLaw_smul (fun S => ((sizeTable S.1.1 S.1.2 : ℝ≥0) : ℝ≥0∞)) R]
  have hA : ∀ v : Fin 8, routineOf v = true → chain.IsOutcome v (some 4) :=
    fun v hv => mem_outlets_routine_A hv
  have hB : ∀ v x : Fin 8, routineOf v = false → (x = 6 ∨ x = 7) → chain.IsOutcome v (some x) :=
    fun v x hv hx => mem_outlets_routine_B hv hx
  rcases mem_positive_pairs R.2 with h | h | h | h | h | h | h | h | h <;> rw [h]
  · rw [kernel_zero, sizeTable_pair _ _ (hA 0 rfl), sizeTable_pair _ _ (hA 1 rfl),
      sizeTable_pair _ _ (hA 4 rfl)]
    simp only [sizeTable, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_cast
    rw [← NNReal.coe_le_coe]
    norm_num
  · rw [kernel_one, sizeTable_pair _ _ (hA 1 rfl), sizeTable_pair _ _ (hB 5 6 rfl (Or.inl rfl)),
      sizeTable_pair _ _ (hA 4 rfl), sizeTable_pair _ _ (hB 5 7 rfl (Or.inr rfl)),
      sizeTable_pair _ _ (hA 2 rfl)]
    simp only [sizeTable, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_cast
    rw [← NNReal.coe_le_coe]
    norm_num
  · rw [kernel_two, sizeTable_pair _ _ (hA 2 rfl), sizeTable_pair _ _ (hA 0 rfl),
      sizeTable_pair _ _ (hA 3 rfl)]
    simp only [sizeTable, Matrix.cons_val, Matrix.cons_val_zero]
    norm_cast
    rw [← NNReal.coe_le_coe]
    norm_num
  · rw [kernel_three, sizeTable_pair _ _ (hA 3 rfl), sizeTable_pair _ _ (hA 0 rfl),
      sizeTable_pair _ _ (hA 4 rfl)]
    simp only [sizeTable, Matrix.cons_val, Matrix.cons_val_zero]
    norm_cast
    rw [← NNReal.coe_le_coe]
    norm_num
  · rw [meanMatrix_dualRows_smul_outlet _ _ (by rw [pair_fst]; rfl),
      sizeTable_pair _ _ (hA 4 rfl)]
    simp [sizeTable]
  · rw [kernel_five_six, sizeTable_pair _ _ (hB 5 6 rfl (Or.inl rfl)),
      sizeTable_pair _ _ (hB 6 6 rfl (Or.inl rfl))]
    simp only [sizeTable, Matrix.cons_val]
    norm_cast
  · rw [kernel_five_seven, sizeTable_pair _ _ (hB 5 7 rfl (Or.inr rfl)),
      sizeTable_pair _ _ (hB 7 7 rfl (Or.inr rfl))]
    simp only [sizeTable, Matrix.cons_val]
    norm_cast
  · rw [meanMatrix_dualRows_smul_outlet _ _ (by rw [pair_fst]; rfl),
      sizeTable_pair _ _ (hB 6 6 rfl (Or.inl rfl))]
    simp [sizeTable]
  · rw [meanMatrix_dualRows_smul_outlet _ _ (by rw [pair_fst]; rfl),
      sizeTable_pair _ _ (hB 7 7 rfl (Or.inr rfl))]
    simp [sizeTable]

theorem outcomeTotal_pos_zero : 0 < chain.outcomeTotal (chain.pair 0 (some 4)) := by
  rw [outcomeTotal_zero]; exact one_pos

/-- **The expected size of the eight-vertex chain conditioned on its outlet from `(a, x_A)` is
`244/41`.** -/
theorem expectedSize_outletConditionedLaw_zero :
    (chain.outcomeSkeleton.componentSkeleton {R | 0 < chain.outcomeTotal R}).expectedSize
        chain.outletConditionedLaw.rows ⟨chain.pair 0 (some 4), outcomeTotal_pos_zero⟩ =
      ((244 / 41 : ℝ≥0) : ℝ≥0∞) := by
  classical
  set Sz := (chain.outcomeSkeleton.componentSkeleton {R | 0 < chain.outcomeTotal R}).expectedSize
    chain.outletConditionedLaw.rows with hSz
  have hpot : ∀ R, Sz R = 1 + ((chain.outcomeSkeleton.componentSkeleton
      {R | 0 < chain.outcomeTotal R}).meanMatrix chain.outletConditionedLaw.rows • Sz) R :=
    fun R => congrFun (NonnegKernel.potential_eq _ 1) R
  obtain ⟨S, hS⟩ : ∃ S : chain.OutcomePair → ℝ≥0∞,
      S = fun P => if h : 0 < chain.outcomeTotal P then Sz ⟨P, h⟩ else 0 := ⟨_, rfl⟩
  have hSP : ∀ P (hP : 0 < chain.outcomeTotal P), S P = Sz ⟨P, hP⟩ := fun P hP => by
    rw [hS]; exact dif_pos hP
  have hSS : Sz = fun R => S R.1 := funext fun R => (hSP R.1 R.2).symm
  have heq : ∀ P (hP : 0 < chain.outcomeTotal P), S P = 1 + (chain.outcomeSkeleton.meanMatrix
      (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • S) P := by
    intro P hP
    have h := hpot ⟨P, hP⟩
    rw [hSS] at h
    rw [← meanMatrix_outletConditionedLaw_smul S ⟨P, hP⟩]
    exact h
  have hle : ∀ P (hP : 0 < chain.outcomeTotal P),
      S P ≤ ((sizeTable P.1.1 P.1.2 : ℝ≥0) : ℝ≥0∞) := fun P hP => by
    rw [hSP P hP]
    exact expectedSize_le_sizeTable ⟨P, hP⟩
  obtain ⟨h0, h1, h2, h3, h4, h56, h57, h66, h77, -, -⟩ := outcomeTotal_table
  have p0 : 0 < chain.outcomeTotal (chain.pair 0 (some 4)) := by rw [h0]; exact one_pos
  have p1 : 0 < chain.outcomeTotal (chain.pair 1 (some 4)) := by rw [h1]; exact one_pos
  have p2 : 0 < chain.outcomeTotal (chain.pair 2 (some 4)) := by rw [h2]; exact one_pos
  have p3 : 0 < chain.outcomeTotal (chain.pair 3 (some 4)) := by rw [h3]; exact one_pos
  have p4 : 0 < chain.outcomeTotal (chain.pair 4 (some 4)) := by rw [h4]; exact one_pos
  have p56 : 0 < chain.outcomeTotal (chain.pair 5 (some 6)) := by rw [h56]; norm_num
  have p57 : 0 < chain.outcomeTotal (chain.pair 5 (some 7)) := by rw [h57]; norm_num
  have p66 : 0 < chain.outcomeTotal (chain.pair 6 (some 6)) := by rw [h66]; exact one_pos
  have p77 : 0 < chain.outcomeTotal (chain.pair 7 (some 7)) := by rw [h77]; exact one_pos
  have e0 := heq _ p0
  have e1 := heq _ p1
  have e2 := heq _ p2
  have e3 := heq _ p3
  have e4 := heq _ p4
  have e56 := heq _ p56
  have e57 := heq _ p57
  have e66 := heq _ p66
  have e77 := heq _ p77
  rw [kernel_zero] at e0
  rw [kernel_one] at e1
  rw [kernel_two] at e2
  rw [kernel_three] at e3
  rw [meanMatrix_dualRows_smul_outlet _ _ (by rw [pair_fst]; rfl), add_zero] at e4
  rw [kernel_five_six] at e56
  rw [kernel_five_seven] at e57
  rw [meanMatrix_dualRows_smul_outlet _ _ (by rw [pair_fst]; rfl), add_zero] at e66
  rw [meanMatrix_dualRows_smul_outlet _ _ (by rw [pair_fst]; rfl), add_zero] at e77
  have f0 := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle _ p0)
  have f1 := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle _ p1)
  have f2 := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle _ p2)
  have f3 := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle _ p3)
  rw [← hSP _ outcomeTotal_pos_zero]
  clear hSP hSS hS hle heq hpot
  generalize S (chain.pair 0 (some 4)) = a0 at *
  generalize S (chain.pair 1 (some 4)) = a1 at *
  generalize S (chain.pair 2 (some 4)) = a2 at *
  generalize S (chain.pair 3 (some 4)) = a3 at *
  generalize S (chain.pair 4 (some 4)) = a4 at *
  generalize S (chain.pair 5 (some 6)) = b56 at *
  generalize S (chain.pair 5 (some 7)) = b57 at *
  generalize S (chain.pair 6 (some 6)) = b66 at *
  generalize S (chain.pair 7 (some 7)) = b77 at *
  subst e4 e66 e77
  subst e56 e57
  lift a0 to ℝ≥0 using f0
  lift a1 to ℝ≥0 using f1
  lift a2 to ℝ≥0 using f2
  lift a3 to ℝ≥0 using f3
  norm_cast at e0 e1 e2 e3 ⊢
  have r0 := congrArg NNReal.toReal e0
  have r1 := congrArg NNReal.toReal e1
  have r2 := congrArg NNReal.toReal e2
  have r3 := congrArg NNReal.toReal e3
  push_cast at r0 r1 r2 r3
  have hA : (a0 : ℝ) = 244 / 41 := by linarith
  exact NNReal.eq (by rw [hA]; norm_num)

/-- **The expected visits of the eight-vertex chain from `a` are `244/41`**: the total over the
finite derivations of the outcome table from `(a, x)` of their mass times their number of nodes,
summed over the outlets `x` of the routine of `a`. -/
theorem visits_zero :
    ∑' x : chain.outlets (chain.routine 0),
        ∑' τ : chain.outcomeSkeleton.Derivation (chain.pair 0 (some x.1)),
          chain.outcomeSkeleton.derivMass chain.outcomeTable τ * (τ.nodeCount : ℝ≥0∞) =
      ((244 / 41 : ℝ≥0) : ℝ≥0∞) := by
  have h := (outletConditionedLaw_expectedCharge_tsum (𝔠 := chain) (fun _ _ => 0)
    ⟨chain.pair 0 (some 4), outcomeTotal_pos_zero⟩).2.2
  rw [expectedSize_outletConditionedLaw_zero] at h
  change _ = (∑' τ : chain.outcomeSkeleton.Derivation (chain.pair 0 (some 4)),
    chain.outcomeSkeleton.derivMass chain.outcomeTable τ * (τ.nodeCount : ℝ≥0∞)) /
      chain.outcomeProb (chain.pair 0 (some 4)) at h
  rw [outcomeProb_pair_some (mem_outlets_routine_A (v := 0) rfl), outcomeTotal_zero, div_one] at h
  exact (tsum_outlets_true fun y => ∑' τ : chain.outcomeSkeleton.Derivation (chain.pair 0 (some y)),
    chain.outcomeSkeleton.derivMass chain.outcomeTable τ * (τ.nodeCount : ℝ≥0∞)).trans h.symm

/-! ### The witness -/

/-- **A returning chain that no share profile at every outlet prices.** The eight-vertex chain
returns from `a` with probability one (no return has probability zero, the return probabilities sum
to one) and makes `244/41` expected visits; on the vertex skeleton at every outlet its own law has
infinite expected size from `a`; and at every charge with a per-rule floor, no share profile on that
skeleton has the chain's own law as its chart, and the chain read from the priced law of any share
profile has rows other than the chain's. -/
theorem returns_not_priced :
    chain.outcomeProb (chain.pair 0 none) = 0 ∧
    ∑' x : chain.outlets (chain.routine 0), chain.outcomeTotal (chain.pair 0 (some x.1)) = 1 ∧
    ∑' x : chain.outlets (chain.routine 0),
        ∑' τ : chain.outcomeSkeleton.Derivation (chain.pair 0 (some x.1)),
          chain.outcomeSkeleton.derivMass chain.outcomeTable τ * (τ.nodeCount : ℝ≥0∞) =
      ((244 / 41 : ℝ≥0) : ℝ≥0∞) ∧
    (chain.everyOutletSkeleton finiteReturns).expectedSize lawEvery.rows 0 = ⊤ ∧
    ∀ (γ : ∀ v, (chain.everyOutletSkeleton finiteReturns).Production v → ℝ≥0)
      (hfl : (chain.everyOutletSkeleton finiteReturns).HasPerRuleChargeFloor γ)
      (sp : ∀ v, (chain.everyOutletSkeleton finiteReturns).Production v → ℝ≥0∞)
      (hsp : (chain.everyOutletSkeleton finiteReturns).IsShareProfile sp),
      (chain.everyOutletSkeleton finiteReturns).chart γ sp ≠ lawEvery.rows ∧
      (chain.ofVertexLaw (everyOutletLawToVertex chain finiteReturns
        (isSolvedCharge_chargedLfp_of_hasChargeFloor productive_everyOutlet hsp
          hfl.hasChargeFloor_of_finite).pricedLaw)).transition ≠ chain.transition :=
  ⟨outcomeProb_zero_none,
    (tsum_outlets_true fun y => chain.outcomeTotal (chain.pair 0 (some y))).trans
      outcomeTotal_zero,
    visits_zero, expectedSize_lawEvery_zero,
    fun _ hfl _ hsp => ⟨chart_ne_lawEvery hfl hsp, ofVertexLaw_pricedLaw_transition_ne hfl hsp⟩⟩

end EveryOutletWitness

end RecursiveMarkovChain

end PricedGrammars
