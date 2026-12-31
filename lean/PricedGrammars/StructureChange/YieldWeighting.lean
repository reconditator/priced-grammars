/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.WeightedAutomaton
public import PricedGrammars.StructureChange.FiniteMachineWeightingDoorCriterion
public import PricedGrammars.StructureChange.PairLabelSynchronizer
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.FiniteMachineWeightingImage

/-!
# A grammar times a weighted automaton on its words

Let a grammar `G` carry production bodies, so that every derivation `τ` has an ordered yield, and
let `𝒲` be a weighted automaton on the tokens. The product `P(τ)·𝒲(yield τ)` is a finite-machine
weighting of `G`: its states are the pairs `(k, q)` of states of `𝒲`, the copy `⟨R, (k, q)⟩` reading
"the yield of this subtree takes the automaton from `k` to `q`". The module builds that weighting,
shows that its run weight is the automaton's weight of the yield, and reads off when the product has
a door share vector: exactly when some word of the language has nonzero weight and the size-weighted
total `Σ_τ |τ|·P(τ)·𝒲(yield τ)` is finite.

## Main definitions

* `YieldWeighting.pairWeight` — the weight of an assignment of a pair of states to every reference
  of a body, along the positions of the body.
* `YieldWeighting.itemsMatrix` — the matrix product along the positions of a body, given a matrix
  at every reference.
* `YieldWeighting.ofTokenChecker` — a deterministic automaton on the tokens as a weighted automaton
  of weights `0` and `1`.
* `Skeleton.BodyAssignment.yieldWeighting` — the weighting of the grammar by the automaton.

## Main results

* `Skeleton.BodyAssignment.runWeight_yieldWeighting` — the run weight of `τ` is the weight of its
  yield; `Skeleton.BodyAssignment.total_yieldWeighting` — for `P ≥ 0` the total is
  `Σ_τ P(τ)·𝒲(yield τ)`.
* `Skeleton.BodyAssignment.hasDoorShareVector_yieldWeighting_tfae` — at the pricing output of an
  admissible grammar and a share vector, equivalent are: some word of the language of `s` has
  nonzero weight and the size-weighted total is finite; the weighting has a door share vector; some
  measure with masses proportional to `P(τ)·𝒲(yield τ)` is the image, under some map, of a proper
  subcritical law on some grammar with finitely many rules.
* `Skeleton.BodyAssignment.hasDoorShareVector_yieldWeighting_of_le` — weights bounded on the
  language and one of them nonzero give a door share vector;
  `Skeleton.BodyAssignment.hasDoorShareVector_yieldWeighting_of_acyclic` — so does an automaton
  without cycles, whatever its weights and its alphabet, when some word of the language has nonzero
  weight, and `Skeleton.BodyAssignment.exists_wordWeight_yield_le_of_acyclic` bounds its weights on
  the yields.
* `Skeleton.BodyAssignment.isLiveRefused_yieldWeighting_iff` — the product is refused exactly when
  every word of the language has weight `0`.
* `Skeleton.BodyAssignment.measure_yield_eq` — `P` proper and subcritical: a measure giving `τ` the
  mass `P(τ)·𝒲(yield τ)/Z` gives the derivations of a word `u` their mass under `P` times
  `𝒲(u)/Z`.
* `Skeleton.BodyAssignment.isSubcriticalImage_withDensity_wordWeight_iff` — the score reading: the
  measure of density `𝒲(yield τ)/Z`, `Z` the total, against the derivation law of the pricing is the
  image of a subcritical law exactly under the same condition.
* `YieldWeighting.wordWeight_ofTokenChecker`, `YieldWeighting.pairWeight_ofTokenChecker` — at a
  deterministic automaton the weight of a word is the indicator of acceptance, and the weight of a
  pair assignment the indicator that the pairs chain along the body.

## Modeling decisions

* **The states are pairs.** The state of a copy is the pair of the automaton's states before and
  after its yield. The start weight of `(k, q)` is the start weight of `k` times the final weight of
  `q`. Along a body, a token multiplies by the automaton's arc weights and sums over the state
  between, and a reference labelled `(k, q)` moves the reading from `k` to `q` at weight one.
* **A weight table, not a score.** The automaton enters as the weights of a finite-machine
  weighting. Its reading as a score of a finished derivation is a statement about a density against
  the derivation law, and it covers the scores a weighted automaton on the words computes.
* `P` is the pricing output at any admissible charge and any share vector in the statements that
  read a grammar's pricing, and any production function with the stated properties elsewhere.
* `Nonempty K` (the automaton has a state) is assumed wherever the weighting's run weight is read.

## Scope

* The automaton has finitely many states and no arcs reading the empty word; a token model with
  unboundedly many states is not covered.
* The size-weighted condition is not decided here.
* A finite positive total does not suffice, and bounded weights are not necessary:
  `LetterWeightWitness.letterAutomaton_at_wall`,
  `LetterWeightWitness.exists_letterAutomaton_unbounded`.

## Tags

weighted automaton, ordered yield, finite-machine weighting, door share vector, Bar-Hillel product
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

open Skeleton ReplicatingDuplication ReplicatingAnnotation

variable {T : Type*} {K : Type} [Fintype K] [DecidableEq K]

/-! ### Pairs of states along a body -/

namespace YieldWeighting

section Body

variable (W : WeightedAutomaton T K) {V : Type} [Fintype V] {G : Skeleton V} {R : V}
  {p : G.Production R}

/-- **The weight of a pair assignment along a body**: with a pair of states `c x` at every
reference `x`, the total weight of the automaton's paths from `k` to `q` along the positions, where
a token moves by an arc and the reference `x` moves from `(c x).1` to `(c x).2` at weight one. -/
def pairWeight (c : (Σ S : V, Fin (G.mult R p S)) → K × K) :
    List (G.BodyItem T p) → K → K → ℝ
  | [], k, q => if k = q then 1 else 0
  | .token a :: L, k, q => ∑ j, W.Step a k j * pairWeight c L j q
  | .ref x :: L, k, q => if (c x).1 = k then pairWeight c L (c x).2 q else 0

theorem pairWeight_nonneg (c : (Σ S : V, Fin (G.mult R p S)) → K × K)
    (L : List (G.BodyItem T p)) (k q : K) : 0 ≤ pairWeight W c L k q := by
  induction L generalizing k with
  | nil => rw [pairWeight]; split_ifs <;> norm_num
  | cons it L ih =>
    cases it with
    | token a => exact Finset.sum_nonneg fun j _ => mul_nonneg (W.Step_nonneg _ _ _) (ih j)
    | ref x => rw [pairWeight]; split_ifs; exacts [ih _, le_rfl]

/-- **The matrix product along the positions of a body**: the letter's matrix at a token, the given
matrix `B x` at the reference `x`. -/
def itemsMatrix (B : (Σ S : V, Fin (G.mult R p S)) → Matrix K K ℝ) :
    List (G.BodyItem T p) → Matrix K K ℝ
  | [] => 1
  | .token a :: L => W.Step a * itemsMatrix B L
  | .ref x :: L => B x * itemsMatrix B L

theorem itemsMatrix_congr {B B' : (Σ S : V, Fin (G.mult R p S)) → Matrix K K ℝ} :
    ∀ {L : List (G.BodyItem T p)}, (∀ x ∈ L.filterMap BodyItem.ref?, B x = B' x) →
      itemsMatrix W B L = itemsMatrix W B' L
  | [], _ => rfl
  | .token a :: L, h => by
    rw [itemsMatrix, itemsMatrix, itemsMatrix_congr fun x hx => h x (by
      simpa [BodyItem.ref?] using hx)]
  | .ref y :: L, h => by
    rw [itemsMatrix, itemsMatrix, h y (by simp [BodyItem.ref?]),
      itemsMatrix_congr fun x hx => h x (by simp [BodyItem.ref?, hx])]

theorem itemsMatrix_word (g : ∀ S, Fin (G.mult R p S) → List T) (L : List (G.BodyItem T p)) :
    itemsMatrix W (fun x => W.wordMatrix (g x.1 x.2)) L =
      W.wordMatrix (L.flatMap (BodyItem.fill g)) := by
  induction L with
  | nil => rfl
  | cons it L ih =>
    rw [List.flatMap_cons, WeightedAutomaton.wordMatrix_append, ← ih]
    cases it with
    | token a => simp [itemsMatrix, BodyItem.fill, WeightedAutomaton.wordMatrix]
    | ref x => rfl

/-- **Pair assignments sum to the matrix product along a body.** For positions `L` with no repeated
reference and matrices `B x` whose entries sum to one at every reference not in `L`, the sum over
all pair assignments `c` of the weight of `c` times `∏_x B x (c x)` is the matrix product along
`L`. -/
theorem sum_pairWeight_mul_prod [DecidableEq V] :
    ∀ (L : List (G.BodyItem T p)), (L.filterMap BodyItem.ref?).Nodup →
      ∀ (B : (Σ S : V, Fin (G.mult R p S)) → Matrix K K ℝ),
        (∀ x ∉ L.filterMap BodyItem.ref?, ∑ v : K × K, B x v.1 v.2 = 1) → ∀ k q : K,
        ∑ c : (Σ S : V, Fin (G.mult R p S)) → K × K,
          pairWeight W c L k q * ∏ x, B x (c x).1 (c x).2 = itemsMatrix W B L k q := by
  intro L
  induction L with
  | nil =>
    intro _ B hB k q
    simp only [pairWeight, itemsMatrix, Matrix.one_apply]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun x (v : K × K) => B x v.1 v.2),
      Finset.prod_eq_one fun x _ => hB x (by simp), mul_one]
  | cons it L ih =>
    intro hnd B hB k q
    cases it with
    | token a =>
      have hnd' : (L.filterMap BodyItem.ref?).Nodup := hnd
      have hB' : ∀ x ∉ L.filterMap BodyItem.ref?, ∑ v : K × K, B x v.1 v.2 = 1 := fun x hx =>
        hB x (by simpa [BodyItem.ref?] using hx)
      simp only [pairWeight, itemsMatrix, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ih hnd' B hB' j q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    | ref y =>
      simp only [List.filterMap_cons, BodyItem.ref?, List.nodup_cons] at hnd
      obtain ⟨hy, hnd'⟩ := hnd
      -- the matrix concentrated at one pair, at the reference `y`
      let B' : K → (Σ S : V, Fin (G.mult R p S)) → Matrix K K ℝ := fun j =>
        Function.update B y (Matrix.of fun a b => if (a, b) = (k, j) then 1 else 0)
      have hB' : ∀ j, ∀ x ∉ L.filterMap BodyItem.ref?, ∑ v : K × K, B' j x v.1 v.2 = 1 := by
        intro j x hx
        by_cases hxy : x = y
        · subst hxy
          have h1 : B' j x = Matrix.of fun a b => if (a, b) = (k, j) then 1 else 0 :=
            Function.update_self _ _ _
          rw [h1]
          exact (Finset.sum_ite_eq' Finset.univ (k, j) fun _ => (1 : ℝ)).trans
            (if_pos (Finset.mem_univ _))
        · have h1 : B' j x = B x := Function.update_of_ne hxy _ _
          rw [h1]
          exact hB x (by simp [BodyItem.ref?, hxy, hx])
      have hit : ∀ j, itemsMatrix W (B' j) L = itemsMatrix W B L := fun j =>
        itemsMatrix_congr W fun x hx => Function.update_of_ne (by rintro rfl; exact hy hx) _ _
      have key : ∀ j, itemsMatrix W B L j q =
          ∑ c : (Σ S : V, Fin (G.mult R p S)) → K × K,
            pairWeight W c L j q * ∏ x, B' j x (c x).1 (c x).2 := fun j => by
        rw [ih hnd' _ (hB' j) j q, hit j]
      have hrhs : itemsMatrix W B (BodyItem.ref y :: L) k q =
          ∑ c : (Σ S : V, Fin (G.mult R p S)) → K × K,
            ∑ j, B y k j * (pairWeight W c L j q * ∏ x, B' j x (c x).1 (c x).2) := by
        rw [itemsMatrix, Matrix.mul_apply, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [key j, Finset.mul_sum]
      rw [hrhs]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hprod : ∀ j, ∏ x, B' j x (c x).1 (c x).2 =
          (if c y = (k, j) then 1 else 0) *
            ∏ x ∈ Finset.univ.erase y, B x (c x).1 (c x).2 := by
        intro j
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y)]
        congr 1
        · have h1 : B' j y = Matrix.of fun a b => if (a, b) = (k, j) then 1 else 0 :=
            Function.update_self _ _ _
          rw [h1]; rfl
        · refine Finset.prod_congr rfl fun x hx => ?_
          have h1 : B' j x = B x := Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
          rw [h1]
      rw [Finset.sum_congr rfl fun j _ => by rw [hprod j]]
      rw [← Finset.mul_prod_erase _ (fun x => B x (c x).1 (c x).2) (Finset.mem_univ y),
        pairWeight]
      by_cases hk : (c y).1 = k
      · rw [if_pos hk, Finset.sum_eq_single (c y).2]
        · rw [if_pos (show c y = (k, (c y).2) from Prod.ext hk rfl), hk]; ring
        · intro j _ hj
          rw [if_neg fun h => hj (by rw [h])]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hk, zero_mul]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        rw [if_neg fun h => hk (by rw [h])]; ring

end Body

/-! ### A deterministic automaton as weights `0` and `1` -/

section Checker

/-- **A token checker as a weighted automaton** of weights `0` and `1`. -/
def ofTokenChecker (𝒟 : TokenChecker T K) : WeightedAutomaton T K where
  start k := if k = 𝒟.start then 1 else 0
  final k := if k ∈ 𝒟.accepting then 1 else 0
  Step a k q := if 𝒟.step k a = q then 1 else 0
  start_nonneg k := by split_ifs <;> norm_num
  final_nonneg k := by split_ifs <;> norm_num
  Step_nonneg a k q := by split_ifs <;> norm_num

/-- The weight of a word under a token checker's `0`/`1` weights is `1` when the checker accepts the
word and `0` otherwise. -/
theorem wordWeight_ofTokenChecker (𝒟 : TokenChecker T K) (u : List T) :
    (ofTokenChecker 𝒟).wordWeight u = if 𝒟.Accepts u then 1 else 0 := by
  have hm : ∀ (u : List T) k q,
      (ofTokenChecker 𝒟).wordMatrix u k q = if 𝒟.effect u k = q then 1 else 0 := by
    intro u
    induction u with
    | nil => intro k q; rw [WeightedAutomaton.wordMatrix_nil, Matrix.one_apply]; rfl
    | cons a u ih =>
      intro k q
      rw [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply,
        Finset.sum_eq_single (𝒟.step k a)]
      · rw [ih, show (ofTokenChecker 𝒟).Step a k (𝒟.step k a) = 1 from if_pos rfl, one_mul]
        rfl
      · intro j _ hj
        rw [show (ofTokenChecker 𝒟).Step a k j = 0 from if_neg hj.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [WeightedAutomaton.wordWeight, Finset.sum_eq_single 𝒟.start,
    Finset.sum_eq_single (𝒟.effect u 𝒟.start)]
  · rw [hm, if_pos rfl, show (ofTokenChecker 𝒟).start 𝒟.start = 1 from if_pos rfl, one_mul,
      mul_one]
    rfl
  · intro q _ hq; rw [hm, if_neg hq.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    rw [show (ofTokenChecker 𝒟).start k = 0 from if_neg hk]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

variable {V : Type} [Fintype V] {G : Skeleton V} {R : V} {p : G.Production R}

open Classical in
/-- Under a token checker's `0`/`1` weights the weight of a pair assignment is `1` when the pairs
chain along the positions and `0` otherwise. -/
theorem pairWeight_ofTokenChecker (𝒟 : TokenChecker T K)
    (c : (Σ S : V, Fin (G.mult R p S)) → K × K) (L : List (G.BodyItem T p)) (k q : K) :
    pairWeight (ofTokenChecker 𝒟) c L k q = if 𝒟.ChainsAlong c L k q then 1 else 0 := by
  induction L generalizing k with
  | nil => exact if_congr Iff.rfl rfl rfl
  | cons it L ih =>
    cases it with
    | token a =>
      simp only [pairWeight, TokenChecker.ChainsAlong]
      simp_rw [ih]
      rw [Finset.sum_eq_single (𝒟.step k a)]
      · have hs : (ofTokenChecker 𝒟).Step a k (𝒟.step k a) = 1 := if_pos rfl
        rw [hs, one_mul]
        exact if_congr Iff.rfl rfl rfl
      · intro j _ hj
        have hs : (ofTokenChecker 𝒟).Step a k j = 0 := if_neg hj.symm
        rw [hs, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    | ref x =>
      by_cases hk : (c x).1 = k <;> simp [pairWeight, TokenChecker.ChainsAlong, ih, hk]

end Checker

end YieldWeighting

/-! ### The weighting of a grammar by an automaton on its words -/

namespace Skeleton.BodyAssignment

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (β : G.BodyAssignment T)
  (W : WeightedAutomaton T K)

/-- **The weighting of a grammar by a weighted automaton on its words**: the finite-machine
weighting whose states are the pairs of states of the automaton. The copy `⟨R, (k, q)⟩` reads "the
yield of this subtree takes the automaton from `k` to `q`"; the start weight of the pair is the
start weight of `k` times the final weight of `q`, and the weight at a production sums the
automaton's own paths over the tokens of the body, the references jumping along their pairs. -/
def yieldWeighting : G.FiniteMachineWeighting (K × K) where
  start kq := W.start kq.1 * W.final kq.2
  start_nonneg _ := mul_nonneg (W.start_nonneg _) (W.final_nonneg _)
  weight _ kq p c := YieldWeighting.pairWeight W c (β.body p).items kq.1 kq.2
  weight_nonneg _ _ _ _ := YieldWeighting.pairWeight_nonneg W _ _ _ _

/-- **The fibre mass of a derivation at the pair `(k, q)` is the entry of its yield's matrix at
`(k, q)`.** -/
theorem fiberMass_table_yieldWeighting [Nonempty K] {R : V} (τ : G.Derivation R) (kq : K × K) :
    fiberMass (β.yieldWeighting W).table τ kq = W.wordMatrix (β.yield τ) kq.1 kq.2 := by
  induction τ generalizing kq with
  | @node R p ch ih =>
    rw [fiberMass.eq_1]
    simp only [ih]
    have h := YieldWeighting.sum_pairWeight_mul_prod W (β.body p).items (β.body p).nodup_refs
      (fun x => W.wordMatrix (β.yield (ch x.1 x.2)))
      (fun x hx => absurd ((β.body p).mem_refs x) hx) kq.1 kq.2
    rw [YieldWeighting.itemsMatrix_word W fun S i => β.yield (ch S i)] at h
    exact h

/-- **The run weight of a derivation is the automaton's weight of its yield.** -/
theorem runWeight_yieldWeighting [Nonempty K] {R : V} (τ : G.Derivation R) :
    (β.yieldWeighting W).runWeight τ = W.wordWeight (β.yield τ) := by
  rw [FiniteMachineWeighting.runWeight]
  simp_rw [β.fiberMass_table_yieldWeighting W τ]
  rw [Fintype.sum_prod_type]
  rfl

/-- For nonnegative rows `P` the total of the weighting is `Σ_τ P(τ)·𝒲(yield τ)` over the
derivations `τ` from `s`, `𝒲(u)` the automaton's weight of a word `u`. -/
theorem total_yieldWeighting [Nonempty K] {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (s : V) :
    (β.yieldWeighting W).total P s =
      ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob P * W.wordWeight (β.yield τ)) := by
  rw [FiniteMachineWeighting.total_eq_tsum _ hP]
  simp_rw [β.runWeight_yieldWeighting W]

/-- At strictly positive rows the total is nonzero exactly when some word of the language of `s` has
nonzero weight. -/
theorem total_yieldWeighting_ne_zero_iff [Nonempty K] {P : G.ProdFun} (hP : G.IsPositiveLaw P)
    (s : V) : (β.yieldWeighting W).total P s ≠ 0 ↔
      ∃ u, β.InLanguage s u ∧ W.wordWeight u ≠ 0 := by
  rw [β.total_yieldWeighting W fun R p => (hP R p).le, Ne, ENNReal.tsum_eq_zero, not_forall]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨_, ⟨τ, rfl⟩, fun h => hτ (by rw [h, mul_zero, ENNReal.ofReal_zero])⟩
  · rintro ⟨u, ⟨τ, rfl⟩, hu⟩
    exact ⟨τ, (ENNReal.ofReal_pos.2 (mul_pos (RootConditioning.prob_pos hP τ)
      ((W.wordWeight_nonneg _).lt_of_ne' hu))).ne'⟩

/-- **When a grammar times a weighted automaton has a door share vector.** At the pricing output `P`
of an admissible grammar and a share vector, equivalent are: some word `u` of the language of `s`
has nonzero weight `𝒲(u)` and `Σ_τ |τ|·P(τ)·𝒲(yield τ)` is finite; the weighting has a door share
vector; some measure with masses proportional to `P(τ)·𝒲(yield τ)` is the image, under some map, of
the derivation law of a proper subcritical law on some grammar with finitely many rules. -/
theorem hasDoorShareVector_yieldWeighting_tfae [Nonempty K] {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) :
    [(∃ u, β.InLanguage s u ∧ W.wordWeight u ≠ 0) ∧
        ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
          ENNReal.ofReal (τ.prob (G.chart γ m) * W.wordWeight (β.yield τ)) ≠ ⊤,
      (β.yieldWeighting W).HasDoorShareVector (G.chart γ m) s,
      ∃ (ν : Measure (G.Derivation s)) (c : ℝ≥0∞), IsSubcriticalImage ν ∧
        ∀ τ, ν {τ} = c * ENNReal.ofReal
          (τ.prob (G.chart γ m) * W.wordWeight (β.yield τ))].TFAE := by
  obtain ⟨hP, hpos, -⟩ := ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have h := (β.yieldWeighting W).hasDoorShareVector_tfae hP.1 s
  rw [β.total_yieldWeighting_ne_zero_iff W hpos] at h
  simpa only [β.runWeight_yieldWeighting W] using h

/-- **Weights bounded on the language are enough**, when one of them is nonzero: at the pricing
output of an admissible grammar and a share vector, the weighting then has a door share vector. -/
theorem hasDoorShareVector_yieldWeighting_of_le [Nonempty K] {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {C : ℝ}
    (hC : ∀ u, β.InLanguage s u → W.wordWeight u ≤ C)
    (hne : ∃ u, β.InLanguage s u ∧ W.wordWeight u ≠ 0) :
    (β.yieldWeighting W).HasDoorShareVector (G.chart γ m) s := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  refine (β.yieldWeighting W).hasDoorShareVector_of_runWeight_le hP hsub (C := C) (fun τ => ?_)
    ((β.total_yieldWeighting_ne_zero_iff W hpos s).2 hne)
  rw [β.runWeight_yieldWeighting W]
  exact hC _ ⟨τ, rfl⟩

omit [DecidableEq V] in
/-- The yields of a grammar are written over finitely many tokens, those of its bodies. -/
theorem exists_finite_forall_mem_yield :
    ∃ A : Set T, A.Finite ∧ ∀ {R : V} (τ : G.Derivation R), ∀ a ∈ β.yield τ, a ∈ A := by
  refine ⟨⋃ R, ⋃ p : G.Production R, {a | BodyItem.token a ∈ (β.body p).items},
    Set.finite_iUnion fun R => Set.finite_iUnion fun p => ?_, fun {R} τ => ?_⟩
  · exact (List.finite_toSet (β.body p).items).preimage fun a _ b _ h => BodyItem.token.inj h
  · induction τ with
    | @node R p ch ih =>
      intro a ha
      rw [yield, Body.fill, List.mem_flatMap] at ha
      obtain ⟨it, hit, ha⟩ := ha
      cases it with
      | token b =>
        rw [BodyItem.fill, List.mem_singleton] at ha
        subst ha
        exact Set.mem_iUnion₂.2 ⟨R, p, hit⟩
      | ref x => exact ih x.1 x.2 a ha

omit [DecidableEq V] in
/-- **An automaton without cycles is bounded on the yields whatever its weights**: a rank of the
states rises strictly along every arc of nonzero weight. -/
theorem exists_wordWeight_yield_le_of_acyclic (r : K → ℕ)
    (hr : ∀ a k q, W.Step a k q ≠ 0 → r k < r q) :
    ∃ C : ℝ, ∀ {R : V} (τ : G.Derivation R), W.wordWeight (β.yield τ) ≤ C := by
  obtain ⟨A, hA, hyield⟩ := β.exists_finite_forall_mem_yield
  obtain ⟨C, hC⟩ := W.exists_wordWeight_le_of_acyclic_of_finite hA r fun a _ => hr a
  exact ⟨C, fun τ => hC _ (hyield τ)⟩

/-- **An automaton without cycles has a door share vector whatever its weights**, at the pricing
output of an admissible grammar and a share vector, when some word of the language has nonzero
weight: a rank of the states rises strictly along every arc of nonzero weight. -/
theorem hasDoorShareVector_yieldWeighting_of_acyclic [Nonempty K] {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (r : K → ℕ)
    (hr : ∀ a k q, W.Step a k q ≠ 0 → r k < r q)
    (hne : ∃ u, β.InLanguage s u ∧ W.wordWeight u ≠ 0) :
    (β.yieldWeighting W).HasDoorShareVector (G.chart γ m) s := by
  obtain ⟨C, hC⟩ := β.exists_wordWeight_yield_le_of_acyclic W r hr
  refine β.hasDoorShareVector_yieldWeighting_of_le W hadm hm (C := C) ?_ hne
  rintro _ ⟨τ, rfl⟩
  exact hC τ

/-- **The refusal**: at the pricing output of an admissible grammar and a share vector, the live
part of the product table is refused exactly when every word of the language of `s` has weight
`0`. -/
theorem isLiveRefused_yieldWeighting_iff [Nonempty K] {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) :
    LabeledCopy.IsLiveRefused G (fun _ => K × K) s
        ((β.yieldWeighting W).rootedProductTable (G.chart γ m) s) ↔
      ∀ u, β.InLanguage s u → W.wordWeight u = 0 := by
  obtain ⟨hP, hpos, -⟩ := ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  rw [← ((β.yieldWeighting W).refusal_theory hP.1 s).1, ← not_iff_not, ← Ne,
    β.total_yieldWeighting_ne_zero_iff W hpos]
  push Not
  rfl

/-- **The score reading.** Read the weight `𝒲(yield τ)` of the yield as a score of the finished
derivation `τ`. At the pricing output `P` of an admissible grammar and a share vector, the measure
of density `𝒲(yield τ)/Z`, `Z = Σ_τ P(τ)·𝒲(yield τ)`, against the derivation law of the pricing is
the image of a subcritical law exactly when some word of the language of `s` has nonzero weight and
the size-weighted total `Σ_τ |τ|·P(τ)·𝒲(yield τ)` is finite. -/
theorem isSubcriticalImage_withDensity_wordWeight_iff [Nonempty K] {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hP : G.IsProperLaw (G.chart γ m)) :
    IsSubcriticalImage ((G.derivationMeasure (G.chart γ m) hP s).withDensity fun τ =>
        ENNReal.ofReal (W.wordWeight (β.yield τ)) / ∑' σ : G.Derivation s,
          ENNReal.ofReal (σ.prob (G.chart γ m) * W.wordWeight (β.yield σ))) ↔
      (∃ u, β.InLanguage s u ∧ W.wordWeight u ≠ 0) ∧
        ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
          ENNReal.ofReal (τ.prob (G.chart γ m) * W.wordWeight (β.yield τ)) ≠ ⊤ := by
  obtain ⟨-, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have h := (β.yieldWeighting W).isSubcriticalImage_withDensity_iff hP hsub s
  rw [β.total_yieldWeighting_ne_zero_iff W hpos, β.total_yieldWeighting W hP.1] at h
  simpa only [β.runWeight_yieldWeighting W] using h

/-- **The masses of the words.** Let `P` be proper and subcritical and `ν` give every derivation `τ`
the mass `P(τ)·𝒲(yield τ)/Z`, for some `Z`, `𝒲(u)` the automaton's weight of a word `u`. Then `ν`
gives the derivations of a word `u` their mass under the derivation law of `P` times `𝒲(u)/Z`. -/
theorem measure_yield_eq {s : V} {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) {Z : ℝ≥0∞} {ν : Measure (G.Derivation s)}
    (hν : ∀ τ, ν {τ} = ENNReal.ofReal (τ.prob P * W.wordWeight (β.yield τ)) / Z) (u : List T) :
    ν {τ | β.yield τ = u} =
      G.derivationMeasure P hP s {τ | β.yield τ = u} * (ENNReal.ofReal (W.wordWeight u) / Z) := by
  have hms : MeasurableSet {τ : G.Derivation s | β.yield τ = u} := .of_discrete
  rw [← Measure.tsum_indicator_apply_singleton ν _ hms,
    ← Measure.tsum_indicator_apply_singleton (G.derivationMeasure P hP s) _ hms,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  by_cases hτ : β.yield τ = u
  · rw [Set.indicator_of_mem (show τ ∈ {τ | β.yield τ = u} from hτ),
      Set.indicator_of_mem (show τ ∈ {τ | β.yield τ = u} from hτ), hν τ, hτ,
      RootConditioning.derivationMeasure_singleton G hP hsub,
      ENNReal.ofReal_mul (Derivation.prob_nonneg hP.1 τ), mul_div_assoc]
  · rw [Set.indicator_of_notMem (show τ ∉ {τ | β.yield τ = u} from hτ),
      Set.indicator_of_notMem (show τ ∉ {τ | β.yield τ = u} from hτ), zero_mul]

end Skeleton.BodyAssignment

end PricedGrammars
