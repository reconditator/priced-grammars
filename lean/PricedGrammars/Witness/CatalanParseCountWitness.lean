/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.YieldImages
public import PricedGrammars.Witness.SpanFormWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import PricedGrammars.Classical.Combinatorics.BinaryTreeCount
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.ShareIdentifiability

/-!
# Finitely many parses per sentence, infinitely many on average

On `S → ⟨S⟩⟨S⟩ | a` (`SpanFormWitness.grammar` with its bodies `SpanFormWitness.body`) the
derivations are the binary trees: the sentence of `k + 1` tokens `a` has the Catalan number `C_k`
of parses and every other sentence has none, so every sentence has finitely many parses. At the
unit charge and a gated closed share vector whose pricing output is `p` at `S → ⟨S⟩⟨S⟩` and `q` at
`S → a`, the expected number of parses of the sentence of a drawn derivation is
`Σ_k C_k²·p^k·q^{k+1}`. At the shares `(5/4, 3/4)` the pricing output is the subcritical law
`(1/4, 3/4)` and this mean is infinite; at the shares `(29/100, 171/100)` the pricing output is
`(1/20, 19/20)` and the mean is finite. Finitely many parses for every sentence does not bound the
mean number of parses of a drawn sentence.

## Main definitions

* `CatalanParseCountWitness.ofTree`, `CatalanParseCountWitness.treeEquiv` — the derivations from
  `S` are the binary trees: an internal node applies `S → ⟨S⟩⟨S⟩`, a leaf applies `S → a`.

## Main results

* `CatalanParseCountWitness.yield_ofTree` — a tree with `k` internal nodes yields `k + 1` tokens
  `a`.
* `CatalanParseCountWitness.parseCount_replicate`, `CatalanParseCountWitness.parseCount_eq_zero`,
  `CatalanParseCountWitness.parseCount_ne_top` — the sentence of `k + 1` tokens `a` has `C_k`
  parses, every other sentence none; every sentence has finitely many.
* `CatalanParseCountWitness.isAdmissibleGrammar` — the grammar is admissible at the unit charge.
* `CatalanParseCountWitness.chart_unitCharge` — at the unit charge, nonnegative shares adding up to
  `2` with a positive solution `y` of the fixed-point equation form a gated closed share vector,
  and the pricing output is in closed form in `y`.
* `CatalanParseCountWitness.tsum_shareLaw_mul_parseCount` — at every gated closed share vector,
  the mean number of parses of a drawn sentence is `Σ_k C_k²·p^k·q^{k+1}`.
* `CatalanParseCountWitness.catalan_parseCount_theory` — at the shares `(5/4, 3/4)`: admissible,
  a share vector, the pricing output `(1/4, 3/4)`, subcritical, finitely many parses per sentence
  (`C_k` for `k + 1` tokens), and an infinite mean number of parses.
* `CatalanParseCountWitness.catalan_parseCount_finite_mean` — at the shares `(29/100, 171/100)`:
  a share vector with pricing output `(1/20, 19/20)` and a finite mean number of parses.
* `CatalanParseCountWitness.tsum_catalan_sq_ne_top_iff` — for `p ≥ 0` and `q > 0` the series
  `Σ_k C_k²·p^k·q^{k+1}` is finite exactly when `p·q ≤ 1/16`.
* `CatalanParseCountWitness.chart_eq_of_pos` — the pricing output at the unit charge in closed form
  in the shares.
* `CatalanParseCountWitness.mean_parseCount_ne_top_iff_output`,
  `CatalanParseCountWitness.mean_parseCount_ne_top_iff` — at the unit charge and nonnegative shares
  adding up to `2`, positive at `S → a`, the mean number of parses is finite exactly when the output
  at `S → ⟨S⟩⟨S⟩` is at most `(2 − √3)/4`, that is, when its share is at most `(5 − 2√3)/4`.

## Modeling decisions

* The grammar and its bodies are `SpanFormWitness.grammar` and `SpanFormWitness.body`: production
  `0` is `S → ⟨S⟩⟨S⟩`, reading its two references in order, and production `1` is `S → a`.
* The law of a drawn derivation is the priced law `Skeleton.shareLaw` of the full arm (`false`) at
  the unit charge and the stated shares: its rows are the pricing output `Skeleton.chart`, read at
  the solved charge given by `Skeleton.chargedLfp`. The share vectors are written as
  literals.
* The expected number of parses of a drawn sentence is `Σ_τ P{τ}·N(yield τ)` over the derivations
  from `S`, in `ℝ≥0∞`, where `N` is `Skeleton.BodyAssignment.parseCount` (the number of
  derivations from `S` yielding the sentence, in `ℕ∞`) read in `ℝ≥0∞`. The derivations are
  countably many and the priced law is the sum of its point masses, so this is the expectation.

## Scope

A witness: one grammar at the unit charge. The mean formula holds at every gated closed share
vector of this grammar. Its finiteness is decided at every share vector with a positive share at
`S → a`; at the boundary `16pq = 1` the mean is finite. How large it is there is not stated.

## Implementation notes

The divergence rests on the Catalan recursion `(k + 2)·C_{k+1} = 2(2k + 1)·C_k`, through which the
terms `C_k²·(1/4)^k·(3/4)^{k+1}` do not decrease from `k = 2` on; the finite side rests on
`C_k ≤ 4^k` and a geometric series.

## Tags

witness, parse count, Catalan number, ambiguity, mean number of parses
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CatalanParseCountWitness

open Skeleton SpanFormWitness

/-- The derivation of `S → ⟨S⟩⟨S⟩ | a` with the shape of a binary tree: an internal node applies
`S → ⟨S⟩⟨S⟩`, a leaf applies `S → a`. -/
def ofTree : BinaryTree Unit → grammar.Derivation 0
  | .nil => leafA
  | .node _ l r =>
    .node (0 : Fin 2) fun S i => atRule (if (i : ℕ) = 0 then ofTree l else ofTree r) S

/-- A binary tree with `k` internal nodes yields the sentence of `k + 1` tokens `a`. -/
theorem yield_ofTree (t : BinaryTree Unit) :
    body.yield (ofTree t) = List.replicate (t.numNodes + 1) 'a' := by
  induction t with
  | nil => rfl
  | node _ l r hl hr =>
    rw [ofTree, yield_node_zero]
    change body.yield (ofTree l) ++ body.yield (ofTree r) = _
    rw [hl, hr, BinaryTree.numNodes, ← List.replicate_add]
    congr 1
    omega

/-- For every production function `Q` on `S → ⟨S⟩⟨S⟩ | a`, the product of the values of `Q` over the
nodes of the derivation of a binary tree with `k` internal nodes is
`Q(S → ⟨S⟩⟨S⟩)^k·Q(S → a)^{k+1}`. -/
theorem prob_ofTree (Q : grammar.ProdFun) (t : BinaryTree Unit) :
    Derivation.prob Q (ofTree t) =
      Q 0 (0 : Fin 2) ^ t.numNodes * Q 0 (1 : Fin 2) ^ (t.numNodes + 1) := by
  induction t with
  | nil =>
    rw [ofTree, leafA, Derivation.prob_node_of_mult_eq_zero Q (1 : Fin 2) (fun S => rfl)]
    simp
  | node _ l r hl hr =>
    refine (Derivation.prob_node Q (R := 0) (0 : Fin 2) _).trans ?_
    rw [Fintype.prod_sigma, Fin.prod_univ_one]
    erw [Fin.prod_univ_two]
    change Q 0 (0 : Fin 2) * (Derivation.prob Q (ofTree l) * Derivation.prob Q (ofTree r)) = _
    rw [hl, hr, BinaryTree.numNodes]
    ring

theorem ofTree_injective : Function.Injective ofTree := by
  intro t₁
  induction t₁ with
  | nil =>
    intro t₂ h
    cases t₂ with
    | nil => rfl
    | node _ l r =>
      exact absurd (congrArg Fin.val (Derivation.node.inj h).1) (by simp)
  | node _ l₁ r₁ hl hr =>
    intro t₂ h
    cases t₂ with
    | nil =>
      exact absurd (congrArg Fin.val (Derivation.node.inj h).1) (by simp)
    | node _ l₂ r₂ =>
      have h := eq_of_heq (Derivation.node.inj h).2
      have h0 := congrFun (congrFun h 0) ⟨0, by simp [grammar]⟩
      have h1 := congrFun (congrFun h 0) ⟨1, by simp [grammar]⟩
      change ofTree l₁ = ofTree l₂ at h0
      change ofTree r₁ = ofTree r₂ at h1
      rw [hl h0, hr h1]

theorem exists_atRule_ofTree_eq : ∀ {R : Fin 1} (τ : grammar.Derivation R),
    ∃ t, atRule (ofTree t) R = τ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    obtain rfl : R = 0 := Subsingleton.elim _ _
    rcases p with ⟨_ | _ | n, hp⟩
    · obtain ⟨l, hl⟩ := ih 0 ⟨0, by simp [grammar]⟩
      obtain ⟨r, hr⟩ := ih 0 ⟨1, by simp [grammar]⟩
      exact ⟨.node () l r, node_zero_ext (by exact hl) (by exact hr)⟩
    · refine ⟨.nil, ?_⟩
      change leafA = _
      unfold leafA
      congr 1
      funext S i
      exact (Nat.not_lt_zero _ i.isLt).elim
    · exact absurd hp (by omega)

theorem ofTree_surjective : Function.Surjective ofTree := fun τ => exists_atRule_ofTree_eq τ

/-- **The derivations of `S → ⟨S⟩⟨S⟩ | a` are the binary trees**: an internal node applies
`S → ⟨S⟩⟨S⟩`, a leaf applies `S → a`. -/
def treeEquiv : BinaryTree Unit ≃ grammar.Derivation 0 :=
  Equiv.ofBijective ofTree ⟨ofTree_injective, ofTree_surjective⟩

/-- The parses of a sentence are the trees whose sentence it is. -/
theorem stringObs_eq_image (w : List Char) :
    body.stringObs 0 w = ofTree '' {t | List.replicate (t.numNodes + 1) 'a' = w} := by
  ext τ
  obtain ⟨t, rfl⟩ := ofTree_surjective τ
  simp [BodyAssignment.mem_stringObs, yield_ofTree, ofTree_injective.eq_iff]

/-- **The sentence of `k + 1` tokens `a` has the `k`-th Catalan number of parses.** -/
theorem parseCount_replicate (k : ℕ) :
    body.parseCount 0 (List.replicate (k + 1) 'a') = catalan k := by
  rw [BodyAssignment.parseCount, stringObs_eq_image, ofTree_injective.encard_image]
  have hset : {t : BinaryTree Unit | List.replicate (t.numNodes + 1) 'a' =
      List.replicate (k + 1) 'a'} = ↑(BinaryTree.treesOfNumNodesEq k) := by
    rw [BinaryTree.coe_treesOfNumNodesEq]
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have := congrArg List.length h
      simp only [List.length_replicate] at this
      omega
    · intro h
      rw [h]
  rw [hset, Set.encard_coe_eq_coe_finsetCard, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- **A sentence other than `a^{k+1}` has no parse.** -/
theorem parseCount_eq_zero {w : List Char} (hw : ∀ k, w ≠ List.replicate (k + 1) 'a') :
    body.parseCount 0 w = 0 := by
  rw [BodyAssignment.parseCount, stringObs_eq_image, Set.encard_eq_zero, Set.image_eq_empty,
    Set.eq_empty_iff_forall_notMem]
  exact fun t ht => hw t.numNodes ht.symm

/-- **Every sentence has finitely many parses.** -/
theorem parseCount_ne_top (w : List Char) : body.parseCount 0 w ≠ ⊤ := by
  rw [BodyAssignment.parseCount, stringObs_eq_image, Set.encard_ne_top_iff]
  refine Set.Finite.image _ ((BinaryTree.treesOfNumNodesEq (w.length - 1)).finite_toSet.subset ?_)
  intro t ht
  rw [Set.mem_ofPred_eq] at ht
  rw [Finset.mem_coe, BinaryTree.mem_treesOfNumNodesEq, ← ht, List.length_replicate]
  omega

/-- **The grammar `S → ⟨S⟩⟨S⟩ | a` is admissible** at `S` and the unit charge. -/
theorem isAdmissibleGrammar : grammar.IsAdmissibleGrammar 0 grammar.unitCharge where
  preconditioned := fun R => by
    obtain rfl : R = 0 := Subsingleton.elim _ _
    exact CountFlow.UsedReaches.refl
  productive := fun R =>
    IsProductive.step (show grammar.Production R from (1 : Fin 2)) fun S hS => absurd rfl hS
  activeCharge := fun _ _ _ => one_pos

/-- **The pricing of `S → ⟨S⟩⟨S⟩ | a` at the unit charge.** A nonnegative family `m` whose two
shares add up to `2`, with a positive solution `y` of `y·(m(S → ⟨S⟩⟨S⟩)/(1 + 2y) + m(S → a)) = 2`,
is a gated closed share vector, and the pricing output is
`m(S → ⟨S⟩⟨S⟩)·y/(2(1 + 2y))` at `S → ⟨S⟩⟨S⟩` and `m(S → a)·y/2` at `S → a`. -/
theorem chart_unitCharge (m : grammar.ProdFun) (hm0 : ∀ R p, 0 ≤ m R p)
    (hs : m 0 (0 : Fin 2) + m 0 (1 : Fin 2) = 2) {y : ℝ} (hy : 0 < y)
    (hfix : y * (m 0 (0 : Fin 2) / (1 + 2 * y) + m 0 (1 : Fin 2)) = 2) :
    grammar.IsGatedClosedShare m ∧
      grammar.chart grammar.unitCharge m 0 (0 : Fin 2) = m 0 (0 : Fin 2) * y / (2 * (1 + 2 * y)) ∧
      grammar.chart grammar.unitCharge m 0 (1 : Fin 2) = m 0 (1 : Fin 2) * y / 2 := by
  have hn : ∀ R : Fin 1, grammar.n R = 2 := fun R => Fintype.card_fin 2
  have hsum : ∀ (R : Fin 1) (f : grammar.Production R → ℝ),
      ∑ p, f p = f (0 : Fin 2) + f (1 : Fin 2) := fun R f => Fin.sum_univ_two f
  have hpc0 : grammar.prodCharge grammar.unitCharge (fun _ => y) (R := 0) (0 : Fin 2) =
      1 + 2 * y := by
    simp [prodCharge, unitCharge, grammar]
  have hpc1 : grammar.prodCharge grammar.unitCharge (fun _ => y) (R := 0) (1 : Fin 2) = 1 := by
    simp [prodCharge, unitCharge, grammar]
  have hnorm : grammar.IsShareNormalized m := fun R => by
    obtain rfl : R = 0 := Subsingleton.elim _ _
    rw [hsum, hn]
    exact_mod_cast hs
  have hphi : ∀ R, grammar.chargedPhiAtShares grammar.unitCharge m (fun _ => y) R = y := by
    intro R
    obtain rfl : R = 0 := Subsingleton.elim _ _
    have hD : m 0 (0 : Fin 2) * (1 + 2 * y)⁻¹ + m 0 (1 : Fin 2) * 1⁻¹ = 2 / y := by
      rw [eq_div_iff hy.ne', inv_one, mul_one, ← div_eq_mul_inv, mul_comm]
      exact hfix
    rw [chargedPhiAtShares, hn, hsum, hpc0, hpc1, hD]
    field_simp
    norm_num
  have hstep : ∀ R (q : grammar.Production R), grammar.stepProdCharge (fun _ => y) q =
      grammar.prodCharge grammar.unitCharge (fun _ => y) q := fun R q => by
    simp [stepProdCharge, prodCharge, unitCharge, grammar]
  have hphi' : ∀ R, grammar.PhiAtShares m (fun _ => y) R = y := fun R => by
    refine Eq.trans ?_ (hphi R)
    rw [PhiAtShares, chargedPhiAtShares]
    simp only [hstep]
  have hgate : grammar.IsGatedClosedShare m :=
    IsGatedClosedShare.of_fixedPointAtShares hm0 hnorm (fun _ => hy.le) hphi'
  have hsolve : grammar.chargedLfp grammar.unitCharge m = fun _ => y :=
    chargedLfp_eq_of_isNonnegFixedPoint_of_isClosedShare grammar _
      (fun _ _ => one_pos) m ⟨hm0, hnorm⟩ hgate.productive ⟨fun _ => hy.le, hphi⟩
  have hchart : ∀ R (q : grammar.Production R), grammar.chart grammar.unitCharge m R q =
      m R q * y / ((grammar.n R : ℝ) * grammar.prodCharge grammar.unitCharge (fun _ => y) q) :=
    fun R q => by rw [chart_eq, hsolve]; rfl
  refine ⟨hgate, ?_, ?_⟩
  · refine (hchart 0 (0 : Fin 2)).trans ?_
    rw [hpc0, hn]
    norm_num
  · refine (hchart 0 (1 : Fin 2)).trans ?_
    rw [hpc1, hn]
    norm_num

/-- **The mean number of parses of a drawn sentence.** At a gated closed share vector `m` of
`S → ⟨S⟩⟨S⟩ | a`, with pricing output `p` at `S → ⟨S⟩⟨S⟩` and `q` at `S → a` at the unit charge, the
expected number of parses of the sentence of a derivation drawn from the priced law of the full arm
is `Σ_k C_k²·p^k·q^{k+1}`, with `C_k` the `k`-th Catalan number. -/
theorem tsum_shareLaw_mul_parseCount {m : grammar.ProdFun} (hm : grammar.IsGatedClosedShare m) :
    ∑' τ, grammar.shareLaw false grammar.unitCharge m 0 {τ} *
        (body.parseCount 0 (body.yield τ) : ℝ≥0∞) =
      ∑' k : ℕ, (catalan k : ℝ≥0∞) ^ 2 * ENNReal.ofReal
        (grammar.chart grammar.unitCharge m 0 (0 : Fin 2) ^ k *
          grammar.chart grammar.unitCharge m 0 (1 : Fin 2) ^ (k + 1)) := by
  obtain ⟨hP, -, hsub, -⟩ := drawnChart_gated_safe isAdmissibleGrammar false hm
  rw [← treeEquiv.tsum_eq]
  have hterm : ∀ t : BinaryTree Unit,
      grammar.shareLaw false grammar.unitCharge m 0 {treeEquiv t} *
          (body.parseCount 0 (body.yield (treeEquiv t)) : ℝ≥0∞) =
        ENNReal.ofReal (grammar.chart grammar.unitCharge m 0 (0 : Fin 2) ^ t.numNodes *
          grammar.chart grammar.unitCharge m 0 (1 : Fin 2) ^ (t.numNodes + 1)) *
          (catalan t.numNodes : ℝ≥0∞) := fun t => by
    change grammar.shareLaw false grammar.unitCharge m 0 {ofTree t} *
        (body.parseCount 0 (body.yield (ofTree t)) : ℝ≥0∞) = _
    rw [shareLaw_of_isProperLaw _ false _ m 0 hP,
      RootConditioning.derivationMeasure_singleton _ hP hsub, yield_ofTree, parseCount_replicate,
      ENat.toENNReal_coe]
    exact congrArg (· * _) (congrArg ENNReal.ofReal (prob_ofTree _ t))
  rw [tsum_congr hterm, BinaryTree.tsum_comp_numNodes (fun k => ENNReal.ofReal
    (grammar.chart grammar.unitCharge m 0 (0 : Fin 2) ^ k *
      grammar.chart grammar.unitCharge m 0 (1 : Fin 2) ^ (k + 1)) * (catalan k : ℝ≥0∞))]
  refine tsum_congr fun k => ?_
  ring

/-- **Finitely many parses per sentence, infinitely many on average.** On `S → ⟨S⟩⟨S⟩ | a` at the
unit charge: the grammar is admissible; the shares `(5/4, 3/4)` form a share vector whose pricing
output is `(1/4, 3/4)`, a subcritical law; every sentence has finitely many parses, the sentence of
`k + 1` tokens `a` having `C_k`; and the expected number of parses of the sentence of a derivation
drawn from the full arm of the priced law (`Skeleton.shareLaw` at `false`) is infinite. -/
theorem catalan_parseCount_theory :
    grammar.IsAdmissibleGrammar 0 grammar.unitCharge ∧
    grammar.IsShareVector (fun _ p => if (p : Fin 2).val = 0 then 5 / 4 else 3 / 4) ∧
    grammar.chart grammar.unitCharge
      (fun _ p => if (p : Fin 2).val = 0 then 5 / 4 else 3 / 4) 0 = ![1 / 4, 3 / 4] ∧
    grammar.IsSubcriticalLaw
      (grammar.chart grammar.unitCharge (fun _ p => if (p : Fin 2).val = 0 then 5 / 4 else 3 / 4)) ∧
    (∀ w, body.parseCount 0 w ≠ ⊤) ∧
    (∀ k, body.parseCount 0 (List.replicate (k + 1) 'a') = catalan k) ∧
    ∑' τ, grammar.shareLaw false grammar.unitCharge
        (fun _ p => if (p : Fin 2).val = 0 then 5 / 4 else 3 / 4) 0 {τ} *
      (body.parseCount 0 (body.yield τ) : ℝ≥0∞) = ⊤ := by
  set m : grammar.ProdFun := fun _ p => if (p : Fin 2).val = 0 then 5 / 4 else 3 / 4
  have hm0 : m 0 (0 : Fin 2) = 5 / 4 := by simp [m]
  have hm1 : m 0 (1 : Fin 2) = 3 / 4 := by simp [m]
  obtain ⟨hgate, hc0, hc1⟩ := chart_unitCharge m
    (fun _ p => by simp only [m]; split_ifs <;> norm_num) (by rw [hm0, hm1]; norm_num)
    (y := 2) (by norm_num) (by rw [hm0, hm1]; norm_num)
  rw [hm0] at hc0
  rw [hm1] at hc1
  norm_num at hc0 hc1
  have hsub := (drawnChart_gated_safe isAdmissibleGrammar false hgate).2.2.1
  refine ⟨isAdmissibleGrammar, ⟨fun _ p => ?_, fun R => ?_⟩, ?_, hsub, parseCount_ne_top,
    parseCount_replicate, ?_⟩
  · simp only [m]
    split_ifs <;> norm_num
  · obtain rfl : R = 0 := Subsingleton.elim _ _
    rw [show ∑ p : grammar.Production 0, m 0 p = m 0 (0 : Fin 2) + m 0 (1 : Fin 2) from
      Fin.sum_univ_two _, hm0, hm1, show grammar.n 0 = 2 from Fintype.card_fin 2]
    norm_num
  · funext p
    rcases p with ⟨_ | _ | n, hp⟩
    · exact hc0
    · exact hc1
    · exact absurd hp (by omega)
  · rw [tsum_shareLaw_mul_parseCount hgate, hc0, hc1]
    set a : ℕ → ℝ := fun k => (catalan k : ℝ) ^ 2 * ((1 / 4) ^ k * (3 / 4) ^ (k + 1)) with ha
    have hterm : ∀ k, (catalan k : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((1 / 4) ^ k * (3 / 4) ^ (k + 1)) =
        ENNReal.ofReal (a k) := fun k => by
      rw [ha, ENNReal.ofReal_mul (p := (catalan k : ℝ) ^ 2) (by positivity),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hcat : ∀ k : ℕ, ((k : ℝ) + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
      intro k
      have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
      have h2 := Nat.succ_mul_centralBinom_succ k
      have h3 := succ_mul_catalan_eq_centralBinom k
      have h : (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
        rw [← h1, ← h3] at h2
        linarith
      exact_mod_cast h
    have hstep : ∀ k, 2 ≤ k → a k ≤ a (k + 1) := fun k hk => by
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hu : 0 ≤ (1 / 4 : ℝ) ^ k * (3 / 4) ^ (k + 1) := by positivity
      have h2 : ((k : ℝ) + 2) ^ 2 * (catalan (k + 1) : ℝ) ^ 2 * ((1 / 4) ^ k * (3 / 4) ^ (k + 1)) =
          4 * (2 * k + 1) ^ 2 * (catalan k : ℝ) ^ 2 * ((1 / 4) ^ k * (3 / 4) ^ (k + 1)) := by
        rw [← mul_pow, hcat k]
        ring
      have h1 := mul_le_mul_of_nonneg_left (show ((k : ℝ) + 2) ^ 2 ≤ 3 / 4 * (2 * k + 1) ^ 2 by
        nlinarith) (mul_nonneg (sq_nonneg (catalan k : ℝ)) hu)
      have hpos : 0 < ((k : ℝ) + 2) ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ hpos
      simp only [a, pow_succ] at h1 h2 ⊢
      linarith
    have hmono : ∀ j, a 2 ≤ a (j + 2) := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact ih.trans (hstep (j + 2) (by omega))
    have ha2 : 0 < a 2 := by
      simp only [a, catalan_two]
      norm_num
    rw [tsum_congr hterm]
    refine top_le_iff.1 ?_
    calc ⊤ = ∑' _ : ℕ, ENNReal.ofReal (a 2) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (by simpa using ha2)).symm
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (a (j + 2)) :=
          ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hmono j)
      _ ≤ ∑' k, ENNReal.ofReal (a k) :=
          ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 2) _

/-- **The finite side.** At the shares `(29/100, 171/100)` of `S → ⟨S⟩⟨S⟩ | a` at the unit charge,
whose pricing output is `(1/20, 19/20)`, the expected number of parses of the sentence of a
derivation drawn from the priced law of the full arm is finite. -/
theorem catalan_parseCount_finite_mean :
    grammar.IsShareVector (fun _ p => if (p : Fin 2).val = 0 then 29 / 100 else 171 / 100) ∧
    grammar.chart grammar.unitCharge
      (fun _ p => if (p : Fin 2).val = 0 then 29 / 100 else 171 / 100) 0 = ![1 / 20, 19 / 20] ∧
    ∑' τ, grammar.shareLaw false grammar.unitCharge
        (fun _ p => if (p : Fin 2).val = 0 then 29 / 100 else 171 / 100) 0 {τ} *
      (body.parseCount 0 (body.yield τ) : ℝ≥0∞) ≠ ⊤ := by
  set m : grammar.ProdFun := fun _ p => if (p : Fin 2).val = 0 then 29 / 100 else 171 / 100
  have hm0 : m 0 (0 : Fin 2) = 29 / 100 := by simp [m]
  have hm1 : m 0 (1 : Fin 2) = 171 / 100 := by simp [m]
  obtain ⟨hgate, hc0, hc1⟩ := chart_unitCharge m
    (fun _ p => by simp only [m]; split_ifs <;> norm_num) (by rw [hm0, hm1]; norm_num)
    (y := 10 / 9) (by norm_num) (by rw [hm0, hm1]; norm_num)
  rw [hm0] at hc0
  rw [hm1] at hc1
  norm_num at hc0 hc1
  refine ⟨⟨fun _ p => ?_, fun R => ?_⟩, ?_, ?_⟩
  · simp only [m]
    split_ifs <;> norm_num
  · obtain rfl : R = 0 := Subsingleton.elim _ _
    rw [show ∑ p : grammar.Production 0, m 0 p = m 0 (0 : Fin 2) + m 0 (1 : Fin 2) from
      Fin.sum_univ_two _, hm0, hm1, show grammar.n 0 = 2 from Fintype.card_fin 2]
    norm_num
  · funext p
    rcases p with ⟨_ | _ | n, hp⟩
    · exact hc0
    · exact hc1
    · exact absurd hp (by omega)
  · rw [tsum_shareLaw_mul_parseCount hgate, hc0, hc1]
    have hle : ∀ k : ℕ, (catalan k : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((1 / 20) ^ k * (19 / 20) ^ (k + 1))
        ≤ ENNReal.ofReal (19 / 20) * ENNReal.ofReal (19 / 25) ^ k := fun k => by
      have hc : (catalan k : ℝ) ≤ 4 ^ k := by
        have h := succ_mul_catalan_eq_centralBinom k
        have h' : catalan k ≤ 4 ^ k :=
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans (h ▸ Nat.centralBinom_le_four_pow k)
        exact_mod_cast h'
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (catalan k : ℝ) ^ 2 * ((1 / 20) ^ k * (19 / 20) ^ (k + 1))
          ≤ (4 ^ k) ^ 2 * ((1 / 20) ^ k * (19 / 20) ^ (k + 1)) := by gcongr
        _ = 19 / 20 * (19 / 25) ^ k := by
          rw [← pow_mul, pow_succ, mul_comm k 2, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc,
            ← mul_pow]
          norm_num
          ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 ?_)
    exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 (by norm_num))).ne'

end CatalanParseCountWitness

end PricedGrammars

/-! ### Where the mean turns infinite -/

open Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace CatalanParseCountWitness

open Skeleton SpanFormWitness

/-- The term of the mean number of parses is `q·(16pq)^k` times the square of `C_k/4^k`. -/
theorem catalan_sq_mul_eq (p q : ℝ) (k : ℕ) :
    (catalan k : ℝ) ^ 2 * (p ^ k * q ^ (k + 1)) =
      q * (16 * (p * q)) ^ k * ((catalan k : ℝ) / 4 ^ k) ^ 2 := by
  have h : (16 : ℝ) ^ k = (4 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [mul_pow, mul_pow, h, div_pow]
  field_simp
  ring

/-- **The series `Σ_k C_k²·p^k·q^{k+1}` is finite exactly when `p·q ≤ 1/16`**, for `p ≥ 0` and
`q > 0`, with `C_k` the `k`-th Catalan number. -/
theorem tsum_catalan_sq_ne_top_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    ∑' k : ℕ, (catalan k : ℝ≥0∞) ^ 2 * ENNReal.ofReal (p ^ k * q ^ (k + 1)) ≠ ⊤ ↔
      p * q ≤ 1 / 16 := by
  set a : ℕ → ℝ := fun k => q * (16 * (p * q)) ^ k * ((catalan k : ℝ) / 4 ^ k) ^ 2 with ha
  have hterm : ∀ k, (catalan k : ℝ≥0∞) ^ 2 * ENNReal.ofReal (p ^ k * q ^ (k + 1)) =
      ENNReal.ofReal (a k) := fun k => by
    change _ = ENNReal.ofReal (q * (16 * (p * q)) ^ k * ((catalan k : ℝ) / 4 ^ k) ^ 2)
    rw [← catalan_sq_mul_eq, ENNReal.ofReal_mul (p := (catalan k : ℝ) ^ 2) (by positivity),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [tsum_congr hterm]
  have hC : ∀ k : ℕ, ((k : ℝ) + 1) * catalan k = Nat.centralBinom k := fun k => by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hr : 1 < 16 * (p * q) := by linarith
    have hpoly := tendsto_pow_const_div_const_pow_of_one_lt 4 hr
    have hev : ∀ᶠ k : ℕ in atTop, q ≤ 4 * a k := by
      filter_upwards [hpoly.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 4] with k h1 h4
      have hk : (4 : ℝ) ≤ k := by exact_mod_cast h4
      have hrk : 0 < (16 * (p * q)) ^ k := by positivity
      rw [div_lt_one hrk] at h1
      have h2 : (4 : ℝ) ^ k < k * Nat.centralBinom k := by
        exact_mod_cast Nat.four_pow_lt_mul_centralBinom k h4
      rw [← hC k] at h2
      have h3 : 1 ≤ (k : ℝ) * (k + 1) * (catalan k / 4 ^ k) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
        linarith
      have hc0 : (0 : ℝ) ≤ catalan k / 4 ^ k := by positivity
      have h5 : 1 ≤ 2 * (k : ℝ) ^ 2 * (catalan k / 4 ^ k) :=
        h3.trans (mul_le_mul_of_nonneg_right (by nlinarith) hc0)
      have h6 : 1 ≤ 4 * (k : ℝ) ^ 4 * (catalan k / 4 ^ k) ^ 2 := by nlinarith
      have h7 : 1 ≤ 4 * (16 * (p * q)) ^ k * (catalan k / 4 ^ k : ℝ) ^ 2 :=
        h6.trans (by gcongr)
      simp only [ha]
      nlinarith
    have hz := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h
    have h8 : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (a k) < ENNReal.ofReal (q / 4) :=
      hz.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
    obtain ⟨k, h9, h10⟩ := (h8.and hev).exists
    exact absurd h9 (not_lt.2 (ENNReal.ofReal_le_ofReal (by linarith)))
  · intro h
    have hle : ∀ k, a k ≤ q * (1 / ((k : ℝ) + 1) ^ 2) := fun k => by
      have h1 : (16 * (p * q)) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      have h2 : (catalan k : ℝ) / 4 ^ k ≤ 1 / (k + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm, hC k]
        exact_mod_cast Nat.centralBinom_le_four_pow k
      calc a k ≤ q * 1 * (1 / ((k : ℝ) + 1)) ^ 2 := by
            simp only [ha]
            gcongr
        _ = _ := by rw [mul_one, one_div_pow]
    have hsum : Summable fun k : ℕ => q * (1 / ((k : ℝ) + 1) ^ 2) := by
      refine Summable.mul_left q ?_
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using this
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hle k))
    exact hsum.tsum_ofReal_ne_top

/-- **The pricing output of `S → ⟨S⟩⟨S⟩ | a` at the unit charge, in closed form.** At nonnegative
shares that add up to two, positive at `S → a`, the family is a gated closed share vector; its
output at `S → ⟨S⟩⟨S⟩` is `p = (3 − √(9 − 4m))/4`, with `m` the share of `S → ⟨S⟩⟨S⟩`, and
`1 − p` at `S → a`; `0 ≤ p < 1/2`, and `m = 2p(3 − 2p)`. -/
theorem chart_eq_of_pos {m : grammar.ProdFun} (hm0 : ∀ R p, 0 ≤ m R p)
    (hs : m 0 (0 : Fin 2) + m 0 (1 : Fin 2) = 2) (hm1 : 0 < m 0 (1 : Fin 2)) :
    grammar.IsGatedClosedShare m ∧
      grammar.chart grammar.unitCharge m 0 (0 : Fin 2) =
        (3 - √(9 - 4 * m 0 (0 : Fin 2))) / 4 ∧
      grammar.chart grammar.unitCharge m 0 (1 : Fin 2) =
        1 - (3 - √(9 - 4 * m 0 (0 : Fin 2))) / 4 ∧
      0 ≤ (3 - √(9 - 4 * m 0 (0 : Fin 2))) / 4 ∧
      (3 - √(9 - 4 * m 0 (0 : Fin 2))) / 4 < 1 / 2 ∧
      m 0 (0 : Fin 2) = 2 * ((3 - √(9 - 4 * m 0 (0 : Fin 2))) / 4) *
        (3 - 2 * ((3 - √(9 - 4 * m 0 (0 : Fin 2))) / 4)) := by
  have h0 := hm0 0 (0 : Fin 2)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 9 - 4 * m 0 (0 : Fin 2) by linarith)
  have hr3 : √(9 - 4 * m 0 (0 : Fin 2)) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hr1 : 1 < √(9 - 4 * m 0 (0 : Fin 2)) := Real.lt_sqrt_of_sq_lt (by linarith)
  set r := √(9 - 4 * m 0 (0 : Fin 2))
  set p := (3 - r) / 4 with hp
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  have hp1 : p < 1 / 2 := by rw [hp]; linarith
  have hmp : m 0 (0 : Fin 2) = 2 * p * (3 - 2 * p) := by rw [hp]; nlinarith
  have hmq : m 0 (1 : Fin 2) = 2 * (1 - p) * (1 - 2 * p) := by linarith
  have h2 : 0 < 1 - 2 * p := by linarith
  have h3 : 0 < 3 - 2 * p := by linarith
  have hd : 1 + 2 * (1 / (1 - 2 * p)) = (3 - 2 * p) / (1 - 2 * p) := by
    field_simp
    ring
  obtain ⟨hg, hc0, hc1⟩ := chart_unitCharge m hm0 hs (y := 1 / (1 - 2 * p)) (by positivity) (by
    rw [hd, hmp, hmq]
    field_simp
    ring)
  refine ⟨hg, ?_, ?_, hp0, hp1, hmp⟩
  · rw [hc0, hd, hmp]
    field_simp
  · rw [hc1, hmq]
    field_simp

/-- **The mean number of parses is finite exactly when the output at `S → ⟨S⟩⟨S⟩` is at most
`(2 − √3)/4`.** Here the grammar is `S → ⟨S⟩⟨S⟩ | a` at the unit charge, the shares are nonnegative,
add up to two and are positive at `S → a`, and the mean is over the sentences of derivations drawn
from the priced law of the full arm. -/
theorem mean_parseCount_ne_top_iff_output {m : grammar.ProdFun} (hm0 : ∀ R p, 0 ≤ m R p)
    (hs : m 0 (0 : Fin 2) + m 0 (1 : Fin 2) = 2) (hm1 : 0 < m 0 (1 : Fin 2)) :
    ∑' τ, grammar.shareLaw false grammar.unitCharge m 0 {τ} *
        (body.parseCount 0 (body.yield τ) : ℝ≥0∞) ≠ ⊤ ↔
      grammar.chart grammar.unitCharge m 0 (0 : Fin 2) ≤ (2 - √3) / 4 := by
  obtain ⟨hg, hc0, hc1, hp0, hp1, -⟩ := chart_eq_of_pos hm0 hs hm1
  rw [tsum_shareLaw_mul_parseCount hg, hc0, hc1,
    tsum_catalan_sq_ne_top_iff hp0 (by linarith)]
  set p := (3 - √(9 - 4 * m 0 (0 : Fin 2))) / 4
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 ≤ √3 := Real.sqrt_nonneg 3
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    nlinarith
  · intro h
    nlinarith

/-- **The mean number of parses is finite exactly when the share of `S → ⟨S⟩⟨S⟩` is at most
`(5 − 2√3)/4`.** Here the grammar is `S → ⟨S⟩⟨S⟩ | a` at the unit charge, the shares are
nonnegative, add up to two and are positive at `S → a`, and the mean is over the sentences of
derivations drawn from the priced law of the full arm. -/
theorem mean_parseCount_ne_top_iff {m : grammar.ProdFun} (hm0 : ∀ R p, 0 ≤ m R p)
    (hs : m 0 (0 : Fin 2) + m 0 (1 : Fin 2) = 2) (hm1 : 0 < m 0 (1 : Fin 2)) :
    ∑' τ, grammar.shareLaw false grammar.unitCharge m 0 {τ} *
        (body.parseCount 0 (body.yield τ) : ℝ≥0∞) ≠ ⊤ ↔
      m 0 (0 : Fin 2) ≤ (5 - 2 * √3) / 4 := by
  obtain ⟨-, hc0, -, hp0, hp1, hmp⟩ := chart_eq_of_pos hm0 hs hm1
  rw [mean_parseCount_ne_top_iff_output hm0 hs hm1, hc0]
  set p := (3 - √(9 - 4 * m 0 (0 : Fin 2))) / 4
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hdiff : m 0 (0 : Fin 2) - (5 - 2 * √3) / 4 =
      (p - (2 - √3) / 4) * (6 - 4 * (p + (2 - √3) / 4)) := by
    rw [hmp]
    ring_nf
    rw [h3]
    ring
  have hfac : 0 < 6 - 4 * (p + (2 - √3) / 4) := by linarith
  constructor
  · intro h
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hfac.le
    linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have := mul_pos (sub_pos.2 hlt) hfac
    linarith

end CatalanParseCountWitness

end PricedGrammars
