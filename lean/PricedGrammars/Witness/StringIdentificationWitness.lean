/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.YieldImages
public import PricedGrammars.Witness.YieldAutomatonWitness
import PricedGrammars.Estimation.GeneralizedEMRounds
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.ShareIdentifiability

/-!
# What strings identify: one number of two free shares, and an ambiguous grammar identified

Two witness grammars with bodies, read through their string laws.

* On `s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a` (`YieldConstraintWitness.yieldGraph` with
  `YieldAutomatonWitness.letterBody`), at every admissible charge, on either arm, at closed share
  vectors with productive support, the string law fixes the product of drawn rows
  `P(s → ⟨T⟩)·P(T → b)`, the probability of `b`, and nothing else.
* On `s → ⟨U⟩⟨V⟩ | ⟨U⟩m | m⟨V⟩`, `U → x | xy`, `V → yz | z` (`StringIdentificationWitness.idGraph`
  with `StringIdentificationWitness.idBody`) the word `xyz` has two parses, yet at every admissible
  charge, on either arm, two share vectors with the same string law are equal.

## Main results

* `YieldAutomatonWitness.string_partial_identification` — the first witness.
* `StringIdentificationWitness.ambiguous_identified` — the second witness.
* `StringIdentificationWitness.face_not_identified` — on the second grammar, at every positive
  charge and on either arm, there are two different closed share vectors with productive support and
  with share zero at `s → ⟨U⟩m` and `s → m⟨V⟩` that have the same string law.

## Modeling decisions

* Probabilities are pricing outputs: the laws are `Skeleton.shareLaw` at the drawn rows
  `Skeleton.drawnChart`, and a derivation's mass is the product of its rows.
* The derivations from `s` are enumerated by hand (`StringIdentificationWitness.dUV`,
  `StringIdentificationWitness.dUm`, `StringIdentificationWitness.dmV`), and the masses of the words
  `xm`, `xym`, `myz`, `mz` recover the drawn rows; the drawn rows determine the share vector
  (`Skeleton.bijOn_drawnChart`).

## Scope

* These are witnesses: each statement is about the named grammar alone.
* The second witness is stated at share vectors only: on the face where both one-sided productions
  of `s` carry share zero it fails (`StringIdentificationWitness.face_not_identified`: the rows of
  `U` and `V` can be exchanged without moving any word's mass).

## Tags

witness, string law, identifiability, ambiguity
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace YieldAutomatonWitness

open Skeleton YieldConstraintWitness

/-- The production of each rule used by the derivation `s → ⟨T⟩ → b` of `yieldGraph`: `T → b` at
`T`. -/
def bProd (S : Fin 3) : yieldGraph.Production S :=
  ⟨if S = 1 then 1 else 0, by fin_cases S <;> decide⟩

/-- The derivation `s → ⟨T⟩ → b` of `yieldGraph`. -/
def bRoot : yieldGraph.Derivation 0 :=
  .node pST fun S i => letterLeaf (ne_zero_of_ref i) (bProd S)

/-- **The only derivation from `s` yielding `b` is `s → ⟨T⟩ → b`** in `yieldGraph` with the bodies
`letterBody`. -/
theorem eq_bRoot (τ : yieldGraph.Derivation 0) (h : letterBody.yield τ = ['b']) : τ = bRoot := by
  cases τ with
  | node p ch =>
    obtain ⟨x₀, hx₀⟩ := exists_ref_zero p
    have hS := ne_zero_of_ref x₀.2
    obtain ⟨q, hq⟩ := exists_eq_letterLeaf hS (ch x₀.1 x₀.2)
    rw [yield_node_zero p ch x₀, hq, yield_letterLeaf] at h
    have hb : x₀.1 = 1 ∧ q.val = 1 := by
      by_contra hc
      rw [if_neg hc] at h
      simp at h
    have hp : p = pST := by
      have hm : yieldGraph.mult 0 p x₀.1 ≠ 0 := fun h0 => (h0 ▸ x₀.2).elim0
      rw [mult_yieldGraph, hb.1] at hm
      change Fin 2 at p
      fin_cases p
      · rfl
      · simp at hm
    subst hp
    rw [bRoot]
    congr 1
    funext S i
    obtain rfl := hx₀ ⟨S, i⟩
    rw [hq]
    congr 1
    obtain ⟨hS1, hq1⟩ := hb
    simp only at hS1
    subst hS1
    exact Fin.ext (by simp [bProd, hq1])

/-- **One number of two free shares.** On `s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a` at every admissible
charge, on either arm, at closed share vectors with productive support: the probability of `b` is
the product of the drawn rows `P(s → ⟨T⟩)·P(T → b)`, and two such share vectors give the same string
law exactly when they give the same product. -/
theorem string_partial_identification (γ : yieldGraph.ProdFun)
    (hadm : yieldGraph.IsAdmissibleGrammar 0 γ) (cut : Bool) (m m' : yieldGraph.ProdFun)
    (hm : (yieldGraph.cutIf cut).IsGatedClosedShare m)
    (hm' : (yieldGraph.cutIf cut).IsGatedClosedShare m') :
    yieldGraph.shareLaw cut γ m 0 (letterBody.stringObs 0 ['b']) =
      ENNReal.ofReal (yieldGraph.drawnChart cut γ m 0 ⟨0, by decide⟩ *
        yieldGraph.drawnChart cut γ m 1 ⟨1, by decide⟩) ∧
    ((∀ w : List Char, yieldGraph.shareLaw cut γ m 0 (letterBody.stringObs 0 w) =
        yieldGraph.shareLaw cut γ m' 0 (letterBody.stringObs 0 w)) ↔
      yieldGraph.drawnChart cut γ m 0 ⟨0, by decide⟩ *
          yieldGraph.drawnChart cut γ m 1 ⟨1, by decide⟩ =
        yieldGraph.drawnChart cut γ m' 0 ⟨0, by decide⟩ *
          yieldGraph.drawnChart cut γ m' 1 ⟨1, by decide⟩) := by
  have hOb : letterBody.stringObs 0 ['b'] = {bRoot} :=
    Set.ext fun τ => ⟨fun h => eq_bRoot τ h, fun h => by
      rw [h]; exact (rfl : letterBody.yield bRoot = ['b'])⟩
  have hsub : Subsingleton (Σ S, Fin (yieldGraph.mult 0 pST S)) :=
    ⟨fun a b => (eq_refT a).trans (eq_refT b).symm⟩
  have hb : ∀ n : yieldGraph.ProdFun, (yieldGraph.cutIf cut).IsGatedClosedShare n →
      yieldGraph.shareLaw cut γ n 0 (letterBody.stringObs 0 ['b']) =
        ENNReal.ofReal (yieldGraph.drawnChart cut γ n 0 ⟨0, by decide⟩ *
          yieldGraph.drawnChart cut γ n 1 ⟨1, by decide⟩) := by
    intro n hn
    obtain ⟨hP, -, hsubc, -⟩ := drawnChart_gated_safe hadm cut hn
    rw [hOb, shareLaw_of_isProperLaw _ cut γ n 0 hP,
      RootConditioning.derivationMeasure_singleton _ hP hsubc, bRoot, Derivation.prob_node,
      Fintype.prod_subsingleton _ refT, letterLeaf, Derivation.prob_node_of_mult_eq_zero]
    · rfl
    · intro S
      rw [mult_yieldGraph]
      simp [refT]
  have hnn : ∀ n : yieldGraph.ProdFun, (yieldGraph.cutIf cut).IsGatedClosedShare n →
      0 ≤ yieldGraph.drawnChart cut γ n 0 ⟨0, by decide⟩ *
        yieldGraph.drawnChart cut γ n 1 ⟨1, by decide⟩ := fun n hn =>
    mul_nonneg ((drawnChart_gated_safe hadm cut hn).1.1 _ _)
      ((drawnChart_gated_safe hadm cut hn).1.1 _ _)
  refine ⟨hb m hm, fun h => ?_, fun h w => ?_⟩
  · have := h ['b']
    rw [hb m hm, hb m' hm'] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (hnn m hm) (hnn m' hm')).1 this
  · have := isProbabilityMeasure_shareLaw_of_gated yieldGraph 0 hadm cut hm
    have := isProbabilityMeasure_shareLaw_of_gated yieldGraph 0 hadm cut hm'
    by_cases hwb : w = ['b']
    · rw [hwb, hb m hm, hb m' hm', h]
    by_cases hwa : w = ['a']
    · have hOa : letterBody.stringObs 0 ['a'] = (letterBody.stringObs 0 ['b'])ᶜ := by
        ext τ
        simp only [BodyAssignment.mem_stringObs, Set.mem_compl_iff]
        rcases (letter_theory τ).2 with h' | h' <;> simp [h']
      have hmeas : MeasurableSet (letterBody.stringObs 0 ['b']) :=
        (Set.to_countable _).measurableSet
      rw [hwa, hOa, prob_compl_eq_one_sub hmeas, prob_compl_eq_one_sub hmeas, hb m hm,
        hb m' hm', h]
    · have hO : letterBody.stringObs 0 w = ∅ := by
        ext τ
        simp only [BodyAssignment.mem_stringObs, Set.mem_empty_iff_false, iff_false]
        rcases (letter_theory τ).2 with h' | h' <;> rw [h'] <;> exact fun e => by simp_all
      rw [hO, measure_empty, measure_empty]

end YieldAutomatonWitness

namespace StringIdentificationWitness

open Skeleton

/-- **The ambiguous grammar identified from strings**: rules `s = 0`, `U = 1`, `V = 2`;
`s → ⟨U⟩⟨V⟩ | ⟨U⟩m | m⟨V⟩` (productions `0`, `1`, `2`), `U → x | xy`, `V → yz | z` (productions
`0`, `1` each). -/
def idGraph : Skeleton (Fin 3) where
  Production R := Fin (![3, 2, 2] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if R = 0 ∧ ((p.val = 0 ∧ S ≠ 0) ∨ (p.val = 1 ∧ S = 1) ∨ (p.val = 2 ∧ S = 2))
    then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The bodies of the identified grammar** over the tokens `Char`: `s → ⟨U⟩⟨V⟩`, `s → ⟨U⟩m`,
`s → m⟨V⟩` read their references and tokens in that order; `U → x`, `U → xy`, `V → yz`, `V → z`. -/
def idBody : idGraph.BodyAssignment Char where
  body {R} p := match R, p with
    | 0, ⟨0, _⟩ => ⟨[.ref ⟨1, ⟨0, by decide +revert⟩⟩, .ref ⟨2, ⟨0, by decide +revert⟩⟩],
        by decide +revert, by decide +revert⟩
    | 0, ⟨1, _⟩ => ⟨[.ref ⟨1, ⟨0, by decide +revert⟩⟩, .token 'm'], by decide +revert,
        by decide +revert⟩
    | 0, ⟨2, _⟩ => ⟨[.token 'm', .ref ⟨2, ⟨0, by decide +revert⟩⟩], by decide +revert,
        by decide +revert⟩
    | 1, ⟨0, _⟩ => ⟨[.token 'x'], by decide +revert, by decide +revert⟩
    | 1, ⟨1, _⟩ => ⟨[.token 'x', .token 'y'], by decide +revert, by decide +revert⟩
    | 2, ⟨0, _⟩ => ⟨[.token 'y', .token 'z'], by decide +revert, by decide +revert⟩
    | 2, ⟨1, _⟩ => ⟨[.token 'z'], by decide +revert, by decide +revert⟩

/-- The production `s → ⟨U⟩⟨V⟩` of the identified grammar. -/
def pUV : idGraph.Production 0 := (0 : Fin 3)

/-- The production `s → ⟨U⟩m` of the identified grammar. -/
def pUm : idGraph.Production 0 := (1 : Fin 3)

/-- The production `s → m⟨V⟩` of the identified grammar. -/
def pmV : idGraph.Production 0 := (2 : Fin 3)

/-- The production `U → x` of the identified grammar. -/
def pUx : idGraph.Production 1 := (0 : Fin 2)

/-- The production `U → xy` of the identified grammar. -/
def pUxy : idGraph.Production 1 := (1 : Fin 2)

/-- The production `V → yz` of the identified grammar. -/
def pVyz : idGraph.Production 2 := (0 : Fin 2)

/-- The production `V → z` of the identified grammar. -/
def pVz : idGraph.Production 2 := (1 : Fin 2)

theorem sum_production_zero (f : idGraph.Production 0 → ℝ) :
    ∑ p, f p = f pUV + f pUm + f pmV := Fin.sum_univ_three f

theorem sum_production_one (f : idGraph.Production 1 → ℝ) : ∑ p, f p = f pUx + f pUxy :=
  Fin.sum_univ_two f

theorem sum_production_two (f : idGraph.Production 2 → ℝ) : ∑ p, f p = f pVyz + f pVz :=
  Fin.sum_univ_two f

theorem mult_idGraph (R : Fin 3) (p : idGraph.Production R) (S : Fin 3) :
    idGraph.mult R p S = if R = 0 ∧ (((p : Fin (![3, 2, 2] R)).val = 0 ∧ S ≠ 0) ∨
      ((p : Fin (![3, 2, 2] R)).val = 1 ∧ S = 1) ∨ ((p : Fin (![3, 2, 2] R)).val = 2 ∧ S = 2))
      then 1 else 0 := rfl

/-- The rule referenced by a production of `s` in the identified grammar is `U` or `V`. -/
theorem ne_zero_of_ref {p : idGraph.Production 0} {S : Fin 3} (i : Fin (idGraph.mult 0 p S)) :
    S ≠ 0 := by
  rintro rfl
  have h : idGraph.mult 0 p 0 = 0 := by rw [mult_idGraph]; simp
  exact (h ▸ i).elim0

/-- The productions of `U` and `V` in the identified grammar have no reference. -/
theorem isEmpty_ref {S : Fin 3} (hS : S ≠ 0) (q : idGraph.Production S) :
    IsEmpty (Σ T, Fin (idGraph.mult S q T)) :=
  ⟨fun x => by
    have h : idGraph.mult S q x.1 = 0 := by rw [mult_idGraph]; simp [hS]
    exact (h ▸ x.2).elim0⟩

/-- The derivation `S → t` of a rule `S ≠ 0` by its production `q` (no reference), in the identified
grammar. -/
def leafOf {S : Fin 3} (hS : S ≠ 0) (q : idGraph.Production S) : idGraph.Derivation S :=
  .node q fun T j => (isEmpty_ref hS q).elim ⟨T, j⟩

/-- In the identified grammar every derivation of a rule `S ≠ 0` is the derivation by its
production. -/
theorem exists_eq_leafOf {S : Fin 3} (hS : S ≠ 0) (σ : idGraph.Derivation S) :
    ∃ q, σ = leafOf hS q := by
  cases σ with
  | node q ch =>
    refine ⟨q, ?_⟩
    rw [leafOf]
    congr 1
    funext T j
    exact (isEmpty_ref hS q).elim ⟨T, j⟩

/-- The production of `S` read off two indices: `l` at `V`, `k` elsewhere, in the identified
grammar. -/
def pick (k l : Fin 2) (S : Fin 3) : idGraph.Production S :=
  ⟨if S = 2 then l.val else k.val, by fin_cases S <;> simp <;> omega⟩

/-- The derivation `s → ⟨U⟩⟨V⟩` with `U` by its production `k` and `V` by `l`, in the identified
grammar. -/
def dUV (k l : Fin 2) : idGraph.Derivation 0 :=
  .node (⟨0, by decide⟩ : idGraph.Production 0) fun S i => leafOf (ne_zero_of_ref i) (pick k l S)

/-- The derivation `s → ⟨U⟩m` with `U` by its production `k`, in the identified grammar. -/
def dUm (k : Fin 2) : idGraph.Derivation 0 :=
  .node (⟨1, by decide⟩ : idGraph.Production 0) fun S i => leafOf (ne_zero_of_ref i) (pick k 0 S)

/-- The derivation `s → m⟨V⟩` with `V` by its production `l`, in the identified grammar. -/
def dmV (l : Fin 2) : idGraph.Derivation 0 :=
  .node (⟨2, by decide⟩ : idGraph.Production 0) fun S i => leafOf (ne_zero_of_ref i) (pick 0 l S)

/-- **The derivations from `s`** in the identified grammar: every one is `s → ⟨U⟩⟨V⟩`, `s → ⟨U⟩m` or
`s → m⟨V⟩` with the productions of its children. -/
theorem eq_dUV_or_dUm_or_dmV (τ : idGraph.Derivation 0) :
    (∃ k l, τ = dUV k l) ∨ (∃ k, τ = dUm k) ∨ (∃ l, τ = dmV l) := by
  cases τ with
  | node p ch =>
    obtain ⟨pv, hpv⟩ := p
    have hpv' : pv < 3 := hpv
    obtain rfl | rfl | rfl : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
    · obtain ⟨k, hk⟩ := exists_eq_leafOf (S := 1) (by decide) (ch 1 ⟨0, by simp [idGraph]⟩)
      obtain ⟨l, hl⟩ := exists_eq_leafOf (S := 2) (by decide) (ch 2 ⟨0, by simp [idGraph]⟩)
      refine Or.inl ⟨k, l, ?_⟩
      unfold dUV
      congr 1
      funext S i
      obtain ⟨iv, hiv⟩ := i
      obtain rfl | rfl | rfl : S = 0 ∨ S = 1 ∨ S = 2 := by fin_cases S <;> simp
      · simp [idGraph] at hiv
      · obtain rfl : iv = 0 := by simp [idGraph] at hiv; omega
        rw [hk]
        exact congrArg _ (Fin.ext (by simp [pick]))
      · obtain rfl : iv = 0 := by simp [idGraph] at hiv; omega
        rw [hl]
        exact congrArg _ (Fin.ext (by simp [pick]))
    · obtain ⟨k, hk⟩ := exists_eq_leafOf (S := 1) (by decide) (ch 1 ⟨0, by simp [idGraph]⟩)
      refine Or.inr (Or.inl ⟨k, ?_⟩)
      unfold dUm
      congr 1
      funext S i
      obtain ⟨iv, hiv⟩ := i
      obtain rfl | rfl | rfl : S = 0 ∨ S = 1 ∨ S = 2 := by fin_cases S <;> simp
      · simp [idGraph] at hiv
      · obtain rfl : iv = 0 := by simp [idGraph] at hiv; omega
        rw [hk]
        exact congrArg _ (Fin.ext (by simp [pick]))
      · simp [idGraph] at hiv
    · obtain ⟨l, hl⟩ := exists_eq_leafOf (S := 2) (by decide) (ch 2 ⟨0, by simp [idGraph]⟩)
      refine Or.inr (Or.inr ⟨l, ?_⟩)
      unfold dmV
      congr 1
      funext S i
      obtain ⟨iv, hiv⟩ := i
      obtain rfl | rfl | rfl : S = 0 ∨ S = 1 ∨ S = 2 := by fin_cases S <;> simp
      · simp [idGraph] at hiv
      · simp [idGraph] at hiv
      · obtain rfl : iv = 0 := by simp [idGraph] at hiv; omega
        rw [hl]
        exact congrArg _ (Fin.ext (by simp [pick]))

theorem prob_leafOf {S : Fin 3} (hS : S ≠ 0) (Q : idGraph.ProdFun) (q : idGraph.Production S) :
    Derivation.prob Q (leafOf hS q) = Q S q :=
  Derivation.prob_node_of_mult_eq_zero Q q (fun T => by rw [mult_idGraph]; simp [hS]) _

/-- The one reference of `s → ⟨U⟩m` in the identified grammar. -/
theorem eq_ref_Um (x : Σ S, Fin (idGraph.mult 0 (⟨1, by decide⟩ : idGraph.Production 0) S)) :
    x = ⟨1, ⟨0, by simp [idGraph]⟩⟩ := by
  obtain ⟨S, iv, hiv⟩ := x
  obtain rfl | rfl | rfl : S = 0 ∨ S = 1 ∨ S = 2 := by fin_cases S <;> simp
  · simp [idGraph] at hiv
  · obtain rfl : iv = 0 := by simp [idGraph] at hiv; omega
    rfl
  · simp [idGraph] at hiv

/-- The one reference of `s → m⟨V⟩` in the identified grammar. -/
theorem eq_ref_mV (x : Σ S, Fin (idGraph.mult 0 (⟨2, by decide⟩ : idGraph.Production 0) S)) :
    x = ⟨2, ⟨0, by simp [idGraph]⟩⟩ := by
  obtain ⟨S, iv, hiv⟩ := x
  obtain rfl | rfl | rfl : S = 0 ∨ S = 1 ∨ S = 2 := by fin_cases S <;> simp
  · simp [idGraph] at hiv
  · simp [idGraph] at hiv
  · obtain rfl : iv = 0 := by simp [idGraph] at hiv; omega
    rfl

theorem prob_dUm (Q : idGraph.ProdFun) (k : Fin 2) :
    Derivation.prob Q (dUm k) = Q 0 ⟨1, by decide⟩ * Q 1 k := by
  have : Subsingleton (Σ S, Fin (idGraph.mult 0 (⟨1, by decide⟩ : idGraph.Production 0) S)) :=
    ⟨fun a b => (eq_ref_Um a).trans (eq_ref_Um b).symm⟩
  refine (Derivation.prob_node (G := idGraph) Q _ _).trans ?_
  rw [Fintype.prod_subsingleton _ ⟨1, ⟨0, by simp [idGraph]⟩⟩, prob_leafOf]
  rfl

theorem prob_dmV (Q : idGraph.ProdFun) (l : Fin 2) :
    Derivation.prob Q (dmV l) = Q 0 ⟨2, by decide⟩ * Q 2 l := by
  have : Subsingleton (Σ S, Fin (idGraph.mult 0 (⟨2, by decide⟩ : idGraph.Production 0) S)) :=
    ⟨fun a b => (eq_ref_mV a).trans (eq_ref_mV b).symm⟩
  refine (Derivation.prob_node (G := idGraph) Q _ _).trans ?_
  rw [Fintype.prod_subsingleton _ ⟨2, ⟨0, by simp [idGraph]⟩⟩, prob_leafOf]
  rfl

/-- **A word parsed only through `s → ⟨U⟩m`** in the identified grammar: if no derivation through
another production of `s` yields `w` and `s → ⟨U⟩m` yields it only with `U` by its production `k₀`,
the parses of `w` are that one derivation. -/
theorem stringObs_eq_dUm {w : List Char} (k₀ : Fin 2) (h₀ : idBody.yield (dUm k₀) = w)
    (h : ∀ k l, idBody.yield (dUV k l) ≠ w) (h' : ∀ k, idBody.yield (dUm k) = w → k = k₀)
    (h'' : ∀ l, idBody.yield (dmV l) ≠ w) :
    idBody.stringObs 0 w = {dUm k₀} := by
  ext τ
  simp only [BodyAssignment.mem_stringObs, Set.mem_singleton_iff]
  refine ⟨fun hτ => ?_, fun hτ => hτ ▸ h₀⟩
  rcases eq_dUV_or_dUm_or_dmV τ with ⟨k, l, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
  · exact absurd hτ (h k l)
  · rw [h' k hτ]
  · exact absurd hτ (h'' l)

/-- **A word parsed only through `s → m⟨V⟩`** in the identified grammar: if no derivation through
another production of `s` yields `w` and `s → m⟨V⟩` yields it only with `V` by its production `l₀`,
the parses of `w` are that one derivation. -/
theorem stringObs_eq_dmV {w : List Char} (l₀ : Fin 2) (h₀ : idBody.yield (dmV l₀) = w)
    (h : ∀ k l, idBody.yield (dUV k l) ≠ w) (h' : ∀ k, idBody.yield (dUm k) ≠ w)
    (h'' : ∀ l, idBody.yield (dmV l) = w → l = l₀) :
    idBody.stringObs 0 w = {dmV l₀} := by
  ext τ
  simp only [BodyAssignment.mem_stringObs, Set.mem_singleton_iff]
  refine ⟨fun hτ => ?_, fun hτ => hτ ▸ h₀⟩
  rcases eq_dUV_or_dUm_or_dmV τ with ⟨k, l, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
  · exact absurd hτ (h k l)
  · exact absurd hτ (h' k)
  · rw [h'' l hτ]

theorem stringObs_xm : idBody.stringObs 0 ['x', 'm'] = {dUm 0} :=
  stringObs_eq_dUm 0 rfl (by decide) (by decide) (by decide)

theorem stringObs_xym : idBody.stringObs 0 ['x', 'y', 'm'] = {dUm 1} :=
  stringObs_eq_dUm 1 rfl (by decide) (by decide) (by decide)

theorem stringObs_myz : idBody.stringObs 0 ['m', 'y', 'z'] = {dmV 0} :=
  stringObs_eq_dmV 0 rfl (by decide) (by decide) (by decide)

theorem stringObs_mz : idBody.stringObs 0 ['m', 'z'] = {dmV 1} :=
  stringObs_eq_dmV 1 rfl (by decide) (by decide) (by decide)

/-- **The word `xyz` has two parses** in the identified grammar, `s → ⟨U → x⟩⟨V → yz⟩` and
`s → ⟨U → xy⟩⟨V → z⟩`. -/
theorem stringObs_xyz : idBody.stringObs 0 ['x', 'y', 'z'] = {dUV 0 0, dUV 1 1} := by
  have h : ∀ k l, idBody.yield (dUV k l) = ['x', 'y', 'z'] → (k = 0 ∧ l = 0) ∨ (k = 1 ∧ l = 1) := by
    decide
  have h' : ∀ k, idBody.yield (dUm k) ≠ ['x', 'y', 'z'] := by decide
  have h'' : ∀ l, idBody.yield (dmV l) ≠ ['x', 'y', 'z'] := by decide
  ext τ
  simp only [BodyAssignment.mem_stringObs, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hτ
    rcases eq_dUV_or_dUm_or_dmV τ with ⟨k, l, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
    · rcases h k l hτ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact absurd hτ (h' k)
    · exact absurd hτ (h'' l)
  · rintro (rfl | rfl) <;> rfl

theorem dUV_ne : dUV 0 0 ≠ dUV 1 1 := by
  intro h
  unfold dUV at h
  have h1 := Derivation.node.inj h
  have h2 := congrFun (congrFun (eq_of_heq h1.2) 1) ⟨0, by simp [idGraph]⟩
  unfold leafOf at h2
  have h3 := (Derivation.node.inj h2).1
  exact absurd (congrArg Fin.val h3) (by simp [pick])

/-- **Ambiguous yet identified from strings.** On `s → ⟨U⟩⟨V⟩ | ⟨U⟩m | m⟨V⟩`, `U → x | xy`,
`V → yz | z` the word `xyz` has two parses, yet at every admissible charge, on either arm, two
share vectors giving the same string law are equal: the masses of `xm`, `xym`, `myz`, `mz` recover
the drawn rows, and the drawn rows determine the share vector. -/
theorem ambiguous_identified :
    idBody.parseCount 0 ['x', 'y', 'z'] = 2 ∧
    ∀ γ : idGraph.ProdFun, idGraph.IsAdmissibleGrammar 0 γ →
      ∀ (cut : Bool) (m m' : idGraph.ProdFun), idGraph.IsShareVector m →
        idGraph.IsShareVector m' →
        (∀ w : List Char, idGraph.shareLaw cut γ m 0 (idBody.stringObs 0 w)
            = idGraph.shareLaw cut γ m' 0 (idBody.stringObs 0 w)) →
        m = m' := by
  refine ⟨by rw [BodyAssignment.parseCount, stringObs_xyz, Set.encard_pair dUV_ne], ?_⟩
  intro γ hadm cut m m' hm hm' h
  obtain ⟨hP, hpos, hsub⟩ := drawnChart_safe hadm cut hm
  obtain ⟨hP', hpos', hsub'⟩ := drawnChart_safe hadm cut hm'
  set Q := idGraph.drawnChart cut γ m with hQ
  set Q' := idGraph.drawnChart cut γ m' with hQ'
  have hmass : ∀ τ₀ : idGraph.Derivation 0, ∀ w, idBody.stringObs 0 w = {τ₀} →
      Derivation.prob Q τ₀ = Derivation.prob Q' τ₀ := by
    intro τ₀ w hw
    have := h w
    rw [hw, shareLaw_of_isProperLaw _ cut γ m 0 hP, shareLaw_of_isProperLaw _ cut γ m' 0 hP',
      RootConditioning.derivationMeasure_singleton _ hP hsub,
      RootConditioning.derivationMeasure_singleton _ hP' hsub'] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (Derivation.prob_nonneg hP.1 _)
      (Derivation.prob_nonneg hP'.1 _)).1 this
  have e1 := hmass _ _ stringObs_xm
  have e2 := hmass _ _ stringObs_xym
  have e3 := hmass _ _ stringObs_myz
  have e4 := hmass _ _ stringObs_mz
  rw [prob_dUm, prob_dUm] at e1 e2
  rw [prob_dmV, prob_dmV] at e3 e4
  have e1' : Q 0 pUm * Q 1 pUx = Q' 0 pUm * Q' 1 pUx := e1
  have e2' : Q 0 pUm * Q 1 pUxy = Q' 0 pUm * Q' 1 pUxy := e2
  have e3' : Q 0 pmV * Q 2 pVyz = Q' 0 pmV * Q' 2 pVyz := e3
  have e4' : Q 0 pmV * Q 2 pVz = Q' 0 pmV * Q' 2 pVz := e4
  have row1 : ∀ P : idGraph.ProdFun, idGraph.IsProperLaw P → P 1 pUx + P 1 pUxy = 1 :=
    fun P hPP => (sum_production_one (P 1)).symm.trans (hPP.2 1)
  have row2 : ∀ P : idGraph.ProdFun, idGraph.IsProperLaw P → P 2 pVyz + P 2 pVz = 1 :=
    fun P hPP => (sum_production_two (P 2)).symm.trans (hPP.2 2)
  have row0 : ∀ P : idGraph.ProdFun, idGraph.IsProperLaw P → P 0 pUV + P 0 pUm + P 0 pmV = 1 :=
    fun P hPP => (sum_production_zero (P 0)).symm.trans (hPP.2 0)
  have hs1 : Q 0 pUm = Q' 0 pUm := by
    linear_combination e1' + e2' + Q' 0 pUm * (row1 Q' hP') - Q 0 pUm * (row1 Q hP)
  have hs2 : Q 0 pmV = Q' 0 pmV := by
    linear_combination e3' + e4' + Q' 0 pmV * (row2 Q' hP') - Q 0 pmV * (row2 Q hP)
  have hs0 : Q 0 pUV = Q' 0 pUV := by
    linear_combination row0 Q hP - row0 Q' hP' - hs1 - hs2
  have hp1 : Q 0 pUm ≠ 0 := (hpos 0 pUm).ne'
  have hp2 : Q 0 pmV ≠ 0 := (hpos 0 pmV).ne'
  have hu0 : Q 1 pUx = Q' 1 pUx := mul_left_cancel₀ hp1 (by rw [e1', hs1])
  have hu1 : Q 1 pUxy = Q' 1 pUxy := mul_left_cancel₀ hp1 (by rw [e2', hs1])
  have hv0 : Q 2 pVyz = Q' 2 pVyz := mul_left_cancel₀ hp2 (by rw [e3', hs2])
  have hv1 : Q 2 pVz = Q' 2 pVz := mul_left_cancel₀ hp2 (by rw [e4', hs2])
  have hQQ : Q = Q' := by
    funext R p
    fin_cases R
    · change Fin 3 at p
      fin_cases p
      · exact hs0
      · exact hs1
      · exact hs2
    · change Fin 2 at p
      fin_cases p
      · exact hu0
      · exact hu1
    · change Fin 2 at p
      fin_cases p
      · exact hv0
      · exact hv1
  exact (bijOn_drawnChart hadm cut).injOn hm hm' hQQ

/-- The rows with `s → ⟨U⟩⟨V⟩` at probability one, `U → x` at `u` and `V → z` at `v`, in the
identified grammar. -/
def faceRows (u v : ℝ) : idGraph.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 1 else 0)
  else if R = 1 then (if p.val = 0 then u else 1 - u) else (if p.val = 0 then 1 - v else v)

/-- The face rows at `s` of the identified grammar. -/
theorem faceRows_zero (u v : ℝ) (p : idGraph.Production 0) :
    faceRows u v 0 p = if p.val = 0 then 1 else 0 := if_pos rfl

/-- The face rows at `U` of the identified grammar. -/
theorem faceRows_one (u v : ℝ) (p : idGraph.Production 1) :
    faceRows u v 1 p = if p.val = 0 then u else 1 - u :=
  (if_neg (by decide)).trans (if_pos rfl)

/-- The face rows at `V` of the identified grammar. -/
theorem faceRows_two (u v : ℝ) (p : idGraph.Production 2) :
    faceRows u v 2 p = if p.val = 0 then 1 - v else v :=
  (if_neg (by decide)).trans (if_neg (by decide))

/-- The face rows of the identified grammar are a proper law when `u`, `v` lie in `[0, 1]`. -/
theorem isProperLaw_faceRows {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    idGraph.IsProperLaw (faceRows u v) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold faceRows
    split_ifs <;> linarith [hu.1, hu.2, hv.1, hv.2]
  · fin_cases R
    · exact (sum_production_zero _).trans (by simp [faceRows, pUV, pUm, pmV])
    · exact (sum_production_one _).trans (by simp [faceRows, pUx, pUxy])
    · exact (sum_production_two _).trans (by simp [faceRows, pVyz, pVz])

/-- The face rows of the identified grammar are subcritical when `u`, `v` lie in `[0, 1]`: no rule
reaches itself. -/
theorem isSubcriticalLaw_faceRows {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    idGraph.IsSubcriticalLaw (faceRows u v) := by
  have h1 : ∀ p : idGraph.Production 0, idGraph.mult 0 p 0 = 0 := by decide
  have h2 : ∀ p : idGraph.Production 1, ∀ S, idGraph.mult 1 p S = 0 := by decide
  have h3 : ∀ p : idGraph.Production 2, ∀ S, idGraph.mult 2 p S = 0 := by decide
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (isProperLaw_faceRows hu hv).1
    (d := ![3, 1, 1]) (fun R => by fin_cases R <;> simp) fun R => ?_
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [meanMatrix_apply]
  fin_cases R
  · change (∑ p : idGraph.Production 0, faceRows u v 0 p * (idGraph.mult 0 p 0 : ℝ)) * 3 +
      (∑ p : idGraph.Production 0, faceRows u v 0 p * (idGraph.mult 0 p 1 : ℝ)) * 1 +
      (∑ p : idGraph.Production 0, faceRows u v 0 p * (idGraph.mult 0 p 2 : ℝ)) * 1 < 3
    rw [sum_production_zero, sum_production_zero, sum_production_zero]
    have a0 : faceRows u v 0 pUV = 1 := faceRows_zero u v pUV
    have a1 : faceRows u v 0 pUm = 0 := faceRows_zero u v pUm
    have a2 : faceRows u v 0 pmV = 0 := faceRows_zero u v pmV
    rw [a0, a1, a2, show idGraph.mult 0 pUV 0 = 0 by decide,
      show idGraph.mult 0 pUV 1 = 1 by decide, show idGraph.mult 0 pUV 2 = 1 by decide]
    norm_num
  · simp [h2]
  · simp [h3]

/-- The mass of `s → ⟨U⟩⟨V⟩` with `U` by its production `k` and `V` by `l`, in the identified
grammar. -/
theorem prob_dUV (Q : idGraph.ProdFun) (k l : Fin 2) :
    Derivation.prob Q (dUV k l) = Q 0 ⟨0, by decide⟩ * (Q 1 k * Q 2 l) := by
  refine (Derivation.prob_node (G := idGraph) Q _ _).trans ?_
  congr 1
  rw [Fintype.prod_sigma, Fin.prod_univ_three]
  have e0 : IsEmpty (Fin (idGraph.mult 0 (⟨0, by decide⟩ : idGraph.Production 0) 0)) :=
    ⟨fun i => by simpa [idGraph] using i.2⟩
  have e1 : Subsingleton (Fin (idGraph.mult 0 (⟨0, by decide⟩ : idGraph.Production 0) 1)) :=
    ⟨fun a b => Fin.ext (by have := a.2; have := b.2; simp [idGraph] at *; omega)⟩
  have e2 : Subsingleton (Fin (idGraph.mult 0 (⟨0, by decide⟩ : idGraph.Production 0) 2)) :=
    ⟨fun a b => Fin.ext (by have := a.2; have := b.2; simp [idGraph] at *; omega)⟩
  rw [Fintype.prod_empty, one_mul, Fintype.prod_subsingleton _ ⟨0, by decide⟩,
    Fintype.prod_subsingleton _ ⟨0, by decide⟩, prob_leafOf, prob_leafOf]
  rfl

/-- The mass of `s → ⟨U⟩⟨V⟩` under the face rows of the identified grammar. -/
theorem prob_faceRows_dUV (u v : ℝ) (k l : Fin 2) :
    Derivation.prob (faceRows u v) (dUV k l) =
      (if k = 0 then u else 1 - u) * (if l = 0 then 1 - v else v) := by
  rw [prob_dUV]
  refine (congrArg₂ (· * ·) (faceRows_zero u v ⟨0, by decide⟩)
    (congrArg₂ (· * ·) (faceRows_one u v k) (faceRows_two u v l))).trans ?_
  fin_cases k <;> fin_cases l <;> simp

/-- **On the face without the one-sided productions the strings do not identify the shares.** On
`s → ⟨U⟩⟨V⟩ | ⟨U⟩m | m⟨V⟩`, `U → x | xy`, `V → yz | z`, at every positive charge and on either arm,
there are two different closed share vectors with productive support that give `s → ⟨U⟩m` and
`s → m⟨V⟩` share zero and have the same string law: the rows of `U` and `V` are exchanged. -/
theorem face_not_identified (γ : idGraph.ProdFun) (hγ : idGraph.IsPositiveCharge γ) (cut : Bool) :
    ∃ m m' : idGraph.ProdFun, (idGraph.cutIf cut).IsGatedClosedShare m ∧
      (idGraph.cutIf cut).IsGatedClosedShare m' ∧
      (m 0 ⟨1, by decide⟩ = 0 ∧ m 0 ⟨2, by decide⟩ = 0) ∧
      (m' 0 ⟨1, by decide⟩ = 0 ∧ m' 0 ⟨2, by decide⟩ = 0) ∧ m ≠ m' ∧
      ∀ w : List Char, idGraph.shareLaw cut γ m 0 (idBody.stringObs 0 w) =
        idGraph.shareLaw cut γ m' 0 (idBody.stringObs 0 w) := by
  have key : ∀ u v : ℝ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
      ∃ m : idGraph.ProdFun, (idGraph.cutIf cut).IsGatedClosedShare m ∧
        (m 0 ⟨1, by decide⟩ = 0 ∧ m 0 ⟨2, by decide⟩ = 0) ∧
        idGraph.drawnChart cut γ m = faceRows u v := by
    intro u v hu hv
    have hQ := isProperLaw_faceRows hu hv
    have hsub := isSubcriticalLaw_faceRows hu hv
    have hsub' : (idGraph.cutIf cut).IsSubcriticalLaw (faceRows u v) := by
      cases cut
      · exact hsub
      · exact (isSubcriticalLaw_cutGraph_iff idGraph hQ.1).2 hsub
    obtain ⟨hm, hrep⟩ := isGatedClosedShare_chartInv_and_repricedOutput_eq
      (G := idGraph.cutIf cut) (γ := γ) hγ hQ hsub'
    refine ⟨_, hm, ⟨?_, ?_⟩, hrep⟩
    · have h0 : faceRows u v 0 ⟨1, by decide⟩ = 0 := by simp [faceRows]
      exact (chartInv_apply _ _ _ _ _).trans (by erw [h0]; simp)
    · have h0 : faceRows u v 0 ⟨2, by decide⟩ = 0 := by simp [faceRows]
      exact (chartInv_apply _ _ _ _ _).trans (by erw [h0]; simp)
  obtain ⟨m, hm, hmz, hmQ⟩ := key (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨m', hm', hmz', hmQ'⟩ := key (1 / 2) (1 / 4) (by norm_num) (by norm_num)
  refine ⟨m, m', hm, hm', hmz, hmz', ?_, fun w => ?_⟩
  · rintro rfl
    have := congrFun (congrFun (hmQ.symm.trans hmQ') 1) pUx
    norm_num [faceRows, pUx] at this
  have hu : (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hv : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hP : idGraph.IsProperLaw (idGraph.drawnChart cut γ m) := hmQ ▸ isProperLaw_faceRows hu hv
  have hP' : idGraph.IsProperLaw (idGraph.drawnChart cut γ m') :=
    hmQ' ▸ isProperLaw_faceRows hv hu
  have hs : idGraph.IsSubcriticalLaw (idGraph.drawnChart cut γ m) :=
    hmQ ▸ isSubcriticalLaw_faceRows hu hv
  have hs' : idGraph.IsSubcriticalLaw (idGraph.drawnChart cut γ m') :=
    hmQ' ▸ isSubcriticalLaw_faceRows hv hu
  rw [shareLaw_of_isProperLaw _ cut γ m 0 hP, shareLaw_of_isProperLaw _ cut γ m' 0 hP']
  set μ := idGraph.derivationMeasure _ hP 0 with hμ
  set μ' := idGraph.derivationMeasure _ hP' 0 with hμ'
  have s1 : ∀ τ, μ {τ} = ENNReal.ofReal (Derivation.prob (faceRows (1 / 4) (1 / 2)) τ) := by
    intro τ
    rw [hμ, RootConditioning.derivationMeasure_singleton _ hP hs, hmQ]
  have s2 : ∀ τ, μ' {τ} = ENNReal.ofReal (Derivation.prob (faceRows (1 / 2) (1 / 4)) τ) := by
    intro τ
    rw [hμ', RootConditioning.derivationMeasure_singleton _ hP' hs', hmQ']
  by_cases hw : w = ['x', 'y', 'z']
  · have hd : Disjoint ({dUV 0 0} : Set (idGraph.Derivation 0)) {dUV 1 1} :=
      Set.disjoint_singleton.2 dUV_ne
    have hO : idBody.stringObs 0 w = {dUV 0 0} ∪ {dUV 1 1} := by rw [hw, stringObs_xyz]; rfl
    rw [hO, measure_union hd (Set.to_countable _).measurableSet,
      measure_union hd (Set.to_countable _).measurableSet, s1, s1, s2, s2, prob_faceRows_dUV,
      prob_faceRows_dUV, prob_faceRows_dUV, prob_faceRows_dUV, ← ENNReal.ofReal_add,
      ← ENNReal.ofReal_add]
    · congr 1
      norm_num
    all_goals norm_num
  · rw [← Measure.tsum_indicator_apply_singleton μ _ (Set.to_countable _).measurableSet,
      ← Measure.tsum_indicator_apply_singleton μ' _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun τ => ?_
    by_cases hτ : τ ∈ idBody.stringObs 0 w
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, s1, s2]
      congr 1
      have hy : idBody.yield τ = w := (BodyAssignment.mem_stringObs _).1 hτ
      rcases eq_dUV_or_dUm_or_dmV τ with ⟨k, l, rfl⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
      · rw [prob_faceRows_dUV, prob_faceRows_dUV]
        fin_cases k <;> fin_cases l
        · exact absurd (hy.symm.trans (by decide)) hw
        · norm_num
        · norm_num
        · exact absurd (hy.symm.trans (by decide)) hw
      · have h0 : ∀ u v : ℝ, faceRows u v 0 ⟨1, by decide⟩ = 0 := fun u v => faceRows_zero u v _
        rw [prob_dUm, prob_dUm, h0, h0, zero_mul, zero_mul]
      · have h0 : ∀ u v : ℝ, faceRows u v 0 ⟨2, by decide⟩ = 0 := fun u v => faceRows_zero u v _
        rw [prob_dmV, prob_dmV, h0, h0, zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ]

end StringIdentificationWitness

end PricedGrammars
