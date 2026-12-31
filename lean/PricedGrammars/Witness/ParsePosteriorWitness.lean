/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.StructureChange.YieldImages
import PricedGrammars.Classical.Probability.ImportanceIdentity
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.StructureChange.YieldInformation
import PricedGrammars.StructureChange.YieldParseCount

/-!
# Parse posteriors on a two-parse grammar

On `s → ⟨A⟩ | ⟨B⟩ | c`, `A → a`, `B → a` (`ParsePosteriorWitness.postGraph` with
`ParsePosteriorWitness.postBody`) at the unit charge on the full arm, the word `a` has two parses.

* Equal shares give the rows `(1/4, 1/4, 1/2)` at `s` and the shares `(3/5, 3/5, 9/5)` give
  `(1/8, 1/8, 3/4)`; the two parse posteriors given `a` agree, and the divergence of the string laws
  equals the relative entropy of the laws, `½·ln(4/3)`: equality in data processing with an
  ambiguous grammar.
* The gated closed share vectors `(3/2, 0, 3/2)` and `(0, 3/2, 3/2)` at `s` each give a law on
  whose support the bodies are unambiguous, the two give the same string law, and they differ at
  the start rule, which is visited with positive probability: injectivity of the yield on the
  support of a law alone does not identify the shares. The relative entropy of the first law from
  the second is infinite and their string divergence is `0`; from the law at `(3/2, 3/2, 0)` both
  divergences are infinite and the parse posteriors given `c` differ.

## Main results

* `ParsePosteriorWitness.chart_unitCharge` — at the unit charge, a nonnegative family with shares
  `1` at `A`, `B` and shares adding up to `3` at `s` is a gated closed share vector, with its
  solved charges and drawn rows in closed form.
* `ParsePosteriorWitness.posterior_equality_theory` — the first item above.
* `ParsePosteriorWitness.support_injective_not_identified` — the second item above.
* `ParsePosteriorWitness.infinite_divergence_theory` — the two infinite divergences of that item.

## Modeling decisions

* Probabilities are pricing outputs: the solved charges are the fixed point of the charged
  operator (`Skeleton.chargedLfp`), the rows the chart at them, and a
  derivation's mass the product of its rows.
* The three derivations from `s` are enumerated by hand (`ParsePosteriorWitness.dA`,
  `ParsePosteriorWitness.dB`, `ParsePosteriorWitness.dc`).

## Scope

These are witnesses: every statement is about the named grammar at the unit charge on the full
arm and at the named share vectors.

## Tags

witness, parse posterior, data processing, identifiability, ambiguity
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace ParsePosteriorWitness

open Skeleton

/-- **The two-parse grammar**: rules `s = 0`, `A = 1`, `B = 2`; `s → ⟨A⟩ | ⟨B⟩ | c` (productions
`0`, `1`, `2`), `A → a`, `B → a`. -/
def postGraph : Skeleton (Fin 3) where
  Production R := Fin (![3, 1, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The bodies of the two-parse grammar** over the tokens `Char`: `s → ⟨A⟩` and `s → ⟨B⟩` read
their one reference, `s → c` reads `c`, `A → a` and `B → a` read `a`. -/
def postBody : postGraph.BodyAssignment Char where
  body {R} p := match R, p with
    | 0, ⟨0, _⟩ => ⟨[.ref ⟨1, ⟨0, by decide +revert⟩⟩], by decide +revert, by decide +revert⟩
    | 0, ⟨1, _⟩ => ⟨[.ref ⟨2, ⟨0, by decide +revert⟩⟩], by decide +revert, by decide +revert⟩
    | 0, ⟨2, _⟩ => ⟨[.token 'c'], by decide +revert, by decide +revert⟩
    | 1, ⟨0, _⟩ => ⟨[.token 'a'], by decide +revert, by decide +revert⟩
    | 2, ⟨0, _⟩ => ⟨[.token 'a'], by decide +revert, by decide +revert⟩

/-- The production `s → ⟨A⟩`. -/
def pA : postGraph.Production 0 := (0 : Fin 3)

/-- The production `s → ⟨B⟩` of the two-parse grammar. -/
def pB : postGraph.Production 0 := (1 : Fin 3)

/-- The production `s → c` of the two-parse grammar. -/
def pc : postGraph.Production 0 := (2 : Fin 3)

/-- The production `A → a` of the two-parse grammar. -/
def pAa : postGraph.Production 1 := (0 : Fin 1)

/-- The production `B → a` of the two-parse grammar. -/
def pBa : postGraph.Production 2 := (0 : Fin 1)

theorem mult_postGraph (R : Fin 3) (p : postGraph.Production R) (S : Fin 3) :
    postGraph.mult R p S = if (R = 0 ∧ (p : Fin (![3, 1, 1] R)).val = 0 ∧ S = 1) ∨
      (R = 0 ∧ (p : Fin (![3, 1, 1] R)).val = 1 ∧ S = 2) then 1 else 0 := rfl

theorem n_postGraph (R : Fin 3) : postGraph.n R = ![3, 1, 1] R := Fintype.card_fin _

theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : postGraph.Production 0 → M) :
    ∑ p, f p = f pA + f pB + f pc := Fin.sum_univ_three f

theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : postGraph.Production 1 → M) :
    ∑ p, f p = f pAa := Fin.sum_univ_one f

theorem sum_production_two {M : Type*} [AddCommMonoid M] (f : postGraph.Production 2 → M) :
    ∑ p, f p = f pBa := Fin.sum_univ_one f

/-- The productions of `A` and `B` in the two-parse grammar have no reference. -/
theorem isEmpty_ref {S : Fin 3} (hS : S ≠ 0) (q : postGraph.Production S) :
    IsEmpty (Σ T, Fin (postGraph.mult S q T)) :=
  ⟨fun x => by
    have h : postGraph.mult S q x.1 = 0 := by rw [mult_postGraph]; simp [hS]
    exact (h ▸ x.2).elim0⟩

/-- The derivation `S → a` of a rule `S ≠ 0` of the two-parse grammar by its production `q`. -/
def leafOf {S : Fin 3} (hS : S ≠ 0) (q : postGraph.Production S) : postGraph.Derivation S :=
  .node q fun T j => (isEmpty_ref hS q).elim ⟨T, j⟩

/-- Every derivation of a rule `S ≠ 0` of the two-parse grammar is the derivation by its production.
-/
theorem exists_eq_leafOf {S : Fin 3} (hS : S ≠ 0) (σ : postGraph.Derivation S) :
    ∃ q, σ = leafOf hS q := by
  cases σ with
  | node q ch =>
    refine ⟨q, ?_⟩
    rw [leafOf]
    congr 1
    funext T j
    exact (isEmpty_ref hS q).elim ⟨T, j⟩

/-- The rule referenced by a production of `s` in the two-parse grammar is `A` or `B`. -/
theorem ne_zero_of_ref {p : postGraph.Production 0} {S : Fin 3} (i : Fin (postGraph.mult 0 p S)) :
    S ≠ 0 := by
  rintro rfl
  have h : postGraph.mult 0 p 0 = 0 := by rw [mult_postGraph]; simp
  exact (h ▸ i).elim0

/-- The one production of a rule of the two-parse grammar other than `s`; at `s` the value is the
production `s → ⟨A⟩`. -/
def leafProd (S : Fin 3) : postGraph.Production S := ⟨0, by fin_cases S <;> decide⟩

/-- The derivation `s → ⟨A⟩ → a` of the two-parse grammar. -/
def dA : postGraph.Derivation 0 :=
  .node pA fun S i => leafOf (ne_zero_of_ref i) (leafProd S)

/-- The derivation `s → ⟨B⟩ → a` of the two-parse grammar. -/
def dB : postGraph.Derivation 0 :=
  .node pB fun S i => leafOf (ne_zero_of_ref i) (leafProd S)

/-- The derivation `s → c` of the two-parse grammar. -/
def dc : postGraph.Derivation 0 :=
  .node pc fun S i => leafOf (ne_zero_of_ref i) (leafProd S)

/-- Every derivation of a rule `S ≠ 0` of the two-parse grammar is the derivation by its one
production. -/
theorem eq_leafOf_leafProd {S : Fin 3} (hS : S ≠ 0) (σ : postGraph.Derivation S) :
    σ = leafOf hS (leafProd S) := by
  obtain ⟨q, rfl⟩ := exists_eq_leafOf hS σ
  congr 1
  obtain ⟨qv, hqv⟩ := q
  have h1 : ![3, 1, 1] S = 1 := by fin_cases S <;> simp_all
  exact Fin.ext (by simp only [leafProd]; omega)

theorem production_zero_cases (p : postGraph.Production 0) : p = pA ∨ p = pB ∨ p = pc := by
  change Fin 3 at p
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- **The derivations from `s`** in the two-parse grammar are `s → ⟨A⟩ → a`, `s → ⟨B⟩ → a` and
`s → c`. -/
theorem derivation_cases (τ : postGraph.Derivation 0) : τ = dA ∨ τ = dB ∨ τ = dc := by
  cases τ with
  | node p ch =>
    have hch : ch = fun S i => leafOf (ne_zero_of_ref i) (leafProd S) :=
      funext fun S => funext fun i => eq_leafOf_leafProd _ _
    subst hch
    rcases production_zero_cases p with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem dA_ne_dB : dA ≠ dB := fun h => absurd (congrArg Fin.val (Derivation.node.inj h).1)
  (by simp [pA, pB])

theorem dA_ne_dc : dA ≠ dc := fun h => absurd (congrArg Fin.val (Derivation.node.inj h).1)
  (by simp [pA, pc])

theorem dB_ne_dc : dB ≠ dc := fun h => absurd (congrArg Fin.val (Derivation.node.inj h).1)
  (by simp [pB, pc])

/-- In the two-parse grammar the parses of `a` are `s → ⟨A⟩ → a` and `s → ⟨B⟩ → a`. -/
theorem stringObs_a : postBody.stringObs 0 ['a'] = {dA, dB} := by
  ext τ
  simp only [BodyAssignment.mem_stringObs, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases derivation_cases τ with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h (by decide)
  · rintro (rfl | rfl) <;> rfl

/-- The one reference of `s → ⟨A⟩` in the two-parse grammar. -/
theorem eq_ref_A (x : Σ S, Fin (postGraph.mult 0 pA S)) : x = ⟨1, ⟨0, by decide⟩⟩ := by
  obtain ⟨S, iv, hiv⟩ := x
  obtain rfl | rfl | rfl : S = 0 ∨ S = 1 ∨ S = 2 := by fin_cases S <;> simp
  · simp [postGraph, pA] at hiv
  · obtain rfl : iv = 0 := by simp [postGraph, pA] at hiv; omega
    rfl
  · simp [postGraph, pA] at hiv

/-- The one reference of `s → ⟨B⟩` in the two-parse grammar. -/
theorem eq_ref_B (x : Σ S, Fin (postGraph.mult 0 pB S)) : x = ⟨2, ⟨0, by decide⟩⟩ := by
  obtain ⟨S, iv, hiv⟩ := x
  obtain rfl | rfl | rfl : S = 0 ∨ S = 1 ∨ S = 2 := by fin_cases S <;> simp
  · simp [postGraph, pB] at hiv
  · simp [postGraph, pB] at hiv
  · obtain rfl : iv = 0 := by simp [postGraph, pB] at hiv; omega
    rfl

theorem prob_leafOf {S : Fin 3} (hS : S ≠ 0) (Q : postGraph.ProdFun) (q : postGraph.Production S) :
    Derivation.prob Q (leafOf hS q) = Q S q :=
  Derivation.prob_node_of_mult_eq_zero Q q (fun T => by rw [mult_postGraph]; simp [hS]) _

theorem prob_dA (Q : postGraph.ProdFun) : Derivation.prob Q dA = Q 0 pA * Q 1 pAa := by
  have : Subsingleton (Σ S, Fin (postGraph.mult 0 pA S)) :=
    ⟨fun a b => (eq_ref_A a).trans (eq_ref_A b).symm⟩
  rw [dA, Derivation.prob_node, Fintype.prod_subsingleton _ ⟨1, ⟨0, by decide⟩⟩, prob_leafOf]
  rfl

theorem prob_dB (Q : postGraph.ProdFun) : Derivation.prob Q dB = Q 0 pB * Q 2 pBa := by
  have : Subsingleton (Σ S, Fin (postGraph.mult 0 pB S)) :=
    ⟨fun a b => (eq_ref_B a).trans (eq_ref_B b).symm⟩
  rw [dB, Derivation.prob_node, Fintype.prod_subsingleton _ ⟨2, ⟨0, by decide⟩⟩, prob_leafOf]
  rfl

theorem prob_dc (Q : postGraph.ProdFun) : Derivation.prob Q dc = Q 0 pc :=
  Derivation.prob_node_of_mult_eq_zero Q pc (fun T => by rw [mult_postGraph]; simp [pc]) _

/-- **The pricing of the two-parse grammar at the unit charge.** A nonnegative family `m` with
shares `1` at `A` and `B` and shares adding up to `3` at `s` is a gated closed share vector; with
`D = m(s → ⟨A⟩)/2 + m(s → ⟨B⟩)/2 + m(s → c)`, the solved charges are `3/D` at `s` and `1` at `A`,
`B`, and the rows at `s` are `m(s → ⟨A⟩)/(2D)`, `m(s → ⟨B⟩)/(2D)`, `m(s → c)/D`. -/
theorem chart_unitCharge (m : postGraph.ProdFun) (hm0 : ∀ R p, 0 ≤ m R p) (hA : m 1 pAa = 1)
    (hB : m 2 pBa = 1) (hs : m 0 pA + m 0 pB + m 0 pc = 3) :
    postGraph.IsGatedClosedShare m ∧
      postGraph.chart postGraph.unitCharge m 0 pA =
        m 0 pA / (2 * (m 0 pA / 2 + m 0 pB / 2 + m 0 pc)) ∧
      postGraph.chart postGraph.unitCharge m 0 pB =
        m 0 pB / (2 * (m 0 pA / 2 + m 0 pB / 2 + m 0 pc)) ∧
      postGraph.chart postGraph.unitCharge m 0 pc = m 0 pc / (m 0 pA / 2 + m 0 pB / 2 + m 0 pc) ∧
      postGraph.chart postGraph.unitCharge m 1 pAa = 1 ∧
      postGraph.chart postGraph.unitCharge m 2 pBa = 1 := by
  set D := m 0 pA / 2 + m 0 pB / 2 + m 0 pc with hD
  have hDpos : 0 < D := by
    have := hm0 0 pA; have := hm0 0 pB; have := hm0 0 pc
    linarith
  set Γ : Fin 3 → ℝ := ![3 / D, 1, 1] with hΓ
  have hR3 : ∀ R : Fin 3, R = 0 ∨ R = 1 ∨ R = 2 := by decide
  have hΓnn : ∀ R, 0 ≤ Γ R := fun R => by
    rcases hR3 R with rfl | rfl | rfl
    · exact div_nonneg (by norm_num) hDpos.le
    · simp [Γ]
    · simp [Γ]
  have hnorm : postGraph.IsShareNormalized m := by
    intro R
    rcases hR3 R with rfl | rfl | rfl
    · rw [sum_production_zero, n_postGraph]; simpa using hs
    · rw [sum_production_one, n_postGraph]; simpa using hA
    · rw [sum_production_two, n_postGraph]; simpa using hB
  have hmultA : ∀ S, (postGraph.mult 0 pA S : ℝ) = if S = 1 then 1 else 0 := fun S => by
    rw [mult_postGraph]; split_ifs <;> simp_all [pA]
  have hmultB : ∀ S, (postGraph.mult 0 pB S : ℝ) = if S = 2 then 1 else 0 := fun S => by
    rw [mult_postGraph]; split_ifs <;> simp_all [pB]
  have hmultc : ∀ S, (postGraph.mult 0 pc S : ℝ) = 0 := fun S => by
    rw [mult_postGraph]; simp [pc]
  have hmultR : ∀ R, R ≠ 0 → ∀ (q : postGraph.Production R) S, (postGraph.mult R q S : ℝ) = 0 :=
    fun R hR q S => by rw [mult_postGraph]; simp [hR]
  have hpcA : postGraph.prodCharge postGraph.unitCharge Γ pA = 2 := by
    simp only [prodCharge, unitCharge, hmultA, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    simp [Γ]; norm_num
  have hpcB : postGraph.prodCharge postGraph.unitCharge Γ pB = 2 := by
    simp only [prodCharge, unitCharge, hmultB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    simp [Γ]; norm_num
  have hpcc : postGraph.prodCharge postGraph.unitCharge Γ pc = 1 := by
    simp [prodCharge, unitCharge, hmultc]
  have hpcR : ∀ R, R ≠ 0 → ∀ q : postGraph.Production R,
      postGraph.prodCharge postGraph.unitCharge Γ q = 1 := fun R hR q => by
    simp [prodCharge, unitCharge, hmultR R hR q]
  have hstep : ∀ R (q : postGraph.Production R), postGraph.stepProdCharge Γ q =
      postGraph.prodCharge postGraph.unitCharge Γ q := fun R q => by
    simp [stepProdCharge, prodCharge, unitCharge, postGraph]
  have hphi : ∀ R, postGraph.chargedPhiAtShares postGraph.unitCharge m Γ R = Γ R := by
    intro R
    rcases hR3 R with rfl | rfl | rfl
    · rw [chargedPhiAtShares, n_postGraph, sum_production_zero, hpcA, hpcB, hpcc]
      simp only [Γ]
      norm_num
      have h2 : m 0 pA + m 0 pB + m 0 pc * 2 ≠ 0 := by
        have := hm0 0 pA; have := hm0 0 pB; have := hm0 0 pc
        linarith
      rw [hD]
      field_simp
    · rw [chargedPhiAtShares, n_postGraph, sum_production_one, hpcR 1 (by decide), hA]
      simp [Γ]
    · rw [chargedPhiAtShares, n_postGraph, sum_production_two, hpcR 2 (by decide), hB]
      simp [Γ]
  have hphi' : ∀ R, postGraph.PhiAtShares m Γ R = Γ R := fun R => by
    rw [← hphi R, PhiAtShares, chargedPhiAtShares]
    simp only [hstep]
  have hgate : postGraph.IsGatedClosedShare m :=
    IsGatedClosedShare.of_fixedPointAtShares hm0 hnorm hΓnn hphi'
  have hsolve : postGraph.chargedLfp postGraph.unitCharge m = Γ :=
    chargedLfp_eq_of_isNonnegFixedPoint_of_isClosedShare postGraph _
      (fun _ _ => one_pos) m ⟨hm0, hnorm⟩ hgate.productive ⟨hΓnn, hphi⟩
  have hchart : ∀ R (q : postGraph.Production R), postGraph.chart postGraph.unitCharge m R q =
      m R q * Γ R / ((postGraph.n R : ℝ) * postGraph.prodCharge postGraph.unitCharge Γ q) :=
    fun R q => by rw [chart_eq, hsolve]; rfl
  refine ⟨hgate, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hchart, hpcA, n_postGraph]
    simp only [Γ]
    norm_num
    field_simp
    ring
  · rw [hchart, hpcB, n_postGraph]
    simp only [Γ]
    norm_num
    field_simp
    ring
  · rw [hchart, hpcc, n_postGraph]
    simp only [Γ]
    norm_num
    field_simp
  · rw [hchart, hpcR 1 (by decide), n_postGraph, hA]
    simp [Γ]
  · rw [hchart, hpcR 2 (by decide), n_postGraph, hB]
    simp [Γ]

/-- **The two-parse grammar is admissible** at `s` and the unit charge. -/
theorem postGraph_isAdmissibleGrammar :
    postGraph.IsAdmissibleGrammar 0 postGraph.unitCharge where
  preconditioned := by
    intro R
    rcases (show R = 0 ∨ R = 1 ∨ R = 2 by decide +revert) with rfl | rfl | rfl
    · exact CountFlow.UsedReaches.refl
    · exact reach_of_reach_of_mult_ne_zero postGraph CountFlow.UsedReaches.refl pA (by decide)
    · exact reach_of_reach_of_mult_ne_zero postGraph CountFlow.UsedReaches.refl pB (by decide)
  productive := by
    have hleaf : ∀ R : Fin 3, R ≠ 0 → postGraph.IsProductive R := fun R hR =>
      IsProductive.step (leafProd R) fun S hS =>
        absurd (show postGraph.mult R _ S = 0 by rw [mult_postGraph]; simp [hR]) hS
    intro R
    by_cases hR : R = 0
    · subst hR
      exact IsProductive.step pc fun S hS => absurd (by rw [mult_postGraph]; simp [pc]) hS
    · exact hleaf R hR
  activeCharge := fun _ _ _ => one_pos

/-- At a gated closed share vector of the two-parse grammar, the priced law of the full arm at the
unit charge gives each derivation the product of its rows. -/
theorem shareLaw_singleton_eq {m : postGraph.ProdFun} (hm : postGraph.IsGatedClosedShare m)
    (τ : postGraph.Derivation 0) :
    postGraph.shareLaw false postGraph.unitCharge m 0 {τ} =
      ENNReal.ofReal (Derivation.prob (postGraph.chart postGraph.unitCharge m) τ) := by
  obtain ⟨hP, -, hsub, -⟩ := drawnChart_gated_safe postGraph_isAdmissibleGrammar false hm
  rw [shareLaw_of_isProperLaw _ false _ m 0 hP, RootConditioning.derivationMeasure_singleton _ hP
    hsub]
  rfl

/-- **The words of the two-parse grammar**: `a` with parses `s → ⟨A⟩ → a`, `s → ⟨B⟩ → a`; `c`
with the parse `s → c`; every other word has none. -/
theorem stringObs_cases (w : List Char) :
    (w = ['a'] ∧ postBody.stringObs 0 w = {dA, dB}) ∨
      (w = ['c'] ∧ postBody.stringObs 0 w = {dc}) ∨ postBody.stringObs 0 w = ∅ := by
  by_cases ha : w = ['a']
  · subst ha
    exact Or.inl ⟨rfl, stringObs_a⟩
  by_cases hc : w = ['c']
  · subst hc
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    ext τ
    simp only [BodyAssignment.mem_stringObs, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases derivation_cases τ with rfl | rfl | rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rfl
    · rintro rfl; rfl
  · refine Or.inr (Or.inr ?_)
    ext τ
    simp only [BodyAssignment.mem_stringObs, Set.mem_empty_iff_false, iff_false]
    rcases derivation_cases τ with rfl | rfl | rfl
    · exact fun h => ha (h.symm.trans (show postBody.yield dA = ['a'] from rfl))
    · exact fun h => ha (h.symm.trans (show postBody.yield dB = ['a'] from rfl))
    · exact fun h => hc (h.symm.trans (show postBody.yield dc = ['c'] from rfl))

/-- The mass of the parses of `a` in the two-parse grammar: the masses of its two parses added. -/
theorem measure_stringObs_a (P : Measure (postGraph.Derivation 0)) :
    P (postBody.stringObs 0 ['a']) = P {dA} + P {dB} := by
  rw [stringObs_a, Set.insert_eq, measure_union (Set.disjoint_singleton.2 dA_ne_dB)
    (measurableSet_singleton _)]

/-- **Equality of string and derivation divergence with ambiguity.** On the two-parse grammar
`s → ⟨A⟩ | ⟨B⟩ | c`, `A → a`, `B → a` at the unit charge on the full arm: `a` has two parses; equal
shares give the rows `(1/4, 1/4, 1/2)` at `s` and the shares `(3/5, 3/5, 9/5)` give
`(1/8, 1/8, 3/4)`; the two parse posteriors given `a` agree; and the divergence of the string laws
equals the relative entropy of the laws, `½·ln(4/3)`. -/
theorem posterior_equality_theory :
    postBody.parseCount 0 ['a'] = 2 ∧
    postGraph.drawnChart false postGraph.unitCharge postGraph.equalShares 0 =
      ![1 / 4, 1 / 4, 1 / 2] ∧
    postGraph.drawnChart false postGraph.unitCharge
        (fun R p => if R = 0 ∧ p.val = 2 then 9 / 5 else if R = 0 then 3 / 5 else 1) 0 =
      ![1 / 8, 1 / 8, 3 / 4] ∧
    ProbabilityTheory.cond
        (postGraph.shareLaw false postGraph.unitCharge postGraph.equalShares 0)
        (postBody.stringObs 0 ['a']) =
      ProbabilityTheory.cond
        (postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 2 then 9 / 5 else if R = 0 then 3 / 5 else 1) 0)
        (postBody.stringObs 0 ['a']) ∧
    InformationTheory.discDiv
        (fun w => postGraph.shareLaw false postGraph.unitCharge
          postGraph.equalShares 0 (postBody.stringObs 0 w))
        (fun w => postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 2 then 9 / 5 else if R = 0 then 3 / 5 else 1) 0
          (postBody.stringObs 0 w)) =
      InformationTheory.discreteRelEntropy
        (postGraph.shareLaw false postGraph.unitCharge postGraph.equalShares 0)
        (postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 2 then 9 / 5 else if R = 0 then 3 / 5 else 1) 0) ∧
    InformationTheory.discreteRelEntropy
        (postGraph.shareLaw false postGraph.unitCharge postGraph.equalShares 0)
        (postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 2 then 9 / 5 else if R = 0 then 3 / 5 else 1) 0) =
      ENNReal.ofReal (Real.log (4 / 3) / 2) := by
  set m₂ : postGraph.ProdFun :=
    fun R p => if R = 0 ∧ p.val = 2 then 9 / 5 else if R = 0 then 3 / 5 else 1 with hm₂
  obtain ⟨hgE, hEA, hEB, hEc, hEAa, hEBa⟩ := chart_unitCharge postGraph.equalShares
    (fun _ _ => zero_le_one) rfl rfl (by simp [equalShares, unitCharge]; norm_num)
  have h2A : m₂ 0 pA = 3 / 5 := by simp [m₂, pA]
  have h2B : m₂ 0 pB = 3 / 5 := by simp [m₂, pB]
  have h2c : m₂ 0 pc = 9 / 5 := by simp [m₂, pc]
  obtain ⟨hg2, h2rA, h2rB, h2rc, h2Aa, h2Ba⟩ := chart_unitCharge m₂
    (fun R p => by simp only [m₂]; split_ifs <;> norm_num) (by simp [m₂]) (by simp [m₂])
    (by rw [h2A, h2B, h2c]; norm_num)
  have hE1 : ∀ R (q : postGraph.Production R), postGraph.equalShares R q = 1 := fun _ _ => rfl
  rw [hE1, hE1, hE1] at hEA hEB hEc
  rw [h2A, h2B, h2c] at h2rA h2rB h2rc
  norm_num at hEA hEB hEc h2rA h2rB h2rc
  have hadm := postGraph_isAdmissibleGrammar
  -- the masses of the three derivations under the two laws
  have mEA : postGraph.shareLaw false postGraph.unitCharge postGraph.equalShares 0 {dA} =
      ENNReal.ofReal (1 / 4) := by rw [shareLaw_singleton_eq hgE, prob_dA, hEA, hEAa, mul_one]
  have mEB : postGraph.shareLaw false postGraph.unitCharge postGraph.equalShares 0 {dB} =
      ENNReal.ofReal (1 / 4) := by rw [shareLaw_singleton_eq hgE, prob_dB, hEB, hEBa, mul_one]
  have mEc : postGraph.shareLaw false postGraph.unitCharge postGraph.equalShares 0 {dc} =
      ENNReal.ofReal (1 / 2) := by rw [shareLaw_singleton_eq hgE, prob_dc, hEc]
  have m2A : postGraph.shareLaw false postGraph.unitCharge m₂ 0 {dA} = ENNReal.ofReal (1 / 8) := by
    rw [shareLaw_singleton_eq hg2, prob_dA, h2rA, h2Aa, mul_one]
  have m2B : postGraph.shareLaw false postGraph.unitCharge m₂ 0 {dB} = ENNReal.ofReal (1 / 8) := by
    rw [shareLaw_singleton_eq hg2, prob_dB, h2rB, h2Ba, mul_one]
  have m2c : postGraph.shareLaw false postGraph.unitCharge m₂ 0 {dc} = ENNReal.ofReal (3 / 4) := by
    rw [shareLaw_singleton_eq hg2, prob_dc, h2rc]
  have hdA : dA ∈ postBody.stringObs 0 ['a'] := (rfl : postBody.yield dA = ['a'])
  have hdB : dB ∈ postBody.stringObs 0 ['a'] := (rfl : postBody.yield dB = ['a'])
  have hdc : dc ∉ postBody.stringObs 0 ['a'] := fun h =>
    absurd ((BodyAssignment.mem_stringObs _).1 h) (by decide)
  -- the parse posteriors given `a`
  have hcond : ProbabilityTheory.cond
        (postGraph.shareLaw false postGraph.unitCharge postGraph.equalShares 0)
        (postBody.stringObs 0 ['a']) =
      ProbabilityTheory.cond (postGraph.shareLaw false postGraph.unitCharge m₂ 0)
        (postBody.stringObs 0 ['a']) := by
    rw [Measure.ext_iff_singleton]
    intro x
    rcases derivation_cases x with rfl | rfl | rfl
    · rw [ProbabilityTheory.cond_singleton_of_mem _ hdA,
        ProbabilityTheory.cond_singleton_of_mem _ hdA,
        measure_stringObs_a, measure_stringObs_a, mEA, mEB, m2A, m2B,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · rw [ProbabilityTheory.cond_singleton_of_mem _ hdB,
        ProbabilityTheory.cond_singleton_of_mem _ hdB,
        measure_stringObs_a, measure_stringObs_a, mEA, mEB, m2A, m2B,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · rw [ProbabilityTheory.cond_singleton_of_not_mem _ hdc,
        ProbabilityTheory.cond_singleton_of_not_mem _ hdc]
  -- the relative entropy of the two laws
  have hKL : InformationTheory.discreteRelEntropy
      (postGraph.shareLaw false postGraph.unitCharge postGraph.equalShares 0)
      (postGraph.shareLaw false postGraph.unitCharge m₂ 0) =
        ENNReal.ofReal (Real.log (4 / 3) / 2) := by
    classical
    rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv,
      tsum_eq_sum (s := {dA, dB, dc}) fun τ hτ => absurd (by
        rcases derivation_cases τ with rfl | rfl | rfl <;> simp) hτ,
      Finset.sum_insert (by simp [dA_ne_dB, dA_ne_dc]), Finset.sum_insert (by simp [dB_ne_dc]),
      Finset.sum_singleton, mEA, mEB, mEc, m2A, m2B, m2c]
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      InformationTheory.klTerm_eq_ofReal (by norm_num) (by norm_num),
      InformationTheory.klTerm_eq_ofReal (by norm_num) (by norm_num)]
    have k1 : (0 : ℝ) ≤ 1 / 4 * Real.log (1 / 4 / (1 / 8)) - 1 / 4 + 1 / 8 :=
      InformationTheory.klReal_nonneg (by norm_num) (by norm_num)
    have k2 : (0 : ℝ) ≤ 1 / 2 * Real.log (1 / 2 / (3 / 4)) - 1 / 2 + 3 / 4 :=
      InformationTheory.klReal_nonneg (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_add k1 k2, ← ENNReal.ofReal_add k1 (add_nonneg k1 k2)]
    congr 1
    have h43 : Real.log (4 / 3) = Real.log 2 + Real.log (2 / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [h43]
    norm_num
    ring
  refine ⟨by rw [BodyAssignment.parseCount, stringObs_a, Set.encard_pair dA_ne_dB], ?_, ?_,
    hcond, ?_, hKL⟩
  · funext q
    rcases production_zero_cases q with rfl | rfl | rfl
    · rw [drawnChart_false, hEA]; rfl
    · rw [drawnChart_false, hEB]; rfl
    · rw [drawnChart_false, hEc]; rfl
  · funext q
    rcases production_zero_cases q with rfl | rfl | rfl
    · rw [drawnChart_false, h2rA]; rfl
    · rw [drawnChart_false, h2rB]; rfl
    · rw [drawnChart_false, h2rc]; rfl
  · refine (BodyAssignment.discDiv_stringObs_eq_iff 0 postBody _ _ _ _ hadm hadm false false hgE
      hg2 (by rw [hKL]; exact ENNReal.ofReal_ne_top)).2 fun w hw => ?_
    rcases stringObs_cases w with ⟨rfl, -⟩ | ⟨rfl, hO⟩ | hO
    · exact hcond
    · rw [hO, Measure.ext_iff_singleton]
      intro x
      by_cases hx : x = dc
      · subst hx
        rw [ProbabilityTheory.cond_singleton_of_mem _ (Set.mem_singleton dc),
          ProbabilityTheory.cond_singleton_of_mem _ (Set.mem_singleton dc), mEc, m2c,
          ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top,
          ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top]
      · rw [ProbabilityTheory.cond_singleton_of_not_mem _ (Set.mem_singleton_iff.not.2 hx),
          ProbabilityTheory.cond_singleton_of_not_mem _ (Set.mem_singleton_iff.not.2 hx)]
    · rw [hO, measure_empty] at hw
      exact absurd hw (lt_irrefl 0)

/-- **Injectivity on the support alone does not identify.** On the two-parse grammar
`s → ⟨A⟩ | ⟨B⟩ | c`, `A → a`, `B → a` at the unit charge on the full arm, the gated closed share
vectors `(3/2, 0, 3/2)` and `(0, 3/2, 3/2)` at `s` each give a law on whose support the bodies are
unambiguous, the two give the same string law, the start rule is visited with positive probability,
and they differ there. -/
theorem support_injective_not_identified :
    (postGraph.cutIf false).IsGatedClosedShare
        (fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1) ∧
    (postGraph.cutIf false).IsGatedClosedShare
        (fun R p => if R = 0 ∧ p.val = 0 then 0 else if R = 0 then 3 / 2 else 1) ∧
    postBody.UnambiguousOn 0 {τ | 0 < postGraph.shareLaw false
        postGraph.unitCharge
        (fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1) 0 {τ}} ∧
    postBody.UnambiguousOn 0 {τ | 0 < postGraph.shareLaw false
        postGraph.unitCharge
        (fun R p => if R = 0 ∧ p.val = 0 then 0 else if R = 0 then 3 / 2 else 1) 0 {τ}} ∧
    (∀ w : List Char,
      postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1) 0
          (postBody.stringObs 0 w) =
        postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 0 then 0 else if R = 0 then 3 / 2 else 1) 0
          (postBody.stringObs 0 w)) ∧
    0 < postGraph.shareLaw false postGraph.unitCharge
        (fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1) 0
        {τ | 0 < τ.visitCount 0} ∧
    (fun R (p : postGraph.Production R) =>
        if R = 0 ∧ p.val = 1 then (0 : ℝ) else if R = 0 then 3 / 2 else 1) 0 ≠
      (fun R (p : postGraph.Production R) =>
        if R = 0 ∧ p.val = 0 then (0 : ℝ) else if R = 0 then 3 / 2 else 1) 0 := by
  set m₁ : postGraph.ProdFun :=
    fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1 with hm₁
  set m₂ : postGraph.ProdFun :=
    fun R p => if R = 0 ∧ p.val = 0 then 0 else if R = 0 then 3 / 2 else 1 with hm₂
  have h1A : m₁ 0 pA = 3 / 2 := by simp [m₁, pA]
  have h1B : m₁ 0 pB = 0 := by simp [m₁, pB]
  have h1c : m₁ 0 pc = 3 / 2 := by simp [m₁, pc]
  have h2A : m₂ 0 pA = 0 := by simp [m₂, pA]
  have h2B : m₂ 0 pB = 3 / 2 := by simp [m₂, pB]
  have h2c : m₂ 0 pc = 3 / 2 := by simp [m₂, pc]
  obtain ⟨hg1, h1rA, h1rB, h1rc, h1Aa, h1Ba⟩ := chart_unitCharge m₁
    (fun R p => by simp only [m₁]; split_ifs <;> norm_num) (by simp [m₁]) (by simp [m₁])
    (by rw [h1A, h1B, h1c]; norm_num)
  obtain ⟨hg2, h2rA, h2rB, h2rc, h2Aa, h2Ba⟩ := chart_unitCharge m₂
    (fun R p => by simp only [m₂]; split_ifs <;> norm_num) (by simp [m₂]) (by simp [m₂])
    (by rw [h2A, h2B, h2c]; norm_num)
  rw [h1A, h1B, h1c] at h1rA h1rB h1rc
  rw [h2A, h2B, h2c] at h2rA h2rB h2rc
  norm_num at h1rA h1rB h1rc h2rA h2rB h2rc
  have p1A : postGraph.shareLaw false postGraph.unitCharge m₁ 0 {dA} = ENNReal.ofReal (1 / 3) := by
    rw [shareLaw_singleton_eq hg1, prob_dA, h1rA, h1Aa, mul_one]
  have p1B : postGraph.shareLaw false postGraph.unitCharge m₁ 0 {dB} = 0 := by
    rw [shareLaw_singleton_eq hg1, prob_dB, h1rB, zero_mul, ENNReal.ofReal_zero]
  have p1c : postGraph.shareLaw false postGraph.unitCharge m₁ 0 {dc} = ENNReal.ofReal (2 / 3) := by
    rw [shareLaw_singleton_eq hg1, prob_dc, h1rc]
  have p2A : postGraph.shareLaw false postGraph.unitCharge m₂ 0 {dA} = 0 := by
    rw [shareLaw_singleton_eq hg2, prob_dA, h2rA, zero_mul, ENNReal.ofReal_zero]
  have p2B : postGraph.shareLaw false postGraph.unitCharge m₂ 0 {dB} = ENNReal.ofReal (1 / 3) := by
    rw [shareLaw_singleton_eq hg2, prob_dB, h2rB, h2Ba, mul_one]
  have p2c : postGraph.shareLaw false postGraph.unitCharge m₂ 0 {dc} = ENNReal.ofReal (2 / 3) := by
    rw [shareLaw_singleton_eq hg2, prob_dc, h2rc]
  have hyAc : postBody.yield dA ≠ postBody.yield dc := by decide
  have hyBc : postBody.yield dB ≠ postBody.yield dc := by decide
  refine ⟨hg1, hg2, ?_, ?_, fun w => ?_, ?_, ?_⟩
  · intro τ hτ τ' hτ' hy
    simp only [Set.mem_ofPred_eq] at hτ hτ'
    rcases derivation_cases τ with rfl | rfl | rfl <;>
      rcases derivation_cases τ' with rfl | rfl | rfl
    all_goals first
      | rfl
      | (rw [p1B] at hτ; exact absurd hτ (lt_irrefl 0))
      | (rw [p1B] at hτ'; exact absurd hτ' (lt_irrefl 0))
      | exact absurd hy hyAc
      | exact absurd hy.symm hyAc
  · intro τ hτ τ' hτ' hy
    simp only [Set.mem_ofPred_eq] at hτ hτ'
    rcases derivation_cases τ with rfl | rfl | rfl <;>
      rcases derivation_cases τ' with rfl | rfl | rfl
    all_goals first
      | rfl
      | (rw [p2A] at hτ; exact absurd hτ (lt_irrefl 0))
      | (rw [p2A] at hτ'; exact absurd hτ' (lt_irrefl 0))
      | exact absurd hy hyBc
      | exact absurd hy.symm hyBc
  · rcases stringObs_cases w with ⟨rfl, -⟩ | ⟨rfl, hO⟩ | hO
    · rw [measure_stringObs_a, measure_stringObs_a, p1A, p1B, p2A, p2B, add_zero, zero_add]
    · rw [hO, p1c, p2c]
    · rw [hO, measure_empty, measure_empty]
  · have := isProbabilityMeasure_shareLaw_of_gated postGraph 0 postGraph_isAdmissibleGrammar
      false hg1
    rw [show {τ : postGraph.Derivation 0 | 0 < τ.visitCount 0} = Set.univ from
      Set.eq_univ_of_forall fun τ => Derivation.visitCount_root_pos τ, measure_univ]
    exact one_pos
  · intro h
    have := congrFun h pB
    rw [h1B, h2B] at this
    norm_num at this

/-- **At an infinite divergence the equality case says nothing of the posteriors.** On the two-parse
grammar `s → ⟨A⟩ | ⟨B⟩ | c`, `A → a`, `B → a` at the unit charge on the full arm: the laws at the
shares `(3/2, 0, 3/2)` and `(0, 3/2, 3/2)` have infinite relative entropy and equal string laws, so
string divergence `0`; the laws at `(3/2, 0, 3/2)` and `(3/2, 3/2, 0)` have both divergences
infinite, and their parse posteriors given `c` differ. -/
theorem infinite_divergence_theory :
    InformationTheory.discreteRelEntropy
        (postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1) 0)
        (postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 0 then 0 else if R = 0 then 3 / 2 else 1) 0) = ⊤ ∧
    InformationTheory.discDiv
        (fun w => postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1) 0
          (postBody.stringObs 0 w))
        (fun w => postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 0 then 0 else if R = 0 then 3 / 2 else 1) 0
          (postBody.stringObs 0 w)) = 0 ∧
    InformationTheory.discreteRelEntropy
        (postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1) 0)
        (postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 2 then 0 else if R = 0 then 3 / 2 else 1) 0) = ⊤ ∧
    InformationTheory.discDiv
        (fun w => postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1) 0
          (postBody.stringObs 0 w))
        (fun w => postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 2 then 0 else if R = 0 then 3 / 2 else 1) 0
          (postBody.stringObs 0 w)) = ⊤ ∧
    0 < postGraph.shareLaw false postGraph.unitCharge
        (fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1) 0
        (postBody.stringObs 0 ['c']) ∧
    ProbabilityTheory.cond
        (postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1) 0)
        (postBody.stringObs 0 ['c']) ≠
      ProbabilityTheory.cond
        (postGraph.shareLaw false postGraph.unitCharge
          (fun R p => if R = 0 ∧ p.val = 2 then 0 else if R = 0 then 3 / 2 else 1) 0)
        (postBody.stringObs 0 ['c']) := by
  obtain ⟨-, -, -, -, hstr, -, -⟩ := support_injective_not_identified
  set m₁ : postGraph.ProdFun :=
    fun R p => if R = 0 ∧ p.val = 1 then 0 else if R = 0 then 3 / 2 else 1 with hm₁
  set m₂ : postGraph.ProdFun :=
    fun R p => if R = 0 ∧ p.val = 0 then 0 else if R = 0 then 3 / 2 else 1 with hm₂
  set m₃ : postGraph.ProdFun :=
    fun R p => if R = 0 ∧ p.val = 2 then 0 else if R = 0 then 3 / 2 else 1 with hm₃
  have h1A : m₁ 0 pA = 3 / 2 := by simp [m₁, pA]
  have h1B : m₁ 0 pB = 0 := by simp [m₁, pB]
  have h1c : m₁ 0 pc = 3 / 2 := by simp [m₁, pc]
  have h2A : m₂ 0 pA = 0 := by simp [m₂, pA]
  have h2B : m₂ 0 pB = 3 / 2 := by simp [m₂, pB]
  have h2c : m₂ 0 pc = 3 / 2 := by simp [m₂, pc]
  have h3A : m₃ 0 pA = 3 / 2 := by simp [m₃, pA]
  have h3B : m₃ 0 pB = 3 / 2 := by simp [m₃, pB]
  have h3c : m₃ 0 pc = 0 := by simp [m₃, pc]
  obtain ⟨hg1, h1rA, -, h1rc, h1Aa, -⟩ := chart_unitCharge m₁
    (fun R p => by simp only [m₁]; split_ifs <;> norm_num) (by simp [m₁]) (by simp [m₁])
    (by rw [h1A, h1B, h1c]; norm_num)
  obtain ⟨hg2, h2rA, -, -, -, -⟩ := chart_unitCharge m₂
    (fun R p => by simp only [m₂]; split_ifs <;> norm_num) (by simp [m₂]) (by simp [m₂])
    (by rw [h2A, h2B, h2c]; norm_num)
  obtain ⟨hg3, -, -, h3rc, -, -⟩ := chart_unitCharge m₃
    (fun R p => by simp only [m₃]; split_ifs <;> norm_num) (by simp [m₃]) (by simp [m₃])
    (by rw [h3A, h3B, h3c]; norm_num)
  rw [h1A, h1B, h1c] at h1rA h1rc
  rw [h2A, h2B, h2c] at h2rA
  rw [h3A, h3B, h3c] at h3rc
  norm_num at h1rA h1rc h2rA h3rc
  have p1A : postGraph.shareLaw false postGraph.unitCharge m₁ 0 {dA} = ENNReal.ofReal (1 / 3) := by
    rw [shareLaw_singleton_eq hg1, prob_dA, h1rA, h1Aa, mul_one]
  have p1c : postGraph.shareLaw false postGraph.unitCharge m₁ 0 {dc} = ENNReal.ofReal (2 / 3) := by
    rw [shareLaw_singleton_eq hg1, prob_dc, h1rc]
  have p2A : postGraph.shareLaw false postGraph.unitCharge m₂ 0 {dA} = 0 := by
    rw [shareLaw_singleton_eq hg2, prob_dA, h2rA, zero_mul, ENNReal.ofReal_zero]
  have p3c : postGraph.shareLaw false postGraph.unitCharge m₃ 0 {dc} = 0 := by
    rw [shareLaw_singleton_eq hg3, prob_dc, h3rc, ENNReal.ofReal_zero]
  have hOc : postBody.stringObs 0 ['c'] = {dc} := by
    rcases stringObs_cases ['c'] with ⟨h, -⟩ | ⟨-, h⟩ | h
    · exact absurd h (by decide)
    · exact h
    · exact absurd (h ▸ (rfl : postBody.yield dc = ['c']) : dc ∈ (∅ : Set _)) (by simp)
  have top_of : ∀ {ι : Type} (a b : ι → ENNReal) (i : ι), a i ≠ 0 → a i ≠ ⊤ → b i = 0 →
      InformationTheory.discDiv a b = ⊤ := by
    intro ι a b i ha ha' hb
    refine ENNReal.tsum_eq_top_of_eq_top ⟨i, ?_⟩
    rw [hb, ENNReal.toReal_zero]
    exact InformationTheory.klTerm_of_pos_of_nonpos (ENNReal.toReal_pos ha ha') le_rfl
  have h1Ane : postGraph.shareLaw false postGraph.unitCharge m₁ 0 {dA} ≠ 0 := by
    rw [p1A]; simp
  have h1cne : postGraph.shareLaw false postGraph.unitCharge m₁ 0 {dc} ≠ 0 := by
    rw [p1c]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [InformationTheory.discreteRelEntropy_eq]
    exact top_of _ _ dA h1Ane (by rw [p1A]; exact ENNReal.ofReal_ne_top) p2A
  · rw [funext hstr]
    exact InformationTheory.discDiv_self_eq_zero _
  · rw [InformationTheory.discreteRelEntropy_eq]
    exact top_of _ _ dc h1cne (by rw [p1c]; exact ENNReal.ofReal_ne_top) p3c
  · exact top_of _ _ ['c'] (by simpa only [hOc] using h1cne)
      (by simp only [hOc, p1c]; exact ENNReal.ofReal_ne_top) (by simp only [hOc, p3c])
  · rw [hOc]
    exact pos_iff_ne_zero.2 h1cne
  · rw [hOc]
    intro h
    have h' := congrArg (fun μ => μ {dc}) h
    simp only [ProbabilityTheory.cond_singleton_of_mem _ (Set.mem_singleton dc), p3c, mul_zero,
      p1c] at h'
    rw [ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top] at h'
    exact one_ne_zero h'

end ParsePosteriorWitness

end PricedGrammars
