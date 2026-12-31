/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.TemperedCounts
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.ImageLaw

/-!
# Witness: an annealed round can lift the abscissa of convergence above its own exponent

The annealed round at the exponent `θ` starts above the abscissa of convergence of every
observation's constrained grammar and never lowers the tempered fit, whose value after the round is
read in `EReal`. The value `+∞` occurs: on `s → ⟨s⟩b | ⟨s⟩c | a`, at the law with rows
`(1/9, 1/9, 7/9)`, for the observation that says nothing (every derivation from `s`) and at
`θ = 1/2`, the round returns the law with rows `(1/3, 1/3, 1/3)`. The powered sum of the first law
at `θ` is `Σ_n 2ⁿ·9^{−n/2}·√(7/9)`, a convergent geometric series; that of the second is
`Σ_n 2ⁿ·3^{−(n+1)/2}`, which diverges.

## Main definitions

* `AnnealedRoundExponentWitness.graph` — the grammar `s → ⟨s⟩b | ⟨s⟩c | a`.
* `AnnealedRoundExponentWitness.rowsBefore`, `AnnealedRoundExponentWitness.rowsAfter` — the rows
  `(1/9, 1/9, 7/9)` and `(1/3, 1/3, 1/3)`.

## Main results

* `AnnealedRoundExponentWitness.exists_isShareVector_chart_eq` — at every positive charge exactly
  one share vector prices to the first rows.
* `AnnealedRoundExponentWitness.annealedRound_lifts_exponent` — for all observation data each of
  whose observations is every derivation, recognised by any automata, at every positive charge and
  from every base share vector: before the round the abscissa of convergence of every constrained
  grammar is below `1/2` and the powered sum at `1/2` is finite; the round at `1/2` prices to the
  second rows; after it every abscissa is above `1/2`, the powered sum at `1/2` is infinite.
* `AnnealedRoundExponentWitness.annealedRound_exponent_theory` — the same with the data shown to
  exist, the powered masses of the observations and the tempered fit.

## Modeling decisions

* **The observation** is the set of all derivations from `s`, so its constrained grammar draws the
  grammar's own law and the tempered counts are those of the escort of that law. The automata are
  any family recognising it; one with a single accepting state exists.
* **Skeletons as multiplicities.** The tokens `a`, `b`, `c` are not recorded: production `0` is
  `⟨s⟩b`, production `1` is `⟨s⟩c`, production `2` is `a`.
* The abscissae are compared with `1/2` through the orders `2/5` and `3/5`; their exact values
  `ln 2 / ln 9` and `ln 2 / ln 3` are not stated.

## Scope

One grammar, one law, one exponent. Nothing is said about how often a round lifts the abscissa, and
nothing about exponents `θ ≥ 1`, where every powered sum of the rows of a priced law is at most one
(`BatchCollision.poweredSum_le_one_of_isDrawnRows`).

## Tags

witness, annealed round, tempered fit, abscissa of convergence, discovery exponent
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace AnnealedRoundExponentWitness

open Skeleton

/-- **The witness grammar** `s → ⟨s⟩b | ⟨s⟩c | a`: productions `0` and `1` reference the rule once,
production `2` references nothing; every surcharge is zero. -/
abbrev graph : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p = 2 then 0 else 1
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The rows `(1/9, 1/9, 7/9)`. -/
noncomputable def rowsBefore : graph.ProdFun := fun _ p => if p = 2 then 7 / 9 else 1 / 9

/-- The rows `(1/3, 1/3, 1/3)`. -/
noncomputable def rowsAfter : graph.ProdFun := fun _ _ => 1 / 3

/-- The grammar `s → ⟨s⟩b | ⟨s⟩c | a` is productive. -/
theorem graph_productive : graph.Productive := fun _ =>
  .step (2 : Fin 3) fun _ h => absurd rfl h

/-- The grammar `s → ⟨s⟩b | ⟨s⟩c | a` is admissible from its one rule at every positive charge. -/
theorem graph_isAdmissibleGrammar {γ : graph.ProdFun} (hγ : graph.IsPositiveCharge γ) :
    graph.IsAdmissibleGrammar () γ :=
  ⟨fun _ => CountFlow.UsedReaches.refl, graph_productive, fun _ _ p => hγ _ p⟩

/-- On `s → ⟨s⟩b | ⟨s⟩c | a`, a sum over the productions has three terms. -/
theorem sum_row (f : Fin 3 → ℝ) : ∑ p : graph.Production (), f p = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- A row of positive entries that sum to one is a proper, positive, subcritical law on
`s → ⟨s⟩b | ⟨s⟩c | a`. -/
theorem law_facts {Q : graph.ProdFun} (h0 : ∀ p : Fin 3, 0 < Q () p)
    (h1 : Q () (0 : Fin 3) + Q () (1 : Fin 3) + Q () (2 : Fin 3) = 1) :
    graph.IsProperLaw Q ∧ graph.IsPositiveLaw Q ∧ graph.IsSubcriticalLaw Q := by
  refine ⟨⟨fun _ p => (h0 p).le, fun _ => (sum_row (Q ())).trans h1⟩, fun _ p => h0 p, ?_⟩
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (fun _ p => (h0 p).le) (d := fun _ => 1)
    (fun _ => one_pos) fun _ => ?_
  have h2 := h0 (2 : Fin 3)
  simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Fintype.sum_unique, mul_one]
  rw [show (∑ p : graph.Production (), Q () p * (graph.mult () p () : ℝ)) =
    Q () (0 : Fin 3) + Q () (1 : Fin 3) by
      rw [show (∑ p : graph.Production (), Q () p * (graph.mult () p () : ℝ)) = _ from
        Fin.sum_univ_three _]
      simp]
  linarith

/-- The rows `(1/9, 1/9, 7/9)` of the grammar `s → ⟨s⟩b | ⟨s⟩c | a` are proper, strictly positive
and subcritical. -/
theorem rowsBefore_facts : graph.IsProperLaw rowsBefore ∧ graph.IsPositiveLaw rowsBefore ∧
    graph.IsSubcriticalLaw rowsBefore := by
  refine law_facts (fun p => ?_) ?_
  · unfold rowsBefore
    split_ifs <;> norm_num
  · simp only [rowsBefore, Fin.isValue]
    norm_num [Fin.ext_iff]

/-- The rows `(1/3, 1/3, 1/3)` of the grammar `s → ⟨s⟩b | ⟨s⟩c | a` are proper, strictly positive
and subcritical. -/
theorem rowsAfter_facts : graph.IsProperLaw rowsAfter ∧ graph.IsPositiveLaw rowsAfter ∧
    graph.IsSubcriticalLaw rowsAfter :=
  law_facts (fun p => by unfold rowsAfter; norm_num) (by unfold rowsAfter; norm_num)

/-- **On `s → ⟨s⟩b | ⟨s⟩c | a`, at every positive charge exactly one share vector prices to the rows
`(1/9, 1/9, 7/9)`.** -/
theorem exists_isShareVector_chart_eq {γ : graph.ProdFun} (hγ : graph.IsPositiveCharge γ) :
    ∃! m : graph.ProdFun, graph.IsShareVector m ∧ graph.chart γ m = rowsBefore :=
  Skeleton.existsUnique_chart_eq_of_isSubcriticalLaw graph_productive
    rowsBefore_facts.1 rowsBefore_facts.2.1 rowsBefore_facts.2.2 hγ

/-- **The law before the round is, up to a constant, the square of the law after it.** Here the
grammar is `s → ⟨s⟩b | ⟨s⟩c | a`, and the rows are `(1/9, 1/9, 7/9)` before the round and
`(1/3, 1/3, 1/3)` after it. -/
theorem prob_rowsBefore_eq (τ : graph.Derivation ()) :
    τ.prob rowsBefore = 7 * τ.prob rowsAfter ^ 2 := by
  have key : ∀ {R : Unit} (τ : graph.Derivation R),
      τ.prob rowsBefore = 7 * τ.prob rowsAfter ^ 2 := by
    intro R τ
    induction τ with
    | @node R p ch ih =>
      obtain rfl : R = () := rfl
      rw [Derivation.prob_node, Derivation.prob_node]
      by_cases hp : p = (2 : Fin 3)
      · subst hp
        have he : IsEmpty (Σ S : Unit, Fin (graph.mult () (2 : Fin 3) S)) :=
          ⟨fun o => absurd o.2.isLt (Nat.not_lt_zero _)⟩
        rw [Fintype.prod_empty, Fintype.prod_empty]
        simp only [rowsBefore, rowsAfter, if_true]
        norm_num
      · have hm : ∀ S, graph.mult () p S = 1 := fun _ => if_neg hp
        set o₀ : Σ S : Unit, Fin (graph.mult () p S) := ⟨(), ⟨0, by rw [hm]; exact one_pos⟩⟩
        have ho : ∀ o : Σ S : Unit, Fin (graph.mult () p S), o = o₀ := by
          rintro ⟨⟨⟩, i⟩
          refine congrArg (Sigma.mk ()) (Fin.ext ?_)
          have h1 : (i : ℕ) < graph.mult () p () := i.isLt
          have h2 := hm ()
          change (i : ℕ) = 0
          omega
        rw [Fintype.prod_eq_single o₀ fun o h => absurd (ho o) h,
          Fintype.prod_eq_single o₀ fun o h => absurd (ho o) h, ih]
        simp only [rowsBefore, rowsAfter, if_neg hp]
        ring
  exact key τ

/-- The powered system of the grammar `s → ⟨s⟩b | ⟨s⟩c | a` at its one rule. -/
theorem poweredStep_eq (Q : graph.ProdFun) (k : ℝ) (Y : Unit → ℝ≥0∞) :
    graph.poweredStep Q k Y () = ENNReal.ofReal (Q () (0 : Fin 3)) ^ k * Y () +
      ENNReal.ofReal (Q () (1 : Fin 3)) ^ k * Y () + ENNReal.ofReal (Q () (2 : Fin 3)) ^ k := by
  rw [poweredStep_apply]
  refine (Fin.sum_univ_three _).trans ?_
  simp

/-- **Before the round the powered sum at `2/5` is finite.** Here the grammar is
`s → ⟨s⟩b | ⟨s⟩c | a`, and the rows before the round are `(1/9, 1/9, 7/9)`. -/
theorem poweredSum_rowsBefore_ne_top : graph.poweredSum rowsBefore (2 / 5) () ≠ ⊤ := by
  have hr : ENNReal.ofReal (1 / 9) ^ (2 / 5 : ℝ) ≤ ENNReal.ofReal (21 / 50) := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : ((1 / 9 : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) ≤ (21 / 50 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have hc : ENNReal.ofReal (7 / 9) ^ (2 / 5 : ℝ) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact ENNReal.rpow_le_one (by rw [ENNReal.ofReal_le_one]; norm_num) (by norm_num)
  have hY : graph.poweredStep rowsBefore (2 / 5) (fun _ => ENNReal.ofReal 7) ≤
      fun _ => ENNReal.ofReal 7 := by
    rintro ⟨⟩
    rw [poweredStep_eq]
    have e0 : rowsBefore () (0 : Fin 3) = 1 / 9 := if_neg (by decide)
    have e1 : rowsBefore () (1 : Fin 3) = 1 / 9 := if_neg (by decide)
    have e2 : rowsBefore () (2 : Fin 3) = 7 / 9 := if_pos rfl
    rw [e0, e1, e2]
    calc _ ≤ ENNReal.ofReal (21 / 50) * ENNReal.ofReal 7 +
          ENNReal.ofReal (21 / 50) * ENNReal.ofReal 7 + ENNReal.ofReal 1 := by gcongr
      _ = ENNReal.ofReal (21 / 50 * 7 + 21 / 50 * 7 + 1) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by norm_num)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (BatchCollision.poweredSum_le_of_poweredStep_le rowsBefore rowsBefore_facts.1 (by norm_num)
      hY ())

/-- **After the round the powered sum at `3/5` is infinite.** Here the grammar is
`s → ⟨s⟩b | ⟨s⟩c | a`, and the rows after the round are `(1/3, 1/3, 1/3)`. -/
theorem poweredSum_rowsAfter_eq_top : graph.poweredSum rowsAfter (3 / 5) () = ⊤ := by
  by_contra hne
  have hr : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 3) ^ (3 / 5 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : (1 / 2 : ℝ) ^ (5 : ℕ) ≤ ((1 / 3 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((1 / 3 : ℝ) ^ (3 / 5 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
  have hfix := congrFun (BatchCollision.poweredStep_poweredSum rowsAfter rowsAfter_facts.1
    (k := 3 / 5) (by norm_num)) ()
  rw [poweredStep_eq] at hfix
  set Y := graph.poweredSum rowsAfter (3 / 5) () with hY
  have e : ∀ p : Fin 3, rowsAfter () p = 1 / 3 := fun _ => rfl
  rw [e, e, e] at hfix
  have hhalf : ENNReal.ofReal (1 / 2) * Y + ENNReal.ofReal (1 / 2) * Y = Y := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h1 : Y + ENNReal.ofReal (1 / 2) ≤ Y := by
    calc Y + ENNReal.ofReal (1 / 2)
        = ENNReal.ofReal (1 / 2) * Y + ENNReal.ofReal (1 / 2) * Y + ENNReal.ofReal (1 / 2) := by
          rw [hhalf]
      _ ≤ _ := by gcongr
      _ = Y := hfix
  have h2 : Y < Y + ENNReal.ofReal (1 / 2) :=
    ENNReal.lt_add_right hne (by rw [Ne, ENNReal.ofReal_eq_zero]; norm_num)
  exact absurd h1 (not_le.2 h2)

/-- Before the round the discovery exponent is below `1/2`. Here the grammar is
`s → ⟨s⟩b | ⟨s⟩c | a`, and the rows before the round are `(1/9, 1/9, 7/9)`. -/
theorem discoveryExponent_rowsBefore_lt : graph.discoveryExponent rowsBefore () < 1 / 2 := by
  rw [discoveryExponent_eq]
  refine lt_of_le_of_lt (csInf_le ⟨0, fun _ h => h.1⟩
    ⟨by norm_num, poweredSum_rowsBefore_ne_top⟩) (by norm_num)

/-- After the round the discovery exponent is above `1/2`. Here the grammar is
`s → ⟨s⟩b | ⟨s⟩c | a`, and the rows after the round are `(1/3, 1/3, 1/3)`. -/
theorem lt_discoveryExponent_rowsAfter : 1 / 2 < graph.discoveryExponent rowsAfter () := by
  rw [discoveryExponent_eq]
  refine lt_of_lt_of_le (b := 3 / 5) (by norm_num) (le_csInf ⟨1, by norm_num, ?_⟩ ?_)
  · rw [poweredSum_eq]
    simp_rw [ENNReal.rpow_one]
    rw [tsum_ofReal_prob_eq_one rowsAfter_facts.1 rowsAfter_facts.2.2]
    exact ENNReal.one_ne_top
  · rintro β ⟨-, hβ⟩
    by_contra h
    refine hβ (top_le_iff.1 ?_)
    rw [← poweredSum_rowsAfter_eq_top]
    exact Skeleton.poweredSum_antitone_of_isProperLaw rowsAfter_facts.1 () (not_le.1 h).le

/-- The powered sum of the law before the round at `1/2` is finite. Here the grammar is
`s → ⟨s⟩b | ⟨s⟩c | a`, and the rows before the round are `(1/9, 1/9, 7/9)`. -/
theorem poweredSum_rowsBefore_half_ne_top : graph.poweredSum rowsBefore (1 / 2) () ≠ ⊤ :=
  ne_top_of_le_ne_top poweredSum_rowsBefore_ne_top
    (Skeleton.poweredSum_antitone_of_isProperLaw rowsBefore_facts.1 () (by norm_num))

/-- The powered sum of the law after the round at `1/2` is infinite. Here the grammar is
`s → ⟨s⟩b | ⟨s⟩c | a`, and the rows after the round are `(1/3, 1/3, 1/3)`. -/
theorem poweredSum_rowsAfter_half_eq_top : graph.poweredSum rowsAfter (1 / 2) () = ⊤ :=
  Skeleton.poweredSum_eq_top_of_lt_discoveryExponent (by norm_num) lt_discoveryExponent_rowsAfter

/-- **The constrained grammar of the observation that says nothing keeps the discovery exponent**,
at every share vector: its derivations carry the grammar's own masses. Here `γ` is a positive
charge, and the constraint accepts every derivation and is not refused. -/
theorem discoveryExponent_constrainedGrammar {γ m : graph.ProdFun} (hγ : graph.IsPositiveCharge γ)
    (hm : graph.IsShareVector m) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (𝒜 : graph.TreeAutomaton Q) (hO : {τ : graph.Derivation () | 𝒜.IsAcceptedBy τ} = Set.univ)
    (hs : ¬ 𝒜.IsConstrainRefused ()) :
    (𝒜.constrainedGrammar () hs).discoveryExponent (𝒜.conditionalRows () hs (graph.chart γ m))
        (𝒜.constrainedStart () hs) = graph.discoveryExponent (graph.chart γ m) () := by
  have hadm := graph_isAdmissibleGrammar hγ
  have hne : (Set.univ : Set (graph.Derivation ())).Nonempty := ⟨.node (2 : Fin 3) fun _ i =>
    absurd i.isLt (Nat.not_lt_zero _), trivial⟩
  obtain ⟨hP, -, hmass⟩ := TreeAutomaton.prob_conditionalRows_eq_div 𝒜 () γ m hadm hm hO hne
  have hone : graph.derivationMeasure (graph.chart γ m) hP () Set.univ = 1 := by
    have := isProbabilityMeasure_derivationMeasure hP
      (ChargedChartBijection.chart_mem graph_productive hγ hm).2.2 ()
    exact measure_univ
  have hsum : ∀ β : ℝ, (𝒜.constrainedGrammar () hs).poweredSum
      (𝒜.conditionalRows () hs (graph.chart γ m)) β (𝒜.constrainedStart () hs) =
        graph.poweredSum (graph.chart γ m) β () := fun β => by
    rw [poweredSum_eq, poweredSum_eq]
    refine (TreeAutomaton.tsum_eq_tsum_indicator_of_constrainedForget 𝒜 hO hne _
      (fun σ => ENNReal.ofReal (σ.prob (graph.chart γ m)) ^ β) fun t τ h => ?_).trans ?_
    · rw [(hmass t τ h).2, hone, ENNReal.toReal_one, div_one]
    · exact tsum_congr fun σ => Set.indicator_of_mem (Set.mem_univ σ) _
  rw [discoveryExponent_eq, discoveryExponent_eq]
  simp_rw [hsum]

/-- **The observation that says nothing exists and is recognised**: some observation data on
`s → ⟨s⟩b | ⟨s⟩c | a` have every derivation as each of their observations, and automata with one
state accept exactly those. -/
theorem exists_observationData_univ : ∃ d : graph.ObservationData (),
    (∀ i, (d.obs i).carrier = Set.univ) ∧
    ∃ 𝒜 : Fin d.size → graph.TreeAutomaton Unit,
      ∀ i, {τ | (𝒜 i).IsAcceptedBy τ} = (d.obs i).carrier := by
  have hne : (Set.univ : Set (graph.Derivation ())).Nonempty := ⟨.node (2 : Fin 3) fun _ i =>
    absurd i.isLt (Nat.not_lt_zero _), trivial⟩
  refine ⟨⟨1, fun _ => ⟨Set.univ, hne⟩, fun _ => 1, fun _ => one_pos, by simp⟩, fun _ => rfl,
    fun _ => ⟨fun _ _ _ => (), Finset.univ⟩, fun i => Set.eq_univ_of_forall fun τ => ?_⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1
    (TreeAutomaton.evalState_isSome (𝒜 := (⟨fun _ _ _ => (), Finset.univ⟩ :
      graph.TreeAutomaton Unit)) τ)
  exact ⟨q, Finset.mem_univ q, hq⟩

/-- **The square root of the law before the round, normalised, is the law after it.** Here the
grammar is `s → ⟨s⟩b | ⟨s⟩c | a`, and the rows are `(1/9, 1/9, 7/9)` before the round and
`(1/3, 1/3, 1/3)` after it. -/
theorem rpow_div_tsum_rowsBefore (τ : graph.Derivation ()) :
    ENNReal.ofReal (τ.prob rowsBefore) ^ (1 / 2 : ℝ) /
      ∑' σ : graph.Derivation (), ENNReal.ofReal (σ.prob rowsBefore) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (τ.prob rowsAfter) := by
  have h : ∀ σ : graph.Derivation (), ENNReal.ofReal (σ.prob rowsBefore) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt 7) * ENNReal.ofReal (σ.prob rowsAfter) := fun σ => by
    have h0 := Derivation.prob_nonneg rowsAfter_facts.1.1 σ
    rw [prob_rowsBefore_eq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq h0,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, tsum_ofReal_prob_eq_one rowsAfter_facts.1 rowsAfter_facts.2.2, mul_one,
    mul_comm, ENNReal.mul_div_cancel_right (by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity) ENNReal.ofReal_ne_top]

/-- **An annealed round lifts the abscissa of convergence above its exponent.** On
`s → ⟨s⟩b | ⟨s⟩c | a`, let `γ` be a positive charge, `m` the share vector pricing to the rows
`(1/9, 1/9, 7/9)`, `m⁰` a share vector, and observation data each of whose observations is every
derivation, recognised by automata `𝒜_i`, with positive charges on their constrained grammars. The
annealed round at `θ = 1/2` is entered with every constrained grammar's abscissa of convergence
below `1/2` and the powered sum at `1/2` finite. Its share vector `m⁺` prices to the rows
`(1/3, 1/3, 1/3)`; there every abscissa is above `1/2` and the powered sum at `1/2` is infinite; the
tempered fit is then `+∞` (`AnnealedRoundExponentWitness.annealedRound_exponent_theory`). -/
theorem annealedRound_lifts_exponent {decP : DecidableEq (Σ S : Unit, graph.Production S)}
    {γ m m0 : graph.ProdFun} (hγ : graph.IsPositiveCharge γ)
    (hm : graph.IsShareVector m) (hrows : graph.chart γ m = rowsBefore)
    (hm0 : graph.IsShareVector m0) (d : graph.ObservationData ())
    (hd : ∀ i, (d.obs i).carrier = Set.univ) {Q : Fin d.size → Type} [∀ i, Fintype (Q i)]
    [∀ i, DecidableEq (Q i)] [∀ i, Nonempty (Q i)] (𝒜 : ∀ i, graph.TreeAutomaton (Q i))
    (hO : ∀ i, {τ | (𝒜 i).IsAcceptedBy τ} = (d.obs i).carrier)
    (γ' : ∀ i, ((𝒜 i).constrainedGrammar ()
      (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).ProdFun)
    (hγ' : ∀ i, ((𝒜 i).constrainedGrammar ()
      (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).IsPositiveCharge
        (γ' i)) :
    (∀ i, ((𝒜 i).constrainedGrammar ()
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).discoveryExponent
        ((𝒜 i).conditionalRows ()
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i) (graph.chart γ m))
        ((𝒜 i).constrainedStart ()
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)) < 1 / 2) ∧
    graph.poweredSum (graph.chart γ m) (1 / 2) () ≠ ⊤ ∧
    graph.chart γ (graph.countSystemShares γ m0 (escortCountTable d 𝒜
        (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (graph.chart γ m)
          (1 / 2) γ')) = rowsAfter ∧
    (∀ i, 1 / 2 < ((𝒜 i).constrainedGrammar ()
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).discoveryExponent
        ((𝒜 i).conditionalRows ()
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i) rowsAfter)
        ((𝒜 i).constrainedStart ()
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i))) ∧
    graph.poweredSum rowsAfter (1 / 2) () = ⊤ := by
  have hadm := graph_isAdmissibleGrammar hγ
  have hO' : ∀ i, {τ | (𝒜 i).IsAcceptedBy τ} = Set.univ := fun i => (hO i).trans (hd i)
  have hbefore : ∀ i, ((𝒜 i).constrainedGrammar ()
      (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).discoveryExponent
        ((𝒜 i).conditionalRows ()
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i) (graph.chart γ m))
        ((𝒜 i).constrainedStart ()
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)) < 1 / 2 := fun i => by
    rw [discoveryExponent_constrainedGrammar hγ hm (𝒜 i) (hO' i), hrows]
    exact discoveryExponent_rowsBefore_lt
  refine ⟨hbefore, ?_, ?_, fun i => ?_, poweredSum_rowsAfter_half_eq_top⟩
  · rw [hrows]
    exact poweredSum_rowsBefore_half_ne_top
  · set N := escortCountTable d 𝒜 (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO)
      (graph.chart γ m) (1 / 2) γ' with hN
    obtain ⟨hmass, -, hlaw, -, hflow, hanch⟩ := TreeAutomaton.temperedCounts_theory (decP := decP)
      graph () γ m hadm hm d 𝒜 hO (1 / 2) (fun i => Or.inl (hbefore i)) γ' hγ'
    have huse : ∀ i, (𝒜 i).escortCopyUses ()
        (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i) (graph.chart γ m)
          (1 / 2) (γ' i) = fun R p => graph.treeLawVisitation rowsAfter () R * rowsAfter R p := by
      intro i
      obtain ⟨ν, -, hν, hc⟩ := hlaw i
      have hνeq : ν = graph.derivationMeasure rowsAfter rowsAfter_facts.1 () := by
        refine Measure.ext_of_singleton fun τ => ?_
        rw [hν τ, RootConditioning.derivationMeasure_singleton graph rowsAfter_facts.1
          rowsAfter_facts.2.2, hd i, hrows]
        simp only [Set.indicator_univ]
        exact rpow_div_tsum_rowsBefore τ
      funext R p
      rw [← hc R p, hνeq, expectedCountsUnder_derivationMeasure rowsAfter_facts.1
        rowsAfter_facts.2.2]
    have hNeq : N = fun R p => graph.treeLawVisitation rowsAfter () R * rowsAfter R p := by
      funext R p
      rw [hN]
      unfold escortCountTable
      simp_rw [huse, ← Finset.sum_mul]
      rw [d.weight_sum, one_mul]
    have hv : 0 < graph.treeLawVisitation rowsAfter () () :=
      lt_of_lt_of_le one_pos (one_le_treeLawVisitation_self rowsAfter_facts.1
        rowsAfter_facts.2.2)
    have hmassN : graph.ruleMass N () = graph.treeLawVisitation rowsAfter () () := by
      rw [ruleMass_apply, hNeq, ← Finset.mul_sum, rowsAfter_facts.1.2, mul_one]
    funext R p
    obtain rfl : R = () := rfl
    have h := (countSystemShares_of_anchored hadm false hm0 hflow hanch).2.2.1 () (by
      rw [hmassN]
      exact hv) p
    refine h.trans ?_
    rw [hmassN]
    change N () p / _ = _
    rw [hNeq]
    exact mul_div_cancel_left₀ _ hv.ne'
  · obtain ⟨m', ⟨hm', hrows'⟩, -⟩ := Skeleton.existsUnique_chart_eq_of_isSubcriticalLaw
      graph_productive rowsAfter_facts.1 rowsAfter_facts.2.1 rowsAfter_facts.2.2 hγ
    have h := discoveryExponent_constrainedGrammar hγ hm' (𝒜 i) (hO' i)
      (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)
    rw [hrows'] at h
    rw [h]
    exact lt_discoveryExponent_rowsAfter

/-- **The witness, read on the observations.** On `s → ⟨s⟩b | ⟨s⟩c | a`, at a positive charge `γ`
and a base share vector `m⁰`: exactly one share vector prices to the rows `(1/9, 1/9, 7/9)`;
observation data each of whose observations is every derivation exist and are recognised by
automata; and for all such data, automata and positive charges of their constrained grammars the
annealed round at `1/2` from that share vector is entered with every constrained grammar's abscissa
of convergence below `1/2` and every powered mass finite, prices to the rows `(1/3, 1/3, 1/3)`, and
leaves every abscissa above `1/2`, every powered mass infinite and the tempered fit `+∞`. -/
theorem annealedRound_exponent_theory {decP : DecidableEq (Σ S : Unit, graph.Production S)}
    {γ m0 : graph.ProdFun} (hγ : graph.IsPositiveCharge γ) (hm0 : graph.IsShareVector m0) :
    (∃! m : graph.ProdFun, graph.IsShareVector m ∧ graph.chart γ m = rowsBefore) ∧
    (∃ d : graph.ObservationData (), (∀ i, (d.obs i).carrier = Set.univ) ∧
      ∃ 𝒜 : Fin d.size → graph.TreeAutomaton Unit,
        ∀ i, {τ | (𝒜 i).IsAcceptedBy τ} = (d.obs i).carrier) ∧
    ∀ m : graph.ProdFun, graph.IsShareVector m → graph.chart γ m = rowsBefore →
      ∀ (d : graph.ObservationData ()), (∀ i, (d.obs i).carrier = Set.univ) →
      ∀ {Q : Fin d.size → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
        [∀ i, Nonempty (Q i)] (𝒜 : ∀ i, graph.TreeAutomaton (Q i))
        (hO : ∀ i, {τ | (𝒜 i).IsAcceptedBy τ} = (d.obs i).carrier)
        (γ' : ∀ i, ((𝒜 i).constrainedGrammar ()
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).ProdFun),
        (∀ i, ((𝒜 i).constrainedGrammar ()
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).IsPositiveCharge
            (γ' i)) →
        (∀ i, ((𝒜 i).constrainedGrammar ()
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).discoveryExponent
            ((𝒜 i).conditionalRows ()
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)
              (graph.chart γ m))
            ((𝒜 i).constrainedStart ()
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)) < 1 / 2 ∧
          ∑' τ, (d.obs i).carrier.indicator
            (fun σ => ENNReal.ofReal (σ.prob (graph.chart γ m)) ^ (1 / 2 : ℝ)) τ ≠ ⊤) ∧
        graph.chart γ (graph.countSystemShares γ m0 (escortCountTable d 𝒜
          (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO) (graph.chart γ m)
            (1 / 2) γ')) = rowsAfter ∧
        (∀ i, 1 / 2 < ((𝒜 i).constrainedGrammar ()
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)).discoveryExponent
            ((𝒜 i).conditionalRows ()
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i) rowsAfter)
            ((𝒜 i).constrainedStart ()
              (TreeAutomaton.not_isConstrainRefused_of_observationData d 𝒜 hO i)) ∧
          ∑' τ, (d.obs i).carrier.indicator
            (fun σ => ENNReal.ofReal (σ.prob rowsAfter) ^ (1 / 2 : ℝ)) τ = ⊤) ∧
        (((1 / 2 : ℝ)⁻¹ : ℝ) : EReal) * ∑ i, ((d.weight i : ℝ) : EReal) * ENNReal.log (∑' τ,
          (d.obs i).carrier.indicator
            (fun σ => ENNReal.ofReal (σ.prob rowsAfter) ^ (1 / 2 : ℝ)) τ) = ⊤ := by
  refine ⟨exists_isShareVector_chart_eq hγ, exists_observationData_univ,
    fun m hm hrows d hd Q _ _ _ 𝒜 hO γ' hγ' => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := annealedRound_lifts_exponent (decP := decP) hγ hm hrows hm0 d hd 𝒜
    hO γ' hγ'
  have hmass : ∀ (P : graph.ProdFun) i, ∑' τ, (d.obs i).carrier.indicator
      (fun σ => ENNReal.ofReal (σ.prob P) ^ (1 / 2 : ℝ)) τ = graph.poweredSum P (1 / 2) () :=
    fun P i => by
      rw [hd i, poweredSum_eq]
      simp only [Set.indicator_univ]
  refine ⟨fun i => ⟨h1 i, (hmass _ i).trans_ne h2⟩, h3, fun i => ⟨h4 i, (hmass _ i).trans h5⟩, ?_⟩
  have hpos : ∃ i : Fin d.size, i ∈ (Finset.univ : Finset (Fin d.size)) := by
    by_contra h
    have h0 : ∑ i, d.weight i = 0 := Finset.sum_eq_zero fun i hi => absurd ⟨i, hi⟩ h
    exact zero_ne_one (h0.symm.trans d.weight_sum)
  have hterm : ∀ i, ((d.weight i : ℝ) : EReal) * ENNReal.log (∑' τ, (d.obs i).carrier.indicator
      (fun σ => ENNReal.ofReal (σ.prob rowsAfter) ^ (1 / 2 : ℝ)) τ) = ⊤ := fun i => by
    rw [hmass, h5, ENNReal.log_top, EReal.coe_mul_top_of_pos (d.weight_pos i)]
  obtain ⟨i, hi⟩ := hpos
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.add_sum_erase _ _ hi,
    EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
      (Finset.sum_nonneg fun _ _ => le_top)), EReal.coe_mul_top_of_pos (by norm_num)]

end AnnealedRoundExponentWitness

end PricedGrammars
