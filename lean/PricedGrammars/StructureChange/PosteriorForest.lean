/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.DerivationLaw.Enumeration.SizeEnumeration
public import PricedGrammars.Pricing.EscortRows
public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.Classical.Order.PredecessorCount
import PricedGrammars.DerivationLaw.Divergence.DivergenceTransport
import PricedGrammars.DerivationLaw.Enumeration.GlobalIndexRange
import PricedGrammars.DerivationLaw.Enumeration.ProbabilityOrderRank
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible
import PricedGrammars.StructureChange.ConstrainedRejectionLaw
import PricedGrammars.StructureChange.NamedLawInstancesConditional
import PricedGrammars.Sweep.Ramp.CounterLawDoors

/-!
# The enumeration of the posterior on the constrained forest

Let `G` be admissible with start `s` at a charge `γ`, `P` its pricing at a share vector `m`, and
`𝒜` a constraint automaton whose accepted set from `s` is a nonempty set `O`. CONSTRAIN by `𝒜` is
then not refused; the constrained grammar `G_𝒜` (`𝒜.constrainedGrammar s hs`, formed at the
witness `hs := 𝒜.not_isConstrainRefused_of_setOf_eq s hO hne` of that; it is preconditioned) carries
the conditional rows of `P`, the posterior, under which a derivation forgetting to `τ ∈ O` has
the mass `P(τ)/P(O)`. This module proves the facts about that posterior that read the forest: its
enumeration (the canonical order by size, the probability order and the certificate of the most
probable derivations). It also carries the bookkeeping that moves powered sums, escort rows and
geometric-mixture rows through preconditioning.

## Main results

* `Skeleton.TreeAutomaton.prob_conditionalRows_eq_div` — admissible `G`, share vector `m`,
  accepted set a nonempty `O`: `0 < P(O)` and a derivation of the constrained grammar forgetting
  to `τ` has `τ ∈ O` and conditional mass `P(τ)/P(O)`.
* `Skeleton.TreeAutomaton.isDrawnRows_conditionalRows` — admissible `G`, share vector `m`,
  CONSTRAIN by `𝒜` not refused: the conditional rows on the constrained grammar are drawn rows.
* `Skeleton.TreeAutomaton.tsum_eq_tsum_indicator_of_constrainedForget` — a sum over the
  constrained grammar's derivations of a quantity read through forgetting is a sum over `O`.
* `Skeleton.TreeAutomaton.exists_forget_constrainedForest` —
  `[Nonempty Q]`, accepted set a nonempty `O`: there is an injective map `F` from the derivations
  of `G_𝒜` to the derivations of `G` from `s` such that forgetting each `t` returns `some (F t)`,
  `F t ∈ O`, and every `σ ∈ O` is `F t` for some `t`.
* `Skeleton.TreeAutomaton.constrainedForest_enumeration_theory` — on `G_𝒜` at the
  posterior rows: the global index is injective, onto the initial segment (onto `ℕ` when there are
  infinitely many derivations), monotone in size and inverse to unranking; the posterior masses;
  the probability rank is injective, onto the same segment (onto `ℕ` when infinite), lists the
  more probable first; the certificate clauses of the bounded rank.
* `Skeleton.poweredSum_precondition`, `Skeleton.twoLawPoweredSum_precondition`,
  `Skeleton.discoveryExponent_precondition`, `Skeleton.restrictProdFun_escortRows`,
  `Skeleton.restrictProdFun_geometricMixtureRows` — powered sums, discovery exponents, escort rows
  and geometric-mixture rows are carried unchanged through preconditioning at any rule.

## Modeling decisions

* The accepted set is given as a set `O` with `{τ | 𝒜.IsAcceptedBy τ} = O`, nonempty; for a
  sentence it is the string observation
  (`TokenChecker.setOf_isAcceptedBy_sentenceChecker_eq_stringObs`).
* The posterior rows are `𝒜.conditionalRows s hs P` on `G_𝒜`; the derivations of `G_𝒜` from
  its start `𝒜.constrainedStart s hs` are forgotten by `constrainedForget`, which is
  `Option`-valued; the map onto `O` of `exists_forget_constrainedForest` is its value, given as an
  existential.
* Masses are `Derivation.prob`; `P(O)` is the derivation measure of `P` at `O`, read in `ℝ`.
* The probability order and its rank are `SizeEnumeration.ProbBefore` and
  `SizeEnumeration.probRank` (ties broken by the canonical order); the certificate is
  `SizeEnumeration.probRankUpTo` at a size bound.

## Scope

The statements on the posterior rows are for an automaton whose constraint is not refused, at an
admissible grammar and a share vector, on the pricing's own arm; those on preconditioning hold for
any skeleton and any rows. The enumeration statements concern the posterior rows only. The
forgetting map onto `O` needs `O` to be nonempty (otherwise the constraint is refused and no
constrained grammar is formed: `Skeleton.TreeAutomaton.constrained_admissible`); it is a bijection
of derivations and involves no law.

## Tags

posterior, constrained grammar, enumeration, k best, mixture, preconditioning, forgetting
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

section Transport

variable {W : Type*} [Fintype W]

/-- The powered sums of the preconditioned skeleton at the restricted rows are those of the
skeleton at every reachable rule. -/
theorem poweredSum_precondition (H : Skeleton W) (r : W) (Q : H.ProdFun) (β : ℝ)
    (S : H.reachSet r) :
    (H.precondition r).poweredSum (H.restrictProdFun r Q) β S = H.poweredSum Q β S.1 := by
  rw [poweredSum, poweredSum]
  simp_rw [← prob_preconditionCoarsening_forget]
  exact (Equiv.ofBijective _ (bijective_preconditionCoarsening_forget H r S)).tsum_eq
    (fun τ => ENNReal.ofReal (τ.prob Q) ^ β)

/-- The two-law powered sums of the preconditioned skeleton at the restricted rows are those of the
skeleton at every reachable rule. -/
theorem twoLawPoweredSum_precondition (H : Skeleton W) (r : W) (P Q : H.ProdFun) (α : ℝ)
    (S : H.reachSet r) :
    (H.precondition r).twoLawPoweredSum (H.restrictProdFun r P) (H.restrictProdFun r Q) α S =
      H.twoLawPoweredSum P Q α S.1 :=
  twoLawPoweredSum_eq_of_equiv
    (Equiv.ofBijective _ (bijective_preconditionCoarsening_forget H r S)).symm
    (fun τ => by
      rw [← prob_preconditionCoarsening_forget]
      exact congrArg _ ((Equiv.ofBijective _
        (bijective_preconditionCoarsening_forget H r S)).apply_symm_apply τ))
    (fun τ => by
      rw [← prob_preconditionCoarsening_forget]
      exact congrArg _ ((Equiv.ofBijective _
        (bijective_preconditionCoarsening_forget H r S)).apply_symm_apply τ)) α

/-- **The escort commutes with preconditioning**: the escort rows of `H`, read on its
preconditioning at `r`, are the escort rows of the preconditioning at the restricted rows. -/
theorem restrictProdFun_escortRows (H : Skeleton W) (r : W) (Q : H.ProdFun) (β : ℝ) :
    H.restrictProdFun r (H.escortRows Q β) =
      (H.precondition r).escortRows (H.restrictProdFun r Q) β := by
  funext R p
  simp only [escortRows, tiltProb, poweredSum_precondition]
  rw [prod_pow_precondition_mult H r R p (fun S => (H.poweredSum Q β S).toReal)]
  rfl

/-- **The geometric mixture commutes with preconditioning**: the geometric-mixture rows of `H`, read
on its preconditioning at `r`, are those of the preconditioning at the restricted rows. -/
theorem restrictProdFun_geometricMixtureRows (H : Skeleton W) (r : W) (P Q : H.ProdFun)
    (α : ℝ) :
    H.restrictProdFun r (H.geometricMixtureRows P Q α) =
      (H.precondition r).geometricMixtureRows (H.restrictProdFun r P) (H.restrictProdFun r Q)
        α := by
  funext R p
  simp only [geometricMixtureRows, twoLawPoweredSum_precondition]
  rw [prod_pow_precondition_mult H r R p (fun S => (H.twoLawPoweredSum P Q α S).toReal)]
  rfl

/-- The discovery exponent of the preconditioned skeleton at the restricted rows is that of the
skeleton, at every reachable rule. -/
theorem discoveryExponent_precondition (H : Skeleton W) (r : W) (Q : H.ProdFun)
    (S : H.reachSet r) :
    (H.precondition r).discoveryExponent (H.restrictProdFun r Q) S =
      H.discoveryExponent Q S.1 := by
  simp only [discoveryExponent, poweredSum_precondition]


end Transport

namespace TreeAutomaton

section ConditionalMasses

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q]


/-- CONSTRAIN by `𝒜` is not refused when its accepted set is a nonempty set `O`. -/
theorem not_isConstrainRefused_of_setOf_eq [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (s : V)
    {O : Set (G.Derivation s)} (hO : {τ | 𝒜.IsAcceptedBy τ} = O) (hne : O.Nonempty) :
    ¬ 𝒜.IsConstrainRefused s := by
  rw [(𝒜.constrained_admissible s).1, not_not]
  obtain ⟨τ, hτ⟩ := hne
  rw [← hO] at hτ
  exact ⟨τ, hτ⟩

/-- **Sums over the constrained grammar are sums over the accepted set**: when the accepted set of
the automaton `𝒜` from the start is a nonempty set `O`, a sum over the derivations of the
constrained grammar from its start of a quantity that depends only on the forgotten derivation is
the sum of that quantity over `O`. -/
theorem tsum_eq_tsum_indicator_of_constrainedForget [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    {s : V} {O : Set (G.Derivation s)} (hO : {τ | 𝒜.IsAcceptedBy τ} = O)
    (hne : O.Nonempty)
    (g : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
      (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) → ℝ≥0∞)
    (f : G.Derivation s → ℝ≥0∞)
    (hgf : ∀ t τ, 𝒜.constrainedForget s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) t = some τ →
      g t = f τ) :
    ∑' t, g t = ∑' σ, O.indicator f σ := by
  have hrefuse := not_isConstrainRefused_of_setOf_eq 𝒜 s hO hne
  have hsome := 𝒜.constrainedForget_isSome s hrefuse
  let F := fun t => Classical.choose (hsome t)
  have hF : ∀ t, 𝒜.constrainedForget s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) t = some (F
      t) :=
    fun t => (Classical.choose_spec (hsome t)).1
  have hFO : ∀ t, F t ∈ O := fun t => hO ▸ (Classical.choose_spec (hsome t)).2
  have hinj : Function.Injective F := fun t₁ t₂ h =>
    𝒜.constrainedForget_injective s _ (hF t₁) (h ▸ hF t₂)
  have hsurj : ∀ σ ∈ O, ∃ t, F t = σ := by
    intro σ hσ
    rw [← hO] at hσ
    obtain ⟨t, ht⟩ := 𝒜.exists_constrainedForget_eq s σ hσ
    exact ⟨t, Option.some_injective _ ((hF t).symm.trans ht)⟩
  rw [← hinj.tsum_eq (f := fun σ => O.indicator f σ)]
  · exact tsum_congr fun t => by rw [Set.indicator_of_mem (hFO t), hgf t _ (hF t)]
  · intro σ hσ
    by_contra hr
    exact hσ (Set.indicator_of_notMem (fun h => hr (by
      obtain ⟨t, ht⟩ := hsurj σ h
      exact ⟨t, ht⟩)) f)

/-- **Forgetting the constrained forest is a bijection onto the accepted set.**
For an automaton whose accepted set from `s` is a nonempty `O`, the derivations of the constrained
grammar `G_𝒜` from its start are forgotten by an injective map `F` onto `O`. -/
theorem exists_forget_constrainedForest [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (s : V) {O : Set (G.Derivation s)} (hO : {τ | 𝒜.IsAcceptedBy τ} = O) (hne : O.Nonempty) :
    ∃ F : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) →
        G.Derivation s,
      Function.Injective F ∧
      (∀ t, 𝒜.constrainedForget s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) t = some (F t) ∧
        F t ∈ O) ∧
      ∀ σ ∈ O, ∃ t, F t = σ := by
  have hr := 𝒜.not_isConstrainRefused_of_setOf_eq s hO hne
  choose F hF hacc using fun t => 𝒜.constrainedForget_isSome s hr t
  refine ⟨F, fun t₁ t₂ h => ?_, fun t => ⟨hF t, hO ▸ hacc t⟩, fun σ hσ => ?_⟩
  · exact 𝒜.constrainedForget_injective s _ (hF t₁) (h ▸ hF t₂)
  · rw [← hO] at hσ
    obtain ⟨t, ht⟩ := 𝒜.exists_constrainedForget_eq s σ hσ
    exact ⟨t, Option.some_inj.1 ((hF t).symm.trans ht)⟩

/-- **The conditional rows give each derivation its posterior mass**: at an admissible grammar with
pricing `P` at a share vector, when the accepted set of `𝒜` is a nonempty `O`, the mass of `O` is
positive and a derivation of the constrained grammar from its start forgetting to `τ` has `τ ∈ O`
and mass `P(τ)/P(O)` under the conditional rows. -/
theorem prob_conditionalRows_eq_div [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    {O : Set (G.Derivation s)} (hO : {τ | 𝒜.IsAcceptedBy τ} = O) (hne : O.Nonempty) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      0 < (G.derivationMeasure (G.chart γ m) hP s O).toReal ∧
      ∀ (t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
              hne))) (τ : G.Derivation s),
        𝒜.constrainedForget s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) t = some τ →
          τ ∈ O ∧ t.prob (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)
              (G.chart γ m)) =
            τ.prob (G.chart γ m) / (G.derivationMeasure (G.chart γ m) hP s O).toReal := by
  have hrefuse := not_isConstrainRefused_of_setOf_eq 𝒜 s hO hne
  obtain ⟨-, -⟩ := ((𝒜.constrained_admissible s).2 hrefuse).1
  obtain ⟨-, -, -, -, hQp, hQpos, hQsub, -⟩ :=
    TreeAutomaton.conditional_law_theory 𝒜 s γ m hadm hm hrefuse
  obtain ⟨hP, hcond⟩ := TreeAutomaton.prob_eq_cond_isAcceptedBy G s 𝒜 γ m hadm hm hrefuse
  have hγ1 : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
      hne)).IsPositiveCharge
      (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).unitCharge :=
    fun _ _ => one_pos
  have hchart := ChargedChartBijection.chart_chartInv hγ1 hQp hQpos hQsub
  have hsub : G.IsSubcriticalLaw (G.chart γ m) := (drawnChart_safe hadm false hm).2.2
  have hPpos : G.IsPositiveLaw (G.chart γ m) := (drawnChart_safe hadm false hm).2.1
  have hprob := isProbabilityMeasure_derivationMeasure hP hsub s
  have hpos : 0 < (G.derivationMeasure (G.chart γ m) hP s O).toReal := by
    obtain ⟨τ, hτ⟩ := hne
    refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.2 hτ))
    rw [RootConditioning.derivationMeasure_singleton _ hP hsub]
    exact ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hPpos τ)
  refine ⟨hP, hpos, fun t τ h => ?_⟩
  have hacc : 𝒜.IsAcceptedBy τ := by
    obtain ⟨τ₀, h₀, hacc₀⟩ := 𝒜.constrainedForget_isSome s hrefuse t
    rw [h₀] at h
    exact Option.some_injective _ h ▸ hacc₀
  have hτO : τ ∈ O := hO ▸ hacc
  refine ⟨hτO, ?_⟩
  have h1 := hcond _ hγ1 t τ h
  rw [hchart, ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hO,
    Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hτO),
    RootConditioning.derivationMeasure_singleton _ hP hsub] at h1
  have h2 := (congrArg ENNReal.toReal h1).symm.trans
    (ENNReal.toReal_ofReal (Derivation.prob_nonneg (fun _ _ => (hQpos _ _).le) t))
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg (fun _ _ => (hPpos _ _).le) τ)] at h2
  exact h2.symm.trans (inv_mul_eq_div _ _)

/-- **The posterior rows are drawn rows**: at an admissible grammar and a share vector, when
CONSTRAIN by `𝒜` is not refused, the conditional rows on the constrained grammar are drawn
rows. -/
theorem isDrawnRows_conditionalRows [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    Skeleton.IsDrawnRows (𝒜.constrainedGrammar s hrefuse)
      (𝒜.conditionalRows s hrefuse (G.chart γ m)) := by
  obtain ⟨-, -, -, -, hQp, hQpos, hQsub, -⟩ :=
    TreeAutomaton.conditional_law_theory 𝒜 s γ m hadm hm hrefuse
  exact isDrawnRows_of_laws hQp hQpos hQsub

end ConditionalMasses

/-- **Enumeration of the constrained forest at the posterior rows.** Let `G` be admissible with
start `s` at `γ`, `P` its pricing at the share vector `m`, and `𝒜` an automaton whose accepted set
is a nonempty `O`. On the preconditioned constrained grammar `G_𝒜`: the canonical order by size
enumerates its derivations with no gaps; a derivation of `G_𝒜` forgets to some `τ ∈ O` with
posterior mass `P(τ)/P(O)`; the probability order at the posterior rows is a bijection onto the
same initial segment, its first `k` positions are at least as probable as every later one, and
the certificate by a size bound and a tail bound locates the first `k` (and some size bound
always certifies them). -/
theorem constrainedForest_enumeration_theory {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (𝒜 : G.TreeAutomaton Q) {O : Set (G.Derivation s)} (hO : {τ | 𝒜.IsAcceptedBy τ} = O)
    (hne : O.Nonempty)
    (o : SizeEnumeration.EnumOrder (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s
        hO hne))) :
    Function.Injective (SizeEnumeration.globalIndex o :
        (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) →
          ℕ) ∧
    (Finite ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))) →
      Set.range (SizeEnumeration.globalIndex o :
          (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
            (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) →
            ℕ) =
        Set.Iio (Nat.card ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
            hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))))) ∧
    (Infinite ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))) →
      Function.Surjective (SizeEnumeration.globalIndex o :
        (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) →
          ℕ)) ∧
    (∀ t t' : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)),
      DerivationLaw.nodeCount t < DerivationLaw.nodeCount t' →
        SizeEnumeration.globalIndex o t < SizeEnumeration.globalIndex o t') ∧
    (∀ (i : ℕ) (t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
        hne)).Derivation
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))),
      SizeEnumeration.globalUnrank o
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))
          i = some t ↔
        SizeEnumeration.globalIndex o t = i) ∧
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ (t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
            (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)))
          (τ : G.Derivation s),
        𝒜.constrainedForget s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) t = some τ →
          τ ∈ O ∧
          t.prob (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
              m)) =
            τ.prob (G.chart γ m) / (G.derivationMeasure (G.chart γ m) hP s O).toReal) ∧
      Function.Injective (SizeEnumeration.probRank o
          (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) :
        (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) →
          ℕ) ∧
      (Finite ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))) →
        Set.range (SizeEnumeration.probRank o
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) :
            (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
              (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) →
              ℕ) =
          Set.Iio (Nat.card
            ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
              (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))))) ∧
      (Infinite ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))) →
        Function.Surjective (SizeEnumeration.probRank o
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) :
          (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
            (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) →
            ℕ)) ∧
      (∀ (k : ℕ) (t t' : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
          hne)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))),
        SizeEnumeration.probRank o
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) t <
          k →
        k ≤ SizeEnumeration.probRank o
            (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) t' →
        t'.prob (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
            m)) ≤
          t.prob (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
              m))) ∧
      ∃ hQ : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).IsProperLaw
          (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)),
        (∀ (L k : ℕ) (T' : ℝ),
          ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
              hne)).derivationMeasure
              (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) hQ
              (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))
              {t | L < DerivationLaw.nodeCount t}).toReal ≤ T' →
          k ≤ DerivationSizeCount.sizeCount
              (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))
            (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) L →
          (∀ t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
              (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)),
            DerivationLaw.nodeCount t ≤ L →
            SizeEnumeration.probRankUpTo o
                (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m))
                L t < k →
            T' < t.prob
              (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m))) →
          {t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
              (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)) |
              SizeEnumeration.probRank o
                (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m))
                t < k} =
            {t | DerivationLaw.nodeCount t ≤ L ∧
              SizeEnumeration.probRankUpTo o
                (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m))
                L t < k}) ∧
        ∀ k : ℕ, (k : ℕ∞) ≤
            ENat.card ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
                hne)).Derivation
              (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))) →
          ∃ L : ℕ, k ≤ DerivationSizeCount.sizeCount
              (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))
              (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))
              L ∧
            ∀ t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
                hne)).Derivation
                (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)),
              DerivationLaw.nodeCount t ≤ L →
              SizeEnumeration.probRankUpTo o
                  (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
                      m))
                  L t < k →
              ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
                  hne)).derivationMeasure
                  (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
                      m)) hQ
                  (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))
                  {t' | L < DerivationLaw.nodeCount t'}).toReal <
                t.prob
                  (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
                      m)) := by
  have hrefuse := not_isConstrainRefused_of_setOf_eq 𝒜 s hO hne
  obtain ⟨-, -, -, -, hQp, hQpos, hQsub, -⟩ :=
    TreeAutomaton.conditional_law_theory 𝒜 s γ m hadm hm hrefuse
  obtain ⟨hP, -, hmass⟩ := prob_conditionalRows_eq_div 𝒜 s γ m hadm hm hO hne
  have hfin : ∀ τ' : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
      hne)).Derivation
      (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)),
      Finite {x // SizeEnumeration.ProbBefore o
        (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) x τ'} :=
    SizeEnumeration.finite_probBefore hQp hQpos hQsub o
  refine ⟨SizeEnumeration.globalIndex_injective o _,
    fun _ => SizeEnumeration.range_globalIndex_eq_Iio o _,
    fun _ => SizeEnumeration.surjective_globalIndex o _,
    fun _ _ h => SizeEnumeration.globalIndex_lt_of_nodeCount_lt o h,
    fun i t => SizeEnumeration.globalUnrank_eq_some_iff o _ i t, hP,
    fun t τ h => hmass t τ h,
    SizeEnumeration.injective_probRank hQp hQpos hQsub o,
    fun _ => @Order.range_natCard_eq_Iio _ _
      (SizeEnumeration.isStrictTotalOrder_probBefore o _ _) _,
    fun h => SizeEnumeration.surjective_probRank hQp hQpos hQsub o h,
    fun k t t' hk hk' => ?_, hQp,
    fun _ _ _ hT hk hbeat => SizeEnumeration.setOf_probRank_lt_eq hQp hQpos hQsub o hT hk hbeat,
    fun _ hk => SizeEnumeration.exists_certifying_size hQp hQpos hQsub o _ hk⟩
  by_contra hlt
  push Not at hlt
  have := @Order.natCard_lt_natCard _ _
    (SizeEnumeration.isStrictTotalOrder_probBefore o _ _) hfin _ _ (Or.inl hlt :
      SizeEnumeration.ProbBefore o _ t' t)
  change SizeEnumeration.probRank o _ t' < SizeEnumeration.probRank o _ t at this
  omega

end TreeAutomaton

end Skeleton

end PricedGrammars
