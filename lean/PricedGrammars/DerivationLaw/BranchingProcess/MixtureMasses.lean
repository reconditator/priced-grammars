/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.MixtureContextFree
import PricedGrammars.DerivationLaw.BranchingProcess.SiblingIndependenceMasses
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ConditionedImport

/-!
# Which arithmetic mixtures of two pricings have the masses of proper rows

Take the arithmetic mixture `λ μ_P + (1-λ) μ_Q` of two derivation laws from `s`, with `λ ∈ (0,1)`.
Proper rows `A` have the mixture as their law when the mixture gives every derivation `τ` the mass
`A(τ)`, the product of the rows of `A` over the nodes of `τ`. This is asked of every proper `A`,
subcritical, critical or supercritical.

When `P` and `Q` are proper, strictly positive and subcritical and every rule is reachable from `s`,
every proper `A` that has the mixture as its law is subcritical. The masses of `A` sum to one from
`s`, hence from every rule, and its expected size from `s` is the mixture of two finite expected
sizes. So the criterion for the mixture to be the law of proper rows, and the uniqueness of these
rows, hold over all proper rows.

## Main results

* `Skeleton.mixtureLaw_singleton` — at proper subcritical `P`, `Q` and `λ ∈ [0,1]`, the mass of a
  derivation `τ` under the mixture is `λ P(τ) + (1-λ) Q(τ)`.
* `Skeleton.isSubcriticalLaw_of_mixtureLaw_singleton_eq_prob` — `P`, `Q` proper and
  subcritical, `P` strictly positive, every rule reachable from `s`: proper rows with the masses of
  the mixture are subcritical.
* `Skeleton.mixtureLaw_singleton_eq_prob_iff` — under the same hypotheses, having the masses of `A`
  is being the derivation measure of `A`.
* `Skeleton.exists_mixtureLaw_singleton_eq_prob_iff` — with `Q` strictly positive as well, some
  proper rows have the masses of the mixture exactly when no production has two references to rules
  of `D*` (the rules where the rows of `P` and `Q` differ, and those reaching one) and a posterior
  factor exists.
* `Skeleton.eq_mixAssignment_of_mixtureLaw_singleton_eq_prob` — under the hypotheses of the
  criterion, these rows are `Skeleton.mixAssignment`.

## Modeling decisions

* "Proper rows `A` have the measure `μ` as their law" is `μ {τ} = ENNReal.ofReal (τ.prob A)` at
  every derivation `τ` from `s`. The measure `Skeleton.derivationMeasure A hA s` satisfies this at
  subcritical rows and is the zero measure at all others.
* `Skeleton.mixtureLaw`, `D*` (`Skeleton.ReachesDiffer`), the two conditions
  (`Skeleton.NoTwoDiffering`, `Skeleton.IsPosteriorFactor`) and `Skeleton.mixAssignment` are those
  of the module `PricedGrammars.DerivationLaw.BranchingProcess.MixtureContextFree`.
* "Every rule is reachable from `s`" is `IsPreconditioned s`.

## Scope

The mixture is one of two laws. The statements on the criterion and on uniqueness assume that every
rule is reachable from `s`, and nothing is said here about rows at rules not reachable from `s`.

## Tags

arithmetic mixture, derivation law, critical law, supercritical law, uniqueness
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The mass of a derivation under the mixture of two derivation laws, at `λ ∈ [0, 1]`. Here `P` and
`Q` are proper and subcritical. -/
theorem mixtureLaw_singleton {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (τ : G.Derivation s) :
    mixtureLaw P Q hPp hQp s lam {τ} =
      ENNReal.ofReal (lam * τ.prob P + (1 - lam) * τ.prob Q) := by
  have hl1 : 0 ≤ 1 - lam := by linarith [hlam.2]
  rw [mixtureLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, RootConditioning.derivationMeasure_singleton G hPp hPsub,
    RootConditioning.derivationMeasure_singleton G hQp hQsub,
    ENNReal.ofReal_add (mul_nonneg hlam.1 (Derivation.prob_nonneg hPp.1 τ))
      (mul_nonneg hl1 (Derivation.prob_nonneg hQp.1 τ)),
    ENNReal.ofReal_mul hlam.1, ENNReal.ofReal_mul hl1]

/-- The mixture of two derivation laws is not the zero measure. Here `P` is proper and subcritical,
`Q` is proper, and `0 < λ < 1`. -/
theorem mixtureLaw_ne_zero {P Q : G.ProdFun} (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (hQp : G.IsProperLaw Q) {s : V} {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    mixtureLaw P Q hPp hQp s lam ≠ 0 := by
  have hprob := isProbabilityMeasure_derivationMeasure hPp hPsub s
  refine Measure.measure_univ_ne_zero.1 ?_
  rw [mixtureLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact (add_pos_of_pos_of_nonneg (ENNReal.ofReal_pos.2 hlam.1) zero_le).ne'

/-- **Proper rows with the masses of the mixture are subcritical.** Let `P`, `Q` be proper and
subcritical, `P` strictly positive, every rule reachable from `s`, and `λ ∈ (0,1)`. Proper rows that
give every derivation from `s` its mass under the mixture are subcritical. -/
theorem isSubcriticalLaw_of_mixtureLaw_singleton_eq_prob {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {s : V} (hpre : G.IsPreconditioned s) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {A : G.ProdFun} (hA : G.IsProperLaw A)
    (h : ∀ τ, mixtureLaw P Q hPp hQp s lam {τ} = ENNReal.ofReal (τ.prob A)) :
    G.IsSubcriticalLaw A := by
  have hl0 := hlam.1
  have hl1 : 0 < 1 - lam := by linarith [hlam.2]
  have hne : ∀ T : V, Nonempty (G.Derivation T) := fun T => by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have := tsum_ofReal_prob_eq_one hPp hPsub T
    rw [tsum_empty] at this
    exact zero_ne_one this
  have hof : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob A) =
      ENNReal.ofReal lam * ENNReal.ofReal (τ.prob P) +
        ENNReal.ofReal (1 - lam) * ENNReal.ofReal (τ.prob Q) := fun τ => by
    rw [← h, mixtureLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
      smul_eq_mul, RootConditioning.derivationMeasure_singleton G hPp hPsub,
      RootConditioning.derivationMeasure_singleton G hQp hQsub]
  have hApos : G.IsPositiveLaw A := by
    intro R p
    obtain ⟨c⟩ := exists_ctx hne (hpre R)
    let σ : G.Derivation R := .node p fun S _ => (hne S).some
    have h2 : 0 < (c.fill σ).prob A := by
      rw [← ENNReal.ofReal_pos, hof]
      exact add_pos_of_pos_of_nonneg (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hl0).ne'
        (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hPpos _)).ne') zero_le
    rw [Ctx.prob_fill, Derivation.prob_node] at h2
    exact lt_of_le_of_ne (hA.1 R p)
      (left_ne_zero_of_mul (right_ne_zero_of_mul h2.ne')).symm
  have hs : DerivationLaw.mass (G.rowsLaw A hA) s = 1 := by
    simp_rw [DerivationLaw.mass, weight_rowsLaw, hof]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      tsum_ofReal_prob_eq_one hPp hPsub, tsum_ofReal_prob_eq_one hQp hQsub, mul_one, mul_one,
      ← ENNReal.ofReal_add hl0.le hl1.le, add_sub_cancel, ENNReal.ofReal_one]
  have hall : ∀ T, DerivationLaw.mass (G.rowsLaw A hA) T = 1 := by
    intro T
    induction hpre T with
    | refl => exact hs
    | step _ p _ hm ih =>
      refine LawVisitation.mass_eq_one_of_production _ ih p ?_ hm
      rw [rowsLaw_productionLaw_apply]
      exact (ENNReal.ofReal_pos.2 (hApos _ p)).ne'
  refine isSubcriticalLaw_of_tsum_ofReal_prob_eq_one hpre hA hApos (fun T => ?_) ?_
  · simpa only [DerivationLaw.mass, weight_rowsLaw] using hall T
  · simp_rw [hof, mul_add]
    rw [ENNReal.tsum_add]
    simp_rw [mul_left_comm _ (ENNReal.ofReal _) _]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tsum_nodeCount_mul_ofReal_prob_ne_top hPp hPsub s),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (tsum_nodeCount_mul_ofReal_prob_ne_top hQp hQsub s)⟩

/-- **Having the masses of `A` is being the derivation measure of `A`**, for the mixture of two
proper subcritical laws `P`, `Q` with `P` strictly positive, every rule reachable from `s`,
`λ ∈ (0,1)` and proper rows `A`. At rows that are not subcritical both sides fail. -/
theorem mixtureLaw_singleton_eq_prob_iff {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hpre : G.IsPreconditioned s) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) {A : G.ProdFun}
    (hA : G.IsProperLaw A) :
    (∀ τ, mixtureLaw P Q hPp hQp s lam {τ} = ENNReal.ofReal (τ.prob A)) ↔
      mixtureLaw P Q hPp hQp s lam = G.derivationMeasure A hA s := by
  refine ⟨fun h => ?_, fun h => singleton_eq_prob_of_eq_derivationMeasure hA (fun h0 => ?_) h⟩
  · have hsub := isSubcriticalLaw_of_mixtureLaw_singleton_eq_prob hPp hPpos hPsub hQp hQsub hpre
      hlam hA h
    exact Measure.ext_of_singleton fun τ => by
      rw [h, RootConditioning.derivationMeasure_singleton G hA hsub]
  · exact mixtureLaw_ne_zero hPp hPsub hQp hlam h0

/-- **Which mixtures have the masses of proper rows.** For proper, strictly positive, subcritical
`P`, `Q`, every rule reachable from `s`, and `λ ∈ (0,1)`: some proper rows, subcritical or not, give
every derivation from `s` its mass under the mixture if and only if no production has two references
to rules of `D*` (the rules where the rows of `P` and `Q` differ, and those reaching one) and there
is a posterior factor. -/
theorem exists_mixtureLaw_singleton_eq_prob_iff {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hpre : G.IsPreconditioned s) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ A : G.ProdFun, G.IsProperLaw A ∧
        ∀ τ, mixtureLaw P Q hPp hQp s lam {τ} = ENNReal.ofReal (τ.prob A)) ↔
      NoTwoDiffering P Q ∧ ∃ κ : V → ℝ, IsPosteriorFactor P Q s κ := by
  rw [← mixture_isDerivationLaw_iff hPp hPpos hPsub hQp hQpos hQsub hpre hlam]
  exact exists_congr fun A => ⟨fun ⟨hA, h⟩ => ⟨hA, (mixtureLaw_singleton_eq_prob_iff hPp hPpos hPsub
    hQp hQsub hpre hlam hA).1 h⟩, fun ⟨hA, h⟩ => ⟨hA, (mixtureLaw_singleton_eq_prob_iff hPp hPpos
    hPsub hQp hQsub hpre hlam hA).2 h⟩⟩

/-- **Uniqueness of the rows with the masses of the mixture.** For proper, strictly positive,
subcritical `P`, `Q`, every rule reachable from `s`, `λ ∈ (0,1)`, no production with two references
to rules of `D*` (the rules where the rows of `P` and `Q` differ, and those reaching one) and a
posterior factor `κ`: proper rows, subcritical or not, that give every derivation from `s` its mass
under the mixture are `mixAssignment P Q lam κ`. -/
theorem eq_mixAssignment_of_mixtureLaw_singleton_eq_prob {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hpre : G.IsPreconditioned s) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (ha : NoTwoDiffering P Q) {κ : V → ℝ} (hb : IsPosteriorFactor P Q s κ) {A : G.ProdFun}
    (hA : G.IsProperLaw A)
    (h : ∀ τ, mixtureLaw P Q hPp hQp s lam {τ} = ENNReal.ofReal (τ.prob A)) :
    A = mixAssignment P Q lam κ :=
  eq_mixAssignment_of_mixture_eq hPp hPpos hPsub hQp hQpos hQsub hpre hlam ha hb hA
    ((mixtureLaw_singleton_eq_prob_iff hPp hPpos hPsub hQp hQsub hpre hlam hA).1 h)

end Skeleton

end PricedGrammars
