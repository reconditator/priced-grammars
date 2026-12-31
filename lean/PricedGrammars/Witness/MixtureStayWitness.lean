/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.MixtureContextFree
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.DerivationLaw.BranchingProcess.MixtureMasses
import PricedGrammars.StructureChange.LiftBaseLawWitness

/-!
# Mixing two pricings on the one-rule stay-exit component gives no derivation law

On the one-rule cyclic component `S → ⟨S⟩ | a` (`RigidSelfLoopWitness.skeleton`: the production
`true` stays, the production `false` exits) no production has two references, so the sibling
argument of `Skeleton.exists_siblingMutualInfo_mix_pos` never applies. The arithmetic mixture of the
derivation laws of two distinct drawn row assignments, with weight `λ ∈ (0, 1)`, is nevertheless the
law of no proper row assignment: under every proper row assignment the chain of `k` stays carries
the geometric mass `q^k(1 − q)`, `q` the stay probability, so the masses of the chains with `0`,
`1`, `2` stays satisfy `μ(1)² = μ(0)μ(2)`, while for the mixture
`ν(0)ν(2) − ν(1)² = λ(1 − λ)(1 − q_P)(1 − q_Q)(q_P − q_Q)² > 0`.

## Main results

* `RigidSelfLoopWitness.noTwoDiffering_and_no_posteriorFactor` — on the stay-exit rule, two row
  tables with different stay probabilities satisfy `NoTwoDiffering` and have no posterior factor.
* `RigidSelfLoopWitness.not_exists_mixtureLaw_singleton_eq_prob` — by
  `Skeleton.exists_mixtureLaw_singleton_eq_prob_iff` the mixture of their laws, with weight in
  `(0, 1)`, has the masses of no proper assignment when both tables are proper, strictly positive
  and subcritical.
* `RigidSelfLoopWitness.mixture_stay_not_singleton_eq_prob` — every production of the skeleton
  has at most one reference; and for every two distinct drawn row assignments `P`, `Q` (pricing
  outputs at any charge and share vector, or drawn rows of cut pricings) and every `λ ∈ (0, 1)`,
  the measure
  `λ·μ_P + (1 − λ)·μ_Q` on the derivations from the rule gives, at every proper row assignment
  `Q'`, some derivation a mass other than its mass under `Q'`.

## Modeling decisions

* **The skeleton is the witness grammar `RigidSelfLoopWitness.skeleton`**; its derivations are the
  chains `BlockLift.chainDeriv k`, built on a skeleton with the same fields.
* **The mixture is a measure named by a formula** on whole derivations,
  `ENNReal.ofReal λ • μ_P + ENNReal.ofReal (1 − λ) • μ_Q`; no row of either assignment is changed.
* **`Q'` ranges over every proper row assignment**, and its law is read by the masses
  `ENNReal.ofReal (τ.prob Q')`, so no convention for rows that are not subcritical enters.

## Scope

* This is a single witness grammar, showing that mixtures fail to be laws of proper rows
  also where no production has two references; it is not a statement about every skeleton.
* In `mixture_stay_not_singleton_eq_prob` `P` and `Q` are assumed drawn (hence strictly positive and
  subcritical) and distinct; nothing is claimed about mixtures of arbitrary proper row assignments.

## Tags

witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace RigidSelfLoopWitness

open Skeleton

/-- **The mixture of two pricings on the stay-exit component is the law of no proper row
assignment.** Every production of `RigidSelfLoopWitness.skeleton` has at most one reference, and
for every two distinct drawn row assignments `P`, `Q` and every `λ ∈ (0, 1)`, the mixture
`λ·μ_P + (1 − λ)·μ_Q` of their derivation laws from the rule has the masses of no proper row
assignment `Q'`, critical ones included; the route is the geometric identity `μ(1)² = μ(0)μ(2)` on
the chains with `0`, `1`, `2` stays. -/
theorem mixture_stay_not_singleton_eq_prob :
    (∀ p : skeleton.Production (), ∑ S, skeleton.mult () p S ≤ 1) ∧
    ∀ P Q : skeleton.ProdFun, Skeleton.IsDrawnRows skeleton P → Skeleton.IsDrawnRows skeleton Q →
      ∀ (hPp : skeleton.IsProperLaw P) (hQp : skeleton.IsProperLaw Q), P ≠ Q →
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ Q' : skeleton.ProdFun, skeleton.IsProperLaw Q' →
        ¬ ∀ τ : skeleton.Derivation (),
          (ENNReal.ofReal lam • skeleton.derivationMeasure P hPp () +
            ENNReal.ofReal (1 - lam) • skeleton.derivationMeasure Q hQp ()) {τ} =
              ENNReal.ofReal (τ.prob Q') := by
  refine ⟨fun p => ?_, fun P Q hP hQ hPp hQp hPQ lam hlam Q' hQ'p heq => ?_⟩
  · cases p <;> simp
  -- the chains of `k` stays, with their likelihoods
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → skeleton.Derivation (), ∀ (Q₀ : skeleton.ProdFun) (k : ℕ),
      (τ k).prob Q₀ = Q₀ () true ^ k * Q₀ () false :=
    ⟨BlockLift.chainDeriv, BlockLift.prob_chainDeriv⟩
  -- the rows of a proper assignment
  have hrow : ∀ {Q₀ : skeleton.ProdFun}, skeleton.IsProperLaw Q₀ → Q₀ () false = 1 - Q₀ () true :=
    fun {Q₀} hQ₀ => by
      have h := hQ₀.2 ()
      simp only [Fintype.sum_bool] at h
      linarith
  have hmass : ∀ {Q₀ : skeleton.ProdFun} (hQ₀ : skeleton.IsProperLaw Q₀),
      skeleton.IsSubcriticalLaw Q₀ → ∀ k : ℕ,
        skeleton.derivationMeasure Q₀ hQ₀ () {τ k} =
          ENNReal.ofReal (Q₀ () true ^ k * (1 - Q₀ () true)) := fun {Q₀} hQ₀ hsub k => by
    rw [RootConditioning.derivationMeasure_singleton _ hQ₀ hsub, ← hrow hQ₀]
    exact congrArg ENNReal.ofReal (hτ Q₀ k)
  set a := P () true
  set b := Q () true
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have ha0 : 0 < a := hPpos () true
  have hb0 : 0 < b := hQpos () true
  have ha1 : 0 < 1 - a := hrow hPp ▸ hPpos () false
  have hb1 : 0 < 1 - b := hrow hQp ▸ hQpos () false
  have hab : a ≠ b := by
    intro h
    apply hPQ
    funext R p
    cases R
    cases p
    · rw [hrow hPp, hrow hQp]
      exact congrArg (1 - ·) h
    · exact h
  obtain ⟨hl0, hl1⟩ := hlam
  -- the mixture's chain masses
  set x : ℕ → ℝ := fun k => lam * (a ^ k * (1 - a)) + (1 - lam) * (b ^ k * (1 - b)) with hx
  have hxnn : ∀ k, 0 ≤ x k := fun k => by
    simp only [hx]; positivity
  have hν : ∀ k : ℕ,
      (ENNReal.ofReal lam • skeleton.derivationMeasure P hPp () +
        ENNReal.ofReal (1 - lam) • skeleton.derivationMeasure Q hQp ())
          {τ k} = ENNReal.ofReal (x k) := fun k => by
    rw [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.smul_apply,
      hmass hPp (Skeleton.isSubcriticalLaw_of_isDrawnRows hP),
      hmass hQp (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ), smul_eq_mul, smul_eq_mul,
      ← ENNReal.ofReal_mul hl0.le, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  set c := Q' () true
  have hc0 : 0 ≤ c := hQ'p.1 () true
  have hc1 : 0 ≤ 1 - c := hrow hQ'p ▸ hQ'p.1 () false
  have hk : ∀ k : ℕ, x k = c ^ k * (1 - c) := fun k => by
    have h := (hν k).symm.trans (heq (τ k))
    rw [hτ, hrow hQ'p] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (hxnn k) (by positivity)).1 h
  have hgeo : x 1 ^ 2 = x 0 * x 2 := by rw [hk 0, hk 1, hk 2]; ring
  have hgap : x 0 * x 2 - x 1 ^ 2 = lam * (1 - lam) * (1 - a) * (1 - b) * (a - b) ^ 2 := by
    simp only [hx]; ring
  have hpos : 0 < lam * (1 - lam) * (1 - a) * (1 - b) * (a - b) ^ 2 := by
    have : 0 < (a - b) ^ 2 := by positivity [sub_ne_zero.2 hab]
    have : 0 < 1 - lam := by linarith
    positivity
  linarith

/-- **The stay-exit rule fails the posterior-factor criterion at two different stay rows.** For two
row tables with `P(stay) ≠ Q(stay)` on `RigidSelfLoopWitness.skeleton`: no production has two
differing references (`NoTwoDiffering`) and no posterior factor `κ` exists at the rule. -/
theorem noTwoDiffering_and_no_posteriorFactor {P Q : skeleton.ProdFun}
    (hne : P () true ≠ Q () true) :
    NoTwoDiffering P Q ∧ ¬ ∃ κ : Unit → ℝ, IsPosteriorFactor P Q () κ := by
  have hrd : ReachesDiffer P Q () := ⟨(), .refl, true, hne⟩
  refine ⟨fun R p x y _ _ => ?_, ?_⟩
  · have hm : ∀ q : skeleton.Production R, skeleton.mult R q () ≤ 1 := fun q => by
      cases R; cases q <;> simp
    obtain ⟨S, i⟩ := x
    obtain ⟨T, j⟩ := y
    cases S; cases T
    have : Subsingleton (Fin (skeleton.mult R p ())) := Fin.subsingleton_iff_le_one.2 (hm p)
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  · rintro ⟨κ, hpos, h1, hstep⟩
    have hk := h1 hrd
    have hst := hstep () true () hrd hrd (by simp)
    rw [hk] at hst
    by_cases hQ : Q () true = 0
    · simp [hQ] at hst
    · have : P () true = Q () true := by
        field_simp at hst
        linarith
      exact hne this
/-- **No proper assignment has the masses of the mixture**, critical ones included, by
`Skeleton.exists_mixtureLaw_singleton_eq_prob_iff` and the failure of the posterior-factor
criterion: proper, strictly positive, subcritical `P`, `Q` on the stay-exit rule with
`P(stay) ≠ Q(stay)` and `λ ∈ (0,1)`. -/
theorem not_exists_mixtureLaw_singleton_eq_prob {P Q : skeleton.ProdFun}
    (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (hQp : skeleton.IsProperLaw Q) (hQpos : skeleton.IsPositiveLaw Q)
    (hQsub : skeleton.IsSubcriticalLaw Q) (hne : P () true ≠ Q () true) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ A : skeleton.ProdFun, skeleton.IsProperLaw A ∧
        ∀ τ, mixtureLaw P Q hPp hQp () lam {τ} = ENNReal.ofReal (τ.prob A) := by
  rw [exists_mixtureLaw_singleton_eq_prob_iff hPp hPpos hPsub hQp hQpos hQsub (fun _ => .refl) hlam]
  exact fun h => (noTwoDiffering_and_no_posteriorFactor hne).2 h.2

end RigidSelfLoopWitness

end PricedGrammars
