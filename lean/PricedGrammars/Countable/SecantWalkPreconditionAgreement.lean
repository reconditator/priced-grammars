/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Countable.SecantWalkActiveCharge

/-!
# The secant walk on the reachable rules is the grammar's own secant walk

On a countable skeleton with a start rule `s`, the rules reachable from `s` form the
preconditioned skeleton `G.precondition s`. A reference of a reachable rule is reachable, so the
secant walk of a pair `(x, x')` of vectors on `G`, started at a reachable rule, never leaves the
reach; and on the reach its kernel is the kernel of the secant walk of the pair read on the
reachable rules. This module proves that the two walks are one walk: from a reachable rule the
probability that the secant walk never stops is the same whether the walk is read on `G` or on
the preconditioned skeleton.

## Main results

* `NonnegKernel.pow_smul_apply_eq_restrict_of_noExit`,
  `NonnegKernel.harmonicPart_apply_eq_restrict_of_noExit` — for a kernel with no step out of a set
  `C`, the powers acting on a vector and the harmonic part read at a state of `C` are those of the
  kernel restricted to `C`.
* `PricedGrammars.CountableSkeleton.secantWalkKernel_precondition` — the kernel of the secant walk
  on the preconditioned skeleton, at the pair read on the reachable rules, is `G`'s kernel at the
  pair, entry by entry; `secantWalkKernel_eq_zero_of_reach` — from a reachable rule `G`'s kernel
  puts no mass off the reach.
* `PricedGrammars.CountableSkeleton.harmonicPart_secantWalkKernel_precondition` — at any pair of
  vectors, with no hypothesis, the harmonic part of the constant one under the two kernels agree at
  a reachable rule: the infimum over `n` of the mass of the `n`-th power is the same;
  `isSubstochastic_secantWalkKernel_precondition` — where `G`'s kernel is substochastic, so is the
  kernel on the preconditioned skeleton.
* `PricedGrammars.CountableSkeleton.secantWalkLaw_precondition_neverStops_eq` — if `G`'s kernel at
  the pair is substochastic, then from a reachable rule the secant walk on the preconditioned
  skeleton and the secant walk on `G` never stop with the same probability.
* `CountableSkeleton.secantWalkLaw_chargedLfp_neverStops_eq_of_isActiveCharge_of_isSubstochastic`
  — at a charge positive on the active productions, shares positive and finite on the reach, the
  least fixed point `Γ̄` and `x'` solved charges on the reach, and `G`'s kernel at `(Γ̄, x')`
  substochastic: from a reachable rule `R`, `G`'s own secant walk of `(Γ̄, x')` never stops with
  probability `1 − Γ̄(R)/x'(R)`.

## Modeling decisions

* The charge and the shares are read on the preconditioned skeleton as `fun R p => γ R.1 p` and
  `fun R p => m R.1 p`, the vectors as `x ∘ Subtype.val`, as in
  `PricedGrammars.Countable.SecantWalkActiveCharge`.
* "Never stops" is the event `{ω | ∀ n, ω n ≠ none}` of the path law; its probability is the
  harmonic part of the constant one under the kernel (`NonnegKernel.pathLaw_dirac_some_survives`).
* The path law `CountableSkeleton.secantWalkLaw` is the chain of the kernel only where the kernel
  is substochastic at every rule. On `G` this asks for the kernel at every rule, reachable or not;
  on the preconditioned skeleton it follows from `G`'s.

## Scope

* The path-law statements on `G` ask that `G`'s kernel at the pair be substochastic and that the
  rule type be countable. At a charge positive only on the active productions, with the pair solved
  only on the reach, `G`'s kernel of `(Γ̄, x')` is substochastic at every rule all the same, and the
  path-law statement without that hypothesis is
  `CountableSkeleton.secantWalkLaw_chargedLfp_neverStops_eq_of_isActiveCharge'`
  (`PricedGrammars.Countable.SecantWalkOnReach`).
* The equality is of the probability that the walk never stops; that the two path laws are one law
  on paths is in `PricedGrammars.Countable.SecantWalkOnReach`.

## Tags

secant walk, preconditioned skeleton, reachable rules, harmonic part, path law
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory

namespace NonnegKernel

variable {ι : Type*}

/-- **Powers of a kernel on a set it does not leave**: if no step of `K` leaves `C`, then at a
state of `C` the `n`-th power of `K` acting on `v` is the `n`-th power of the restriction of `K`
to `C` acting on `v` read on `C`. -/
theorem pow_smul_apply_eq_restrict_of_noExit {K : NonnegKernel ι} {C : Set ι}
    (hC : ∀ a b, a ∈ C → b ∉ C → K a b = 0) (v : ι → ℝ≥0∞) (n : ℕ) (i : C) :
    (K ^ n • v) i = ((K.restrict C) ^ n • fun j : C ↦ v j) i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_smul, mul_smul, smul_apply, smul_apply]
    rw [← tsum_subtype_eq_of_support_subset (s := C) fun j hj ↦ ?_]
    · exact tsum_congr fun j ↦ by rw [ih j, restrict_apply]
    · by_contra hjC
      exact hj (by simp [hC i j i.2 hjC])

/-- **The harmonic part on a set the kernel does not leave**: if no step of `K` leaves `C`, then
at a state of `C` the harmonic part of `v` under `K` is that of `v` read on `C` under the
restriction of `K` to `C`. -/
theorem harmonicPart_apply_eq_restrict_of_noExit {K : NonnegKernel ι} {C : Set ι}
    (hC : ∀ a b, a ∈ C → b ∉ C → K a b = 0) (v : ι → ℝ≥0∞) (i : C) :
    K.harmonicPart v i = (K.restrict C).harmonicPart (fun j : C ↦ v j) i := by
  rw [harmonicPart_apply, harmonicPart_apply]
  exact iInf_congr fun n ↦ pow_smul_apply_eq_restrict_of_noExit hC v n i

end NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {s : V}

/-- **The secant walk's kernel on the reachable rules** is `G`'s: at the pair read on the
reachable rules, the kernel of the preconditioned skeleton at `(R, S)` is `G`'s kernel at
`(R, S)`. -/
theorem secantWalkKernel_precondition (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x x' : V → ℝ≥0∞) (R S : {R : V // G.Reach s R}) :
    (G.precondition s).secantWalkKernel (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (x ∘ Subtype.val) (x' ∘ Subtype.val) R S =
      G.secantWalkKernel γ m x x' R S := by
  simp only [secantWalkKernel, NonnegKernel.doobTransform_apply, secantMap, meanMatrix_apply,
    secantRow, prodCharge_precondition, Function.comp_apply]
  congr 2

/-- From a rule reachable from `s`, `G`'s secant walk kernel puts no mass on a rule `s` does not
reach. -/
theorem secantWalkKernel_eq_zero_of_reach (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x x' : V → ℝ≥0∞) {R S : V} (hR : G.Reach s R)
    (hS : ¬ G.Reach s S) : G.secantWalkKernel γ m x x' R S = 0 := by
  have hm : ∀ p : G.Production R, G.mult R p S = 0 := fun p ↦ by
    by_contra hp
    exact hS (hR.tail ⟨p, hp⟩)
  simp [secantWalkKernel, NonnegKernel.doobTransform_apply, secantMap, meanMatrix_apply, hm]

/-- The kernel of the secant walk on the preconditioned skeleton is the restriction of `G`'s
kernel to the reachable rules. -/
theorem secantWalkKernel_precondition_eq_restrict (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x x' : V → ℝ≥0∞) :
    (G.precondition s).secantWalkKernel (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (x ∘ Subtype.val) (x' ∘ Subtype.val) =
      (G.secantWalkKernel γ m x x').restrict {R | G.Reach s R} := by
  funext R S
  exact secantWalkKernel_precondition γ m x x' R S

/-- **One walk, kernel form**: at any pair of vectors and any rule `R` reachable from `s`, the
harmonic part of the constant one under the secant walk's kernel on the preconditioned skeleton,
at `R`, is that under `G`'s kernel — the infimum over `n` of the mass of the `n`-th power from `R`
is the same. No hypothesis. -/
theorem harmonicPart_secantWalkKernel_precondition (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x x' : V → ℝ≥0∞) {R : V} (hR : G.Reach s R) :
    ((G.precondition s).secantWalkKernel (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (x ∘ Subtype.val) (x' ∘ Subtype.val)).harmonicPart 1 ⟨R, hR⟩ =
      (G.secantWalkKernel γ m x x').harmonicPart 1 R := by
  rw [secantWalkKernel_precondition_eq_restrict,
    NonnegKernel.harmonicPart_apply_eq_restrict_of_noExit (C := {R | G.Reach s R})
      (fun a b ha hb ↦ secantWalkKernel_eq_zero_of_reach γ m x x' ha hb) 1 ⟨R, hR⟩]
  rfl

/-- Where `G`'s secant walk kernel at a pair is substochastic, so is the kernel on the
preconditioned skeleton at the pair read on the reachable rules. -/
theorem isSubstochastic_secantWalkKernel_precondition {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x x' : V → ℝ≥0∞}
    (hK : (G.secantWalkKernel γ m x x').IsSubstochastic) :
    ((G.precondition s).secantWalkKernel (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (x ∘ Subtype.val) (x' ∘ Subtype.val)).IsSubstochastic := fun R ↦ by
  simp only [secantWalkKernel_precondition]
  exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans (hK R)

/-- **One walk**: if `G`'s secant walk kernel at the pair `(x, x')` is substochastic, then from a
rule `R` reachable from `s` the secant walk on the preconditioned skeleton, at the pair read on
the reachable rules, never stops with the same probability as `G`'s own secant walk from `R`. -/
theorem secantWalkLaw_precondition_neverStops_eq [Countable V]
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x x' : V → ℝ≥0∞}
    (hK : (G.secantWalkKernel γ m x x').IsSubstochastic) {R : V} (hR : G.Reach s R) :
    (G.precondition s).secantWalkLaw (fun R p => γ R.1 p) (fun R p => m R.1 p)
        (x ∘ Subtype.val) (x' ∘ Subtype.val) ⟨R, hR⟩ {ω | ∀ n, ω n ≠ none} =
      G.secantWalkLaw γ m x x' R {ω | ∀ n, ω n ≠ none} := by
  rw [secantWalkLaw_of_isSubstochastic (isSubstochastic_secantWalkKernel_precondition hK),
    secantWalkLaw_of_isSubstochastic hK, NonnegKernel.pathLaw_dirac_some_survives,
    NonnegKernel.pathLaw_dirac_some_survives]
  exact harmonicPart_secantWalkKernel_precondition γ m x x' hR

/-- **The gap as `G`'s own secant walk's survival, at a charge positive on the active
productions**: shares positive and finite on the reach, the least fixed point `Γ̄` a solved charge
on the reach of `s`, `x'` any solved charge on the reach, and `G`'s secant walk kernel at
`(Γ̄, x')` substochastic; from a rule `R` reachable from `s`, `G`'s secant walk of `(Γ̄, x')` never
stops with probability `1 − Γ̄(R)/x'(R)`. -/
theorem secantWalkLaw_chargedLfp_neverStops_eq_of_isActiveCharge_of_isSubstochastic [Countable V]
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hγ : G.IsActiveCharge s γ)
    (hm : ∀ R, G.Reach s R → ∀ p : G.Production R, 0 < m R p ∧ m R p ≠ ⊤)
    (hΓ : G.IsSolvedChargeOnReach s γ m (G.chargedLfp γ m)) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedChargeOnReach s γ m x')
    (hK : (G.secantWalkKernel γ m (G.chargedLfp γ m) x').IsSubstochastic) {R : V}
    (hR : G.Reach s R) :
    G.secantWalkLaw γ m (G.chargedLfp γ m) x' R {ω | ∀ n, ω n ≠ none} =
      1 - G.chargedLfp γ m R / x' R := by
  rw [← secantWalkLaw_precondition_neverStops_eq hK hR]
  exact secantWalkLaw_chargedLfp_neverStops_eq_of_isActiveCharge hγ hm hΓ hx' hR

end CountableSkeleton

end PricedGrammars
