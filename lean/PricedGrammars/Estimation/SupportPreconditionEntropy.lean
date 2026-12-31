/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.Estimation.ChargeInferenceSupport
import PricedGrammars.Pricing.ImportedLawSupport
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.Sweep.Ramp.CounterLawDoors

/-!
# The entropy of a proper law on its masked, preconditioned support

A proper law `Q` on a skeleton `G` keeps a production at every rule (its support is a
kept set, `IsProperLaw.support`). Masking `G` to that support and preconditioning at a start `s`
gives the skeleton `H = (G.maskSub hQ.support).precondition s`, with start `reachStart s`, on
which `Q` reads as `restrictProdFun s (supportRestrict Q Q _)`. This file shows that every sum of
a function of the likelihood vanishing at zero, and in particular the entropy, is the same on
`H` from its start as on `G` from `s`, and packages the readings of a proper subcritical law on
`H`: productive, the law proper, strictly positive and subcritical, and its entropy
unchanged.

## Main results

* `Skeleton.tsum_prob_maskSub_support_precondition` — on a skeleton, at a proper law
  `Q` and a start `s`, for a real function `F` with `F 0 = 0`, the sum of `F` of the likelihood
  over the derivations of `H` from its start is the sum over the derivations of `G` from `s`.
* `Skeleton.derivationEntropy_maskSub_support_precondition` — under the same hypotheses, the
  entropy of `Q` read on `H` from its start is the entropy of `Q` from `s`.
* `Skeleton.maskSub_support_precondition_readings` — on a skeleton, at a proper
  subcritical law `Q̂` and any start `s`: `H` is productive, `Q̂` read on `H` is
  proper, strictly positive and subcritical, and its entropy from the start of `H` is the
  entropy of `Q̂` from `s`.

## Modeling decisions

* **The support skeleton is built from existing operations**: the support of a proper law as a
  kept set (`IsProperLaw.support`), `maskSub`, `precondition`, `reachStart`, `restrictProdFun`
  and `supportRestrict`; this file adds no definition.
* **Derivations are compared by forgetting**: a derivation of `H` is read in the masked skeleton
  (a bijection, `bijective_preconditionCoarsening_forget`) and then in `G`
  (`maskForget`, injective); a derivation of `G` of nonzero likelihood applies only productions
  of the support, so it is reached. A derivation of `G` outside the image has likelihood zero
  and contributes `F 0 = 0`.
* **The law is an input that is read.** `Q` is read on `H` by restriction; nothing here edits it
  or produces it from a charge.

## Scope

* The law must be proper; the readings package also needs the
  law subcritical (for productivity of `H` and subcriticality of the read law).
* The sum transfer is stated for functions of the likelihood vanishing at zero; sums weighted by
  other statistics of a derivation are not treated here.
* No isomorphism of `H` with the restriction along the support (`restrictToKept`) is stated
  here, and no reading is transported between the two forms.

## Tags

entropy, support mask, preconditioning, proper law, derivation correspondence
-/

@[expose] public section

open scoped BigOperators
open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Sums of a function of the likelihood transfer to the masked, preconditioned support of a
proper law**: on a skeleton, for a proper law `Q`, a start `s` and a real function `F`
vanishing at zero, the sum of `F` of the likelihood of `Q` read on
`(G.maskSub hQ.support).precondition s`, over its derivations from its start, is the sum of `F`
of the likelihood of `Q` over the derivations of `G` from `s`. -/
theorem tsum_prob_maskSub_support_precondition {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (s : V) (F : ℝ → ℝ) (hF : F 0 = 0) :
    ∑' t : ((G.maskSub hQ.support).precondition s).Derivation
        ((G.maskSub hQ.support).reachStart s),
      F (t.prob ((G.maskSub hQ.support).restrictProdFun s
        (G.supportRestrict Q Q hQ.isKeptSet_supportMask))) =
    ∑' τ : G.Derivation s, F (τ.prob Q) := by
  classical
  set A := hQ.support with hAdef
  set H := G.maskSub A with hHdef
  set q := G.supportRestrict Q Q hQ.isKeptSet_supportMask with hqdef
  have hstep : (∑' t : (H.precondition s).Derivation (H.reachStart s),
      F (t.prob (H.restrictProdFun s q))) = ∑' u : H.Derivation s, F (u.prob q) := by
    refine Eq.trans ?_ ((Equiv.ofBijective _ (H.bijective_preconditionCoarsening_forget s
      (H.reachStart s))).tsum_eq (fun u : H.Derivation s => F (u.prob q)))
    exact tsum_congr fun t => congrArg F (H.prob_preconditionCoarsening_forget s q t).symm
  rw [hstep]
  have hex : ∀ u : H.Derivation s, ∃ σ, G.maskForget A u = some σ :=
    fun u => exists_maskForget_eq_some A u
  let g : H.Derivation s → G.Derivation s := fun u => Classical.choose (hex u)
  have hg : ∀ u, G.maskForget A u = some (g u) := fun u => Classical.choose_spec (hex u)
  have hginj : Function.Injective g := fun u₁ u₂ h =>
    maskForget_injective A u₁ u₂ (hg u₁) (h ▸ hg u₂)
  have hval : ∀ u, F ((g u).prob Q) = F (u.prob q) := by
    intro u
    have huses := uses_maskForget A u (hg u)
    rw [Derivation.prob_eq, Derivation.prob_eq, huses, Multiset.map_map]
    rfl
  simp only [← hval]
  refine hginj.tsum_eq (f := fun τ : G.Derivation s => F (τ.prob Q)) fun τ hτ => ?_
  have hpos : τ.prob Q ≠ 0 := by
    intro h0
    exact hτ (by simp only [h0, hF])
  have huse : ∀ u ∈ τ.uses, u.2 ∈ A u.1 := by
    intro u hu
    refine (G.mem_supportMask Q u.2).2 (lt_of_le_of_ne (hQ.1 _ _) fun h0 => hpos ?_)
    rw [Derivation.prob_eq]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨u, hu, h0.symm⟩)
  obtain ⟨σ, hσ⟩ := exists_maskForget_eq_of_uses A τ huse
  exact ⟨σ, Option.some_injective _ ((hg σ).symm.trans hσ)⟩

/-- **The entropy is unchanged on the masked, preconditioned support of a proper law**: on a
skeleton, for a proper law `Q` and a start `s`, the entropy of `Q` read on
`(G.maskSub hQ.support).precondition s`, from its start, is the entropy of `Q` from `s`. -/
theorem derivationEntropy_maskSub_support_precondition {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (s : V) :
    ((G.maskSub hQ.support).precondition s).derivationEntropy
        ((G.maskSub hQ.support).restrictProdFun s
          (G.supportRestrict Q Q hQ.isKeptSet_supportMask))
        ((G.maskSub hQ.support).reachStart s) = G.derivationEntropy Q s := by
  rw [derivationEntropy_eq, derivationEntropy_eq]
  exact tsum_prob_maskSub_support_precondition hQ s _ Real.negMulLog_zero

/-- **A proper subcritical law read on its masked, preconditioned support**: on a
skeleton, for a proper subcritical law `Q̂` and any start `s`, the skeleton
`H = (G.maskSub hQhp.support).precondition s` is productive, `Q̂` read on `H` is
proper, strictly positive and subcritical, and its entropy from the start of `H` is the entropy
of `Q̂` from `s`. -/
theorem maskSub_support_precondition_readings [DecidableEq V] (s : V)
    {Qh : G.ProdFun} (hQhp : G.IsProperLaw Qh) (hQhsub : G.IsSubcriticalLaw Qh) :
    ((G.maskSub hQhp.support).precondition s).Productive ∧
    ((G.maskSub hQhp.support).precondition s).IsProperLaw
      ((G.maskSub hQhp.support).restrictProdFun s
        (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask)) ∧
    ((G.maskSub hQhp.support).precondition s).IsPositiveLaw
      ((G.maskSub hQhp.support).restrictProdFun s
        (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask)) ∧
    ((G.maskSub hQhp.support).precondition s).IsSubcriticalLaw
      ((G.maskSub hQhp.support).restrictProdFun s
        (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask)) ∧
    ((G.maskSub hQhp.support).precondition s).derivationEntropy
        ((G.maskSub hQhp.support).restrictProdFun s
          (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask))
        ((G.maskSub hQhp.support).reachStart s) = G.derivationEntropy Qh s :=
  ⟨productive_precondition_supportMask G s hQhp hQhsub,
    ImportedLaw.isProperLaw_restrict hQhp s,
    ImportedLaw.isPositiveLaw_restrict_keptSet hQhp.isKeptSet_supportMask s,
    ImportedLaw.isSubcriticalLaw_restrict hQhp s hQhsub,
    derivationEntropy_maskSub_support_precondition hQhp s⟩

end Skeleton

end PricedGrammars
