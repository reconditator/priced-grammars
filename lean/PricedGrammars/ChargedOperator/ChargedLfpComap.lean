/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.GrammarIso
import PricedGrammars.Pricing.PreconditionPricing
import PricedGrammars.Pricing.ReachAgreementSolve

/-!
# The from-zero solve pulls back along a reference-closed embedding

Let `f` map the rules of a skeleton `H` injectively into the rules of `G`, with bijections of the
productions that transport every multiplicity, such that no production of an image rule
references a rule outside the image. Then the charged operator at shares of `G`, read on the image,
is the operator of `H` at the pulled-back charge and shares. This file iterates that identity:
every from-zero iterate of `G`, read on the image, is the iterate of `H`; so the from-zero solve
and the chart of `H` at the pulled-back charge and shares are those of `G` on the image. The
identities hold at every real function `γ` in place of the charge and all shares, with no
positivity and no fixed-point argument, so they also hold at the junk values of the solve.

Across an agreement of two skeletons on the sub-skeletons reachable from two rules, the
preconditioned skeleton embeds into both; the from-zero solves and the charts therefore agree at
corresponding reachable rules and productions, at any charges and shares that agree on the
reachable productions.

## Main results

* `Skeleton.iterate_chargedPhiAtShares_comap` — the iterates commute with the embedding.
* `Skeleton.chargedLfp_comap`, `Skeleton.chart_comap` — the from-zero solve and
  the chart pull back.
* `Skeleton.ReachAgreement.chargedLfp_eq`, `Skeleton.ReachAgreement.chart_eq` —
  the from-zero solves and the charts agree across an agreement, at any agreeing charges and shares.

## Modeling decisions

* **Pulled-back production functions.** The charge and shares of `H` are those of `G` read along
  the embedding, `fun u p => γ (f u) (e u p)`, the form of the `chargedPhiAtShares_comap`.
* **Junk-free identities.** Since the from-zero solve is the supremum of the iterates, an identity
  of every iterate is an identity of the solve, including where the solve takes its junk value.

## Scope

Only the from-zero solve and the chart are transported. Nothing here is said about fixed points
other than the from-zero solve, about positivity, or about derivation laws.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

section Comap

variable {U : Type*} [Fintype U] {V : Type*} [Fintype V] {H : Skeleton U}
  {G : Skeleton V} {f : U → V} {e : ∀ u, H.Production u ≃ G.Production (f u)}

/-- **The iterates commute with a reference-closed embedding.** Along an injective map of the rules
of a skeleton `H` into those of `G`, with bijections of the productions transporting multiplicities
and sending no reference outside the image, every iterate of the charged operator at shares of `G`,
read on the image, is the iterate of the operator of `H` at the pulled-back charge and shares, from
the pulled-back state. -/
theorem iterate_chargedPhiAtShares_comap (hf : Function.Injective f)
    (hmult : ∀ u (p : H.Production u) v, G.mult (f u) (e u p) (f v) = H.mult u p v)
    (hout : ∀ u (p : H.Production u) T, G.mult (f u) (e u p) T ≠ 0 → ∃ v, f v = T)
    (γ m : G.ProdFun) (x : V → ℝ) (k : ℕ) :
    (H.chargedPhiAtShares (fun u p => γ (f u) (e u p)) (fun u p => m (f u) (e u p)))^[k]
        (fun v => x (f v)) =
      fun v => ((G.chargedPhiAtShares γ m)^[k] x) (f v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext u
    exact (chargedPhiAtShares_comap hf hmult hout γ m _ u).symm

/-- **The from-zero solve pulls back** along a reference-closed embedding of a skeleton `H` into a
skeleton `G`: at every charge and shares of `G`, the from-zero solve of `H` at the pulled-back
charge and shares is the from-zero solve of `G` on the image. -/
theorem chargedLfp_comap (hf : Function.Injective f)
    (hmult : ∀ u (p : H.Production u) v, G.mult (f u) (e u p) (f v) = H.mult u p v)
    (hout : ∀ u (p : H.Production u) T, G.mult (f u) (e u p) T ≠ 0 → ∃ v, f v = T)
    (γ m : G.ProdFun) (u : U) :
    H.chargedLfp (fun u p => γ (f u) (e u p)) (fun u p => m (f u) (e u p)) u =
      G.chargedLfp γ m (f u) := by
  rw [chargedLfp_apply, chargedLfp_apply]
  exact iSup_congr fun k => congrFun (iterate_chargedPhiAtShares_comap hf hmult hout γ m 0 k) u

/-- **The chart pulls back** along a reference-closed embedding of a skeleton `H` into a skeleton
`G`: at every charge and shares of `G`, the chart of `H` at the pulled-back charge and shares is the
chart of `G` on the image. -/
theorem chart_comap (hf : Function.Injective f)
    (hmult : ∀ u (p : H.Production u) v, G.mult (f u) (e u p) (f v) = H.mult u p v)
    (hout : ∀ u (p : H.Production u) T, G.mult (f u) (e u p) T ≠ 0 → ∃ v, f v = T)
    (γ m : G.ProdFun) (u : U) (p : H.Production u) :
    H.chart (fun u p => γ (f u) (e u p)) (fun u p => m (f u) (e u p)) u p =
      G.chart γ m (f u) (e u p) := by
  have hW : H.chargedLfp (fun u p => γ (f u) (e u p)) (fun u p => m (f u) (e u p)) =
      fun v => G.chargedLfp γ m (f v) :=
    funext fun v => chargedLfp_comap hf hmult hout γ m v
  rw [chart_eq, chart_eq, hW]
  exact (pricingOutput_comap hf hmult hout γ m (G.chargedLfp γ m) u p).symm

end Comap

namespace ReachAgreement

universe u v

variable {V : Type u} [Fintype V] {V' : Type v} [Fintype V'] {G : Skeleton V}
  {G' : Skeleton V'} {R₀ : V} {R₀' : V'}

/-- **The from-zero solves agree across an agreement**, at any charges and shares of the two
skeletons that agree on the productions reachable from `R₀`: at every rule reachable from `R₀`,
the from-zero solve of `G'` at the corresponding rule is that of `G`. -/
theorem chargedLfp_eq (a : G.ReachAgreement G' R₀ R₀') {γ m : G.ProdFun} {γ' m'
    : G'.ProdFun}
    (hγγ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      γ' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = γ S p)
    (hmm : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      m' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = m S p)
    (S : V) (hS : G.Reach R₀ S) :
    G'.chargedLfp γ' m' (a.ruleEquiv ⟨S, hS⟩).1 = G.chargedLfp γ m S := by
  have h1 := chargedLfp_comap (e := a.reachProductionEquiv) a.reachMap_injective
      a.mult_reachMap
    a.exists_reachMap_of_mult_ne_zero γ' m' ⟨S, G.mem_reachSet.2 hS⟩
  rw [a.comap_eq_restrictProdFun hγγ, a.comap_eq_restrictProdFun hmm,
    G.precondition_chargedLfp R₀ γ m S (G.mem_reachSet.2 hS)] at h1
  exact h1.symm

/-- **The charts agree across an agreement**, at any charges and shares of the two skeletons that
agree on the productions reachable from `R₀`: at every production of a rule reachable from `R₀`, the
chart of `G'` at the corresponding production is that of `G`. Here `G` and `G'` are skeletons that
agree on what is reachable from the rules `R₀` and `R₀'`. -/
theorem chart_eq (a : G.ReachAgreement G' R₀ R₀') {γ m : G.ProdFun} {γ' m' : G'.ProdFun}
    (hγγ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      γ' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = γ S p)
    (hmm : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      m' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = m S p)
    (S : V) (hS : G.Reach R₀ S) (p : G.Production S) :
    G'.chart γ' m' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = G.chart γ m S p := by
  have h1 := chart_comap (e := a.reachProductionEquiv) a.reachMap_injective a.mult_reachMap
    a.exists_reachMap_of_mult_ne_zero γ' m' ⟨S, G.mem_reachSet.2 hS⟩ p
  have h2 := chart_comap (H := G.precondition R₀) (f := Subtype.val)
    (e := fun _ => Equiv.refl _) Subtype.val_injective (fun _ _ _ => rfl)
    (G.precondition_exists_val_of_mult_ne_zero R₀) γ m ⟨S, G.mem_reachSet.2 hS⟩ p
  rw [a.comap_eq_restrictProdFun hγγ, a.comap_eq_restrictProdFun hmm] at h1
  exact h1.symm.trans h2

end ReachAgreement

end Skeleton

end PricedGrammars
