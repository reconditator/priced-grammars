/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket
public import PricedGrammars.Charge.ExportCharge
public import PricedGrammars.Pricing.ComponentSystems
public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ReachClosedOperator

/-!
# Solving across an agreement of two skeletons, and local families price agreeing sub-skeletons
  alike

Two skeletons, on possibly different types of rules, that agree on the sub-skeletons reachable from
`R₀` and `R₀'` (`Skeleton.ReachAgreement`) price those sub-skeletons alike: when the charges and the
shares are positive and agree on the reachable productions, every nonnegative fixed point of the one
and every nonnegative fixed point of the other agree on the reachable rules (read through the rule
bijection), and so do the pricing outputs, the components of the root, the effective charges on the
component of the root, the mean matrices of the output on that component, and its component radius.

A cost family on every type of rules is local when its charge on the productions of a rule reads
only the sub-skeleton reachable from that rule. For a local family the charges agree by
construction, so on two admissible skeletons that agree below `R` and `R'`, with share vectors
agreeing there, the family supplies the same charge on the component of `R`, and the whole transport
above holds at the family's charges.

## Main results

### Transport along a map of rules

* `Skeleton.sum_mult_comap`, `Skeleton.chargedPhiAtShares_comap`,
  `Skeleton.isNonnegFixedPoint_comap`, `Skeleton.pricingOutput_comap`,
  `Skeleton.meanMatrix_comap` — along an injective map of rules with bijections of the
  productions that transport multiplicities and send no reference outside the image, a fixed
  point pulls back to a fixed point, and the pricing output and the mean matrix pull back.

### Pricing across an agreement

* `Skeleton.ReachAgreement.mem_component_iff` — the rule bijection matches the component of
  `R₀` with the component of `R₀'`.
* `Skeleton.ReachAgreement.nonnegFixedPoint_eq` — at charges and shares agreeing on the
  reachable productions and positive there, nonnegative fixed points agree on the reachable
  rules.
* `Skeleton.ReachAgreement.pricingOutput_eq`, `ReachAgreement.effectiveCharge_eq`,
  `ReachAgreement.meanMatrix_eq` — the pricing outputs, the effective charges on the component of
  the root and the mean matrices of corresponding assignments agree.
* `Skeleton.ReachAgreement.componentRadius_meanMatrix_eq` — the component radii of the mean
  matrices of the outputs on the two components of the roots agree.

### Local families

* `UniformCostFamily.IsLocal.componentSystem_agree` — for a local family on two admissible skeletons
  agreeing below `R` and `R'`, with a share vector on the one and shares of the other agreeing with
  it on every production of every rule reachable from `R`: the family's charges agree on the
  component of `R`, the components correspond, and at any two nonnegative fixed points the solved
  charges, the effective charges and the pricing outputs on the component agree, as do the component
  radii of the mean matrices of the outputs on the two components.

## Modeling decisions

* **Uniqueness, not a construction, identifies the solved charges.** Both fixed points restrict to
  fixed points of the preconditioned skeleton at `R₀` (the reachable rules), one through the
  inclusion, the other through the rule bijection; the nonnegative fixed point there is unique at a
  positive charge and positive shares (`ChargedSolveDynamics.isNonnegFixedPoint_unique`).
  Hence the fixed points may be any nonnegative ones.
* **Components are read by reaching back.** A rule reachable from `R` is in the component of `R`
  exactly when it reaches `R` back; that is another module's lemma
  (`Condensation.mem_component_iff_reach` of
  `ReachAcyclicDerivations`), used to match the components of the two roots.
* **Only the reachable part is asked.** Positivity and agreement of the charges and shares are
  asked on the productions of the reachable rules only; nothing is asked of the rest of either
  skeleton. For a local family the shares are asked to agree on every rule reachable from `R`,
  not only on its component, because the solved charges on the component read the solved charges
  strictly below it, which read the shares there.
* **The radius is read on the block.** The component radius is the spectral radius of a
  zero-padded principal block; its nonzero spectrum is that of the block on the component, so a
  bijection of the components preserving the entries preserves the radius, whatever the sizes of
  the two types of rules.

## Scope

* Transport of the pricing objects across an agreement, at charges and shares agreeing on the
  reachable part and at arbitrary nonnegative fixed points. Nothing here proves that a fixed point
  exists.
* Locality of a family is a hypothesis of the family statement; nothing here proves that any
  particular family is local.

## Tags

agreement, reachable sub-skeleton, fixed point, uniqueness, pricing output, component radius,
cost family, locality, component system
-/

@[expose] public section
section AgreementTransport

open scoped BigOperators

namespace PricedGrammars

/-! ### Pulling the pricing back along a map of rules -/

namespace Skeleton

section Comap

variable {U : Type*} [Fintype U] {V : Type*} [Fintype V] {H : Skeleton U}
  {G : Skeleton V} {f : U → V} {e : ∀ u, H.Production u ≃ G.Production (f u)}

/-- Along an injective map of rules `f` with bijections `e` of the productions that transport
multiplicities and send no reference outside the image of `f`, a sum of a function of the
references weighted by the multiplicities pulls back. -/
theorem sum_mult_comap (hf : Function.Injective f)
    (hmult : ∀ u (p : H.Production u) v, G.mult (f u) (e u p) (f v) = H.mult u p v)
    (hout : ∀ u (p : H.Production u) T, G.mult (f u) (e u p) T ≠ 0 → ∃ v, f v = T)
    (u : U) (p : H.Production u) (g : V → ℝ) :
    ∑ T, (G.mult (f u) (e u p) T : ℝ) * g T = ∑ v, (H.mult u p v : ℝ) * g (f v) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) ?_,
    Finset.sum_image (fun x _ y _ h => hf h)]
  · simp only [hmult]
  · intro T _ hT
    by_contra hne
    obtain ⟨v, rfl⟩ := hout u p T (fun h => hne (by rw [h, Nat.cast_zero, zero_mul]))
    exact hT (Finset.mem_image_of_mem f (Finset.mem_univ v))

/-- The conditional mean pulls back along a map of rules. Here the map of rules is injective, it
comes with bijections of the productions that transport multiplicities, and no reference leaves its
image. -/
theorem prodCharge_comap (hf : Function.Injective f)
    (hmult : ∀ u (p : H.Production u) v, G.mult (f u) (e u p) (f v) = H.mult u p v)
    (hout : ∀ u (p : H.Production u) T, G.mult (f u) (e u p) T ≠ 0 → ∃ v, f v = T)
    (γ : G.ProdFun) (x : V → ℝ) (u : U) (p : H.Production u) :
    G.prodCharge γ x (e u p) =
      H.prodCharge (fun u p => γ (f u) (e u p)) (fun v => x (f v)) p := by
  simp only [prodCharge]
  rw [sum_mult_comap hf hmult hout u p x]

/-- The charged operator at shares pulls back along a map of rules. Here the map of rules is
injective, it comes with bijections of the productions that transport multiplicities, and no
reference leaves its image. -/
theorem chargedPhiAtShares_comap (hf : Function.Injective f)
    (hmult : ∀ u (p : H.Production u) v, G.mult (f u) (e u p) (f v) = H.mult u p v)
    (hout : ∀ u (p : H.Production u) T, G.mult (f u) (e u p) T ≠ 0 → ∃ v, f v = T)
    (γ m : G.ProdFun) (x : V → ℝ) (u : U) :
    G.chargedPhiAtShares γ m x (f u) =
      H.chargedPhiAtShares (fun u p => γ (f u) (e u p)) (fun u p => m (f u) (e u p))
        (fun v => x (f v)) u := by
  have hn : G.n (f u) = H.n u := (Fintype.card_congr (e u)).symm
  simp only [chargedPhiAtShares]
  rw [hn, ← Equiv.sum_comp (e u)]
  simp only [prodCharge_comap hf hmult hout γ x u]

/-- **A nonnegative fixed point pulls back** along a map of rules to a fixed point at the
pulled-back charge and shares. Here the map of rules is injective, it comes with bijections of the
productions that transport multiplicities, and no reference leaves its image. -/
theorem isNonnegFixedPoint_comap (hf : Function.Injective f)
    (hmult : ∀ u (p : H.Production u) v, G.mult (f u) (e u p) (f v) = H.mult u p v)
    (hout : ∀ u (p : H.Production u) T, G.mult (f u) (e u p) T ≠ 0 → ∃ v, f v = T)
    {γ m : G.ProdFun} {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    H.IsNonnegFixedPoint (fun u p => γ (f u) (e u p)) (fun u p => m (f u) (e u p))
      (fun v => Γ (f v)) :=
  ⟨fun u => hΓ.1 (f u), fun u => by
    rw [← chargedPhiAtShares_comap hf hmult hout]
    exact hΓ.2 (f u)⟩

/-- The pricing output pulls back along a map of rules. Here the map of rules is injective, it comes
with bijections of the productions that transport multiplicities, and no reference leaves its image.
-/
theorem pricingOutput_comap (hf : Function.Injective f)
    (hmult : ∀ u (p : H.Production u) v, G.mult (f u) (e u p) (f v) = H.mult u p v)
    (hout : ∀ u (p : H.Production u) T, G.mult (f u) (e u p) T ≠ 0 → ∃ v, f v = T)
    (γ m : G.ProdFun) (x : V → ℝ) (u : U) (p : H.Production u) :
    G.pricingOutput γ m x (f u) (e u p) =
      H.pricingOutput (fun u p => γ (f u) (e u p)) (fun u p => m (f u) (e u p))
        (fun v => x (f v)) u p := by
  have hn : G.n (f u) = H.n u := (Fintype.card_congr (e u)).symm
  simp only [pricingOutput_apply]
  rw [hn, prodCharge_comap hf hmult hout γ x u p]

/-- The mean matrix of an assignment pulls back along a map of rules. Here the map of rules comes
with bijections of the productions that transport multiplicities. -/
theorem meanMatrix_comap
    (hmult : ∀ u (p : H.Production u) v, G.mult (f u) (e u p) (f v) = H.mult u p v)
    (P : G.ProdFun) (u v : U) :
    G.meanMatrix P (f u) (f v) = H.meanMatrix (fun u p => P (f u) (e u p)) u v := by
  simp only [meanMatrix_apply]
  rw [← Equiv.sum_comp (e u)]
  simp only [hmult]

end Comap

end Skeleton

/-! ### Components of reachable rules -/

/-! ### Transport across an agreement -/

namespace Skeleton

section Precondition

variable {V : Type*} [Fintype V] (G : Skeleton V) (R₀ : V)

/-- A reference of a rule of the preconditioned skeleton at `R₀` is a rule of it. -/
theorem precondition_exists_val_of_mult_ne_zero (u : {S : V // S ∈ G.reachSet R₀})
    (p : (G.precondition R₀).Production u) (T : V) (h : G.mult u.1 p T ≠ 0) :
    ∃ v : {S : V // S ∈ G.reachSet R₀}, v.1 = T :=
  ⟨⟨T, G.mem_reachSet.2 ((G.mem_reachSet.1 u.2).step p trivial h)⟩, rfl⟩

end Precondition

namespace ReachAgreement

universe u v

variable {V : Type u} [Fintype V] {V' : Type v} [Fintype V'] {G : Skeleton V}
  {G' : Skeleton V'} {R₀ : V} {R₀' : V'}

/-- The rule map of an agreement, read on the rules of the preconditioned skeleton at `R₀`. -/
def reachMap (a : G.ReachAgreement G' R₀ R₀') (u : {S : V // S ∈ G.reachSet R₀}) : V' :=
  (a.ruleEquiv ⟨u.1, G.mem_reachSet.1 u.2⟩).1

/-- The production bijections of an agreement, read on the preconditioned skeleton at `R₀`. -/
def reachProductionEquiv (a : G.ReachAgreement G' R₀ R₀') (u : {S : V // S ∈ G.reachSet R₀}) :
    (G.precondition R₀).Production u ≃ G'.Production (a.reachMap u) :=
  a.productionEquiv ⟨u.1, G.mem_reachSet.1 u.2⟩

/-- The rule map of an agreement is injective. -/
theorem reachMap_injective (a : G.ReachAgreement G' R₀ R₀') : Function.Injective a.reachMap :=
  fun x y h => by
    have hxy : (⟨x.1, G.mem_reachSet.1 x.2⟩ : {S : V // G.Reach R₀ S}) =
        ⟨y.1, G.mem_reachSet.1 y.2⟩ := a.ruleEquiv.injective (Subtype.ext h)
    exact Subtype.ext (congrArg (fun z : {S : V // G.Reach R₀ S} => z.1) hxy)

/-- The rule map of an agreement transports multiplicities. -/
theorem mult_reachMap (a : G.ReachAgreement G' R₀ R₀') (u : {S : V // S ∈ G.reachSet R₀})
    (p : (G.precondition R₀).Production u) (w : {S : V // S ∈ G.reachSet R₀}) :
    G'.mult (a.reachMap u) (a.reachProductionEquiv u p) (a.reachMap w) =
      (G.precondition R₀).mult u p w :=
  a.mult_eq ⟨u.1, G.mem_reachSet.1 u.2⟩ (show G.Production u.1 from p) ⟨w.1, G.mem_reachSet.1 w.2⟩

/-- A reference of the image of a reachable rule is the image of a reachable rule. -/
theorem exists_reachMap_of_mult_ne_zero (a : G.ReachAgreement G' R₀ R₀')
    (u : {S : V // S ∈ G.reachSet R₀}) (p : (G.precondition R₀).Production u) (T' : V')
    (h : G'.mult (a.reachMap u) (a.reachProductionEquiv u p) T' ≠ 0) :
    ∃ w, a.reachMap w = T' := by
  have hT' : G'.Reach R₀' T' :=
    (a.ruleEquiv ⟨u.1, G.mem_reachSet.1 u.2⟩).2.step _ trivial h
  refine ⟨⟨(a.ruleEquiv.symm ⟨T', hT'⟩).1, G.mem_reachSet.2 (a.ruleEquiv.symm ⟨T', hT'⟩).2⟩, ?_⟩
  simp only [reachMap, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- A production function of `G'` agreeing with one of `G` on the reachable productions pulls
back along the agreement to the restriction of the latter. -/
theorem comap_eq_restrictProdFun (a : G.ReachAgreement G' R₀ R₀') {γ : G.ProdFun}
    {γ' : G'.ProdFun}
    (hγγ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      γ' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = γ S p) :
    (fun u p => γ' (a.reachMap u) (a.reachProductionEquiv u p)) = G.restrictProdFun R₀ γ :=
  funext fun u => funext fun p => hγγ u.1 (G.mem_reachSet.1 u.2) p

/-- **Fixed points agree on the reachable rules**: at charges and shares positive on the
reachable productions of `G` and agreeing across the agreement, every nonnegative fixed point
of `G` and every nonnegative fixed point of `G'` agree at corresponding reachable rules. -/
theorem nonnegFixedPoint_eq (a : G.ReachAgreement G' R₀ R₀') {γ m : G.ProdFun} {γ' m' : G'.ProdFun}
    (hγ : ∀ S, G.Reach R₀ S → ∀ p : G.Production S, 0 < γ S p)
    (hm : ∀ S, G.Reach R₀ S → ∀ p : G.Production S, 0 < m S p)
    (hγγ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      γ' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = γ S p)
    (hmm : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      m' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = m S p)
    {Γ : V → ℝ} {Γ' : V' → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') (S : V) (hS : G.Reach R₀ S) :
    Γ' (a.ruleEquiv ⟨S, hS⟩).1 = Γ S := by
  have h1 : (G.precondition R₀).IsNonnegFixedPoint (G.restrictProdFun R₀ γ)
      (G.restrictProdFun R₀ m) (fun T => Γ T.1) :=
    ⟨fun T => hΓ.1 T.1, fun T => by
      rw [G.precondition_chargedPhiAtShares R₀ γ m Γ T.1 T.2]
      exact hΓ.2 T.1⟩
  have h2 := isNonnegFixedPoint_comap (e := a.reachProductionEquiv) a.reachMap_injective
    a.mult_reachMap a.exists_reachMap_of_mult_ne_zero hΓ'
  rw [a.comap_eq_restrictProdFun hγγ, a.comap_eq_restrictProdFun hmm] at h2
  have hγpos : (G.precondition R₀).IsPositiveCharge (G.restrictProdFun R₀ γ) :=
    fun w p => hγ w.1 (G.mem_reachSet.1 w.2) p
  have hmpos : (G.precondition R₀).IsUnnormalizedShares (G.restrictProdFun R₀ m) :=
    fun w p => hm w.1 (G.mem_reachSet.1 w.2) p
  have h := ChargedSolveDynamics.isNonnegFixedPoint_unique hγpos hmpos h1 h2
  exact (congrFun h ⟨S, G.mem_reachSet.2 hS⟩).symm

/-- **The pricing outputs agree** at corresponding reachable productions, at charges and shares
positive on the reachable productions of `G` and agreeing across the agreement, and at any two
nonnegative fixed points. -/
theorem pricingOutput_eq (a : G.ReachAgreement G' R₀ R₀') {γ m : G.ProdFun}
    {γ' m' : G'.ProdFun}
    (hγ : ∀ S, G.Reach R₀ S → ∀ p : G.Production S, 0 < γ S p)
    (hm : ∀ S, G.Reach R₀ S → ∀ p : G.Production S, 0 < m S p)
    (hγγ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      γ' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = γ S p)
    (hmm : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      m' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = m S p)
    {Γ : V → ℝ} {Γ' : V' → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') (S : V) (hS : G.Reach R₀ S) (p : G.Production S)
        :
    G'.pricingOutput γ' m' Γ' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) =
      G.pricingOutput γ m Γ S p := by
  have hΓe : (fun w => Γ' (a.reachMap w)) = fun T : {S : V // S ∈ G.reachSet R₀} => Γ T.1 :=
    funext fun w => a.nonnegFixedPoint_eq hγ hm hγγ hmm hΓ hΓ' w.1 (G.mem_reachSet.1 w.2)
  have h1 := pricingOutput_comap (e := a.reachProductionEquiv) a.reachMap_injective a.mult_reachMap
    a.exists_reachMap_of_mult_ne_zero γ' m' Γ' ⟨S, G.mem_reachSet.2 hS⟩ p
  have h2 := pricingOutput_comap (H := G.precondition R₀) (f := Subtype.val)
    (e := fun _ => Equiv.refl _) Subtype.val_injective (fun _ _ _ => rfl)
    (G.precondition_exists_val_of_mult_ne_zero R₀) γ m Γ ⟨S, G.mem_reachSet.2 hS⟩ p
  rw [a.comap_eq_restrictProdFun hγγ, a.comap_eq_restrictProdFun hmm, hΓe] at h1
  exact h1.trans h2.symm

/-- **The mean matrices agree** on corresponding reachable rules, for assignments agreeing at
corresponding reachable productions. -/
theorem meanMatrix_eq (a : G.ReachAgreement G' R₀ R₀') {P : G.ProdFun} {P' : G'.ProdFun}
    (hPP : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      P' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = P S p)
    (S : V) (hS : G.Reach R₀ S) (T : V) (hT : G.Reach R₀ T) :
    G'.meanMatrix P' (a.ruleEquiv ⟨S, hS⟩).1 (a.ruleEquiv ⟨T, hT⟩).1 =
      G.meanMatrix P S T := by
  have h1 := meanMatrix_comap (e := a.reachProductionEquiv) a.mult_reachMap P'
    ⟨S, G.mem_reachSet.2 hS⟩ ⟨T, G.mem_reachSet.2 hT⟩
  have h2 := meanMatrix_comap (H := G.precondition R₀) (f := Subtype.val)
    (e := fun _ => Equiv.refl _) (fun _ _ _ => rfl) P ⟨S, G.mem_reachSet.2 hS⟩
    ⟨T, G.mem_reachSet.2 hT⟩
  rw [a.comap_eq_restrictProdFun hPP] at h1
  exact h1.trans h2.symm

variable [DecidableEq V] [DecidableEq V']

/-- **The components of the roots correspond**: a rule reachable from `R₀` is in the component of
`R₀` exactly when its image is in the component of `R₀'`. -/
theorem mem_component_iff (a : G.ReachAgreement G' R₀ R₀') {S : V} (hS : G.Reach R₀ S) :
    S ∈ Condensation.component G R₀ ↔ (a.ruleEquiv ⟨S, hS⟩).1 ∈ Condensation.component G' R₀' := by
  rw [Condensation.mem_component_iff_reach G hS,
    Condensation.mem_component_iff_reach G' (a.ruleEquiv ⟨S, hS⟩).2]
  constructor
  · intro hSR
    have h := a.reach_image hS hSR
    have hroot : (a.ruleEquiv ⟨R₀, CountFlow.UsedReaches.trans hS hSR⟩).1 = R₀' :=
      a.ruleEquiv_root
    rwa [hroot] at h
  · intro h
    have h2 := a.reach_preimage hS h CountFlow.UsedReaches.refl
    have hroot : a.ruleEquiv.symm ⟨R₀', CountFlow.UsedReaches.refl⟩ = G.reachRoot R₀ := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext a.ruleEquiv_root.symm
    rwa [hroot] at h2

/-- **The effective charges on the components of the roots agree** at corresponding reachable
productions, at charges and shares positive on the reachable productions of `G` and agreeing
across the agreement, and at any two nonnegative fixed points. -/
theorem effectiveCharge_eq (a : G.ReachAgreement G' R₀ R₀') {γ m : G.ProdFun}
    {γ' m' : G'.ProdFun}
    (hγ : ∀ S, G.Reach R₀ S → ∀ p : G.Production S, 0 < γ S p)
    (hm : ∀ S, G.Reach R₀ S → ∀ p : G.Production S, 0 < m S p)
    (hγγ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      γ' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = γ S p)
    (hmm : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      m' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = m S p)
    {Γ : V → ℝ} {Γ' : V' → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') (S : V) (hS : G.Reach R₀ S) (p : G.Production S)
        :
    G'.effectiveCharge γ' Γ' (Condensation.component G' R₀') (a.ruleEquiv ⟨S, hS⟩).1
        (a.productionEquiv ⟨S, hS⟩ p) =
      G.effectiveCharge γ Γ (Condensation.component G R₀) S p := by
  have hsum : ∀ (C : Finset V) (c w : V → ℝ),
      ∑ T ∈ Cᶜ, c T * w T = ∑ T, c T * (if T ∈ C then 0 else w T) := by
    intro C c w
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_not,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.compl_eq_univ_sdiff]
  have hsum' : ∀ (C : Finset V') (c w : V' → ℝ),
      ∑ T ∈ Cᶜ, c T * w T = ∑ T, c T * (if T ∈ C then 0 else w T) := by
    intro C c w
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_not,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.compl_eq_univ_sdiff]
  simp only [effectiveCharge_apply]
  rw [hγγ S hS p, hsum', hsum]
  congr 1
  have h1 := sum_mult_comap (e := a.reachProductionEquiv) a.reachMap_injective a.mult_reachMap
    a.exists_reachMap_of_mult_ne_zero ⟨S, G.mem_reachSet.2 hS⟩ p
    (fun T => if T ∈ Condensation.component G' R₀' then 0 else Γ' T)
  have h2 := sum_mult_comap (H := G.precondition R₀) (f := Subtype.val)
    (e := fun _ => Equiv.refl _) Subtype.val_injective (fun _ _ _ => rfl)
    (G.precondition_exists_val_of_mult_ne_zero R₀) ⟨S, G.mem_reachSet.2 hS⟩ p
    (fun T => if T ∈ Condensation.component G R₀ then 0 else Γ T)
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : G.Reach R₀ w.1 := G.mem_reachSet.1 w.2
  have hmem : a.reachMap w ∈ Condensation.component G' R₀' ↔ w.1 ∈ Condensation.component G R₀ :=
    (a.mem_component_iff hw).symm
  have hΓw : Γ' (a.reachMap w) = Γ w.1 := a.nonnegFixedPoint_eq hγ hm hγγ hmm hΓ hΓ' w.1 hw
  simp only [hmem, hΓw]

/-- **The bijection of the components of the roots** given by an agreement. -/
noncomputable def compEquiv (a : G.ReachAgreement G' R₀ R₀') :
    Condensation.component G R₀ ≃ Condensation.component G' R₀' :=
  Equiv.ofBijective
    (fun i => ⟨(a.ruleEquiv ⟨i.1, Condensation.reach_of_mem_component G i.2⟩).1,
      (a.mem_component_iff (Condensation.reach_of_mem_component G i.2)).1 i.2⟩)
    ⟨fun i j h => by
      have hij : (⟨i.1, Condensation.reach_of_mem_component G i.2⟩ : {S : V // G.Reach R₀ S}) =
          ⟨j.1, Condensation.reach_of_mem_component G j.2⟩ :=
        a.ruleEquiv.injective
          (Subtype.ext (congrArg (fun z : Condensation.component G' R₀' => (z : V')) h))
      exact Subtype.ext (congrArg (fun z : {S : V // G.Reach R₀ S} => z.1) hij),
    fun j => by
      set T := a.ruleEquiv.symm ⟨j.1, Condensation.reach_of_mem_component G' j.2⟩ with hT
      have hTj : a.ruleEquiv ⟨T.1, T.2⟩ = ⟨j.1, Condensation.reach_of_mem_component G' j.2⟩ := by
        rw [Subtype.coe_eta, hT, Equiv.apply_symm_apply]
      have hTC : T.1 ∈ Condensation.component G R₀ := by
        rw [a.mem_component_iff T.2, hTj]
        exact j.2
      refine ⟨⟨T.1, hTC⟩, Subtype.ext ?_⟩
      exact congrArg (fun z : {S' : V' // G'.Reach R₀' S'} => z.1) hTj⟩

/-- **The component radii of the outputs agree**: at charges and shares positive on the reachable
productions of `G` and agreeing across the agreement, and at any two nonnegative fixed points, the
component radii of the mean matrices of the pricing outputs on the components of the
roots are equal. -/
theorem componentRadius_meanMatrix_eq (a : G.ReachAgreement G' R₀ R₀') {γ m : G.ProdFun}
    {γ' m' : G'.ProdFun}
    (hγ : ∀ S, G.Reach R₀ S → ∀ p : G.Production S, 0 < γ S p)
    (hm : ∀ S, G.Reach R₀ S → ∀ p : G.Production S, 0 < m S p)
    (hγγ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      γ' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = γ S p)
    (hmm : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      m' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = m S p)
    {Γ : V → ℝ} {Γ' : V' → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hΓ' : G'.IsNonnegFixedPoint γ' m' Γ') :
    Matrix.componentRadius (G'.meanMatrix (G'.pricingOutput γ' m' Γ')) (Condensation.component G'
        R₀') =
      Matrix.componentRadius (G.meanMatrix (G.pricingOutput γ m Γ)) (Condensation.component G R₀) :=
  Matrix.componentRadius_eq_of_equiv _ _ _ _ a.compEquiv fun i j =>
    a.meanMatrix_eq (a.pricingOutput_eq hγ hm hγγ hmm hΓ hΓ') i.1
      (Condensation.reach_of_mem_component G i.2) j.1 (Condensation.reach_of_mem_component G j.2)

/-- **The agreement matches the components** of every pair of reachable rules. -/
theorem mem_component_iff_of_reach {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V']
    [DecidableEq V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {R₀ : V} {R₀' : V'}
    (a : G.ReachAgreement G' R₀ R₀') (T S : { S // G.Reach R₀ S }) : (↑S : V) ∈
    PricedGrammars.Condensation.component G (↑T : V) ↔ (↑((a.ruleEquiv : { S // G.Reach R₀
        S } →
      {
    S' // G'.Reach R₀' S' }) S) : V') ∈ PricedGrammars.Condensation.component G'
        (↑((a.ruleEquiv
    : { S // G.Reach R₀ S } → { S' // G'.Reach R₀' S' }) T) : V') := by
  by_cases hTS : G.Reach T.1 S.1
  · exact (a.restrict T.2 _ rfl).mem_component_iff hTS
  · constructor
    · intro h
      exact absurd (Condensation.reach_of_mem_component G h) hTS
    · intro h
      exfalso
      apply hTS
      have h2 := a.reach_preimage T.2 (Condensation.reach_of_mem_component G' h) (a.ruleEquiv S).2
      rwa [Subtype.coe_eta, Equiv.symm_apply_apply] at h2

/-- **The cut multiplicities agree** at corresponding reachable rules. -/
theorem cutGraph_mult_eq {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V']
    [DecidableEq V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {R₀ : V} {R₀' : V'}
    (a : G.ReachAgreement G' R₀ R₀') (T S : { S // G.Reach R₀ S }) (p : G.Production (↑T : V)) :
    (PricedGrammars.Condensation.cutGraph G').mult (↑((a.ruleEquiv : { S // G.Reach R₀ S }
      → {
    S' // G'.Reach R₀' S' }) T) : V') ((a.productionEquiv T : G.Production (↑T : V) → G'.Production
        (↑((a.ruleEquiv :
    { S // G.Reach R₀ S } → { S' // G'.Reach R₀' S' }) T) : V')) p) (↑((a.ruleEquiv : { S // G.Reach
    R₀ S } → { S' // G'.Reach R₀' S' }) S) : V') = (PricedGrammars.Condensation.cutGraph
    G).mult (↑T : V) p (↑S : V) := by
  by_cases hc : S.1 ∈ Condensation.component G T.1
  · rw [Condensation.cutGraph_mult_of_mem G p hc,
      Condensation.cutGraph_mult_of_mem G' _ ((a.mem_component_iff_of_reach T S).1 hc), a.mult_eq]
  · rw [Condensation.cutGraph_mult_of_not_mem G p hc,
      Condensation.cutGraph_mult_of_not_mem G' _ (mt (a.mem_component_iff_of_reach T S).2 hc)]

/-- The image of a rule reachable from `R₀` in the cut skeleton is reachable from `R₀'` in the
cut skeleton. -/
theorem cutGraph_reach_image {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V']
    [DecidableEq V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {R₀ : V} {R₀' : V'}
    (a : G.ReachAgreement G' R₀ R₀') {S : V}
    (h : (PricedGrammars.Condensation.cutGraph G).Reach R₀ S) :
    (PricedGrammars.Condensation.cutGraph G').Reach R₀' (↑((a.ruleEquiv : { S // G.Reach R₀
    S } → { S' // G'.Reach R₀' S' }) (Subtype.mk S
    (PricedGrammars.Condensation.reach_of_reach_cutGraph G h))) : V') := by
  induction h with
  | refl =>
    have hr : (a.ruleEquiv ⟨R₀, CountFlow.UsedReaches.refl⟩).1 = R₀' := a.ruleEquiv_root
    rw [hr]
    exact CountFlow.UsedReaches.refl
  | @step T S hT q _ hm ih =>
    refine ih.step (a.productionEquiv ⟨T, Condensation.reach_of_reach_cutGraph G hT⟩ q) trivial ?_
    rw [a.cutGraph_mult_eq ⟨T, _⟩ ⟨S, _⟩ q]
    exact hm

/-- The preimage of a rule reachable from `R₀'` in the cut skeleton is reachable from `R₀` in the
cut skeleton. -/
theorem cutGraph_reach_preimage {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V']
    [DecidableEq V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {R₀ : V} {R₀' : V'}
    (a : G.ReachAgreement G' R₀ R₀') {S' : V'}
    (h : (PricedGrammars.Condensation.cutGraph G').Reach R₀' S') :
    (PricedGrammars.Condensation.cutGraph G).Reach R₀ (↑((a.ruleEquiv.symm : { S' //
    G'.Reach R₀' S' } → { S // G.Reach R₀ S }) (Subtype.mk S'
    (PricedGrammars.Condensation.reach_of_reach_cutGraph G' h))) : V) := by
  induction h with
  | refl =>
    have hroot : a.ruleEquiv.symm ⟨R₀', CountFlow.UsedReaches.refl⟩ = G.reachRoot R₀ := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext a.ruleEquiv_root.symm
    rw [hroot]
    exact CountFlow.UsedReaches.refl
  | @step T' S' hT' q' _ hm ih =>
    have hT'₀ : G'.Reach R₀' T' := Condensation.reach_of_reach_cutGraph G' hT'
    have hS'₀ : G'.Reach R₀' S' := by
      obtain ⟨p', hp'⟩ := Condensation.refs_cutGraph G' ⟨q', hm⟩
      exact hT'₀.step p' trivial hp'
    obtain ⟨T, hT⟩ : ∃ T, a.ruleEquiv T = ⟨T', hT'₀⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
    obtain ⟨S, hS⟩ : ∃ S, a.ruleEquiv S = ⟨S', hS'₀⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
    have ihT := ih
    rw [← hT, Equiv.symm_apply_apply] at ihT
    rw [← hS, Equiv.symm_apply_apply]
    have hT1 : (a.ruleEquiv T).1 = T' := congrArg Subtype.val hT
    have hS1 : (a.ruleEquiv S).1 = S' := congrArg Subtype.val hS
    subst hT1 hS1
    refine ihT.step ((a.productionEquiv T).symm (show G'.Production _ from q')) trivial ?_
    rw [← a.cutGraph_mult_eq T S, Equiv.apply_symm_apply]
    exact hm

/-- **The agreement of the cut skeletons** induced by an agreement of two skeletons: the rules
reachable in the cut skeletons correspond through the rule bijection, and the productions
through the production bijections. -/
def cut {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V'] [DecidableEq V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    {R₀ : V} {R₀' : V'} (a : G.ReachAgreement G' R₀ R₀') :
    (PricedGrammars.Condensation.cutGraph G).ReachAgreement
    (PricedGrammars.Condensation.cutGraph G') R₀ R₀' where
  ruleEquiv :=
    { toFun := fun S => ⟨(a.ruleEquiv ⟨S.1, Condensation.reach_of_reach_cutGraph G S.2⟩).1,
        a.cutGraph_reach_image S.2⟩
      invFun := fun S' =>
        ⟨(a.ruleEquiv.symm ⟨S'.1, Condensation.reach_of_reach_cutGraph G' S'.2⟩).1,
          a.cutGraph_reach_preimage S'.2⟩
      left_inv := fun S => by
        apply Subtype.ext
        simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun S' => by
        apply Subtype.ext
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
  ruleEquiv_root := a.ruleEquiv_root
  productionEquiv S := a.productionEquiv ⟨S.1, Condensation.reach_of_reach_cutGraph G S.2⟩
  mult_eq S p T := a.cutGraph_mult_eq ⟨S.1, _⟩ ⟨T.1, _⟩ p
  cost_eq _ _ := rfl

/-- **The charge at a field agrees** at corresponding reachable productions, for fields agreeing
at corresponding reachable rules. -/
theorem charge_transport {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V']
    [DecidableEq V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {R₀ : V} {R₀' : V'}
    (a : G.ReachAgreement G' R₀ R₀') {pool : V → ℝ} {pool' : V' → ℝ}
    (hpool : ∀ (S : { S // G.Reach R₀ S }), pool' (↑((a.ruleEquiv : { S // G.Reach R₀ S } → { S' //
      G'.Reach R₀' S' }) S) : V') = pool (↑S : V))
    (T : { S // G.Reach R₀ S }) (p : G.Production (↑T : V)) :
        PricedGrammars.Condensation.charge
    G' pool' (↑((a.ruleEquiv : { S // G.Reach R₀ S } → { S' // G'.Reach R₀' S' }) T) : V')
    ((a.productionEquiv T : G.Production (↑T : V) → G'.Production (↑((a.ruleEquiv : { S // G.Reach
        R₀ S } → { S' //
    G'.Reach R₀' S' }) T) : V')) p) = PricedGrammars.Condensation.charge G pool (↑T : V) p
      :=
    by
  unfold Condensation.charge Condensation.below
  congr 1
  rw [Finset.prod_filter, Finset.prod_filter]
  refine a.prod_eq_of_reach (fun S hS => ?_) (fun S' hS' => ?_) (fun S => ?_)
  · have h0 : G.mult T.1 p S = 0 := by
      by_contra hne
      exact hS (T.2.step p trivial hne)
    simp [h0]
  · have h0 : G'.mult (a.ruleEquiv T).1 (a.productionEquiv T p) S' = 0 := by
      by_contra hne
      exact hS' ((a.ruleEquiv T).2.step _ trivial hne)
    simp [h0]
  · rw [a.mult_eq T p S, hpool S]
    by_cases hc : S.1 ∈ Condensation.component G T.1
    · simp [hc, (a.mem_component_iff_of_reach T S).1 hc]
    · simp [hc, mt (a.mem_component_iff_of_reach T S).2 hc]

/-- **Neumann solves agree across an agreement**: for matrices whose rows at reachable rules
reference only reachable rules and agree at corresponding reachable rules, and sources agreeing
at corresponding reachable rules, the Neumann solves agree at corresponding reachable rules. -/
theorem neumannSolve_transport {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V']
    [DecidableEq V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {R₀ : V} {R₀' : V'}
    (a : G.ReachAgreement G' R₀ R₀') {M : Matrix V V ℝ} {M' : Matrix V' V' ℝ} {d : V → ℝ}
    {d' : V' → ℝ}
    (hclosed : ∀ (T : { S // G.Reach R₀ S }) (S : V), M (↑T : V) S ≠ (0 : ℝ) → G.Reach R₀ S)
    (hclosed' : ∀ (T' : V'), G'.Reach R₀' T' → ∀ (S' : V'), M' T' S' ≠ (0 : ℝ) → G'.Reach R₀' S')
    (hM : ∀ (T S : { S // G.Reach R₀ S }), M' (↑((a.ruleEquiv : { S // G.Reach R₀ S } → { S' //
      G'.Reach R₀' S' }) T) : V') (↑((a.ruleEquiv : { S // G.Reach R₀ S } → { S' // G'.Reach R₀' S'
      }) S) : V') = M (↑T : V) (↑S : V))
    (hd : ∀ (T : { S // G.Reach R₀ S }), d' (↑((a.ruleEquiv : { S // G.Reach R₀ S } → { S' //
      G'.Reach R₀' S' }) T) : V') = d (↑T : V))
    (T : { S // G.Reach R₀ S }) : M'.neumannSolve d' (↑((a.ruleEquiv : { S // G.Reach R₀ S } → { S'
    // G'.Reach R₀' S' }) T) : V') = M.neumannSolve d (↑T : V) := by
  have key : ∀ (k : ℕ) (T : {S : V // G.Reach R₀ S}),
      ((M' ^ k) |>.mulVec d') (a.ruleEquiv T).1 = ((M ^ k) |>.mulVec d) T.1 := by
    intro k
    induction k with
    | zero =>
      intro T
      rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec, hd T]
    | succ k ih =>
      intro T
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      refine a.sum_eq_of_reach (fun S hS => ?_) (fun S' hS' => ?_) (fun S => ?_)
      · have h0 : M T.1 S = 0 := by
          by_contra hne
          exact hS (hclosed T S hne)
        rw [h0, zero_mul]
      · have h0 : M' (a.ruleEquiv T).1 S' = 0 := by
          by_contra hne
          exact hS' (hclosed' _ (a.ruleEquiv T).2 S' hne)
        rw [h0, zero_mul]
      · have := ih S
        simp only [Matrix.mulVec, dotProduct] at this
        rw [hM T S, this]
  exact tsum_congr fun k => key k T

/-- **The shares the chart reads off are transported across an agreement**, at any charges and rows
of the two skeletons that agree on the productions reachable from `R₀`: at every production of a
rule reachable from `R₀`, the shares the chart of `G'` reads off (`chartInv`) at the corresponding
production are those of `G`. -/
theorem chartInv_eq {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V']
    [DecidableEq V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {R₀ : V} {R₀' : V'}
    (a : G.ReachAgreement G' R₀ R₀') {γ Q : G.ProdFun} {γ' Q' : G'.ProdFun}
    (hγ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      γ' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = γ S p)
    (hQ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      Q' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = Q S p)
    (S : V) (hS : G.Reach R₀ S) (p : G.Production S) :
    G'.chartInv γ' Q' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = G.chartInv γ Q S p
        := by
  have hsum : ∀ (T : {T : V // G.Reach R₀ T}) (f : G.Production T.1 → ℝ)
      (f' : G'.Production (a.ruleEquiv T).1 → ℝ), (∀ q, f' (a.productionEquiv T q) = f q) →
      ∑ q', f' q' = ∑ q, f q := fun T f f' hf =>
    (Equiv.sum_comp (a.productionEquiv T) f').symm.trans (Finset.sum_congr rfl fun q _ => hf q)
  have hE : ∀ (T : V) (hT : G.Reach R₀ T),
      G'.expectedCharge γ' Q' (a.ruleEquiv ⟨T, hT⟩).1 = G.expectedCharge γ Q T := by
    intro T hT
    refine a.neumannSolve_transport (M := G.meanMatrix Q) (M' := G'.meanMatrix Q')
      (d := G.chargePerNode γ Q) (d' := G'.chargePerNode γ' Q') ?_ ?_ ?_ ?_ ⟨T, hT⟩
    · intro T S h
      obtain ⟨q, hq⟩ := refs_of_meanMatrix_ne_zero h
      exact T.2.step q trivial hq
    · intro T hT S h
      obtain ⟨q, hq⟩ := refs_of_meanMatrix_ne_zero h
      exact hT.step q trivial hq
    · intro T S
      exact a.meanMatrix_eq hQ T.1 T.2 S.1 S.2
    · intro T
      rw [chargePerNode_apply, chargePerNode_apply]
      exact hsum T _ _ fun q => by rw [hQ T.1 T.2 q, hγ T.1 T.2 q]
  rw [chartInv_apply, chartInv_apply, prodChargeAtExpected_apply, prodChargeAtExpected_apply,
    hE S hS, hQ S hS p, hγ S hS p,
    show G'.n (a.ruleEquiv ⟨S, hS⟩).1 = G.n S from Fintype.card_congr (a.productionEquiv ⟨S,
        hS⟩).symm]
  congr 3
  refine a.sum_eq_of_reach (F := fun T => (G.mult S p T : ℝ) * G.expectedCharge γ Q T)
    (F' := fun T' => (G'.mult (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) T' : ℝ) *
      G'.expectedCharge γ' Q' T') ?_ ?_ ?_
  · intro T hT
    have h0 : G.mult S p T = 0 := by
      by_contra h
      exact hT (hS.step p trivial h)
    simp [h0]
  · intro T' hT'
    have h0 : G'.mult (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) T' = 0 := by
      by_contra h
      exact hT' ((a.ruleEquiv ⟨S, hS⟩).2.step _ trivial h)
    simp [h0]
  · intro T
    rw [a.mult_eq, hE T.1 T.2]

/-- **Two agreements from one skeleton transport the shares the chart reads off**: when `H` from `u`
agrees with `G` from `R₀` and with `G'` from `R₀'`, and the charges and the rows of `G` and `G'`
agree at the images of every production reachable from `u`, the shares the charts of `G` and `G'`
read off (`chartInv`) agree there. -/
theorem chartInv_eq_of_common {V : Type*} [Fintype V] [DecidableEq V] {V' : Type*} [Fintype V']
    [DecidableEq V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {R₀ : V} {R₀' : V'} {W : Type*} [Fintype W]
    {H : PricedGrammars.Skeleton W} {u : W} (a : H.ReachAgreement G u R₀)
    (a' : H.ReachAgreement G' u R₀') {γ Q : G.ProdFun} {γ' Q' : G'.ProdFun}
    (hγ : ∀ (T : W) (hT : H.Reach u T) (p : H.Production T),
      γ (a.ruleEquiv ⟨T, hT⟩).1 (a.productionEquiv ⟨T, hT⟩ p) =
        γ' (a'.ruleEquiv ⟨T, hT⟩).1 (a'.productionEquiv ⟨T, hT⟩ p))
    (hQ : ∀ (T : W) (hT : H.Reach u T) (p : H.Production T),
      Q (a.ruleEquiv ⟨T, hT⟩).1 (a.productionEquiv ⟨T, hT⟩ p) =
        Q' (a'.ruleEquiv ⟨T, hT⟩).1 (a'.productionEquiv ⟨T, hT⟩ p))
    (T : W) (hT : H.Reach u T) (p : H.Production T) :
    G.chartInv γ Q (a.ruleEquiv ⟨T, hT⟩).1 (a.productionEquiv ⟨T, hT⟩ p) =
      G'.chartInv γ' Q' (a'.ruleEquiv ⟨T, hT⟩).1 (a'.productionEquiv ⟨T, hT⟩ p) := by
  classical
  let γH : H.ProdFun := fun v q =>
    if h : H.Reach u v then γ' (a'.ruleEquiv ⟨v, h⟩).1 (a'.productionEquiv ⟨v, h⟩ q) else 0
  let QH : H.ProdFun := fun v q =>
    if h : H.Reach u v then Q' (a'.ruleEquiv ⟨v, h⟩).1 (a'.productionEquiv ⟨v, h⟩ q) else 0
  rw [a.chartInv_eq (γ := γH) (Q := QH)
      (fun S hS q => by simp only [γH, dif_pos hS]; exact hγ S hS q)
      (fun S hS q => by simp only [QH, dif_pos hS]; exact hQ S hS q) T hT p,
    a'.chartInv_eq (γ := γH) (Q := QH) (fun S hS q => by simp only [γH, dif_pos hS])
      (fun S hS q => by simp only [QH, dif_pos hS]) T hT p]

end ReachAgreement

end Skeleton

end PricedGrammars

end AgreementTransport

section LocalFamilyAgreement

namespace PricedGrammars

namespace UniformCostFamily

universe u

/-- **A local family prices agreeing sub-skeletons alike.** For two admissible skeletons (on
possibly different types of rules) agreeing on the sub-skeletons reachable from `R` and `R'`, at a
share vector of the one and any shares of the other agreeing with it on the reachable productions,
and at any two nonnegative fixed points of the family's charges: the charges agree on the
productions of every rule reachable from `R`; the components of `R` and `R'` correspond; at every
reachable rule the solved charges, the effective charges and the pricing outputs agree; and the
component radii of the mean matrices of the outputs on the two components agree. -/
theorem IsLocal.componentSystem_agree (F : UniformCostFamily.{u}) (hF : F.IsLocal)
    {V V' : Type u} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (G : Skeleton V) (G' : Skeleton V') (s : V) (s' : V')
    (hadm : G.IsAdmissibleGrammar s ((F.family V).charge G))
    (hadm' : G'.IsAdmissibleGrammar s' ((F.family V').charge G'))
    (R : V) (R' : V') (a : G.ReachAgreement G' R R')
    (m : G.ProdFun) (m' : G'.ProdFun) (hm : G.IsShareVector m)
    (hmm : ∀ (S : V) (hS : G.Reach R S) (p : G.Production S),
      m' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) = m S p)
    (Γ : V → ℝ) (Γ' : V' → ℝ)
    (hΓ : G.IsNonnegFixedPoint ((F.family V).charge G) m Γ)
    (hΓ' : G'.IsNonnegFixedPoint ((F.family V').charge G') m' Γ') :
    (∀ (S : V) (hS : G.Reach R S), ∀ p : G.Production S,
      (F.family V').charge G' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) =
        (F.family V).charge G S p) ∧
    (∀ (S : V) (hS : G.Reach R S),
      S ∈ Condensation.component G R ↔ (a.ruleEquiv ⟨S, hS⟩).1 ∈ Condensation.component G' R') ∧
    (∀ (S : V) (hS : G.Reach R S),
      Γ' (a.ruleEquiv ⟨S, hS⟩).1 = Γ S ∧
      ∀ p : G.Production S,
        G'.effectiveCharge ((F.family V').charge G') Γ' (Condensation.component G' R')
            (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) =
          G.effectiveCharge ((F.family V).charge G) Γ (Condensation.component G R) S p ∧
        G'.pricingOutput ((F.family V').charge G') m' Γ'
            (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) =
          G.pricingOutput ((F.family V).charge G) m Γ S p) ∧
    Matrix.componentRadius (G'.meanMatrix (G'.pricingOutput ((F.family V').charge G') m' Γ'))
        (Condensation.component G' R') =
      Matrix.componentRadius (G.meanMatrix (G.pricingOutput ((F.family V).charge G) m Γ))
        (Condensation.component G R) := by
  have hγ : ∀ S, G.Reach R S → ∀ p : G.Production S, 0 < (F.family V).charge G S p :=
    fun S _ p => hadm.charge_pos S p
  have hm0 : ∀ S, G.Reach R S → ∀ p : G.Production S, 0 < m S p := fun S _ p => hm.1 S p
  have hγγ : ∀ (S : V) (hS : G.Reach R S) (p : G.Production S),
      (F.family V').charge G' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) =
        (F.family V).charge G S p :=
    fun S hS p => hF.charge_eq_of_reach hadm.productive
      hadm'.productive a hS p
  exact ⟨fun S hS p => hγγ S hS p, fun S hS => a.mem_component_iff hS,
    fun S hS => ⟨a.nonnegFixedPoint_eq hγ hm0 hγγ hmm hΓ hΓ' S hS, fun p =>
      ⟨a.effectiveCharge_eq hγ hm0 hγγ hmm hΓ hΓ' S hS p,
        a.pricingOutput_eq hγ hm0 hγγ hmm hΓ hΓ' S hS p⟩⟩,
    a.componentRadius_meanMatrix_eq hγ hm0 hγγ hmm hΓ hΓ'⟩

end UniformCostFamily

end PricedGrammars

end LocalFamilyAgreement
