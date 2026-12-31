/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
public import PricedGrammars.Skeleton.GrammarCoarsening
public import PricedGrammars.StructureChange.SplitGrammar

/-!
# The annotation map: a refinement's tree map is a bijection

`GrammarCoarsening.Coarsening.forget_inj` says that erasing an annotation loses nothing: the
tree map of a refinement is injective. That is only half of the correspondence. The
other half, proved here, is *surjectivity* — every derivation of the coarse grammar
is the image of one of the refined grammar — so a function on the coarse grammar's
derivations and a function on the fine grammar's derivations from one root carry the same
information.

Surjectivity is not a structural induction. Recovering the fine derivation over a
coarse one means walking down the coarse tree while carrying the fine rule the
labelling dictates, and the child handed to the recursive call has to be
transported along an equality of rules — so it is not a subterm of the node it
came from. The argument therefore runs on the *height* of the coarse derivation,
which strictly drops at every child.

## Main definitions

* `annotEquiv`, `annotate` — the annotation bijection and the annotation map,
  the two-sided inverse of the tree map of a refinement.

## Main results

* `height_child_lt` — the strict decrease that drives the recursion.
* `exists_forget_eq`, `forget_refine_surjective` — **every coarse derivation is
  the image of a fine one**.

## Modeling decisions

* A refinement is a `RefLabeling` of a `Skeleton`; its tree map is
  `Coarsening.forget (refineCoarsening G ℓ)`, rooted at a fine rule `R'` over the coarse
  root `ℓ.base R'`.
* The surjectivity recursion runs on the height of the coarse derivation, because the child
  handed to the recursive call is transported along an equality of rules and is not a
  syntactic subterm.

## Scope

* The results are purely combinatorial: they concern the tree map of a refinement and its
  inverse, and say nothing about laws, charges or shares on either grammar.
* The bijection is between derivations from one fine root `R'` and derivations from its
  coarse image `ℓ.base R'`; derivations from coarse roots are not pooled across fine roots.

## Implementation notes

* The bijection is obtained from injectivity plus surjectivity rather than by
  defining the inverse directly. The two-sided inverse then comes from
  `Equiv.ofBijective`.

## Tags

annotation, refinement, coarsening, derivation, bijection
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Annotation

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw
open PricedGrammars.ResidualLedger
open PricedGrammars.GrammarCoarsening
open PricedGrammars.SplitGrammar

variable {V : Type*} [Fintype V] {V' : Type*} [Fintype V'] [DecidableEq V']
variable {G : Skeleton V}

/-! ### The height of a derivation drops at a child -/

/-- **A child is strictly shorter than the node it hangs from.** -/
theorem height_child_lt (G : Skeleton V) {R : V} (p : G.Production R)
    (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S) (S : V) (i : Fin (G.mult R p S)) :
    height (ch S i) < height (Derivation.node p ch) := by
  have hle : height (ch S i)
      ≤ Finset.univ.sup fun c : Σ U : V, Fin (G.mult R p U) => height (ch c.1 c.2) :=
    Finset.le_sup (f := fun c : Σ U : V, Fin (G.mult R p U) => height (ch c.1 c.2))
      (Finset.mem_univ (⟨S, i⟩ : Σ U : V, Fin (G.mult R p U)))
  rw [height_node]
  omega

/-- Transporting a derivation along an equality of rules does not change its height. -/
@[simp] theorem height_relabel {U S : V} (h : U = S) (t : G.Derivation U) :
    height (relabel h t) = height t := by subst h; rfl

/-- Transporting a child twice, out to a named rule and back, is the child. -/
theorem relabel_relabel_child {R : V} {p : G.Production R}
    (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S)
    {x y : Σ S : V, Fin (G.mult R p S)} (hxy : x = y) {W : V}
    (h₁ : x.1 = W) (h₂ : W = y.1) :
    relabel h₂ (relabel h₁ (ch x.1 x.2)) = ch y.1 y.2 := by
  cases hxy; cases h₁; rfl

/-! ### Every coarse derivation is the image of a fine one -/

/-- **Surjectivity of the tree map of a refinement**, by recursion on the height of
the coarse derivation. Given a fine rule over the coarse root, the labelling names
each child's fine rule, and the recursive call receives the corresponding coarse
child, transported along the equality of rules the labelling supplies. -/
theorem exists_forget_eq (ℓ : RefLabeling G V') :
    ∀ (n : ℕ) {S : V} (t : G.Derivation S), height t ≤ n →
      ∀ (R' : V') (h : S = ℓ.base R'),
        ∃ t' : (refineGraph G ℓ).Derivation R',
          Coarsening.forget (refineCoarsening G ℓ) R' t' = relabel h t := by
  intro n
  induction n with
  | zero =>
      intro S t ht
      cases t with
      | node p ch => exact absurd ht (height_node_ne_zero p ch)
  | succ n ih =>
      intro S t ht
      cases t with
      | node p ch =>
          intro R' h
          subst h
          set c := refineCoarsening G ℓ with hc
          have href : ∀ (S' : V') (i : Fin ((refineGraph G ℓ).mult R' p S')),
              ((c.ref R' p).symm ⟨S', i⟩).1 = ℓ.base S' := by
            intro S' i
            have hkey := c.ref_fst R' p ((c.ref R' p).symm ⟨S', i⟩)
            rw [Equiv.apply_symm_apply] at hkey
            exact hkey.symm
          have hchild : ∀ (S' : V') (i : Fin ((refineGraph G ℓ).mult R' p S')),
              ∃ u : (refineGraph G ℓ).Derivation S',
                Coarsening.forget c S' u
                  = relabel (href S' i)
                      (ch ((c.ref R' p).symm ⟨S', i⟩).1 ((c.ref R' p).symm ⟨S', i⟩).2) := by
            intro S' i
            refine ih (ch ((c.ref R' p).symm ⟨S', i⟩).1 ((c.ref R' p).symm ⟨S', i⟩).2) ?_
              S' (href S' i)
            have hlt := height_child_lt G p ch ((c.ref R' p).symm ⟨S', i⟩).1
              ((c.ref R' p).symm ⟨S', i⟩).2
            omega
          choose ch' hch' using hchild
          refine ⟨Derivation.node p ch', ?_⟩
          rw [relabel_rfl]
          refine (Coarsening.forget_node c p ch').trans ?_
          refine congrArg (Derivation.node p) (funext fun U => funext fun i => ?_)
          have hsymm : (c.ref R' p).symm (c.ref R' p ⟨U, i⟩) = ⟨U, i⟩ :=
            Equiv.symm_apply_apply _ _
          rw [hch' (c.ref R' p ⟨U, i⟩).1 (c.ref R' p ⟨U, i⟩).2]
          exact relabel_relabel_child ch hsymm _ _

/-- **Every coarse derivation is the image of a fine one.** -/
theorem exists_forget_eq_self (ℓ : RefLabeling G V') (R' : V')
    (t : G.Derivation (ℓ.base R')) :
    ∃ t' : (refineGraph G ℓ).Derivation R', Coarsening.forget
      (refineCoarsening G ℓ) R' t' = t := by
  obtain ⟨t', ht'⟩ := exists_forget_eq ℓ (height t) t le_rfl R' rfl
  exact ⟨t', ht'⟩

/-- **The tree map of a refinement is surjective.** -/
theorem forget_refine_surjective (ℓ : RefLabeling G V') (R' : V') :
    Function.Surjective (Coarsening.forget (refineCoarsening G ℓ) R') :=
  fun t => exists_forget_eq_self ℓ R' t

/-- **The tree map of a refinement is a bijection**: a fine derivation carries no
information beyond its coarse image and its fine root. -/
theorem forget_refine_bijective (ℓ : RefLabeling G V') (R' : V') :
    Function.Bijective (Coarsening.forget (refineCoarsening G ℓ) R') :=
  ⟨fun t₁ t₂ h => forget_refine_injective ℓ t₁ t₂ h, forget_refine_surjective ℓ R'⟩

/-- **The annotation bijection.** -/
noncomputable def annotEquiv (ℓ : RefLabeling G V') (R' : V') :
    (refineGraph G ℓ).Derivation R' ≃ G.Derivation (ℓ.base R') :=
  Equiv.ofBijective _ (forget_refine_bijective ℓ R')

/-- The annotation bijection is the tree map of the refinement, on the nose. -/
@[simp] theorem annotEquiv_apply (ℓ : RefLabeling G V') (R' : V')
    (t' : (refineGraph G ℓ).Derivation R') :
    annotEquiv ℓ R' t' = Coarsening.forget (refineCoarsening G ℓ) R' t' := rfl

/-- **The annotation map**: the fine derivation over a coarse one. -/
noncomputable def annotate (ℓ : RefLabeling G V') (R' : V')
    (t : G.Derivation (ℓ.base R')) : (refineGraph G ℓ).Derivation R' :=
  (annotEquiv ℓ R').symm t

/-- Annotating a coarse derivation and then erasing the annotation returns it. -/
@[simp] theorem forget_annotate (ℓ : RefLabeling G V') (R' : V')
    (t : G.Derivation (ℓ.base R')) :
    Coarsening.forget (refineCoarsening G ℓ) R' (annotate ℓ R' t) = t :=
  (annotEquiv ℓ R').apply_symm_apply t

/-- Erasing the annotation of a fine derivation and re-annotating returns it. -/
@[simp] theorem annotate_forget (ℓ : RefLabeling G V') (R' : V')
    (t' : (refineGraph G ℓ).Derivation R') :
    annotate ℓ R' (Coarsening.forget (refineCoarsening G ℓ) R' t') = t' :=
  (annotEquiv ℓ R').symm_apply_apply t'


variable {ℓ : RefLabeling G V'} {R' : V'}


variable {W : Type*} [Fintype W] {H : Skeleton W} {u : W}


end Annotation

end PricedGrammars
