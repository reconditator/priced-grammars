/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DoubleReferenceRejoin
public import PricedGrammars.Skeleton.FragmentCut
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum

/-!
# When a component is re-entered at most once, a cut of a given depth is unique

A completed return inside a set of rules carries one distinguished hole; plugging a
complete derivation there gives a complete derivation. Two returns of the *same size* with two
derivations plugged in can in general give one and the same derivation — the map that forgets which
node the cut was taken at is not injective. This file shows that when no production of a rule of the
set carries two distinct child occurrences whose rules lie in the set, that cannot happen: the two
returns and the two derivations coincide.

The reason is local, and it is the whole content of the file. Compare the two cuts from the root
down. As long as they pass through the same child occurrence they agree, and the induction descends.
The first time they part company, one production of one rule of the set carries two distinct child
occurrences whose rules lie in the set — the first occurrence is on one cut's path, the second on
the other's — which is exactly what is excluded. Off the two paths no hole is left, so
the side fragments are complete derivations read as fragments, determined by what they fill to.

## Main definitions

* `Skeleton.returnSum` — the weighted sum of the completed returns of one size at a rule
  inside a set of rules, read at an order.

## Main results

* `BlockLift.Fragment.ofDeriv_fill_of_isFinished`, `BlockLift.Fragment.eq_of_isFinished_of_fill_eq`
  — a fragment with no hole is determined by the derivation it fills to.
* `BlockLift.Fragment.hole_ne_of_child_ne` — a hole of a child, distinguished from another hole of
  that child, stays distinguished when both are read as holes of the production node.
* `BlockLift.Fragment.eq_hole_of_fill_eq` — **the uniqueness of the cut**: two fragments of the same
  number of production nodes, each with one distinguished hole at the same rule and no other hole,
  each with its path inside a set of rules that no production re-enters twice, that fill to the same
  derivation, are the same fragment with the same distinguished hole.
* `Skeleton.CompletedReturn.eq_of_splice_eq` — the same for completed returns: at equal sizes,
  splicing is injective in the pair of the return and the derivation.
* `Skeleton.returnSum_pos`, `Skeleton.returnSum_ne_top` — at strictly positive rows a return of the
  given size makes the return sum positive; where also no production of the set re-enters it twice,
  the order is nonnegative and the rule has a complete derivation, the return sums are finite.
* `Skeleton.returnSum_mul_strataSum_le` — **the return sums multiply into the graded sums**: at a
  set of rules no production re-enters twice, strictly positive rows and a nonnegative order, the
  graded sum at the sum of the sizes is at least the return sum times the graded sum.

## Modeling decisions

* **Pricing coordinates.** The uniqueness of the cut is pure combinatorics of derivations and
  fragments; the return sums read the caller's rows, whose only hypothesis is strict positivity, and
  raise a product of row entries to the order. No row is edited and no law is indexed by the order.
* **Branching is not excluded, re-entry twice is.** The hypothesis is on the productions of the
  rules of the given set only, and only about their references *into that set*: a production may
  carry any
  number of references to rules outside the set, and the rules outside the set may branch freely.
* **The size is part of the hypothesis.** A derivation carrying two nodes at one rule is cut at
  either of them, the shallower cut leaving a larger derivation hanging. Equal sizes fix the depth.
* **The conclusion is an equality of pairs.** Fragment and hole are delivered together, as one
  element of the sigma type, because the hole's type depends on the fragment.

## Scope

Not proved here: anything when the set of rules *is* re-entered twice by a production; that the cut
at a node reconstructs that node, and no correspondence between the nodes of a filled fragment and
the fragment's holes is built (none is needed); that the return sums are supermultiplicative under
grafting a return into a return, and so no Fekete limit for them; that they reach the growth rate.
No witness grammar is built.

## Tags

derivation fragment, cut, uniqueness, completed return, splicing, injectivity
-/

@[expose] public section

namespace PricedGrammars

namespace BlockLift

namespace Fragment

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A fragment with no hole is the derivation it fills to**, read as a fragment. -/
theorem ofDeriv_fill_of_isFinished : ∀ {R : V} (β : Fragment G R), β.IsFinished →
    ∀ g : ∀ S, β.Hole S → G.Derivation S, ofDeriv (β.fill g) = β
  | _, .hole B, hfin, _ => (hfin B ⟨PUnit.unit, rfl⟩).elim
  | _, .node p ch, hfin, g => by
      rw [Fragment.fill_node, ofDeriv_node]
      refine congrArg (Fragment.node p) (funext fun T => funext fun i => ?_)
      exact ofDeriv_fill_of_isFinished (ch T i) (fun S s => hfin S ⟨T, i, s⟩) _

/-- **A fragment with no hole is determined by the derivation it fills to.** -/
theorem eq_of_isFinished_of_fill_eq {R : V} {β β' : Fragment G R} (h : β.IsFinished)
    (h' : β'.IsFinished) (g : ∀ S, β.Hole S → G.Derivation S)
    (g' : ∀ S, β'.Hole S → G.Derivation S) (hfill : β.fill g = β'.fill g') : β = β' := by
  rw [← ofDeriv_fill_of_isFinished β h g, ← ofDeriv_fill_of_isFinished β' h' g', hfill]

/-- A hole of a child, distinguished from another hole of that child, stays distinguished when both
are read as holes of the production node. -/
theorem hole_ne_of_child_ne {A R T : V} {p : G.Production A}
    {ch : ∀ S, Fin (G.mult A p S) → Fragment G S} {i : Fin (G.mult A p T)}
    {u : (ch T i).Hole R} {S : V} {s : (ch T i).Hole S}
    (h : (⟨S, s⟩ : Σ X, (ch T i).Hole X) ≠ ⟨R, u⟩) :
    (⟨S, ⟨T, i, s⟩⟩ : Σ X, (Fragment.node p ch).Hole X) ≠ ⟨R, ⟨T, i, u⟩⟩ := by
  intro hEq
  refine h ?_
  obtain ⟨hS, hheq⟩ := Sigma.mk.inj hEq
  subst hS
  have h2 := eq_of_heq hheq
  have h3 : s = u := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)).2
  rw [h3]

/-- **The uniqueness of a cut of a given depth.** Two fragments with the same number of production
nodes, each carrying one distinguished hole at the rule `R` and no other hole, each with its
root-to-hole path inside a set of rules `C` that no production re-enters twice, that fill to one and
the same derivation, are the same fragment with the same distinguished hole. -/
theorem eq_hole_of_fill_eq {C : Finset V} (hE : ¬ G.EntersTwice C) {R : V} :
    ∀ {A : V} (β : Fragment G A) (u : β.Hole R) (g : ∀ S, β.Hole S → G.Derivation S),
      (∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨R, u⟩ → False) →
      (∀ W ∈ β.pathRules u, W ∈ C) →
      ∀ (β' : Fragment G A) (u' : β'.Hole R) (g' : ∀ S, β'.Hole S → G.Derivation S),
        (∀ (S : V) (s : β'.Hole S), (⟨S, s⟩ : Σ S, β'.Hole S) ≠ ⟨R, u'⟩ → False) →
        (∀ W ∈ β'.pathRules u', W ∈ C) →
        β.order = β'.order → β.fill g = β'.fill g' →
        (⟨β, u⟩ : Σ γ : Fragment G A, γ.Hole R) = ⟨β', u'⟩ := by
  intro A β
  induction β with
  | hole B =>
      intro u g hg hp β' u' g' hg' hp' horder hfill
      cases β' with
      | hole B =>
          exact congrArg (fun z : (Fragment.hole B : Fragment G B).Hole R =>
            (⟨Fragment.hole B, z⟩ : Σ γ : Fragment G B, γ.Hole R))
            (eq_of_order_eq_zero_hole (Fragment.hole B) rfl u u')
      | node q ch' =>
          rw [Fragment.order_hole, Fragment.order_node] at horder
          omega
  | node p ch ih =>
      intro u g hg hp β' u' g' hg' hp' horder hfill
      cases β' with
      | hole B =>
          rw [Fragment.order_hole, Fragment.order_node] at horder
          omega
      | node p' ch' =>
          rw [Fragment.fill_node, Fragment.fill_node] at hfill
          injection hfill with _ hpe hche
          subst hpe
          have hchfill : ∀ (W : V) (j : Fin (G.mult _ p W)),
              (ch W j).fill (fun S s => g S ⟨W, j, s⟩)
                = (ch' W j).fill (fun S s => g' S ⟨W, j, s⟩) :=
            fun W j => congrFun (congrFun (eq_of_heq hche) W) j
          obtain ⟨T, i, u2⟩ := u
          obtain ⟨T', i', u2'⟩ := u'
          by_cases hTi : (⟨T, i⟩ : Σ W, Fin (G.mult _ p W)) = ⟨T', i'⟩
          · have hT : T = T' := congrArg Sigma.fst hTi
            subst hT
            have hi : i = i' := eq_of_heq (Sigma.mk.inj hTi).2
            subst hi
            -- off the path both fragments are finished, hence equal
            have hoff : ∀ (W : V) (j : Fin (G.mult _ p W)),
                (⟨W, j⟩ : Σ W, Fin (G.mult _ p W)) ≠ ⟨T, i⟩ → ch W j = ch' W j := by
              intro W j hne
              refine eq_of_isFinished_of_fill_eq (fun S s => hg S ⟨W, j, s⟩ ?_)
                (fun S s => hg' S ⟨W, j, s⟩ ?_) _ _ (hchfill W j)
              · intro hEq
                exact hne (congrArg (fun z : Σ X : V, (Fragment.node p ch).Hole X =>
                  (⟨z.2.1, z.2.2.1⟩ : Σ X, Fin (G.mult _ p X))) hEq)
              · intro hEq
                exact hne (congrArg (fun z : Σ X : V, (Fragment.node p ch').Hole X =>
                  (⟨z.2.1, z.2.2.1⟩ : Σ X, Fin (G.mult _ p X))) hEq)
            -- the orders of the two distinguished children therefore agree
            have hord : (ch T i).order = (ch' T i).order := by
              classical
              rw [Fragment.order_node, Fragment.order_node] at horder
              have hsig : ∀ ζ : ∀ W, Fin (G.mult _ p W) → Fragment G W,
                  ∑ W : V, ∑ j : Fin (G.mult _ p W), (ζ W j).order
                    = ∑ x : Σ W : V, Fin (G.mult _ p W), (ζ x.1 x.2).order :=
                fun ζ => (Fintype.sum_sigma fun x : Σ W : V, Fin (G.mult _ p W) =>
                  (ζ x.1 x.2).order).symm
              rw [hsig ch, hsig ch'] at horder
              have hsplit : ∀ ζ : ∀ W, Fin (G.mult _ p W) → Fragment G W,
                  (ζ T i).order +
                      ∑ x ∈ (Finset.univ.erase (⟨T, i⟩ : Σ W : V, Fin (G.mult _ p W))),
                        (ζ x.1 x.2).order
                    = ∑ x : Σ W : V, Fin (G.mult _ p W), (ζ x.1 x.2).order :=
                fun ζ => Finset.add_sum_erase Finset.univ
                  (fun x : Σ W : V, Fin (G.mult _ p W) => (ζ x.1 x.2).order)
                  (Finset.mem_univ (⟨T, i⟩ : Σ W : V, Fin (G.mult _ p W)))
              have herase : ∑ x ∈ (Finset.univ.erase (⟨T, i⟩ : Σ W : V, Fin (G.mult _ p W))),
                  (ch x.1 x.2).order
                  = ∑ x ∈ (Finset.univ.erase (⟨T, i⟩ : Σ W : V, Fin (G.mult _ p W))),
                    (ch' x.1 x.2).order :=
                Finset.sum_congr rfl fun x hx =>
                  congrArg Fragment.order (hoff x.1 x.2 (Finset.ne_of_mem_erase hx))
              rw [← hsplit ch, ← hsplit ch', herase] at horder
              omega
            -- the induction hypothesis at the distinguished child
            have hkey := ih T i u2 (fun S s => g S ⟨T, i, s⟩)
              (fun S s hne => hg S ⟨T, i, s⟩ (hole_ne_of_child_ne hne))
              (fun W hW => hp W (List.mem_cons_of_mem _ hW))
              (ch' T i) u2' (fun S s => g' S ⟨T, i, s⟩)
              (fun S s hne => hg' S ⟨T, i, s⟩ (hole_ne_of_child_ne hne))
              (fun W hW => hp' W (List.mem_cons_of_mem _ hW))
              hord (hchfill T i)
            have hchch : ch = ch' := by
              funext W j
              by_cases hWj : (⟨W, j⟩ : Σ W, Fin (G.mult _ p W)) = ⟨T, i⟩
              · have hW : W = T := congrArg Sigma.fst hWj
                subst hW
                have hj : j = i := eq_of_heq (Sigma.mk.inj hWj).2
                subst hj
                exact congrArg Sigma.fst hkey
              · exact hoff W j hWj
            subst hchch
            have hu2 : u2 = u2' := eq_of_heq (Sigma.mk.inj hkey).2
            subst hu2
            rfl
          · -- the two paths part company: the production re-enters `C` twice
            exfalso
            refine hE ⟨_, hp _ (Fragment.root_mem_pathRules _ _), p, T, i, T', i', ?_, ?_, hTi⟩
            · exact hp T (List.mem_cons_of_mem _ (Fragment.root_mem_pathRules _ _))
            · exact hp' T' (List.mem_cons_of_mem _ (Fragment.root_mem_pathRules _ _))

end Fragment

end BlockLift

namespace Skeleton

open BlockLift

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace CompletedReturn

/-- **Splicing is injective in the pair, at equal sizes**, when no production of a rule of the set
re-enters it twice: two completed returns of one size with two complete derivations plugged in that
give the same derivation are the same return and the same derivation. -/
theorem eq_of_splice_eq {C : Finset V} (hE : ¬ G.EntersTwice C) {R : V}
    {ρ ρ' : G.CompletedReturn C R} {σ σ' : G.Derivation R} (hsize : ρ.size = ρ'.size)
    (h : ρ.splice σ = ρ'.splice σ') : ρ = ρ' ∧ σ = σ' := by
  have hkey := Fragment.eq_hole_of_fill_eq hE ρ.toFragment ρ.targetHole
    (Fragment.spliceFun ρ.toFragment ρ.targetHole ρ.unique_hole σ) ρ.unique_hole ρ.path_mem
    ρ'.toFragment ρ'.targetHole (Fragment.spliceFun ρ'.toFragment ρ'.targetHole ρ'.unique_hole σ')
    ρ'.unique_hole ρ'.path_mem hsize h
  have hfill : ρ.toFragment.fill (Fragment.spliceFun ρ.toFragment ρ.targetHole ρ.unique_hole σ)
      = ρ.toFragment.fill (Fragment.spliceFun ρ.toFragment ρ.targetHole ρ.unique_hole σ') := by
    have hβ : ρ.toFragment = ρ'.toFragment := congrArg Sigma.fst hkey
    obtain ⟨β, u, hs, hpm⟩ := ρ
    obtain ⟨β', u', hs', hpm'⟩ := ρ'
    cases hβ
    have hu : u = u' := eq_of_heq (Sigma.mk.inj hkey).2
    cases hu
    exact h
  refine ⟨?_, ?_⟩
  · have hβ : ρ.toFragment = ρ'.toFragment := congrArg Sigma.fst hkey
    obtain ⟨β, u, hs, hpm⟩ := ρ
    obtain ⟨β', u', hs', hpm'⟩ := ρ'
    cases hβ
    have hu : u = u' := eq_of_heq (Sigma.mk.inj hkey).2
    cases hu
    rfl
  · have := Fragment.eq_of_fill_eq ρ.toFragment ρ.targetHole _ _ hfill
    rwa [Fragment.spliceFun_self, Fragment.spliceFun_self] at this

end CompletedReturn

/-! ### The weighted return sums -/

open scoped ENNReal

/-- **The weighted sum of the completed returns of one size** at a rule inside a set of rules, read
at an order: the sum, over the completed returns at the rule inside the set whose size is the given
one, of the fragment's own factor raised to the order. -/
noncomputable def returnSum (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) (R : V) (a : ℕ)
    (β : ℝ) : ℝ≥0∞ :=
  ∑' ρ : {ρ : G.CompletedReturn C R // ρ.size = a},
    ENNReal.ofReal (ρ.1.toFragment.nodeProd Q) ^ β

/-- **A return of the given size makes its return sum positive.** Here `Q` is strictly positive. -/
theorem returnSum_pos {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V} {R : V} {a : ℕ}
    (ha : a ∈ G.returnSizes C R) (β : ℝ) : 0 < G.returnSum Q C R a β := by
  obtain ⟨ρ, hρ⟩ := mem_returnSizes.mp ha
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (⟨ρ, hρ⟩ :
    {ρ : G.CompletedReturn C R // ρ.size = a}))
  exact ENNReal.rpow_pos
    (ENNReal.ofReal_pos.mpr (BlockLift.Fragment.nodeProd_pos hQ ρ.toFragment))
    ENNReal.ofReal_ne_top

/-- **The graded sums dominate the return sums times the graded sums.** Splicing a complete
derivation into a completed return of a fixed size adds the sizes, multiplies the likelihood by the
return's own factor, and — no production of the set re-entering it twice — is injective in the pair.
Here `Q` is strictly positive and the order `β` is nonnegative. -/
theorem returnSum_mul_strataSum_le {C : Finset V} (hE : ¬ G.EntersTwice C) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {R : V} {β : ℝ} (hβ : 0 ≤ β) (a t : ℕ) :
    G.returnSum Q C R a β * G.strataSum Q R t β ≤ G.strataSum Q R (a + t) β := by
  classical
  have hinj : Function.Injective
      (fun x : {ρ : G.CompletedReturn C R // ρ.size = a} × G.Derivation R =>
        x.1.1.splice x.2) := by
    rintro ⟨⟨ρ, hρ⟩, σ⟩ ⟨⟨ρ', hρ'⟩, σ'⟩ h
    obtain ⟨h1, h2⟩ := CompletedReturn.eq_of_splice_eq hE (by rw [hρ, hρ']) h
    cases h1
    cases h2
    rfl
  have hprod : ∑' x : {ρ : G.CompletedReturn C R // ρ.size = a} × G.Derivation R,
      ENNReal.ofReal (x.1.1.toFragment.nodeProd Q) ^ β * gradedTerm Q t β x.2
        = G.returnSum Q C R a β * G.strataSum Q R t β := by
    rw [returnSum, strataSum_eq_tsum_gradedTerm,
      ENNReal.tsum_prod (f := fun (y : {ρ : G.CompletedReturn C R // ρ.size = a})
        (σ : G.Derivation R) =>
          ENNReal.ofReal (y.1.toFragment.nodeProd Q) ^ β * gradedTerm Q t β σ)]
    exact (tsum_congr fun _ => ENNReal.tsum_mul_left).trans ENNReal.tsum_mul_right
  have hterm : ∀ x : {ρ : G.CompletedReturn C R // ρ.size = a} × G.Derivation R,
      ENNReal.ofReal (x.1.1.toFragment.nodeProd Q) ^ β * gradedTerm Q t β x.2
        ≤ gradedTerm Q (a + t) β (x.1.1.splice x.2) := by
    rintro ⟨⟨ρ, hρ⟩, σ⟩
    by_cases hs : DerivationLaw.nodeCount σ = t
    · have hsz : DerivationLaw.nodeCount (ρ.splice σ) = a + t := by
        rw [CompletedReturn.nodeCount_splice, hρ, hs]
      have hnp : 0 ≤ ρ.toFragment.nodeProd Q :=
        (BlockLift.Fragment.nodeProd_pos hQ ρ.toFragment).le
      rw [gradedTerm_of_eq Q β hsz, gradedTerm_of_eq Q β hs, CompletedReturn.prob_splice,
        ENNReal.ofReal_mul hnp, ENNReal.mul_rpow_of_nonneg _ _ hβ]
    · rw [gradedTerm_of_ne Q β hs, mul_zero]
      exact zero_le
  calc G.returnSum Q C R a β * G.strataSum Q R t β
      = ∑' x : {ρ : G.CompletedReturn C R // ρ.size = a} × G.Derivation R,
          ENNReal.ofReal (x.1.1.toFragment.nodeProd Q) ^ β * gradedTerm Q t β x.2 := hprod.symm
    _ ≤ ∑' x : {ρ : G.CompletedReturn C R // ρ.size = a} × G.Derivation R,
          gradedTerm Q (a + t) β (x.1.1.splice x.2) := ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' d : G.Derivation R, gradedTerm Q (a + t) β d :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj _
    _ = G.strataSum Q R (a + t) β := (strataSum_eq_tsum_gradedTerm Q R (a + t) β).symm

/-- **The return sums are finite**: they are dominated by a graded sum divided by a positive one.
Here `Q` is strictly positive, no production of the set `C` re-enters it twice, the order `β` is
nonnegative and `R` has a complete derivation. -/
theorem returnSum_ne_top {C : Finset V} (hE : ¬ G.EntersTwice C) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {R : V} {β : ℝ} (hβ : 0 ≤ β) (a : ℕ) (τ : G.Derivation R) :
    G.returnSum Q C R a β ≠ ⊤ := by
  have hpos : 0 < G.strataSum Q R (DerivationLaw.nodeCount τ) β :=
    strataSum_pos_of_derivation Q β τ rfl (RootConditioning.prob_pos hQ τ)
  have hle := returnSum_mul_strataSum_le hE hQ hβ (R := R) a
    (DerivationLaw.nodeCount τ)
  intro hcon
  rw [hcon, ENNReal.top_mul hpos.ne'] at hle
  exact absurd (top_le_iff.mp hle)
    (strataSum_ne_top_of_isPositiveLaw hQ R (a + DerivationLaw.nodeCount τ) β)

end Skeleton

section

open PricedGrammars.BlockLift PricedGrammars.BlockLift.Fragment
open PricedGrammars.Skeleton
variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The uniqueness of a cut of a given path length.** Two fragments, each carrying one
distinguished hole at the rule `R` and no other hole, each with its root-to-hole path inside a set
of rules `C` that no production re-enters twice, with paths of the same length, that fill to one and
the same derivation, are the same fragment with the same distinguished hole. -/
theorem BlockLift.Fragment.eq_hole_of_fill_eq_of_length {C : Finset V} (hE : ¬ G.EntersTwice C)
    {R : V} :
    ∀ {A : V} (β : Fragment G A) (u : β.Hole R) (g : ∀ S, β.Hole S → G.Derivation S),
      (∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨R, u⟩ → False) →
      (∀ W ∈ β.pathRules u, W ∈ C) →
      ∀ (β' : Fragment G A) (u' : β'.Hole R) (g' : ∀ S, β'.Hole S → G.Derivation S),
        (∀ (S : V) (s : β'.Hole S), (⟨S, s⟩ : Σ S, β'.Hole S) ≠ ⟨R, u'⟩ → False) →
        (∀ W ∈ β'.pathRules u', W ∈ C) →
        (β.pathRules u).length = (β'.pathRules u').length → β.fill g = β'.fill g' →
        (⟨β, u⟩ : Σ γ : Fragment G A, γ.Hole R) = ⟨β', u'⟩ := by
  intro A β
  induction β with
  | hole B =>
      intro u g hg hp β' u' g' hg' hp' hlen hfill
      cases β' with
      | hole B =>
          exact congrArg (fun z : (Fragment.hole B : Fragment G B).Hole R =>
            (⟨Fragment.hole B, z⟩ : Σ γ : Fragment G B, γ.Hole R))
            (eq_of_order_eq_zero_hole (Fragment.hole B) rfl u u')
      | node q ch' =>
          have := two_le_length_pathRules_node q ch' u'
          rw [pathRules_hole, List.length_singleton] at hlen
          omega
  | node p ch ih =>
      intro u g hg hp β' u' g' hg' hp' hlen hfill
      cases β' with
      | hole B =>
          have := two_le_length_pathRules_node p ch u
          rw [pathRules_hole, List.length_singleton] at hlen
          omega
      | node p' ch' =>
          rw [Fragment.fill_node, Fragment.fill_node] at hfill
          injection hfill with _ hpe hche
          subst hpe
          have hchfill : ∀ (W : V) (j : Fin (G.mult _ p W)),
              (ch W j).fill (fun S s => g S ⟨W, j, s⟩)
                = (ch' W j).fill (fun S s => g' S ⟨W, j, s⟩) :=
            fun W j => congrFun (congrFun (eq_of_heq hche) W) j
          obtain ⟨T, i, u2⟩ := u
          obtain ⟨T', i', u2'⟩ := u'
          by_cases hTi : (⟨T, i⟩ : Σ W, Fin (G.mult _ p W)) = ⟨T', i'⟩
          · have hT : T = T' := congrArg Sigma.fst hTi
            subst hT
            have hi : i = i' := eq_of_heq (Sigma.mk.inj hTi).2
            subst hi
            have hoff : ∀ (W : V) (j : Fin (G.mult _ p W)),
                (⟨W, j⟩ : Σ W, Fin (G.mult _ p W)) ≠ ⟨T, i⟩ → ch W j = ch' W j := by
              intro W j hne
              refine eq_of_isFinished_of_fill_eq (fun S s => hg S ⟨W, j, s⟩ ?_)
                (fun S s => hg' S ⟨W, j, s⟩ ?_) _ _ (hchfill W j)
              · intro hEq
                exact hne (congrArg (fun z : Σ X : V, (Fragment.node p ch).Hole X =>
                  (⟨z.2.1, z.2.2.1⟩ : Σ X, Fin (G.mult _ p X))) hEq)
              · intro hEq
                exact hne (congrArg (fun z : Σ X : V, (Fragment.node p ch').Hole X =>
                  (⟨z.2.1, z.2.2.1⟩ : Σ X, Fin (G.mult _ p X))) hEq)
            have hlen' : ((ch T i).pathRules u2).length = ((ch' T i).pathRules u2').length :=
              Nat.succ_injective hlen
            have hkey := ih T i u2 (fun S s => g S ⟨T, i, s⟩)
              (fun S s hne => hg S ⟨T, i, s⟩ (hole_ne_of_child_ne hne))
              (fun W hW => hp W (List.mem_cons_of_mem _ hW))
              (ch' T i) u2' (fun S s => g' S ⟨T, i, s⟩)
              (fun S s hne => hg' S ⟨T, i, s⟩ (hole_ne_of_child_ne hne))
              (fun W hW => hp' W (List.mem_cons_of_mem _ hW))
              hlen' (hchfill T i)
            have hchch : ch = ch' := by
              funext W j
              by_cases hWj : (⟨W, j⟩ : Σ W, Fin (G.mult _ p W)) = ⟨T, i⟩
              · have hW : W = T := congrArg Sigma.fst hWj
                subst hW
                have hj : j = i := eq_of_heq (Sigma.mk.inj hWj).2
                subst hj
                exact congrArg Sigma.fst hkey
              · exact hoff W j hWj
            subst hchch
            have hu2 : u2 = u2' := eq_of_heq (Sigma.mk.inj hkey).2
            subst hu2
            rfl
          · exfalso
            refine hE ⟨_, hp _ (Fragment.root_mem_pathRules _ _), p, T, i, T', i', ?_, ?_, hTi⟩
            · exact hp T (List.mem_cons_of_mem _ (Fragment.root_mem_pathRules _ _))
            · exact hp' T' (List.mem_cons_of_mem _ (Fragment.root_mem_pathRules _ _))

end

end PricedGrammars
