/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.FragmentFillLikelihood
public import PricedGrammars.Skeleton.FragmentHoleGraft
public import PricedGrammars.Skeleton.NodeSubtree
import PricedGrammars.Classical.Topology.PiTsum

/-!
# Cutting a derivation at a node, and the reversibility of splicing

Filling a partial derivation — a fragment — with complete derivations at its holes builds a
complete derivation. This file provides the inverse operation and the injectivity that makes the
two a genuine correspondence: a complete derivation can be cut at ANY node of it into the fragment
above that node, with its one hole there, together with the complete derivation hanging at the
node; filling the fragment again returns the derivation unchanged. Splicing a derivation into such
a cut is injective, and the size and the likelihood of the result are the sums, resp. the products,
of the two pieces'.

## Main definitions

* `Skeleton.replaceChild` — a family indexed by the child occurrences of a production, with
  the value at one named occurrence replaced.
* `BlockLift.Fragment.graftHoleInv` — where a hole of a graft comes from: the hole grafted at, and
  the hole inside the grafted fragment. A left inverse of the hole map.
* `BlockLift.Fragment.spliceAt` — **splicing**: the derivation obtained by putting a complete
  derivation at one named hole of a fragment with no other hole.
* `Skeleton.CompletedReturn.splice` — the same operation on a completed return.
* `BlockLift.refCut` — the cut of a derivation at a relation `H` between rules: every child
  occurrence of rule `T` below a node of rule `R` with `H R T` becomes a hole carrying the
  derivation below it, every other child is cut in turn.

## Main results

* `BlockLift.Fragment.fill_injective` — **filling is injective in the pieces**: for one fragment,
  two families of complete derivations giving the same derivation are the same family.
* `BlockLift.Fragment.graftHole_injective`, `BlockLift.Fragment.graftHoleInv_graftHole` — **the hole
  map of a graft is injective**, with `graftHoleInv` as a left inverse.
* `BlockLift.Fragment.exists_fill_of_matches` — a fragment agreeing with a derivation cuts it.
* `BlockLift.Fragment.fill_graft` — filling a graft is filling the pieces.
* `BlockLift.toDeriv_refCut` (with `BlockLift.refCut_node`) — the cut at a relation loses
  nothing: filling the cut fragment with its pieces returns the derivation, for every `H`.
* `DerivationNodes.Node.exists_cut` — **the cut at an arbitrary node**: the fragment above it, the
  hole at it, and the family of derivations hanging, with filling returning the derivation, the
  derivation at the hole being the sub-derivation at the node, and the fragment having no other
  hole.
* `DerivationNodes.Node.exists_cut_split` — the same, with the size and the likelihood of the
  derivation split between the fragment and the sub-derivation at the node.
* `BlockLift.Fragment.spliceAt_injective` — **splicing is injective**: distinct derivations
  spliced at one cut give distinct derivations.
* `BlockLift.Fragment.spliceAt_fill`, `Skeleton.CompletedReturn.nodeCount_splice`,
  `Skeleton.CompletedReturn.prob_splice` — splicing reassembles a cut, and adds the sizes
  and multiplies the likelihoods.
* `Skeleton.CompletedReturn.nodeCount_iterate_splice`,
  `Skeleton.CompletedReturn.prob_iterate_splice` — splicing one return `k` times adds `k`
  times its size and multiplies the likelihood by the `k`-th power of its factor.

## Modeling decisions

* **Pricing coordinates.** Everything here is combinatorics of derivations and of their holes. The
  statements that mention a law read a fixed family of row entries `Q` and multiply the entries the
  pieces name, or (`BlockLift.Fragment.measure_fill_image`) take measures on derivations whose point
  masses factor; no row is formed, tilted, floored or smoothed.
* **The cut is taken at a node, not at a first return.** `Node.exists_cut` takes an arbitrary node
  of an arbitrary complete derivation; a first return, a deepest node inside a set of rules, or
  any other named node is an instance of it. Nothing asks the grammar to be acyclic, irreducible
  or single-reference, and nothing asks the fragment to be linear.
* **The fragment above a node keeps the hanging sub-derivations.** The cut leaves one hole, at the
  node; there is no other, because the siblings along the path are kept expanded in full. So the
  fragment's own number of production nodes is the size of the derivation less the size of the
  sub-derivation at the node, which is what `exists_cut_split` reads.
* **Existence rather than a named cut map.** The cut is delivered as an existence statement
  because the fragment above a node is built by replacing one child occurrence, and every use of
  it goes through the three clauses rather than through the construction. Uniqueness of the
  hanging family, given the fragment, is `fill_injective`.
* **Universes.** Everything is stated for rules in an arbitrary universe, `{V : Type*}`.
  Decidable equality of the rules is asked where the holes are enumerated or one child occurrence
  is named; it is a property of the index type of the rules and narrows no grammar class.

## Scope

The cut is delivered at a node, and splicing at a FIXED cut is injective. The map that forgets the
node — sending a pair (fragment above, derivation hanging) to the assembled derivation alone — is
not claimed to be injective: two distinct nodes of one derivation can give two cuts that assemble to
that derivation, so a count over pairs bounds a count over derivations only after the node is
carried or divided out. Not proved here: that the cut at a node reconstructs that same node (the
node correspondence through filling is not built), that the rules on the path to the cut lie in a
given set, hence no packaging of the cut as a completed return; nothing about spans, strata,
censuses, growth rates or pressures. No node deepest inside a set of rules is named or shown to
exist here.

## Tags

derivation, fragment, cut, node, splicing, injectivity, likelihood, size
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Derivation

variable {V : Type*} [Fintype V] {G : Skeleton V}

end Derivation

/-- **Replacing one child occurrence** of a production: the family `f`, with the value at the
named occurrence `⟨S, i⟩` replaced by `v`. -/
def replaceChild {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {F : V → Sort*}
    {R : V} {p : G.Production R} (f : ∀ T, Fin (G.mult R p T) → F T) {S : V}
    (i : Fin (G.mult R p S)) (v : F S) (T : V) (j : Fin (G.mult R p T)) : F T :=
  Function.update (fun c : Σ U, Fin (G.mult R p U) => f c.1 c.2) ⟨S, i⟩ v ⟨T, j⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- At the named occurrence the replacement takes the new value. -/
theorem replaceChild_self {F : V → Sort*} {R : V} {p : G.Production R}
    (f : ∀ T, Fin (G.mult R p T) → F T) {S : V} (i : Fin (G.mult R p S)) (v : F S) :
    replaceChild f i v S i = v :=
  Function.update_self (β := fun c : Σ U, Fin (G.mult R p U) => F c.1) ⟨S, i⟩ v _

/-- At every other occurrence the replacement takes the old value. -/
theorem replaceChild_of_ne {F : V → Sort*} {R : V} {p : G.Production R}
    (f : ∀ T, Fin (G.mult R p T) → F T) {S : V} (i : Fin (G.mult R p S)) (v : F S)
    {T : V} {j : Fin (G.mult R p T)} (h : (⟨T, j⟩ : Σ U, Fin (G.mult R p U)) ≠ ⟨S, i⟩) :
    replaceChild f i v T j = f T j :=
  Function.update_of_ne (β := fun c : Σ U, Fin (G.mult R p U) => F c.1) h v _

end Skeleton

namespace BlockLift

namespace Fragment

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Filling is injective in the pieces -/

/-- **Filling is injective in the pieces.** Two families of complete derivations placed at the
holes of one fragment that give the same derivation are the same family: nothing about the pieces
is lost by splicing them into the fragment. -/
theorem fill_injective : ∀ {R : V} (β : Fragment G R)
    (g g' : ∀ S, β.Hole S → G.Derivation S), β.fill g = β.fill g' → g = g' := by
  intro R β
  induction β with
  | hole R =>
    intro g g' h
    rw [fill_hole, fill_hole] at h
    funext S s
    obtain ⟨u, rfl⟩ := s
    cases u
    exact h
  | node p ch ih =>
    intro g g' h
    rw [fill_node, fill_node] at h
    injection h with _ _ hch'
    funext S s
    obtain ⟨T, i, s⟩ := s
    exact congrFun (congrFun (ih T i _ _ (congrFun (congrFun hch' T) i)) S) s

/-- **The derivation at one hole is determined by the filled derivation.** -/
theorem eq_of_fill_eq {R T : V} (β : Fragment G R) (u : β.Hole T)
    (g g' : ∀ S, β.Hole S → G.Derivation S) (h : β.fill g = β.fill g') : g T u = g' T u :=
  congrFun (congrFun (fill_injective β g g' h) T) u

/-! ### A complete derivation read as a fragment -/

/-- **Filling a complete derivation read as a fragment returns it.** -/
theorem fill_ofDeriv : ∀ {R : V} (w : G.Derivation R)
    (g : ∀ U, (ofDeriv w).Hole U → G.Derivation U), (ofDeriv w).fill g = w
  | _, .node p ch, _g =>
      congrArg (Derivation.node p) (funext fun T => funext fun i => fill_ofDeriv (ch T i) _)

/-- **Filling a fragment known to be a complete derivation returns that derivation**, in the form
that applies without rewriting under the type of the filling family. -/
theorem fill_eq_of_eq_ofDeriv {R : V} {β : Fragment G R} {w : G.Derivation R}
    (h : β = ofDeriv w) (g : ∀ U, β.Hole U → G.Derivation U) : β.fill g = w := by
  subst h
  exact fill_ofDeriv w g

/-! ### A fragment that agrees with a derivation cuts it -/

/-- **A fragment that agrees with a derivation cuts it**: there is a family of complete
derivations at its holes filling it to that derivation. With `fill_injective` the family is
unique, so agreeing is exactly being a cut. -/
theorem exists_fill_of_matches : ∀ {R : V} {β : Fragment G R} {τ : G.Derivation R},
    β.Matches τ → ∃ g : ∀ S, β.Hole S → G.Derivation S, β.fill g = τ := by
  intro R β τ h
  induction h with
  | hole τ => exact ⟨fun _ s => s.2 ▸ τ, rfl⟩
  | @node _ p _ _ _ ih =>
    choose G₀ hG₀ using ih
    exact ⟨fun T s => G₀ s.1 s.2.1 T s.2.2,
      congrArg (Derivation.node p) (funext fun T => funext fun i => hG₀ T i)⟩

/-! ### Filling a graft -/

/-- **Filling a graft is filling the pieces**: the derivation obtained by filling the holes of a
graft is the outer fragment filled with the grafted fragments, each filled at its own holes. -/
theorem fill_graft : ∀ {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S)
    (g : ∀ U, (β.graft f).Hole U → G.Derivation U),
    (β.graft f).fill g = β.fill fun S s => (f S s).fill fun U x => g U (β.graftHole f s x)
  | _, .hole _, _f, _g => rfl
  | _, .node p ch, f, g =>
      congrArg (Derivation.node p) (funext fun T => funext fun i =>
        fill_graft (ch T i) (fun S s => f S ⟨T, i, s⟩) fun U x => g U ⟨T, i, x⟩)

/-! ### The holes of a graft, named from the pieces -/

/-- **Where a hole of a graft comes from**: the hole of the outer fragment the piece was grafted at,
together with the hole inside that piece. This is the inverse of the hole map
(`graftHoleInv_graftHole`, with `BlockLift.Fragment.exists_graftHole`). -/
def graftHoleInv : ∀ {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S) {U : V},
    (β.graft f).Hole U → Σ T : V, Σ t : β.Hole T, (f T t).Hole U
  | _, .hole R, _, _, y => ⟨R, ⟨PUnit.unit, rfl⟩, y⟩
  | _, .node p ch, f, U, y =>
      have y' : Σ T : V, Σ i : Fin (G.mult _ p T),
          ((ch T i).graft fun S s => f S ⟨T, i, s⟩).Hole U := y
      have z := graftHoleInv (ch y'.1 y'.2.1) (fun S s => f S ⟨y'.1, y'.2.1, s⟩) y'.2.2
      ⟨z.1, ⟨y'.1, y'.2.1, z.2.1⟩, z.2.2⟩

/-- **Naming a hole of a graft and reading it back returns it.** -/
theorem graftHoleInv_graftHole : ∀ {R : V} (β : Fragment G R)
    (f : ∀ S, β.Hole S → Fragment G S) {T : V} (t : β.Hole T) {U : V} (x : (f T t).Hole U),
    β.graftHoleInv f (β.graftHole f t x) = ⟨T, t, x⟩ := by
  intro R β
  induction β with
  | hole R =>
    intro f T t U x
    obtain ⟨u, rfl⟩ := t
    cases u
    rfl
  | node p ch ih =>
    intro f T t U x
    obtain ⟨W, i, t⟩ := t
    exact congrArg (fun z : Σ A : V, Σ s : (ch W i).Hole A, (f A ⟨W, i, s⟩).Hole U =>
        (⟨z.1, ⟨W, i, z.2.1⟩, z.2.2⟩ :
          Σ A : V, Σ s : (Fragment.node p ch).Hole A, (f A s).Hole U))
      (ih W i (fun S s => f S ⟨W, i, s⟩) t x)

/-- **The hole map of a graft is injective**: two holes of grafted pieces naming the same hole of
the graft are the same hole of the same piece, grafted at the same hole. With the surjectivity the
holes of a graft are exactly the holes of its pieces, so a sum over them does not overcount. -/
theorem graftHole_injective {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S)
    {T T' U : V} (t : β.Hole T) (t' : β.Hole T') (x : (f T t).Hole U) (x' : (f T' t').Hole U)
    (h : β.graftHole f t x = β.graftHole f t' x') :
    (⟨T, t, x⟩ : Σ T : V, Σ t : β.Hole T, (f T t).Hole U) = ⟨T', t', x'⟩ := by
  rw [← graftHoleInv_graftHole β f t x, ← graftHoleInv_graftHole β f t' x', h]

/-! ### A cut with one distinguished hole: size, likelihood and splicing -/

section Collapse

variable [DecidableEq V]

/-- **A sum over the holes collapses** to the value at one named hole when every other hole
contributes `0`. -/
theorem sum_hole_eq_of_eq_zero {R T : V} (β : Fragment G R) {M : Type*} [AddCommMonoid M]
    (φ : ∀ S, β.Hole S → M) (u : β.Hole T)
    (h : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → φ S s = 0) :
    ∑ S, ∑ s : β.Hole S, φ S s = φ T u := by
  rw [Finset.sum_eq_single T (fun S _ hS => ?_) (fun hc => absurd (Finset.mem_univ T) hc)]
  · exact Fintype.sum_eq_single u fun s hs => h T s fun hEq => hs (eq_of_heq (Sigma.mk.inj hEq).2)
  · exact Finset.sum_eq_zero fun s _ => h S s fun hEq => hS (congrArg Sigma.fst hEq)

/-- **A product over the holes collapses** to the value at one named hole when every other hole
contributes `1`. -/
theorem prod_hole_eq_of_eq_one {R T : V} (β : Fragment G R) {M : Type*} [CommMonoid M]
    (φ : ∀ S, β.Hole S → M) (u : β.Hole T)
    (h : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → φ S s = 1) :
    ∏ S, ∏ s : β.Hole S, φ S s = φ T u := by
  rw [Finset.prod_eq_single T (fun S _ hS => ?_) (fun hc => absurd (Finset.mem_univ T) hc)]
  · exact Fintype.prod_eq_single u fun s hs => h T s fun hEq => hs (eq_of_heq (Sigma.mk.inj hEq).2)
  · exact Finset.prod_eq_one fun s _ => h S s fun hEq => hS (congrArg Sigma.fst hEq)

end Collapse

/-- **The size of a derivation splits at a cut**: when the fragment has no hole but one, the size
of the filled derivation is the fragment's number of production nodes plus the size of the
derivation at the distinguished hole. -/
theorem nodeCount_fill_of_unique_hole {R T : V} (β : Fragment G R)
    (g : ∀ S, β.Hole S → G.Derivation S) (u : β.Hole T)
    (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → False) :
    DerivationLaw.nodeCount (β.fill g) =
      β.order + DerivationLaw.nodeCount (g T u) := by
  classical
  rw [nodeCount_fill, sum_hole_eq_of_eq_zero β (fun S s => DerivationLaw.nodeCount (g S s)) u]
  intro S s hne
  exact (hs S s hne).elim

/-- **The likelihood of a derivation splits at a cut**: when the fragment has no hole but one, the
likelihood of the filled derivation is the fragment's own factor times the likelihood of the
derivation at the distinguished hole. -/
theorem prob_fill_of_unique_hole (Q : G.ProdFun) {R T : V} (β : Fragment G R)
    (g : ∀ S, β.Hole S → G.Derivation S) (u : β.Hole T)
    (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → False) :
    (β.fill g).prob Q = β.nodeProd Q * (g T u).prob Q := by
  classical
  rw [prob_fill, prod_hole_eq_of_eq_one β (fun S s => (g S s).prob Q) u]
  intro S s hne
  exact (hs S s hne).elim

/-- **The family that splices at one hole**: the derivation `σ` at the named hole `u`; the
hypothesis says the fragment has no other hole. The holes carry no decidable equality, so the
comparison is the classical one. -/
noncomputable def spliceFun {R T : V} (β : Fragment G R) (u : β.Hole T)
    (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → False)
    (σ : G.Derivation T) (S : V) (s : β.Hole S) : G.Derivation S :=
  @dite _ ((⟨S, s⟩ : Σ S, β.Hole S) = ⟨T, u⟩) (Classical.propDecidable _)
    (fun h => cast (congrArg G.Derivation (congrArg Sigma.fst h).symm) σ)
    (fun h => (hs S s h).elim)

/-- At the named hole the splicing family gives the derivation spliced in. -/
theorem spliceFun_self {R T : V} (β : Fragment G R) (u : β.Hole T)
    (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → False)
    (σ : G.Derivation T) : β.spliceFun u hs σ T u = σ :=
  dif_pos rfl

/-- **Splicing a derivation into a cut**: the derivation obtained by putting `σ` at the named
hole `u` of `β`. -/
noncomputable def spliceAt {R T : V} (β : Fragment G R) (u : β.Hole T)
    (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → False)
    (σ : G.Derivation T) : G.Derivation R :=
  β.fill (β.spliceFun u hs σ)

/-- **Splicing reassembles a cut**: putting back the derivation that hung at the distinguished
hole returns the derivation the cut came from. -/
theorem spliceAt_fill {R T : V} (β : Fragment G R) (u : β.Hole T)
    (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → False)
    (g : ∀ S, β.Hole S → G.Derivation S) : β.spliceAt u hs (g T u) = β.fill g := by
  refine congrArg β.fill (funext fun S => funext fun s => ?_)
  by_cases h : (⟨S, s⟩ : Σ S, β.Hole S) = ⟨T, u⟩
  · have hS : S = T := congrArg Sigma.fst h
    subst hS
    have hu : s = u := eq_of_heq (Sigma.mk.inj h).2
    subst hu
    exact spliceFun_self β s hs (g S s)
  · exact (hs S s h).elim

/-- **Splicing is injective**: two distinct derivations put at one named hole of one fragment give
two distinct derivations. This is the reversibility a count over pieces needs: nothing is
collapsed by the splice. -/
theorem spliceAt_injective {R T : V} (β : Fragment G R) (u : β.Hole T)
    (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → False) :
    Function.Injective (β.spliceAt u hs) := by
  intro σ σ' h
  have key := eq_of_fill_eq β u _ _ h
  rwa [spliceFun_self β u hs σ, spliceFun_self β u hs σ'] at key

/-- **The size of a splice** is the fragment's number of production nodes plus the size of the
derivation spliced in. -/
theorem nodeCount_spliceAt {R T : V} (β : Fragment G R) (u : β.Hole T)
    (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → False)
    (σ : G.Derivation T) :
    DerivationLaw.nodeCount (β.spliceAt u hs σ) =
      β.order + DerivationLaw.nodeCount σ := by
  rw [spliceAt, nodeCount_fill_of_unique_hole β _ u hs, spliceFun_self β u hs σ]

/-- **The likelihood of a splice** is the fragment's own factor times the likelihood of the
derivation spliced in. -/
theorem prob_spliceAt (Q : G.ProdFun) {R T : V} (β : Fragment G R) (u : β.Hole T)
    (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨T, u⟩ → False)
    (σ : G.Derivation T) :
    (β.spliceAt u hs σ).prob Q = β.nodeProd Q * σ.prob Q := by
  rw [spliceAt, prob_fill_of_unique_hole Q β _ u hs, spliceFun_self β u hs σ]

end Fragment

end BlockLift

namespace Skeleton

namespace CompletedReturn

open BlockLift

variable {V : Type*} [Fintype V] {G : Skeleton V} {C : Finset V} {R : V}

/-- **Splicing a derivation into a completed return**: the derivation obtained by putting `σ` at
the return's distinguished hole, the return having no other hole (`unique_hole`). -/
noncomputable def splice (ρ : G.CompletedReturn C R) (σ : G.Derivation R) : G.Derivation R :=
  ρ.toFragment.spliceAt ρ.targetHole ρ.unique_hole σ

/-- **The size of a splice is the size of the return plus the size of the derivation.** -/
theorem nodeCount_splice (ρ : G.CompletedReturn C R) (σ : G.Derivation R) :
    DerivationLaw.nodeCount (ρ.splice σ) = ρ.size + DerivationLaw.nodeCount σ :=
  Fragment.nodeCount_spliceAt ρ.toFragment ρ.targetHole ρ.unique_hole σ

/-- **The likelihood of a splice is the return's own factor times the derivation's.** -/
theorem prob_splice (Q : G.ProdFun) (ρ : G.CompletedReturn C R) (σ : G.Derivation R) :
    (ρ.splice σ).prob Q = ρ.toFragment.nodeProd Q * σ.prob Q :=
  Fragment.prob_spliceAt Q ρ.toFragment ρ.targetHole ρ.unique_hole σ

end CompletedReturn

end Skeleton

namespace DerivationNodes

namespace Node

open Skeleton BlockLift BlockLift.Fragment

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The cut of a derivation at a node.** From a complete derivation and any node of it: the
fragment above that node, one hole at the node, and the complete derivations hanging at the holes —
filling the fragment returns the derivation, the derivation at the distinguished hole is the
sub-derivation at the node, and the fragment has no other hole. -/
theorem exists_cut : ∀ {R : V} {t : G.Derivation R} (n : Node t),
    ∃ (β : Fragment G R) (u : β.Hole n.rule) (g : ∀ S, β.Hole S → G.Derivation S),
      β.fill g = t ∧ g n.rule u = n.subtree ∧
      ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨n.rule, u⟩ → False := by
  intro R t n
  classical
  induction n with
  | root t =>
    refine ⟨Fragment.hole _, ⟨PUnit.unit, rfl⟩, fun _ s => s.2 ▸ t, rfl, rfl, ?_⟩
    rintro S ⟨u, rfl⟩ hs
    cases u
    exact absurd rfl hs
  | @child R p ch S i n' ih =>
    obtain ⟨β', u', g', h1, h2, h3⟩ := ih
    obtain ⟨F, hFself, hFne⟩ :
        ∃ F : ∀ T, Fin (G.mult R p T) → Fragment G T, F S i = β' ∧
          ∀ (T : V) (j : Fin (G.mult R p T)),
            (⟨T, j⟩ : Σ W, Fin (G.mult R p W)) ≠ ⟨S, i⟩ → F T j = ofDeriv (ch T j) :=
      ⟨replaceChild (fun T j => ofDeriv (ch T j)) i β', replaceChild_self _ i β',
        fun T j h => replaceChild_of_ne _ i β' h⟩
    subst hFself
    have hno : ∀ (T : V) (j : Fin (G.mult R p T)),
        (⟨T, j⟩ : Σ W, Fin (G.mult R p W)) ≠ ⟨S, i⟩ → ∀ (U : V), (F T j).Hole U → False :=
      fun T j h U x => by
        revert x
        rw [hFne T j h]
        exact fun x => isFinished_ofDeriv _ U x
    refine ⟨Fragment.node p F,⟨S, i, u'⟩, fun U y =>
      if h : (⟨y.1, y.2.1⟩ : Σ W, Fin (G.mult R p W)) = ⟨S, i⟩ then
        g' U (cast (congrArg (fun c : Σ W, Fin (G.mult R p W) => (F c.1 c.2).Hole U) h) y.2.2)
      else
        (hno y.1 y.2.1 h U y.2.2).elim, ?_, ?_, ?_⟩
    · refine congrArg (Derivation.node p) (funext fun T => funext fun j => ?_)
      by_cases hTj : (⟨T, j⟩ : Σ W, Fin (G.mult R p W)) = ⟨S, i⟩
      · have hT : T = S := congrArg Sigma.fst hTj
        subst hT
        have hj : j = i := by simpa using hTj
        subst hj
        refine Eq.trans (congrArg (F T j).fill (funext fun U => funext fun x => ?_)) h1
        exact dif_pos rfl
      · exact fill_eq_of_eq_ofDeriv (hFne T j hTj) _
    · exact Eq.trans (dif_pos rfl) h2
    · rintro U ⟨T, j, x⟩ hne
      by_cases hTj : (⟨T, j⟩ : Σ W, Fin (G.mult R p W)) = ⟨S, i⟩
      · have hT : T = S := congrArg Sigma.fst hTj
        subst hT
        have hj : j = i := by simpa using hTj
        subst hj
        refine h3 U x fun hEq => hne ?_
        exact congrArg (fun z : Σ A : V, (F T j).Hole A =>
          (⟨z.1, ⟨T, j, z.2⟩⟩ : Σ A : V, (Fragment.node p F).Hole A)) hEq
      · exact hno T j hTj U x

/-- **The cut of a derivation at a node splits its size and its likelihood.** The fragment above
the node and the sub-derivation at it carry between them every production node and every row
entry of the derivation. -/
theorem exists_cut_split (Q : G.ProdFun) {R : V} {t : G.Derivation R} (n : Node t) :
    ∃ (β : Fragment G R) (u : β.Hole n.rule) (g : ∀ S, β.Hole S → G.Derivation S),
      β.fill g = t ∧ g n.rule u = n.subtree ∧
      (∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨n.rule, u⟩ → False) ∧
      β.order + DerivationLaw.nodeCount n.subtree = DerivationLaw.nodeCount t ∧
      t.prob Q = β.nodeProd Q * n.subtree.prob Q := by
  obtain ⟨β, u, g, h1, h2, h3⟩ := n.exists_cut
  refine ⟨β, u, g, h1, h2, h3, ?_, ?_⟩
  · have key := nodeCount_fill_of_unique_hole β g u h3
    rw [h1, h2] at key
    omega
  · have key := prob_fill_of_unique_hole Q β g u h3
    rwa [h1, h2] at key

/-- **Splicing the cut at a node back together returns the derivation.** -/
theorem exists_spliceAt_eq (Q : G.ProdFun) {R : V} {t : G.Derivation R} (n : Node t) :
    ∃ (β : Fragment G R) (u : β.Hole n.rule)
      (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨n.rule, u⟩ → False),
      β.spliceAt u hs n.subtree = t ∧
      β.order + DerivationLaw.nodeCount n.subtree = DerivationLaw.nodeCount t ∧
      t.prob Q = β.nodeProd Q * n.subtree.prob Q := by
  obtain ⟨β, u, g, h1, h2, h3, h4, h5⟩ := n.exists_cut_split Q
  exact ⟨β, u, h3, by rw [← h2, spliceAt_fill β u h3 g, h1], h4, h5⟩

end Node

end DerivationNodes

open PricedGrammars.BlockLift PricedGrammars.Condensation in
open PricedGrammars.DerivationLaw in
/-- **Splicing one return `k` times adds `k` times its size.** -/
theorem Skeleton.CompletedReturn.nodeCount_iterate_splice {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {C : Finset V} {R : V}
    (ρ : G.CompletedReturn C R) (k : ℕ) (σ : G.Derivation R) :
    PricedGrammars.DerivationLaw.nodeCount (ρ.splice^[k] σ) = k * ρ.size +
    PricedGrammars.DerivationLaw.nodeCount σ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', nodeCount_splice, ih]
    ring

open PricedGrammars.BlockLift PricedGrammars.Condensation in
open PricedGrammars.DerivationLaw in
/-- **Splicing one return `k` times multiplies the likelihood by the `k`-th power of its
factor.** -/
theorem Skeleton.CompletedReturn.prob_iterate_splice {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {C : Finset V} {R : V} (Q : G.ProdFun)
    (ρ : G.CompletedReturn C R) (k : ℕ) (σ : G.Derivation R) :
    PricedGrammars.Skeleton.Derivation.prob Q (ρ.splice^[k] σ) =
    PricedGrammars.BlockLift.Fragment.nodeProd Q ρ.toFragment ^ k *
    PricedGrammars.Skeleton.Derivation.prob Q σ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', prob_splice, ih]
    ring

open MeasureTheory PricedGrammars.Skeleton in
open scoped ENNReal in
/-- **Rectangles of fillings**: for a measure `ν` on the derivations from `T` and a fragment `β`
whose fillings have point masses `c` times the product over the holes of point masses under measures
`m S`, the fillings with the piece at each hole in its set have mass `c` times the product over the
holes of the masses of the sets. -/
theorem BlockLift.Fragment.measure_fill_image {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {T : V}
    (ν : MeasureTheory.Measure (G.Derivation T))
    (β : PricedGrammars.BlockLift.Fragment G T)
    (m : (S : V) → MeasureTheory.Measure (G.Derivation S)) (c : ENNReal)
    (h : ∀ (g : (S : V) → β.Hole S → G.Derivation S),
      (ν : Set (G.Derivation T) → ENNReal) {β.fill g} =
        c * ∏ S, ∏ s, (m S : Set (G.Derivation S) → ENNReal) {g S s})
    (A : (S : V) → β.Hole S → Set (G.Derivation S)) : (ν : Set (G.Derivation T) → ENNReal)
    (β.fill '' {g | ∀ (S : V) (s : β.Hole S), g S s ∈ A S s}) = c * ∏ S, ∏ s, (m S : Set
    (G.Derivation S) → ENNReal) (A S s) := by
  classical
  set B : Set (∀ S, β.Hole S → G.Derivation S) := {g | ∀ S s, g S s ∈ A S s}
  have hinj : Function.Injective β.fill := fun g g' hg => β.fill_injective g g' hg
  rw [← ν.tsum_indicator_apply_singleton _ MeasurableSet.of_discrete]
  rw [← hinj.tsum_eq (f := (β.fill '' B).indicator fun τ => ν {τ}) (fun τ hτ => by
    by_contra hr
    refine hτ (Set.indicator_of_notMem ?_ _)
    rintro ⟨g, -, hg⟩
    exact hr ⟨g, hg⟩)]
  have hpt : ∀ g, (β.fill '' B).indicator (fun τ => ν {τ}) (β.fill g) =
      c * ∏ S, ∏ s : β.Hole S, (A S s).indicator (fun t => m S {t}) (g S s) := by
    intro g
    by_cases hg : g ∈ B
    · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hg), h]
      congr 1
      exact Finset.prod_congr rfl fun S _ => Finset.prod_congr rfl fun s _ =>
        (Set.indicator_of_mem (hg S s) (fun t => m S {t})).symm
    · rw [Set.indicator_of_notMem (by rintro ⟨g', hg', he⟩; exact hg (hinj he ▸ hg'))]
      obtain ⟨S, s, hs⟩ : ∃ S s, g S s ∉ A S s := by
        simpa only [B, Set.mem_ofPred_eq, not_forall] using hg
      rw [Finset.prod_eq_zero (Finset.mem_univ S)
        (Finset.prod_eq_zero (Finset.mem_univ s) (Set.indicator_of_notMem hs _)), mul_zero]
  simp_rw [hpt]
  rw [ENNReal.tsum_mul_left, @ENNReal.tsum_pi_prod V _ (fun S => β.Hole S → G.Derivation S)
    (fun S f => ∏ s, (A S s).indicator (fun t => m S {t}) (f s))]
  congr 1
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [@ENNReal.tsum_pi_prod (β.Hole S) _ (fun _ => G.Derivation S)
    (fun s t => (A S s).indicator (fun t => m S {t}) t)]
  exact Finset.prod_congr rfl fun s _ =>
    (m S).tsum_indicator_apply_singleton _ MeasurableSet.of_discrete

open PricedGrammars.Skeleton in
/-- **A filled fragment**: a fragment together with a complete derivation at each of its
holes. -/
abbrev BlockLift.FragmentFilling.{u_1} {V : Type u_1} [Fintype V]
    (G : PricedGrammars.Skeleton V) (R : V) : Type u_1 :=
  Σ β : Fragment G R, ∀ S, β.Hole S → G.Derivation S

open PricedGrammars.Skeleton in
/-- **A production node over filled fragments**: the fragment applying `p` at the root with the
fragments of `c` at its child occurrences, and the derivations of `c` at the holes below. -/
def BlockLift.FragmentFilling.node {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} (p : G.Production R)
    (c : (T : V) → Fin (G.mult R p T) → PricedGrammars.BlockLift.FragmentFilling G T) :
    PricedGrammars.BlockLift.FragmentFilling G R :=
  ⟨.node p fun T i => (c T i).1, fun U x => (c x.1 x.2.1).2 U x.2.2⟩

open PricedGrammars.Skeleton in
/-- **The derivation a filled fragment stands for**: the fragment with the derivations placed at
its holes. -/
def BlockLift.FragmentFilling.toDeriv {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V}
    (x : PricedGrammars.BlockLift.FragmentFilling G R) : G.Derivation R := x.1.fill x.2

open PricedGrammars.Skeleton in
/-- A production node over filled fragments stands for the node over their derivations. -/
@[simp]
theorem BlockLift.FragmentFilling.toDeriv_node {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} (p : G.Production R)
    (c : (T : V) → Fin (G.mult R p T) → PricedGrammars.BlockLift.FragmentFilling G T) :
    (PricedGrammars.BlockLift.FragmentFilling.node p c).toDeriv =
    PricedGrammars.Skeleton.Derivation.node p fun T i ↦ (c T i).toDeriv := rfl

open PricedGrammars.Skeleton in
/-- **The bare hole carrying a derivation**: the fragment is a single hole at the root, and the
derivation is placed there. -/
def BlockLift.FragmentFilling.ofHole {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} (τ : G.Derivation R) :
    PricedGrammars.BlockLift.FragmentFilling G R :=
  ⟨.hole R, fun _ s => s.2 ▸ τ⟩

open PricedGrammars.Skeleton in
/-- A bare hole stands for the derivation it carries. -/
@[simp]
theorem BlockLift.FragmentFilling.toDeriv_ofHole {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} (τ : G.Derivation R) :
    (PricedGrammars.BlockLift.FragmentFilling.ofHole τ).toDeriv = τ := rfl

namespace BlockLift

noncomputable section

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

open FragmentFilling

/-! ### The cut of a derivation at a relation between rules -/

open Classical in
/-- **The cut of a derivation at a relation** `H` between rules: every child occurrence of rule
`T` below a node of rule `R` with `H R T` becomes a hole carrying the derivation below it; every
other child is cut in turn. -/
def refCut (H : V → V → Prop) : ∀ {R : V}, G.Derivation R → FragmentFilling G R
  | R, .node p ch => FragmentFilling.node p fun T i =>
      if H R T then ofHole (ch T i) else refCut H (ch T i)

open Classical in
/-- **The cut at a node of a derivation, unfolded.** At a derivation applying the production `p` of
the rule `R` to the children `ch`, the cut at the relation `H` applies `p` over filled fragments: at
a child occurrence of rule `T` a bare hole carrying the child when `H R T`, and the cut of the child
otherwise. -/
theorem refCut_node (H : V → V → Prop) {R : V} (p : G.Production R)
    (ch : ∀ T, Fin (G.mult R p T) → G.Derivation T) :
    refCut H (.node p ch) = FragmentFilling.node p fun T i =>
      if H R T then ofHole (ch T i) else refCut H (ch T i) := rfl

/-- **The cut loses nothing**: filling the cut fragment with its pieces returns the derivation. -/
theorem toDeriv_refCut (H : V → V → Prop) {R : V} (τ : G.Derivation R) :
    (refCut H τ).toDeriv = τ := by
  classical
  induction τ with
  | @node R p ch ih =>
    rw [refCut_node, toDeriv_node]
    refine congrArg _ (funext fun T => funext fun i => ?_)
    by_cases hH : H R T
    · rw [if_pos hH, toDeriv_ofHole]
    · rw [if_neg hH, ih]

end

end BlockLift

end PricedGrammars
