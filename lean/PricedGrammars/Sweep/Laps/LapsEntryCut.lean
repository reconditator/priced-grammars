/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Skeleton.FragmentCut
public import PricedGrammars.Sweep.Laps.LapsDecorationSum

/-!
# The entry cut

Cut a complete derivation of a grammar `G` at every child occurrence whose rule lies in a cyclic
component other than its parent's component — an *entry* into that component. What stays above the
cuts is a fragment, the *entry cut*; what hangs below each hole is a complete derivation, a *piece*.
The derivation is recovered from its entry cut and its pieces, and conversely a fragment that
expands no entry is the entry cut of every filling of it. The cut is built for an arbitrary relation
`H` between a parent rule and a child rule (`BlockLift.refCut`) and specialised to the entry
relation (`Condensation.IsEntryRef`).

Below a spent copy of a cyclic rule, or an unlabelled copy of an acyclic one, the decoration sum
of the decorated law (`Laps.DecoratedSkeleton.decorationMass`) factors at the entry cut: the
product of the base law `P` over the cut's productions, times, at each hole, the piece's
decoration sum averaged over the entry window of the hole's rule.

## Main definitions

* `BlockLift.Fragment.IsRefCut` — the fragments the cut `BlockLift.refCut` of a derivation at
  every child occurrence related to its parent by `H` produces.
* `Condensation.IsEntryRef` — a reference into a cyclic component other than the parent's.
* `Condensation.entryCut`, `Condensation.entryPieces` — the entry cut and its pieces.

The cut `BlockLift.refCut`, the fillings of a fragment `BlockLift.FragmentFilling` and the
derivation a filling stands for, `BlockLift.FragmentFilling.toDeriv`, are defined in
`PricedGrammars.Skeleton.FragmentCut`.

## Main results

* `BlockLift.isRefCut_refCut`, `BlockLift.refCut_fill_of_isRefCut` — for every relation `H`:
  the cut is a fragment of the cut's kind, and a fragment of the cut's kind is the cut of each
  of its fillings (that the cut loses nothing is `BlockLift.toDeriv_refCut`, proved in
  `FragmentCut`);
  `BlockLift.Fragment.IsRefCut.exists_rel` — every hole of such a fragment is a child related
  by `H` to some rule.
* `Condensation.fill_entryCut`, `Condensation.isRefCut_entryCut`,
  `Condensation.entryCut_fill_of_isRefCut` — the same at the entry relation.
* `Laps.DecoratedSkeleton.decorationMass_eq_nodeProd_entryCut_mul` — for a proper law `P`, any
  setting, and a root label that is spent (count `0` at a cyclic rule) or unlabelled (bit off at
  an acyclic rule): the decoration sum is `P`'s product over the entry cut times, per hole of
  rule `S`, `Σ_w entryFactor S w · decorationMass (piece) w`.

## Modeling decisions

* **Only entries are holes.** A derivation has child occurrences of rules only, and the cut leaves a
  hole exactly at the entries (`Condensation.isRefCut_entryCut`), so the product over the holes in
  the decoration identity is the product over the entries.
* **Cut, then pieces.** The cut returns the fragment and its pieces together, as a filled
  fragment; the cut and its converse are stated on filled fragments, which avoids casts between
  the pieces of two equal fragments.
* **Entries.** A child occurrence of `S` below a node of `R` is an entry when the component of `S`
  is cyclic and differs from the component of `R`. An acyclic child is never cut: below a spent or
  unlabelled copy it receives the label `(0, false)`, the same as a spent in-component child, and
  the cut continues through it.
* **Pricing coordinates.** The cut is combinatorics of derivations. The identity reads the
  decoration sums of the decorated skeleton's rows, which name the forced law; nothing here edits a
  row or a law.

## Scope

The decoration identity is at the root of a derivation and at a spent or unlabelled root label only;
at a positive count, or under the reach bit, nothing is claimed. It is stated for the decoration
sums (a real identity per derivation), not for the forced law as a measure. The measure statement —
below a spent or unlabelled node the cut part follows `P` and the pieces are independent forced
draws from their entries — is `Laps.DecoratedSkeleton.map_eraseValues_entryCut_pieces`, in
`PricedGrammars.Sweep.Laps.LapsEntryCutLaw`. No bijection between the derivations from a rule and
the filled fragments of the cut's kind is stated, and no product formula for the base law `P` alone
over the entry cut. No witness grammar is built.

## Tags

entry cut, fragment, cyclic component, forced law, decoration sum, decorated skeleton
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace FragmentFilling

/-- A hole filled with a derivation is the bare hole carrying it. -/
theorem ofHole_fill_of_eq {R : V} {β : Fragment G R} (h : β = .hole R)
    (g : ∀ S, β.Hole S → G.Derivation S) : ofHole (β.fill g) = ⟨β, g⟩ := by
  subst h
  refine Sigma.ext rfl (heq_of_eq (funext fun S => funext fun s => ?_))
  obtain ⟨u, rfl⟩ := s
  rfl

/-- A production node over filled fragments, read off a filled production node. -/
theorem node_eq {R : V} (p : G.Production R) (c : ∀ T, Fin (G.mult R p T) → FragmentFilling G T)
    (ch : ∀ T, Fin (G.mult R p T) → Fragment G T)
    (g : ∀ S, (Fragment.node p ch).Hole S → G.Derivation S)
    (h : ∀ T i, c T i = ⟨ch T i, fun S s => g S ⟨T, i, s⟩⟩) :
    node p c = ⟨.node p ch, g⟩ := by
  have hc : c = fun T i => ⟨ch T i, fun S s => g S ⟨T, i, s⟩⟩ :=
    funext fun T => funext fun i => h T i
  subst hc
  rfl

variable [DecidableEq V]

/-- **Weighing a bare hole**: own factor `1`, and the one piece is the derivation. -/
theorem nodeProd_mul_prod_ofHole (Q : G.ProdFun) (F : ∀ S, G.Derivation S → ℝ) {R : V}
    (τ : G.Derivation R) :
    (ofHole τ).1.nodeProd Q * ∏ S, ∏ s : (ofHole τ).1.Hole S, F S ((ofHole τ).2 S s) = F R τ := by
  change (Fragment.hole R : Fragment G R).nodeProd Q *
    ∏ S, ∏ s : (Fragment.hole R : Fragment G R).Hole S, F S (s.2 ▸ τ) = F R τ
  rw [Fragment.nodeProd_hole, one_mul]
  rw [Finset.prod_eq_single R (fun S _ hS => ?_) (fun h => absurd (Finset.mem_univ R) h)]
  · rw [Fintype.prod_eq_single ⟨PUnit.unit, rfl⟩ fun x hx => absurd (Subtype.ext rfl) hx]
  · have : IsEmpty ((Fragment.hole R : Fragment G R).Hole S) := ⟨fun x => hS x.2.symm⟩
    exact Finset.prod_of_isEmpty _

/-- **Weighing a production node over filled fragments**: the row entry of `p` times the
weighings of the children. -/
theorem nodeProd_mul_prod_node (Q : G.ProdFun) (F : ∀ S, G.Derivation S → ℝ) {R : V}
    (p : G.Production R) (c : ∀ T, Fin (G.mult R p T) → FragmentFilling G T) :
    (node p c).1.nodeProd Q * ∏ S, ∏ s : (node p c).1.Hole S, F S ((node p c).2 S s) =
      Q R p * ∏ T, ∏ i, ((c T i).1.nodeProd Q * ∏ S, ∏ s : (c T i).1.Hole S,
        F S ((c T i).2 S s)) := by
  change (Fragment.node p fun T i => (c T i).1).nodeProd Q *
    ∏ S, ∏ s : (Fragment.node p fun T i => (c T i).1).Hole S,
      F S ((c s.1 s.2.1).2 S s.2.2) = _
  rw [Fragment.nodeProd_node, mul_assoc]
  congr 1
  have key : ∀ S, ∏ s : (Fragment.node p fun T i => (c T i).1).Hole S,
      F S ((c s.1 s.2.1).2 S s.2.2) =
      ∏ T, ∏ i, ∏ s : (c T i).1.Hole S, F S ((c T i).2 S s) := fun S =>
    (Fintype.prod_sigma (fun x : (Σ T, Σ i : Fin (G.mult _ p T), (c T i).1.Hole S) =>
      F S ((c x.1 x.2.1).2 S x.2.2))).trans (Finset.prod_congr rfl fun T _ => Fintype.prod_sigma _)
  simp_rw [key, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun T _ => Finset.prod_comm

end FragmentFilling

open FragmentFilling

/-- **The fragments a cut at `H` produces**: every hole sits at a child occurrence of a rule `T`
below a node of rule `R` with `H R T`, every such child is a hole, and every other child is a
fragment of the same kind (a fragment that is a hole is not of the kind). -/
def Fragment.IsRefCut (H : V → V → Prop) : ∀ {R : V}, Fragment G R → Prop
  | _, .hole _ => False
  | R, .node _ ch => ∀ T i, (H R T ∧ ch T i = .hole T) ∨ (¬ H R T ∧ (ch T i).IsRefCut H)

/-- The cut of a derivation at `H` is a fragment of the kind `Fragment.IsRefCut` describes. -/
theorem isRefCut_refCut (H : V → V → Prop) {R : V} (τ : G.Derivation R) :
    (refCut H τ).1.IsRefCut H := by
  classical
  induction τ with
  | @node R p ch ih =>
    rw [refCut_node]
    intro T i
    by_cases hH : H R T
    · exact Or.inl ⟨hH, by simp only [if_pos hH]; rfl⟩
    · refine Or.inr ⟨hH, ?_⟩
      simp only [if_neg hH]
      exact ih T i

/-- **A fragment of the cut's kind is the cut of each of its fillings**, with the filling
derivations as the pieces. -/
theorem refCut_fill_of_isRefCut (H : V → V → Prop) {R : V} {β : Fragment G R}
    (hβ : β.IsRefCut H) (g : ∀ S, β.Hole S → G.Derivation S) :
    refCut H (β.fill g) = ⟨β, g⟩ := by
  classical
  induction β with
  | hole R => exact False.elim hβ
  | @node R p ch ih =>
    rw [Fragment.fill_node, refCut_node]
    refine FragmentFilling.node_eq p _ ch g fun T i => ?_
    rcases hβ T i with ⟨hH, hh⟩ | ⟨hH, hc⟩
    · rw [if_pos hH]
      exact ofHole_fill_of_eq hh _
    · rw [if_neg hH]
      exact ih T i hc _

variable [DecidableEq V]

end BlockLift

namespace Condensation

open Skeleton BlockLift

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **An entry reference** from a rule `R` to a rule `S`: `S` lies in a cyclic component, and that
component is not the component of `R`. A child occurrence of `S` below a node of `R` is an entry
into the component of `S`. -/
def IsEntryRef (G : Skeleton V) (R S : V) : Prop :=
  ¬ IsAcyclicComponent G S ∧ S ∉ component G R

/-- **The entry cut** of a derivation: its fragment from the root down to, and excluding, every
entry into a cyclic component other than its parent's, each such occurrence left as a hole. -/
def entryCut {R : V} (τ : G.Derivation R) : Fragment G R := (refCut (IsEntryRef G) τ).1

/-- **The pieces below the entry cut**: at each hole of the entry cut, the subderivation of `τ`
hanging there — the derivation from an entry into a cyclic component. -/
def entryPieces {R : V} (τ : G.Derivation R) : ∀ S, (entryCut τ).Hole S → G.Derivation S :=
  (refCut (IsEntryRef G) τ).2

/-- **A derivation is its entry cut filled with its pieces.** -/
theorem fill_entryCut {R : V} (τ : G.Derivation R) : (entryCut τ).fill (entryPieces τ) = τ :=
  toDeriv_refCut _ τ

/-- **The entry cut expands no entry**: its holes sit at entries, every entry below one of its
production nodes is a hole, and every other child is expanded. -/
theorem isRefCut_entryCut {R : V} (τ : G.Derivation R) :
    (entryCut τ).IsRefCut (IsEntryRef G) :=
  isRefCut_refCut _ τ

/-- **A fragment that expands no entry is the entry cut of each of its fillings**, the filling
derivations being the pieces. -/
theorem entryCut_fill_of_isRefCut {R : V} {β : Fragment G R} (hβ : β.IsRefCut (IsEntryRef G))
    (g : ∀ S, β.Hole S → G.Derivation S) :
    (⟨entryCut (β.fill g), entryPieces (β.fill g)⟩ : FragmentFilling G R) = ⟨β, g⟩ :=
  refCut_fill_of_isRefCut _ hβ g

end Condensation

namespace Laps

namespace DecoratedSkeleton

open Skeleton BlockLift Condensation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- **The decoration sum factors at the entry cut**: for a proper law `P`, at a spent copy of a
cyclic rule or an unlabelled copy of an acyclic rule, the decoration sum of a derivation is the
product of `P` over the productions of its entry cut times, at each hole, the decoration sum of
the piece there averaged over the entry window of the hole's rule. -/
theorem decorationMass_eq_nodeProd_entryCut_mul (hPp : G.IsProperLaw P) {T : V} {j : σ.Label}
    (hj : (¬ IsAcyclicComponent G T ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G T ∧ j.2 = false))
    (τ : G.Derivation T) :
    σ.decorationMass P τ j = (entryCut τ).nodeProd P * ∏ S, ∏ s : (entryCut τ).Hole S,
      ∑ w : σ.Label, σ.entryFactor S w * σ.decorationMass P (entryPieces τ S s) w := by
  classical
  set F : ∀ S, G.Derivation S → ℝ :=
    fun S t => ∑ w : σ.Label, σ.entryFactor S w * σ.decorationMass P t w with hF
  change _ = (refCut (IsEntryRef G) τ).1.nodeProd P *
    ∏ S, ∏ s : (refCut (IsEntryRef G) τ).1.Hole S, F S ((refCut (IsEntryRef G) τ).2 S s)
  induction τ generalizing j with
  | @node T p ch ih =>
    rw [decorationMass_node_of_spent hPp hj p ch, refCut_node,
      FragmentFilling.nodeProd_mul_prod_node, Fintype.prod_sigma]
    congr 1
    refine Finset.prod_congr rfl fun U _ => Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    by_cases hH : IsEntryRef G T U
    · have hn : ¬ (U ∈ component G T ∧ ¬ IsAcyclicComponent G T) := fun h => hH.2 h.1
      rw [if_pos hH, FragmentFilling.nodeProd_mul_prod_ofHole]
      simp only [hn, if_false, hF]
    · rw [if_neg hH]
      have hδ : ∀ w : σ.Label, (if U ∈ component G T ∧ ¬ IsAcyclicComponent G T then
          (if w = ((0 : Fin (σ.bound + 1)), false) then (1 : ℝ) else 0)
          else σ.entryFactor U w) = if w = ((0 : Fin (σ.bound + 1)), false) then 1 else 0 := by
        intro w
        by_cases h1 : U ∈ component G T ∧ ¬ IsAcyclicComponent G T
        · rw [if_pos h1]
        · rw [if_neg h1]
          have hU : IsAcyclicComponent G U := by
            by_contra hU
            have hin : U ∈ component G T := by_contra fun hn => hH ⟨hU, hn⟩
            have hac : IsAcyclicComponent G T := by_contra fun hT => h1 ⟨hin, hT⟩
            have href : Refs G T U := ⟨p, fun h0 => by have := i.isLt; omega⟩
            have hUT : U = T := Finset.mem_singleton.mp (hac.1 ▸ hin)
            exact hac.2 (hUT ▸ href)
          unfold entryFactor entryMin entryWidth
          rw [dif_pos hU, dif_pos hU, labelWindow_false_zero_one]
      simp_rw [hδ, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ ((0 : Fin (σ.bound + 1)), false),
        if_pos (Finset.mem_univ _)]
      refine ih U i ?_
      by_cases hU : IsAcyclicComponent G U
      · exact Or.inr ⟨hU, rfl⟩
      · exact Or.inl ⟨hU, rfl⟩

end DecoratedSkeleton

end Laps

section

open PricedGrammars.BlockLift MeasureTheory PricedGrammars.Skeleton
open scoped ENNReal
variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Where the holes of a cut sit**: every hole of a fragment of the cut's kind at a relation
`H` sits at a rule `S` related by `H` to some rule. -/
theorem BlockLift.Fragment.IsRefCut.exists_rel {H : V → V → Prop} :
    ∀ {R : V} {β : Fragment G R}, β.IsRefCut H → ∀ {S : V}, β.Hole S →
      ∃ R', H R' S
  | _, .hole _, h, _, s => by
    exact False.elim h
  | R, .node p ch, h, S, s => by
    obtain ⟨T, i, s⟩ := s
    rcases h T i with ⟨hH, hh⟩ | ⟨-, hc⟩
    · have hTS : T = S := by
        revert s
        rw [hh]
        exact fun s => s.2
      subst hTS
      exact ⟨R, hH⟩
    · exact hc.exists_rel s

end

end PricedGrammars
