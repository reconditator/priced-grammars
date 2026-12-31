/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.Skeleton.NodeSubtree
public import PricedGrammars.Skeleton.NodeTransport

/-!
# Marked derivations and their split along the path to the mark

A *marked derivation* from a rule `s` is a complete derivation `τ` from `s` together with one of
its nodes `u` (`DerivationNodes.Node τ`). This module gives the marked derivations their
measurable structure and splits each of them along the path from the root to the mark: the
productions applied on the path and the reference taken at each of them, the complete derivations
standing at every reference the path does not take, and the derivation hanging from the mark (its
production together with the complete derivations at all of its references). The split is a
bijection: these pieces, with matching rules, determine the marked derivation.

## Main definitions

* `Skeleton.MarkedDerivation` — a derivation from `s` with one marked node.
* `Skeleton.MarkedDerivation.equivSigma` — the same data as a dependent pair `(τ, u)`.
* `Skeleton.SpineSplit` — the split data from a rule: either the derivation hanging from the
  mark (`stop`), or one production on the path, the reference it takes, the complete derivations
  at its other references and the split data from the reference taken (`step`).
* `DerivationNodes.Node.spineSplit` — the split of a marked derivation.
* `Skeleton.refInsert` — a family of derivations at the references of a production, from one
  derivation at a named reference and one at each other reference.
* `Skeleton.MarkedDerivation.cons` — a marked derivation placed at one reference of a production.
* `Skeleton.SpineSplit.glue` — the reconstruction of a marked derivation from its split.
* `Skeleton.markedSplit`, `Skeleton.markedSplitMeasurableEquiv` — the split as a bijection, and
  as a measurable equivalence.
* `Skeleton.SpineSplit.path`, `Skeleton.SpineSplit.offPath`, `Skeleton.SpineSplit.mark`,
  `Skeleton.SpineSplit.markProd` — the readings of the split: the steps of the path, the steps
  with their off-path derivations, the derivation at the mark, the production at the mark.

## Main results

* `Skeleton.SpineSplit.equivSum`, `Skeleton.SpineSplit.tsum_eq` — the split datum as a sum type
  (stop or step) and the matching split of a `tsum` over split data.
* `Skeleton.map_markedSplitMeasurableEquiv_singleton` — the pushforward of a measure under the
  split evaluates at a point as the measure of the glued marked derivation.
* `Skeleton.prob_node_refInsert` — the probability of a node with the derivation at one reference
  replaced, as the row value `Q(p|R)` times the inserted derivation's probability times the product
  over the other references.
* `Skeleton.MarkedDerivation.instCountable` and the discrete σ-algebra — on every skeleton the
  marked derivations from `s` form a countable type, every set of them measurable.
* `DerivationNodes.Node.glue_spineSplit`, `Skeleton.SpineSplit.spineSplit_glue` — **the
  reconstruction identities**: gluing the split of `(τ, u)` returns `(τ, u)`, and splitting a
  glued marked derivation returns the split data.
* `DerivationNodes.Node.path_spineSplit`, `DerivationNodes.Node.mark_spineSplit`,
  `DerivationNodes.Node.markProd_spineSplit`, `Skeleton.SpineSplit.map_fst_offPath` — the path
  of the split is the node's path `DerivationNodes.Node.path`, its mark is the sub-derivation at
  the node (`DerivationNodes.Node.subtree`), its mark production is the node's production, and
  the off-path list read without its derivations is the path.
* `Skeleton.SpineSplit.eq_of_offPath_eq`, `Skeleton.MarkedDerivation.eq_of_offPath_eq` — the
  path with its off-path derivations, and the derivation at the mark, determine the split and
  so the marked derivation.

## Modeling decisions

* **A marked derivation is a structure** with the derivation `tree` and the node `mark`; it is
  the dependent pair `Σ τ, DerivationNodes.Node τ` up to `MarkedDerivation.equivSigma`. Its
  σ-algebra is the discrete one, as for derivations (`DerivationLaw.instMeasurableSpaceDerivation`):
  the type is countable, a countable union of the finite node types (`DerivationNodes.Node.finite`).
  The split data carry the discrete σ-algebra too, so the split, its inverse and every reading of
  the split (path, off-path list, mark, mark production) are measurable for every σ-algebra on
  their targets (`Measurable.of_discrete`).
* **The split is an inductive type indexed by the rule it starts from.** A `step` at a rule `R`
  records a production `p` of `R`, a reference `c = (S, i)` of `p`, a derivation at every
  reference `c' ≠ c` (from the rule of `c'`), and the split data from `S`; the chain condition
  (each step starts at the rule of the reference taken before) holds by the typing, so no
  condition on a list is carried. A `stop` records the derivation hanging from the mark: its root
  production is the production at the mark, its children the derivations at all the references of
  that production.
  The path, the off-path list and the mark are functions of the split data.
* **The path reads the parent side**, as `DerivationNodes.Node.path` does: a step records the
  rule and production applied and the reference taken; the production at the mark is read from the
  derivation hanging there.
* **No charge and no share vector.** Rows enter only in `Skeleton.prob_node_refInsert`, a product
  identity, and a measure only in `Skeleton.map_markedSplitMeasurableEquiv_singleton`.

## Scope

* The results hold on every skeleton, without hypotheses; nothing here is stated about a particular
  law on the marked derivations or about the independence of the pieces of the split.
* The off-path derivations are recorded as a family on the references `c' ≠ c` of each step, not
  as a flat list of derivations; that the off-path list with the mark determines the split is
  `SpineSplit.eq_of_offPath_eq`.

## Tags

marked derivation, pointed derivation, spine, path to the mark, off-path subtrees, split,
reconstruction
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

open DerivationNodes

variable {V : Type*} [Fintype V]

/-- **A marked derivation from `s`**: a complete derivation from `s` with one of its nodes
marked. -/
structure MarkedDerivation (G : Skeleton V) (s : V) where
  /-- The derivation. -/
  tree : G.Derivation s
  /-- The marked node. -/
  mark : Node tree

namespace MarkedDerivation

variable {G : Skeleton V} {s : V}

/-- **A marked derivation is a pair `(τ, u)`** of a derivation and one of its nodes. -/
def equivSigma : G.MarkedDerivation s ≃ Σ τ : G.Derivation s, Node τ where
  toFun x := ⟨x.tree, x.mark⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The marked derivations from `s` form a countable type.** -/
instance instCountable : Countable (G.MarkedDerivation s) := by
  have : ∀ τ : G.Derivation s, Countable (Node τ) := fun τ =>
    have := Node.finite τ
    inferInstance
  exact Countable.of_equiv _ equivSigma.symm

/-- The discrete σ-algebra on the marked derivations: every set of them is measurable. -/
instance instMeasurableSpace : MeasurableSpace (G.MarkedDerivation s) := ⊤

/-- Under the discrete σ-algebra every set of marked derivations is measurable. -/
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace (G.MarkedDerivation s) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end MarkedDerivation

/-- **The split data of a marked derivation from `R`.** Either the mark is at the root and the
datum is the derivation hanging there (`stop`), or the path to the mark leaves `R` through the
production `p` and its reference `c`, with a complete derivation at every other reference of
`p`, and continues with the split data from the rule of `c` (`step`). -/
inductive SpineSplit (G : Skeleton V) : V → Type _
  /-- The mark is here; the datum is the derivation hanging from it. -/
  | stop {R : V} (σ : G.Derivation R) : SpineSplit G R
  /-- One step of the path: the production applied, the reference taken, the derivations at the
  other references, and the split data from the reference taken. -/
  | step {R : V} (p : G.Production R) (c : Σ S : V, Fin (G.mult R p S))
      (off : ∀ c' : Σ S : V, Fin (G.mult R p S), c' ≠ c → G.Derivation c'.1)
      (rest : SpineSplit G c.1) : SpineSplit G R

end Skeleton

namespace DerivationNodes

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The split of a marked derivation** along the path from the root to the mark `u`: at each
node of the path, the production applied, the reference taken and the derivations at the other
references; at `u`, the derivation hanging from it. -/
def Node.spineSplit : ∀ {R : V} {t : G.Derivation R}, Node t → G.SpineSplit R
  | _, t, .root _ => .stop t
  | _, _, @Node.child _ _ _ _ p ch S i n =>
      .step p ⟨S, i⟩ (fun c' _ => ch c'.1 c'.2) n.spineSplit

/-- Transporting a node along an equality of derivations does not change its split. -/
@[simp] theorem Node.spineSplit_nodeCongr {R : V} {t₁ t₂ : G.Derivation R} (h : t₁ = t₂)
    (n : Node t₁) : (NodeTransport.nodeCongr h n).spineSplit = n.spineSplit := by
  subst h
  rfl

end DerivationNodes

namespace Skeleton

open DerivationNodes

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Readings of the split -/

namespace SpineSplit

/-- **The path of the split**: for each step, the rule and production applied and the reference
taken, from the root down. -/
def path : ∀ {R : V}, G.SpineSplit R → List (Stepdata G)
  | _, .stop _ => []
  | R, .step p c _ rest => ⟨⟨R, p⟩, c⟩ :: rest.path

/-- **The path with its off-path derivations**: each step of the path together with the
complete derivations at the references of its production it does not take. -/
def offPath : ∀ {R : V}, G.SpineSplit R →
    List (Σ z : Stepdata G, ∀ c' : Σ S : V, Fin (G.mult z.1.1 z.1.2 S), c' ≠ z.2 →
      G.Derivation c'.1)
  | _, .stop _ => []
  | R, .step p c off rest => ⟨⟨⟨R, p⟩, c⟩, off⟩ :: rest.offPath

/-- **The derivation at the mark**, with its rule: the production applied at the mark and the
complete derivations at all of its references. -/
def mark : ∀ {R : V}, G.SpineSplit R → Σ T : V, G.Derivation T
  | R, .stop σ => ⟨R, σ⟩
  | _, .step _ _ _ rest => rest.mark

/-- **The production at the mark**: the root production of the derivation at the mark. -/
def markProd {R : V} (y : G.SpineSplit R) : Option (GrammarCoarsening.Prods G) :=
  (Node.root y.mark.2).prod

/-- The off-path list, its derivations forgotten, is the path. -/
theorem map_fst_offPath {R : V} (y : G.SpineSplit R) : y.offPath.map Sigma.fst = y.path := by
  induction y with
  | stop _ => rfl
  | step _ _ _ _ ih => exact congrArg (_ :: ·) ih

/-- **The off-path list and the derivation at the mark determine the split.** -/
theorem eq_of_offPath_eq {R : V} (y₁ y₂ : G.SpineSplit R) (ho : y₁.offPath = y₂.offPath)
    (hm : y₁.mark = y₂.mark) : y₁ = y₂ := by
  induction y₁ with
  | stop σ₁ =>
      cases y₂ with
      | stop σ₂ =>
          simp only [mark, Sigma.mk.injEq, heq_eq_eq, true_and] at hm
          rw [hm]
      | step => simp [offPath] at ho
  | step p₁ c₁ off₁ rest₁ ih =>
      cases y₂ with
      | stop => simp [offPath] at ho
      | step p₂ c₂ off₂ rest₂ =>
          simp only [offPath, List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at ho
          obtain ⟨⟨⟨rfl, hc⟩, hoff⟩, ho⟩ := ho
          cases hc
          cases hoff
          cases ih rest₂ ho hm
          rfl

end SpineSplit

/-! ### The reconstruction -/

variable [DecidableEq V]

/-- **The derivations at the references of a production**, from a derivation `x` at the reference
`c` and a derivation at every other reference. -/
def refInsert {R : V} {p : G.Production R} (c : Σ S : V, Fin (G.mult R p S))
    (x : G.Derivation c.1) (off : ∀ c' : Σ S : V, Fin (G.mult R p S), c' ≠ c → G.Derivation c'.1)
    (S : V) (i : Fin (G.mult R p S)) : G.Derivation S :=
  if h : (⟨S, i⟩ : Σ S : V, Fin (G.mult R p S)) = c then
    cast (congrArg (fun c' : Σ S : V, Fin (G.mult R p S) => G.Derivation c'.1) h.symm) x
  else off ⟨S, i⟩ h

/-- At the named reference the family is the derivation put there. -/
theorem refInsert_self {R : V} {p : G.Production R} (c : Σ S : V, Fin (G.mult R p S))
    (x : G.Derivation c.1) (off : ∀ c' : Σ S : V, Fin (G.mult R p S), c' ≠ c → G.Derivation c'.1) :
    refInsert c x off c.1 c.2 = x := by
  rw [refInsert, dif_pos rfl]
  rfl

/-- At another reference the family is the derivation that `off` gives there. -/
theorem refInsert_of_ne {R : V} {p : G.Production R} (c : Σ S : V, Fin (G.mult R p S))
    (x : G.Derivation c.1) (off : ∀ c' : Σ S : V, Fin (G.mult R p S), c' ≠ c → G.Derivation c'.1)
    {S : V} {i : Fin (G.mult R p S)} (h : (⟨S, i⟩ : Σ S : V, Fin (G.mult R p S)) ≠ c) :
    refInsert c x off S i = off ⟨S, i⟩ h :=
  dif_neg h

/-- Putting back the derivation at one reference of a family, with the family at the other
references, returns the family. -/
theorem refInsert_eq {R : V} {p : G.Production R}
    (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S) (S : V) (i : Fin (G.mult R p S)) :
    refInsert ⟨S, i⟩ (ch S i) (fun c' _ => ch c'.1 c'.2) = ch := by
  funext T j
  by_cases h : (⟨T, j⟩ : Σ S : V, Fin (G.mult R p S)) = ⟨S, i⟩
  · rw [refInsert, dif_pos h]
    obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq hj
    rfl
  · exact refInsert_of_ne _ _ _ h

namespace MarkedDerivation

/-- **A marked derivation placed at one reference of a production**: the derivation applying `p`
at the root, with the derivation of `y` at the reference `c` and `off` at the other references,
marked at the node of `y`. -/
def cons {R : V} (p : G.Production R) (c : Σ S : V, Fin (G.mult R p S))
    (off : ∀ c' : Σ S : V, Fin (G.mult R p S), c' ≠ c → G.Derivation c'.1)
    (y : G.MarkedDerivation c.1) : G.MarkedDerivation R :=
  ⟨.node p (refInsert c y.tree off),
    .child c.1 c.2 (NodeTransport.nodeCongr (refInsert_self c y.tree off).symm y.mark)⟩

/-- Placing a node of the derivation at a reference, with the derivations of a family at the other
references, gives the family's derivation marked at that node. -/
theorem cons_child {R : V} (p : G.Production R)
    (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S) (S : V) (i : Fin (G.mult R p S))
    (n : Node (ch S i)) :
    cons p ⟨S, i⟩ (fun c' _ => ch c'.1 c'.2) ⟨ch S i, n⟩ = ⟨.node p ch, .child S i n⟩ := by
  have key : ∀ (ch' : ∀ S : V, Fin (G.mult R p S) → G.Derivation S) (h : ch = ch')
      (e : ch S i = ch' S i),
      (⟨.node p ch', .child S i (NodeTransport.nodeCongr e n)⟩ : G.MarkedDerivation R) =
        ⟨.node p ch, .child S i n⟩ := by
    intro ch' h e
    subst h
    rfl
  exact key _ (refInsert_eq ch S i).symm _

end MarkedDerivation

namespace SpineSplit

/-- **The reconstruction**: the marked derivation with the given split data. -/
def glue : ∀ {R : V}, G.SpineSplit R → G.MarkedDerivation R
  | _, .stop σ => ⟨σ, .root σ⟩
  | _, .step p c off rest => MarkedDerivation.cons p c off rest.glue

/-- **Splitting a glued marked derivation returns the split data.** -/
theorem spineSplit_glue {R : V} (y : G.SpineSplit R) : y.glue.mark.spineSplit = y := by
  induction y with
  | stop _ => rfl
  | step p c off rest ih =>
      change SpineSplit.step p c (fun c' _ => refInsert c rest.glue.tree off c'.1 c'.2)
        (NodeTransport.nodeCongr _ rest.glue.mark).spineSplit = _
      rw [Node.spineSplit_nodeCongr, ih]
      congr 1
      funext c' h
      exact refInsert_of_ne c _ off h

end SpineSplit

end Skeleton

namespace DerivationNodes

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} [DecidableEq V]

/-- **Gluing the split of a marked derivation returns it.** -/
theorem Node.glue_spineSplit {R : V} {t : G.Derivation R} (u : Node t) :
    u.spineSplit.glue = ⟨t, u⟩ := by
  induction u with
  | root _ => rfl
  | @child _ p ch S i n ih =>
      change MarkedDerivation.cons p ⟨S, i⟩ (fun c' _ => ch c'.1 c'.2) n.spineSplit.glue = _
      rw [ih]
      exact MarkedDerivation.cons_child p ch S i n

end DerivationNodes

namespace Skeleton

open DerivationNodes

variable {V : Type*} [Fintype V] {G : Skeleton V} [DecidableEq V]

/-- **The split as a bijection**: a marked derivation from `s` and its split data determine each
other, the inverse being the reconstruction `SpineSplit.glue`. -/
def markedSplit (s : V) : G.MarkedDerivation s ≃ G.SpineSplit s where
  toFun x := x.mark.spineSplit
  invFun y := y.glue
  left_inv x := Node.glue_spineSplit x.mark
  right_inv y := y.spineSplit_glue

end Skeleton

namespace DerivationNodes

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The path of the split is the path to the node.** -/
@[simp] theorem Node.path_spineSplit {R : V} {t : G.Derivation R} (u : Node t) :
    u.spineSplit.path = u.path := by
  induction u with
  | root _ => rfl
  | child _ _ _ ih => exact congrArg (_ :: ·) ih

/-- **The mark of the split is the sub-derivation at the node**, with its rule. -/
@[simp] theorem Node.mark_spineSplit {R : V} {t : G.Derivation R} (u : Node t) :
    u.spineSplit.mark = ⟨u.rule, u.subtree⟩ := by
  induction u with
  | root _ => rfl
  | child _ _ _ ih => exact ih

/-- **The production at the mark of the split is the production the node applies.** -/
@[simp] theorem Node.markProd_spineSplit {R : V} {t : G.Derivation R} (u : Node t) :
    u.spineSplit.markProd = u.prod := by
  rw [SpineSplit.markProd, Node.mark_spineSplit]
  exact (Node.prod_eq_prod_root_subtree u).symm

end DerivationNodes

namespace Skeleton

open DerivationNodes

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace SpineSplit

/-- **The split data from a rule form a countable type.** -/
instance instCountable (R : V) : Countable (G.SpineSplit R) := by
  classical
  exact Countable.of_equiv _ (markedSplit R)

/-- The discrete σ-algebra on the split data. -/
instance instMeasurableSpace (R : V) : MeasurableSpace (G.SpineSplit R) := ⊤

/-- Under the discrete σ-algebra every set of split data is measurable. -/
instance instDiscreteMeasurableSpace (R : V) : DiscreteMeasurableSpace (G.SpineSplit R) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end SpineSplit

/-- **The split as a measurable equivalence** between the marked derivations from `s` and their
split data, both with the discrete σ-algebra. -/
def markedSplitMeasurableEquiv [DecidableEq V] (s : V) :
    G.MarkedDerivation s ≃ᵐ G.SpineSplit s where
  toEquiv := markedSplit s
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- **A marked derivation is determined by its path with the off-path derivations and by the
sub-derivation at its mark.** -/
theorem MarkedDerivation.eq_of_offPath_eq {s : V} (x₁ x₂ : G.MarkedDerivation s)
    (ho : x₁.mark.spineSplit.offPath = x₂.mark.spineSplit.offPath)
    (hm : (⟨x₁.mark.rule, x₁.mark.subtree⟩ : Σ T : V, G.Derivation T) =
      ⟨x₂.mark.rule, x₂.mark.subtree⟩) :
    x₁ = x₂ := by
  classical
  refine (markedSplit s).injective (SpineSplit.eq_of_offPath_eq _ _ ho ?_)
  change x₁.mark.spineSplit.mark = x₂.mark.spineSplit.mark
  rw [Node.mark_spineSplit, Node.mark_spineSplit, hm]

open scoped ENNReal in
/-- The image of a measure on the marked derivations under the split gives a split datum the
mass of its reconstruction. -/
theorem map_markedSplitMeasurableEquiv_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} (μ : MeasureTheory.Measure (G.MarkedDerivation s))
    (y : G.SpineSplit s) : (MeasureTheory.Measure.map
    (⇑(PricedGrammars.Skeleton.markedSplitMeasurableEquiv s) : G.MarkedDerivation s → G.SpineSplit
    s) μ : Set (G.SpineSplit s) → ENNReal) {y} = (μ : Set (G.MarkedDerivation s) → ENNReal) {y.glue}
        :=
    by
  rw [MeasurableEquiv.map_apply]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ((markedSplit s).eq_symm_apply).symm

section

open scoped ENNReal
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The probability of a derivation with one named reference filled factors into the row value,
the probability at the named reference and the probabilities at the other references. -/
theorem prob_node_refInsert (Q : G.ProdFun) {R : V} (p : G.Production R)
    (c : Σ S : V, Fin (G.mult R p S)) (x : G.Derivation c.1)
    (off : ∀ c' : Σ S : V, Fin (G.mult R p S), c' ≠ c → G.Derivation c'.1) :
    (Derivation.node p (refInsert c x off)).prob Q =
      Q R p * (x.prob Q * ∏ c' : {c' : Σ S : V, Fin (G.mult R p S) // c' ≠ c},
        (off c'.1 c'.2).prob Q) := by
  rw [Derivation.prob_node, Fintype.prod_eq_mul_prod_subtype_ne _ c, refInsert_self]
  congr 2
  refine Finset.prod_congr rfl fun c' _ => ?_
  rw [refInsert_of_ne c x off c'.2]

/-- **The split data from `R` by their first piece**: a derivation hanging from a mark at the
root, or a production of `R` with one of its references, the derivations at its other
references and the split data from the reference taken. -/
def SpineSplit.equivSum {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V} (R : V) :
    G.SpineSplit R ≃ G.Derivation R ⊕ (pc : (p : G.Production R) × (S : V) × Fin (G.mult R p S)) ×
    ((c' : (S : V) × Fin (G.mult R pc.fst S)) → c' ≠ pc.snd → G.Derivation c'.fst) × G.SpineSplit
    pc.snd.fst where
  toFun
    | .stop σ => .inl σ
    | .step p c off rest => .inr ⟨⟨p, c⟩, off, rest⟩
  invFun
    | .inl σ => .stop σ
    | .inr z => .step z.1.1 z.1.2 z.2.1 z.2.2
  left_inv y := by cases y <;> rfl
  right_inv z := by rcases z with σ | ⟨⟨p, c⟩, off, rest⟩ <;> rfl

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- A sum over the split data from `R` is the sum over the marks at the root plus the sum over
the first step and what follows it. -/
theorem SpineSplit.tsum_eq {R : V} (f : G.SpineSplit R → ℝ≥0∞) :
    ∑' y, f y = ∑' σ, f (.stop σ) +
      ∑ pc : (Σ p : G.Production R, Σ S : V, Fin (G.mult R p S)),
        ∑' off : (∀ c' : Σ S : V, Fin (G.mult R pc.1 S), c' ≠ pc.2 → G.Derivation c'.1),
          ∑' rest : G.SpineSplit pc.2.1, f (.step pc.1 pc.2 off rest) := by
  rw [← (SpineSplit.equivSum R).symm.tsum_eq, Summable.tsum_sum ENNReal.summable
    ENNReal.summable, ENNReal.tsum_sigma']
  congr 1
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun pc _ => ?_
  exact ENNReal.tsum_prod (f := fun off rest => f (.step pc.1 pc.2 off rest))

end

end

end Skeleton

end PricedGrammars
