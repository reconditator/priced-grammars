/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Classical.Topology.PiTsum

/-!
# The rooted labelled copy of a countable skeleton

Give every rule `R` of a countable skeleton `G` a countable nonempty set of values `Φ R` and fix
a start `s`. The *rooted labelled copy* has a fresh root and one copy `⟨R, a⟩` of every rule per
value; the root has one production per start value `a`, referencing `⟨s, a⟩` once; the copy
`⟨R, a⟩` has one *replicated production* `⟨p, c⟩` per production `p` of `R` and *value tuple* `c`
on the references of `p`, referencing the copy `⟨S, c(S, i)⟩` at every reference `(S, i)`.
Countably many values per rule keep the productions of every rule countable: a production has
finitely many references, so its value tuples form a finite product of countable sets.
*Forgetting* sends a derivation of the copy to the derivation of `G` that applies the base
productions. Under any table `ω` on the copy (a value in `[0, ∞]` at every production), the
derivations from `⟨R, a⟩` that forget to `τ` carry the *fibre mass* of `τ` at `a`, and the tree
total `Z_ω(⟨R, a⟩)` is the sum of the fibre masses over the derivations of `G` from `R`.

## Main definitions

* `CountableSkeleton.LabeledCopy.ValueTuple`, `CountableSkeleton.LabeledCopy.ReplicatedProduction`
  — the value tuples on the references of a production, and the replicated productions.
* `CountableSkeleton.LabeledCopy.copyMult` — the reference multiset of a replicated production.
* `CountableSkeleton.LabeledCopy.rootedCopy` — the rooted labelled copy, a countable skeleton on
  `Option (Σ R, Φ R)` with root `none`.
* `CountableSkeleton.LabeledCopy.refEquiv` — the references of `p` against those of a replicated
  production `⟨p, c⟩`.
* `CountableSkeleton.LabeledCopy.forget` — forgetting.
* `CountableSkeleton.LabeledCopy.fiberMass` — the fibre mass of a derivation at a value.
* `CountableSkeleton.LabeledCopy.IsWeightTableOn` — a weight table on the copy with a start weight.

## Main results

* `CountableSkeleton.LabeledCopy.tsum_fiber_eq_fiberMass` — under any table on the copy, the
  derivations from `⟨R, a⟩` forgetting to `τ` have total mass the fibre mass of `τ` at `a`.
* `CountableSkeleton.LabeledCopy.extinctionVector_rootedCopy_some` — the tree total at a copy is
  the sum of the fibre masses; any table.
* `CountableSkeleton.LabeledCopy.extinctionVector_rootedCopy_none`,
  `CountableSkeleton.LabeledCopy.IsWeightTableOn.extinctionVector_none` — the tree total at the
  root is `Σ_a π(a)·Z_ω(⟨s, a⟩)`.
* `CountableSkeleton.LabeledCopy.copyMult_prod` — the reference multiset of a replicated production
  read as a product over the references of the base production.

## Modeling decisions

* **The value sets** are countable and nonempty (`[∀ R, Countable (Φ R)]`,
  `[∀ R, Nonempty (Φ R)]`): a value tuple is a function from the finitely many references of a
  production to countable sets, so each rule of the copy has countably many productions, and every
  rule of the copy has a production, as a countable skeleton requires. A finite value set (a flag, a
  finite automaton state) is the special case; an unbounded counter or a height is covered as well.
* **Every start value has a root production.** The root has one production per value of `Φ s`;
  the start weight `π` enters as the root row of a weight table (`IsWeightTableOn`), so a value of
  start mass `0` gives a root production of weight `0`, which adds nothing to the tree total and
  is not in the live part (`CountableSkeleton.livePart`). The copy itself does not depend on `π`.
* **Weights in `[0, ∞]`.** A table on the copy is a row function in `[0, ∞]`; its tree total is
  `CountableSkeleton.extinctionVector` of the table, the sum over the finite derivations of the
  product of the weights (`CountableSkeleton.tsum_derivMass`).
* **References.** The reference multiset of a replicated production counts its references, as it
  does in every countable skeleton; `refEquiv` matches them with the references of the base
  production, so forgetting is a function and the fibre of a derivation factors over the references
  of its production.
* **Universes.** The root productions are `Φ s` lifted to the universe of the replicated
  productions.

## Scope

Forgetting, fibre masses and tree totals are proved for every table, at countable value sets, with
no finiteness of the rules or of the value sets and no positivity. Uncountable value sets are not
covered: the copy would not be a countable skeleton. Not built in this module: the draw law (the
push-forward of a named law under forgetting) and its fibre-sum form, the size relation of
forgetting, the mixture over start values, and the identification of a copy with a constrained
grammar.

## Tags

countable skeleton, rooted labelled copy, replicating duplication, forgetting, fibre mass,
weight table, tree total
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LabeledCopy

universe u v w

variable {V : Type u} (G : CountableSkeleton.{u, v} V) (Φ : V → Type w)

/-- A **value tuple** of a production `p`: a value of `Φ S` at every reference `(S, i)` of `p`. -/
abbrev ValueTuple {R : V} (p : G.Production R) : Type (max u w) :=
  (z : Σ S : (G.mult R p).support, Fin (G.mult R p S)) → Φ z.1.1

/-- A **replicated production** of a rule `R`: a production `p` of `R` with a value tuple on its
references. -/
abbrev ReplicatedProduction (R : V) : Type (max u v w) :=
  Σ p : G.Production R, ValueTuple G Φ p

/-- The copy `⟨S, c(S, i)⟩` named at a reference of a replicated production's base production. -/
abbrev refTarget {R : V} (e : ReplicatedProduction G Φ R)
    (z : Σ S : (G.mult R e.1).support, Fin (G.mult R e.1 S)) : Option (Σ R : V, Φ R) :=
  some ⟨z.1.1, e.2 z⟩

/-- The **reference multiset of a replicated production**: one reference to the copy `⟨S, c(S, i)⟩`
for every reference `(S, i)` of `p`. -/
def copyMult {R : V} (e : ReplicatedProduction G Φ R) : Option (Σ R : V, Φ R) →₀ ℕ :=
  ∑ z, Finsupp.single (refTarget G Φ e z) 1

/-- The productions of the rooted labelled copy: a start value at the root, a replicated
production at a copy. -/
abbrev CopyProduction (s : V) : Option (Σ R : V, Φ R) → Type (max u v w)
  | none => ULift.{max u v} (Φ s)
  | some x => ReplicatedProduction G Φ x.1

/-- The reference multisets of the rooted labelled copy. -/
abbrev copyMultOf (s : V) : ∀ x, CopyProduction G Φ s x → Option (Σ R : V, Φ R) →₀ ℕ
  | none, a => Finsupp.single (some ⟨s, ULift.down a⟩) 1
  | some _, e => copyMult G Φ e

/-- **The rooted labelled copy** of `G` by the countable nonempty value sets `Φ` at the start `s`:
the rules are a fresh root `none` and the copies `⟨R, a⟩`, `a ∈ Φ R`; the root has one
production per start value `a`, referencing `⟨s, a⟩` once; the copy `⟨R, a⟩` has one production
per production `p` of `R` and value tuple `c` on its references, referencing `⟨S, c(S, i)⟩` at
every reference `(S, i)`. -/
abbrev rootedCopy [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)] (s : V) :
    CountableSkeleton (Option (Σ R : V, Φ R)) where
  Production := CopyProduction G Φ s
  countable x := by
    cases x with
    | none => exact (inferInstance : Countable (ULift (Φ s)))
    | some x => exact (inferInstance : Countable (ReplicatedProduction G Φ x.1))
  nonempty x := by
    cases x with
    | none => exact ⟨ULift.up (Classical.arbitrary _)⟩
    | some x =>
      exact ⟨(⟨Classical.arbitrary _, fun _ => Classical.arbitrary _⟩ :
        ReplicatedProduction G Φ x.1)⟩
  mult := copyMultOf G Φ s

/-! ### References of a replicated production -/

variable {G Φ}

open Classical in
/-- The reference multiset of a replicated production counts, at `x`, the references of the base
production whose copy is `x`. -/
theorem copyMult_apply {R : V} (e : ReplicatedProduction G Φ R) (x : Option (Σ R : V, Φ R)) :
    copyMult G Φ e x = (Finset.univ.filter fun z => refTarget G Φ e z = x).card := by
  simp only [copyMult, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.card_filter]

open Classical in
/-- The references of the base production whose copy is `x` are as many as the multiplicity of `x`
in the reference multiset of the replicated production. -/
def fiberEquiv {R : V} (e : ReplicatedProduction G Φ R) (x : Option (Σ R : V, Φ R)) :
    {z // refTarget G Φ e z = x} ≃ Fin (copyMult G Φ e x) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, copyMult_apply])

/-- The copy named at a reference of the base production is in the reference multiset. -/
theorem refTarget_mem_support {R : V} (e : ReplicatedProduction G Φ R)
    (z : Σ S : (G.mult R e.1).support, Fin (G.mult R e.1 S)) :
    refTarget G Φ e z ∈ (copyMult G Φ e).support := by
  classical
  rw [Finsupp.mem_support_iff, copyMult_apply, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- **The reference correspondence**: a reference `(S, i)` of `p` goes to a reference of the
replicated production to the copy `⟨S, c(S, i)⟩`. -/
abbrev refToCopy {R : V} (e : ReplicatedProduction G Φ R)
    (z : Σ S : (G.mult R e.1).support, Fin (G.mult R e.1 S)) :
    Σ x : (copyMult G Φ e).support, Fin (copyMult G Φ e x) :=
  ⟨⟨refTarget G Φ e z, refTarget_mem_support e z⟩, fiberEquiv e _ ⟨z, rfl⟩⟩

theorem refToCopy_fiber {R : V} (e : ReplicatedProduction G Φ R) (x : Option (Σ R : V, Φ R))
    (hx : x ∈ (copyMult G Φ e).support) (w : {z // refTarget G Φ e z = x}) :
    refToCopy e w.1 = ⟨⟨x, hx⟩, fiberEquiv e x w⟩ := by
  obtain ⟨z, rfl⟩ := w
  rfl

/-- **The reference correspondence is a bijection** between the references of `p` and those of the
replicated production `⟨p, c⟩`. -/
def refEquiv {R : V} (e : ReplicatedProduction G Φ R) :
    (Σ S : (G.mult R e.1).support, Fin (G.mult R e.1 S)) ≃
      Σ x : (copyMult G Φ e).support, Fin (copyMult G Φ e x) where
  toFun := refToCopy e
  invFun y := ((fiberEquiv e y.1.1).symm y.2).1
  left_inv z := by
    change ((fiberEquiv e _).symm (fiberEquiv e _ ⟨z, rfl⟩)).1 = z
    rw [Equiv.symm_apply_apply]
  right_inv y := by
    obtain ⟨⟨x, hx⟩, k⟩ := y
    change refToCopy e ((fiberEquiv e x).symm k).1 = _
    rw [refToCopy_fiber e x hx, Equiv.apply_symm_apply]

theorem refEquiv_apply {R : V} (e : ReplicatedProduction G Φ R)
    (z : Σ S : (G.mult R e.1).support, Fin (G.mult R e.1 S)) :
    refEquiv e z = refToCopy e z := rfl

/-- **The reference multiset of a replicated production as a product over references**:
`Π_x g(x)^{c(x)}` over the multiset is the product of `g` at the copy named at each reference of
the base production. -/
theorem copyMult_prod {R : V} (e : ReplicatedProduction G Φ R) (g : Option (Σ R : V, Φ R) → ℝ≥0∞) :
    (copyMult G Φ e).prod (fun x k => g x ^ k) = ∏ z, g (refTarget G Φ e z) := by
  rw [copyMult, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [Finsupp.prod_single_index (by rw [pow_zero]), pow_one]

/-! ### Forgetting -/

variable [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

variable (Φ) in
/-- The rule of `G` a rule of the rooted labelled copy reads: `s` at the root, `R` at `⟨R, a⟩`. -/
abbrev baseRule (s : V) : Option (Σ R : V, Φ R) → V
  | none => s
  | some x => x.1

theorem rootedCopy_mult_none (s : V) (a : (rootedCopy G Φ s).Production none) :
    (rootedCopy G Φ s).mult none a = Finsupp.single (some ⟨s, ULift.down a⟩) 1 := rfl

theorem rootedCopy_mult_some (s : V) (x : Σ R : V, Φ R)
    (e : (rootedCopy G Φ s).Production (some x)) :
    (rootedCopy G Φ s).mult (some x) e = copyMult G Φ (e : ReplicatedProduction G Φ x.1) := rfl

theorem zero_lt_rootedCopy_mult_none (s : V) (a : (rootedCopy G Φ s).Production none) :
    0 < (rootedCopy G Φ s).mult none a (some ⟨s, ULift.down a⟩) := by
  rw [rootedCopy_mult_none, Finsupp.single_eq_same]
  exact Nat.one_pos

/-- **Forgetting** on the rooted labelled copy: a derivation from a copy `⟨R, a⟩` goes to the
derivation of `G` from `R` that applies, at every node, the production `p` of its replicated
production `⟨p, c⟩`; a derivation from the root drops the root. -/
def forget (s : V) :
    ∀ {x : Option (Σ R : V, Φ R)}, (rootedCopy G Φ s).Derivation x → G.Derivation (baseRule Φ s x)
  | none, .node a ch =>
    @forget s (some ⟨s, ULift.down a⟩)
      (ch (some ⟨s, ULift.down a⟩) ⟨0, zero_lt_rootedCopy_mult_none s a⟩)
  | some x, .node e ch =>
    .node (e : ReplicatedProduction G Φ x.1).1 ((G.childrenEquiv _).symm fun z =>
      @forget s (refToCopy (e : ReplicatedProduction G Φ x.1) z).1.1
        (ch (refToCopy (e : ReplicatedProduction G Φ x.1) z).1.1
          (refToCopy (e : ReplicatedProduction G Φ x.1) z).2))

/-- The children of a node of a copy, indexed by the references. -/
theorem childrenEquiv_symm_apply_ref (s : V) (x : Σ R : V, Φ R)
    (e : (rootedCopy G Φ s).Production (some x))
    (c : ∀ y : Σ S : ((rootedCopy G Φ s).mult (some x) e).support,
      Fin ((rootedCopy G Φ s).mult (some x) e S), (rootedCopy G Φ s).Derivation y.1.1)
    (y : Σ S : ((rootedCopy G Φ s).mult (some x) e).support,
      Fin ((rootedCopy G Φ s).mult (some x) e S)) :
    ((rootedCopy G Φ s).childrenEquiv e).symm c y.1.1 y.2 = c y :=
  congrFun (((rootedCopy G Φ s).childrenEquiv e).apply_symm_apply c) y

/-- **Forgetting at a node of a copy**: the node applies the base production, and each of its
references `(S, i)` carries the image of the child at the matched reference of the copy. -/
theorem forget_node_some (s : V) (x : Σ R : V, Φ R) (e : ReplicatedProduction G Φ x.1)
    (c : ∀ y : Σ S : (copyMult G Φ e).support, Fin (copyMult G Φ e S),
      (rootedCopy G Φ s).Derivation y.1.1) :
    forget s (Derivation.node (G := rootedCopy G Φ s) (R := some x) e
        (((rootedCopy G Φ s).childrenEquiv (R := some x) e).symm c)) =
      Derivation.node e.1 ((G.childrenEquiv e.1).symm fun z => forget s (c (refEquiv e z))) := by
  exact congrArg (Derivation.node e.1) (congrArg _ (funext fun z =>
    congrArg (forget s) (childrenEquiv_symm_apply_ref s x e c (refEquiv e z))))

/-! ### The fibre mass -/

/-- **The fibre mass** of a derivation `τ` of `G` from `R` at a value `a ∈ Φ R` under a table `ω` on
the rooted labelled copy: the sum over the value tuples `c` of the root production `p` of
`ω(⟨p, c⟩)` at the copy `⟨R, a⟩` times the product of the children's fibre masses at their values.
It is the total mass, under `ω`, of the derivations from `⟨R, a⟩` that forget to `τ`
(`tsum_fiber_eq_fiberMass`). -/
def fiberMass (s : V) (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞) :
    ∀ {R : V}, G.Derivation R → Φ R → ℝ≥0∞
  | R, .node p ch, a => ∑' c : ValueTuple G Φ p,
      ω (some ⟨R, a⟩) (⟨p, c⟩ : ReplicatedProduction G Φ R) *
        ∏ z, fiberMass s ω (ch z.1.1 z.2) (c z)

/-- Unfolding the fibre mass at a node, written over the references. -/
theorem fiberMass_node (s : V) (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (a : Φ R) :
    fiberMass s ω (.node p ch) a = ∑' c : ValueTuple G Φ p,
      ω (some ⟨R, a⟩) (⟨p, c⟩ : ReplicatedProduction G Φ R) *
        ∏ z, fiberMass s ω (G.childrenEquiv p ch z) (c z) := by
  rw [fiberMass]
  rfl

open Classical in
/-- **The fibre of forgetting carries the fibre mass**: under any table `ω` on the rooted labelled
copy, the derivations from the copy `⟨R, a⟩` that forget to `τ` have total mass the fibre mass of
`τ` at `a`. -/
theorem tsum_fiber_eq_fiberMass (s : V) (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞)
    {R : V} (τ : G.Derivation R) (a : Φ R) :
    ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩),
        (if forget s τ' = τ then (rootedCopy G Φ s).derivMass ω τ' else 0) =
      fiberMass s ω τ a := by
  induction τ with
  | @node R p ch ih =>
    rw [tsum_derivation_eq (G := rootedCopy G Φ s) (some ⟨R, a⟩), fiberMass_node]
    change ∑' e : ReplicatedProduction G Φ R, _ = _
    rw [ENNReal.tsum_sigma', tsum_eq_single p]
    · refine tsum_congr fun c => ?_
      set e : ReplicatedProduction G Φ R := ⟨p, c⟩ with he
      set σ := refEquiv e
      have hterm : ∀ c' : (∀ y : Σ S : (copyMult G Φ e).support, Fin (copyMult G Φ e S),
          (rootedCopy G Φ s).Derivation y.1.1),
          (if forget s (Derivation.node (G := rootedCopy G Φ s) (R := some ⟨R, a⟩) e
              (((rootedCopy G Φ s).childrenEquiv (R := some ⟨R, a⟩) e).symm c')) =
              Derivation.node p ch then
            (rootedCopy G Φ s).derivMass ω (Derivation.node (G := rootedCopy G Φ s)
              (R := some ⟨R, a⟩) e
                (((rootedCopy G Φ s).childrenEquiv (R := some ⟨R, a⟩) e).symm c'))
            else 0) =
          ω (some ⟨R, a⟩) e * ∏ z, (if forget s (c' (refToCopy e z)) = G.childrenEquiv p ch z
            then (rootedCopy G Φ s).derivMass ω (c' (refToCopy e z)) else 0) := by
        intro c'
        have h1 : forget s (Derivation.node (G := rootedCopy G Φ s) (R := some ⟨R, a⟩) e
            (((rootedCopy G Φ s).childrenEquiv (R := some ⟨R, a⟩) e).symm c')) =
            Derivation.node p ((G.childrenEquiv p).symm fun z => forget s (c' (refToCopy e z))) :=
          forget_node_some s ⟨R, a⟩ e c'
        have h3 : (Derivation.node p ((G.childrenEquiv p).symm fun z =>
            forget s (c' (refToCopy e z))) = Derivation.node p ch) ↔
            ∀ z, forget s (c' (refToCopy e z)) = G.childrenEquiv p ch z := by
          rw [Derivation.node.injEq, heq_eq_eq, Equiv.symm_apply_eq, funext_iff]
          exact and_iff_right rfl
        rw [h1, derivMass_node_eq_prod_ref, Equiv.apply_symm_apply, h3,
          ← Equiv.prod_comp σ, Finset.prod_ite_zero]
        simp only [Finset.mem_univ, true_implies]
        split_ifs
        · rfl
        · rw [mul_zero]
      rw [tsum_congr hterm, ENNReal.tsum_mul_left]
      congr 1
      set D : (Σ S : (copyMult G Φ e).support, Fin (copyMult G Φ e S)) → Type _ :=
        fun y => (rootedCopy G Φ s).Derivation y.1.1
      rw [← (Equiv.piCongrLeft D σ).tsum_eq]
      have hpi : ∀ (c'' : ∀ z, D (σ z)) z,
          Equiv.piCongrLeft D σ c'' (refToCopy e z) = c'' z :=
        fun c'' z => Equiv.piCongrLeft_apply_apply D σ c'' z
      simp only [hpi]
      exact (ENNReal.tsum_pi_prod (fun z (d : D (σ z)) =>
        if forget s d = G.childrenEquiv p ch z then (rootedCopy G Φ s).derivMass ω d else 0)).trans
        (Finset.prod_congr rfl fun z _ => ih z.1.1 z.2 (c z))
    · intro p' hp'
      refine ENNReal.tsum_eq_zero.mpr fun c => ENNReal.tsum_eq_zero.mpr fun c' => if_neg ?_
      intro h
      exact hp' (Derivation.node.inj
        ((forget_node_some s ⟨R, a⟩ (⟨p', c⟩ : ReplicatedProduction G Φ R) c').symm.trans h)).1

/-! ### Weight tables on the labelled copy and tree totals -/

variable (Φ) in
/-- **A weight table on the rooted labelled copy** with start weight `π`: a table `ω` on the
rooted labelled copy whose value at the root production of a start value `a` is `π(a)`. Values
are in `[0, ∞]`. -/
def IsWeightTableOn (s : V) (π : Φ s → ℝ≥0∞) (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞) :
    Prop :=
  ∀ a : Φ s, ω none (ULift.up a) = π a

open Classical in
/-- **The tree total at a copy is the sum of the fibre masses**: under any table `ω` on the rooted
labelled copy, the tree total `Z_ω(⟨R, a⟩)` of `ω` is the sum over the
derivations `τ` of `G` from `R` of the fibre mass of `τ` at `a`. -/
theorem extinctionVector_rootedCopy_some (s : V)
    (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞) (R : V) (a : Φ R) :
    (rootedCopy G Φ s).extinctionVector ω (some ⟨R, a⟩) =
      ∑' τ : G.Derivation R, fiberMass s ω τ a := by
  rw [← tsum_derivMass]
  calc ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩), (rootedCopy G Φ s).derivMass ω τ'
      = ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩), ∑' τ : G.Derivation R,
          (if forget s τ' = τ then (rootedCopy G Φ s).derivMass ω τ' else 0) :=
        tsum_congr fun τ' => by simp
    _ = ∑' τ : G.Derivation R, ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩),
          (if forget s τ' = τ then (rootedCopy G Φ s).derivMass ω τ' else 0) :=
        ENNReal.tsum_comm
    _ = ∑' τ : G.Derivation R, fiberMass s ω τ a :=
        tsum_congr fun τ => tsum_fiber_eq_fiberMass s ω τ a

/-- **The tree total at the root**: `Z_ω(root) = Σ_a ω(root → ⟨s, a⟩)·Z_ω(⟨s, a⟩)`, under any table
`ω` on the rooted labelled copy. -/
theorem extinctionVector_rootedCopy_none (s : V)
    (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞) :
    (rootedCopy G Φ s).extinctionVector ω none =
      ∑' a : Φ s, ω none (ULift.up a) * (rootedCopy G Φ s).extinctionVector ω (some ⟨s, a⟩) := by
  have h := congrFun (generatingMap_extinctionVector (G := rootedCopy G Φ s) ω) none
  rw [generatingMap_apply] at h
  rw [← h, ← (Equiv.ulift (α := Φ s)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [rootedCopy_mult_none, Finsupp.prod_single_index (by rw [pow_zero]), pow_one]
  rfl

/-- **The tree total at the root of a weight table**: `Z_ω(root) = Σ_a π(a)·Z_ω(⟨s, a⟩)`. -/
theorem IsWeightTableOn.extinctionVector_none {s : V} {π : Φ s → ℝ≥0∞}
    {ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞} (hω : IsWeightTableOn Φ s π ω) :
    (rootedCopy G Φ s).extinctionVector ω none =
      ∑' a : Φ s, π a * (rootedCopy G Φ s).extinctionVector ω (some ⟨s, a⟩) := by
  rw [extinctionVector_rootedCopy_none]
  exact tsum_congr fun a => by rw [hω a]

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
