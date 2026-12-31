/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.AutomatonCopy
public import PricedGrammars.Countable.RunMassBound
import PricedGrammars.Countable.DrawLaw

/-!
# Kept sets on the rooted labelled copy: the masked synchronised skeleton, runs, kept tables

Let `G` be a countable skeleton with countable nonempty value sets `Φ R`. A *kept set* `κ` names,
at every copy `⟨R, a⟩` of the labelled copy, which replicated productions `⟨p, c⟩` are kept: the
value tuple `c` of the children is read from the parent's copy (top-down), as for the state
synchroniser whose labels are the value tuples. The *masked synchronised skeleton* has the copies
as rules and the kept productions; a *run* of `κ` on a derivation `τ` of `G` from a value `a` is a
labelling of the nodes of `τ` by kept productions — a derivation of the rooted labelled copy from
`⟨R, a⟩`, all of whose productions are kept, that forgets to `τ`. The *kept table* of a table `w`
on the replicated productions is `w` on the kept set, `0` off it and a start weight at the root; the
bottom-up masked table of a tree automaton is the kept table of the kept set `δ(p, c) = a`.

## Main definitions

* `CountableSkeleton.LabeledCopy.keptCopy` — the masked synchronised skeleton of a kept set.
* `CountableSkeleton.LabeledCopy.IsKept`, `CountableSkeleton.LabeledCopy.keptEmbed` — kept
  derivations of the rooted copy, and a derivation of the masked skeleton read on the rooted copy.
* `CountableSkeleton.LabeledCopy.Run`, `CountableSkeleton.LabeledCopy.runEquiv` — runs, and the
  derivations of the masked skeleton as derivations of `G` with a run.
* `CountableSkeleton.LabeledCopy.keptTable` — the kept table.
* `CountableSkeleton.LabeledCopy.IsDeterministic` — at most one kept value tuple per production.

## Main results

* `CountableSkeleton.LabeledCopy.runEquiv`, `CountableSkeleton.LabeledCopy.runEquiv_fst`,
  `CountableSkeleton.LabeledCopy.nodeCount_forget_keptEmbed` — from every copy `⟨R, a⟩`,
  forgetting is a bijection from the derivations of the masked skeleton onto the pairs
  (derivation of `G` from `R`, run on it from `a`), keeping the node count; any kept set with a
  kept production at every copy.
* `CountableSkeleton.LabeledCopy.maskedTable_eq_keptTable` — the masked table of a transition is a
  kept table.
* `CountableSkeleton.LabeledCopy.extinctionVector_keptTable_some`,
  `CountableSkeleton.LabeledCopy.extinctionDualRows_keptTable_some`,
  `CountableSkeleton.LabeledCopy.extinctionDualRows_keptTable_of_not` — the tree totals and the
  named-law rows of the kept table at the copies are those of the masked skeleton (and `0` off the
  kept set); any table.
* `CountableSkeleton.LabeledCopy.fiberMass_keptTable_one_le_one`,
  `CountableSkeleton.LabeledCopy.run_subsingleton`,
  `CountableSkeleton.LabeledCopy.forget_keptEmbed_injective` — at a deterministic kept set, run
  masses are at most one, runs are unique and forgetting is injective.
* `CountableSkeleton.LabeledCopy.nonempty_run_of_fiberMass_ne_zero` — nonzero run mass gives a
  run.
* `CountableSkeleton.LabeledCopy.tsum_derivMass_mul_nodeCount_productTable_keptTable_le` — the
  run-mass size bound at a deterministic kept set, for every table on `G`.

## Modeling decisions

* **Labels are value tuples.** The kept set is a predicate on the replicated productions of each
  copy, so the labels of the state synchroniser are the value tuples of the labelled copy and a
  kept set reads the children's values from the parent's copy. A synchroniser whose labels carry
  more than the child values is not covered here.
* **Runs as labellings.** A run is a derivation of the rooted copy from `⟨R, a⟩` with every
  production kept that forgets to `τ`; it is data (a subtype), and uniqueness is the separate
  statement `run_subsingleton`.
* **No root and no restriction in the masked skeleton.** The masked synchronised skeleton has all
  copies as rules (no fresh root, no restriction to the productive part from a start copy); it
  needs a kept production at every copy, as every countable skeleton has a production at every
  rule.
* **Tables in `[0, ∞]`.** A kept table is a row function; its named law is read where the tree
  totals are finite and nonzero; nothing here forms a law.

## Scope

* The restriction to the productive part from a start copy, the refusal criterion and the size
  statements of the synchronised grammar are not stated here on countable skeletons.
* The finite synchroniser of the finite library (`Skeleton.Synchronizer`) is not related to this
  construction here.

## Tags

labelled copy, kept set, synchroniser, run, masked skeleton, kept table, named law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LabeledCopy

universe u v w

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Φ : V → Type w}

/-- No reference of a replicated production is to the root. -/
theorem copyMult_none {R : V} (e : ReplicatedProduction G Φ R) : copyMult G Φ e none = 0 := by
  classical
  rw [copyMult_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ h
  exact Option.some_ne_none _ h

/-- A product over the reference multiset of a replicated production read on the copies. -/
theorem prod_comapDomain_copyMult {R : V} (e : ReplicatedProduction G Φ R)
    (g : Option (Σ R : V, Φ R) → ℝ≥0∞) :
    ((copyMult G Φ e).comapDomain some (Option.some_injective _).injOn).prod
        (fun y k => g (some y) ^ k) = (copyMult G Φ e).prod fun y k => g y ^ k := by
  unfold Finsupp.prod
  rw [Finsupp.comapDomain_support]
  refine Finset.prod_preimage some _ _ (fun y => g y ^ copyMult G Φ e y) fun y hy hr => ?_
  cases y with
  | none => exact absurd (copyMult_none e) (Finsupp.mem_support_iff.mp hy)
  | some y => exact absurd ⟨y, rfl⟩ hr

variable (G Φ) in
/-- **The masked synchronised skeleton** of a kept set `κ` on the labelled copy: the copies
`⟨R, a⟩` as rules, at `⟨R, a⟩` the replicated productions `⟨p, c⟩` with `κ ⟨R, a⟩ ⟨p, c⟩` (the value
tuple read from the parent's copy), each referencing `⟨S, c(S, i)⟩` at every reference `(S, i)`.
It needs a kept production at every copy. -/
def keptCopy (κ : ∀ x : Σ R : V, Φ R, ReplicatedProduction G Φ x.1 → Prop)
    (hκ : ∀ x, ∃ e, κ x e) [∀ R, Countable (Φ R)] : CountableSkeleton (Σ R : V, Φ R) where
  Production x := {e : ReplicatedProduction G Φ x.1 // κ x e}
  countable _ := Subtype.countable
  nonempty x := (hκ x).elim fun e he => ⟨⟨e, he⟩⟩
  mult _ e := (copyMult G Φ e.1).comapDomain some (Option.some_injective _).injOn

variable {κ : ∀ x : Σ R : V, Φ R, ReplicatedProduction G Φ x.1 → Prop} {hκ : ∀ x, ∃ e, κ x e}
  [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

omit [∀ R, Nonempty (Φ R)] in
theorem keptCopy_mult_apply (x : Σ R : V, Φ R) (e : (keptCopy G Φ κ hκ).Production x)
    (y : Σ R : V, Φ R) : (keptCopy G Φ κ hκ).mult x e y = copyMult G Φ e.1 (some y) := rfl

/-! ### Kept derivations of the rooted copy -/

variable (κ) in
/-- A derivation of the rooted labelled copy is **kept** when it starts at a copy and every one of
its productions is kept. -/
def IsKept (s : V) : ∀ {x : Option (Σ R : V, Φ R)}, (rootedCopy G Φ s).Derivation x → Prop
  | none, _ => False
  | some x, .node e ch => κ x e ∧ ∀ y k, IsKept s (ch y k)

/-- **A derivation of the masked synchronised skeleton, read on the rooted labelled copy**: the same
productions at the same nodes. -/
def keptEmbed (s : V) :
    ∀ {x : Σ R : V, Φ R}, (keptCopy G Φ κ hκ).Derivation x → (rootedCopy G Φ s).Derivation (some x)
  | x, .node e ch => .node (G := rootedCopy G Φ s) (R := some x) e.1 fun y k =>
    match y, k with
    | none, k => (Fin.cast (copyMult_none e.1) k).elim0
    | some y, k => keptEmbed s (ch y k)

theorem isKept_node (s : V) {x : Σ R : V, Φ R} (e : (rootedCopy G Φ s).Production (some x))
    (ch : ∀ y, Fin ((rootedCopy G Φ s).mult (some x) e y) → (rootedCopy G Φ s).Derivation y) :
    IsKept κ s (.node e ch) ↔ κ x e ∧ ∀ y k, IsKept κ s (ch y k) := by
  rw [IsKept]

theorem isKept_keptEmbed (s : V) {x : Σ R : V, Φ R} (σ : (keptCopy G Φ κ hκ).Derivation x) :
    IsKept κ s (keptEmbed s σ) := by
  induction σ with
  | @node x e ch ih =>
    rw [keptEmbed, isKept_node]
    refine ⟨e.2, fun y k => ?_⟩
    cases y with
    | none => exact (Fin.cast (copyMult_none e.1) k).elim0
    | some y => exact ih y k

theorem keptEmbed_injective' (s : V) : ∀ {x : Σ R : V, Φ R}
    (σ₁ σ₂ : (keptCopy G Φ κ hκ).Derivation x), keptEmbed s σ₁ = keptEmbed s σ₂ → σ₁ = σ₂
  | _, .node e₁ ch₁, .node e₂ ch₂, h => by
    simp only [keptEmbed, Derivation.node.injEq] at h
    obtain ⟨he, hch⟩ := h
    obtain rfl : e₁ = e₂ := Subtype.ext he
    have hch := eq_of_heq hch
    congr 1
    funext y k
    exact keptEmbed_injective' s _ _ (congrFun (congrFun hch (some y)) k)

theorem keptEmbed_injective (s : V) {x : Σ R : V, Φ R} :
    Function.Injective (keptEmbed (κ := κ) (hκ := hκ) s (x := x)) :=
  fun σ₁ σ₂ => keptEmbed_injective' s σ₁ σ₂

theorem exists_keptEmbed_eq_aux (s : V) {o : Option (Σ R : V, Φ R)}
    (τ' : (rootedCopy G Φ s).Derivation o) (h : IsKept κ s τ') (x : Σ R : V, Φ R)
    (hx : o = some x) : ∃ σ : (keptCopy G Φ κ hκ).Derivation x, keptEmbed s σ = hx ▸ τ' := by
  induction τ' generalizing x with
  | @node o e ch ih =>
    subst hx
    rw [isKept_node] at h
    choose σ hσ using fun y k => ih (some y) k (h.2 (some y) k) y rfl
    refine ⟨.node ⟨e, h.1⟩ σ, ?_⟩
    unfold keptEmbed
    congr 1
    funext y k
    cases y with
    | none => exact (Fin.cast (copyMult_none e) k).elim0
    | some y => exact hσ y k

theorem exists_keptEmbed_eq (s : V) {x : Σ R : V, Φ R}
    (τ' : (rootedCopy G Φ s).Derivation (some x)) (h : IsKept κ s τ') :
    ∃ σ : (keptCopy G Φ κ hκ).Derivation x, keptEmbed s σ = τ' :=
  exists_keptEmbed_eq_aux s τ' h x rfl

theorem nodeCount_keptEmbed (s : V) {x : Σ R : V, Φ R} (σ : (keptCopy G Φ κ hκ).Derivation x) :
    (keptEmbed s σ).nodeCount = σ.nodeCount := by
  induction σ with
  | @node x e ch ih =>
    rw [keptEmbed, Derivation.nodeCount_node, Derivation.nodeCount_node]
    congr 1
    change ∑ y ∈ (copyMult G Φ e.1).support, _ = ∑ y ∈ ((copyMult G Φ e.1).comapDomain some
      (Option.some_injective _).injOn).support, _
    rw [Finsupp.comapDomain_support]
    calc _ = ∑ y ∈ (copyMult G Φ e.1).support.preimage some (Option.some_injective _).injOn,
          ∑ k : Fin (copyMult G Φ e.1 (some y)), (keptEmbed s (ch y k)).nodeCount := by
          refine (Finset.sum_preimage some _ _ _ fun y hy hr => ?_).symm
          cases y with
          | none => exact absurd (copyMult_none e.1) (Finsupp.mem_support_iff.mp hy)
          | some y => exact absurd ⟨y, rfl⟩ hr
      _ = _ := Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ih y k

/-! ### Runs -/

variable (κ) in
/-- **A run** of the kept set `κ` on a derivation `τ` of `G` from `R`, from the value `a`: a kept
replicated production at every node of `τ`, at the root one of the copy `⟨R, a⟩`, at each child one
of the copy its parent's value tuple names there — that is, a derivation of the rooted labelled copy
from `⟨R, a⟩` with every production kept that forgets to `τ`. -/
def Run (s : V) {R : V} (τ : G.Derivation R) (a : Φ R) : Type _ :=
  {τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩) // forget s τ' = τ ∧ IsKept κ s τ'}

/-- **Derivations of the masked synchronised skeleton are derivations of `G` with a run**:
from every copy `⟨R, a⟩`, forgetting the values is a bijection onto the pairs (derivation of `G`
from `R`, run on it from `a`). -/
def runEquiv (s : V) (R : V) (a : Φ R) :
    (keptCopy G Φ κ hκ).Derivation ⟨R, a⟩ ≃ Σ τ : G.Derivation R, Run κ s τ a :=
  (Equiv.ofBijective (fun σ => (⟨keptEmbed s σ, isKept_keptEmbed s σ⟩ :
      {τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩) // IsKept κ s τ'}))
    ⟨fun _ _ h => keptEmbed_injective s (congrArg Subtype.val h),
      fun τ' => (exists_keptEmbed_eq s τ'.1 τ'.2).elim fun σ hσ => ⟨σ, Subtype.ext hσ⟩⟩).trans
  { toFun := fun τ' => ⟨forget s τ'.1, τ'.1, rfl, τ'.2⟩
    invFun := fun r => ⟨r.2.1, r.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨τ, τ', rfl, h⟩; rfl }

/-- **The derivation of `G` paired with a run is the forgotten one.** For a derivation `σ` of the
masked synchronised skeleton from a copy `⟨R, a⟩`, the first component of `runEquiv` at `σ` is the
image under forgetting of `σ` read on the rooted labelled copy. -/
theorem runEquiv_fst (s : V) {R : V} {a : Φ R} (σ : (keptCopy G Φ κ hκ).Derivation ⟨R, a⟩) :
    (runEquiv s R a σ).1 = forget s (keptEmbed s σ) := rfl

/-- **Forgetting keeps the node count** of a derivation of the masked synchronised skeleton. -/
theorem nodeCount_forget_keptEmbed (s : V) {x : Σ R : V, Φ R}
    (σ : (keptCopy G Φ κ hκ).Derivation x) :
    (forget s (keptEmbed s σ)).nodeCount = σ.nodeCount := by
  have h := nodeCount_forget s (keptEmbed s σ)
  simp only [Option.isNone_some, Bool.false_eq_true, if_false, add_zero] at h
  rw [← h, nodeCount_keptEmbed]

/-! ### The kept table -/

variable (κ) in
open Classical in
/-- **The kept table** of a kept set `κ` on the rooted labelled copy: a table `w` on the kept
replicated productions, `0` on the others, and the start weight `π` at the root. -/
def keptTable (s : V) (π : Φ s → ℝ≥0∞)
    (w : ∀ x : Σ R : V, Φ R, ReplicatedProduction G Φ x.1 → ℝ≥0∞) :
    ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞
  | none, a => π (ULift.down a)
  | some x, e => if κ x e then w x e else 0

theorem keptTable_some (s : V) (π : Φ s → ℝ≥0∞)
    (w : ∀ x : Σ R : V, Φ R, ReplicatedProduction G Φ x.1 → ℝ≥0∞) (x : Σ R : V, Φ R)
    (e : ReplicatedProduction G Φ x.1) [Decidable (κ x e)] :
    keptTable κ s π w (some x) e = if κ x e then w x e else 0 := by
  rw [keptTable]
  congr

/-- The kept table is a weight table on the rooted labelled copy with start weight `π`. -/
theorem isWeightTableOn_keptTable (s : V) (π : Φ s → ℝ≥0∞)
    (w : ∀ x : Σ R : V, Φ R, ReplicatedProduction G Φ x.1 → ℝ≥0∞) :
    IsWeightTableOn Φ s π (keptTable κ s π w) := fun _ => rfl

/-- **The masked table of a transition is a kept table**: the bottom-up kept set `δ(p, c) = a`
at the copy `⟨R, a⟩`, with the rows of `P` on the kept productions. -/
theorem maskedTable_eq_keptTable (P : ∀ R, G.Production R → ℝ≥0∞)
    (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R) (s : V) (π : Φ s → ℝ≥0∞) :
    maskedTable G Φ P δ s π =
      keptTable (fun x e => δ x.1 e.1 e.2 = x.2) s π (fun x e => P x.1 e.1) := by
  funext x e
  cases x <;> rfl

/-- **The tree system of the kept table at a copy is the masked synchronised skeleton's.** -/
theorem generatingMap_keptTable_some (s : V) (π : Φ s → ℝ≥0∞)
    (w : ∀ x : Σ R : V, Φ R, ReplicatedProduction G Φ x.1 → ℝ≥0∞)
    (u : Option (Σ R : V, Φ R) → ℝ≥0∞) (x : Σ R : V, Φ R) :
    (rootedCopy G Φ s).generatingMap (keptTable κ s π w) u (some x) =
      (keptCopy G Φ κ hκ).generatingMap (fun x e => w x e.1) (u ∘ some) x := by
  classical
  rw [generatingMap_apply, generatingMap_apply]
  have h : ∀ e : {e // κ x e}, w x e.1 * ((keptCopy G Φ κ hκ).mult x e).prod
      (fun y k => (u ∘ some) y ^ k) = w x e.1 * (copyMult G Φ e.1).prod fun y k => u y ^ k :=
    fun e => congrArg _ (prod_comapDomain_copyMult e.1 u)
  change _ = ∑' e : {e // κ x e}, _
  rw [tsum_congr h]
  refine (tsum_congr fun e => ?_).trans (tsum_subtype {e | κ x e}
    (fun e => w x e * (copyMult G Φ e).prod fun y k => u y ^ k)).symm
  rw [keptTable_some, Set.indicator]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · exact zero_mul _

/-- **The tree totals of the kept table at the copies are the masked synchronised skeleton's**:
`Z(⟨R, a⟩)` under the kept table is the tree total of `w` on the kept productions; any table. -/
theorem extinctionVector_keptTable_some (s : V) (π : Φ s → ℝ≥0∞)
    (w : ∀ x : Σ R : V, Φ R, ReplicatedProduction G Φ x.1 → ℝ≥0∞) (x : Σ R : V, Φ R) :
    (rootedCopy G Φ s).extinctionVector (keptTable κ s π w) (some x) =
      (keptCopy G Φ κ hκ).extinctionVector (fun x e => w x e.1) x := by
  set Z := (rootedCopy G Φ s).extinctionVector (keptTable κ s π w)
  set K := (keptCopy G Φ κ hκ).extinctionVector (fun x e => w x e.1)
  have h1 : K ≤ Z ∘ some := extinctionVector_le_of_generatingMap_le fun y => by
    rw [← generatingMap_keptTable_some s π w Z y]
    exact (congrFun (generatingMap_extinctionVector _) (some y)).le
  let v : Option (Σ R : V, Φ R) → ℝ≥0∞ := fun o => o.elim (∑' a, π a * K ⟨s, a⟩) K
  have h2 : Z ≤ v := extinctionVector_le_of_generatingMap_le fun o => by
    cases o with
    | none =>
      rw [generatingMap_apply, ← (Equiv.ulift (α := Φ s)).symm.tsum_eq]
      refine (tsum_congr fun a => ?_).le
      rw [rootedCopy_mult_none, Finsupp.prod_single_index (by rw [pow_zero]), pow_one]
      rfl
    | some y =>
      rw [generatingMap_keptTable_some]
      exact (congrFun (generatingMap_extinctionVector _) y).le
  exact le_antisymm (h2 (some x)) (h1 x)

/-- **The named-law rows of the kept table are the masked synchronised skeleton's**: at a kept
replicated production, `ω(⟨p, c⟩)·Π Z(children)/Z(⟨R, a⟩)` is the named-law row of `w` on the
masked synchronised skeleton; any table. -/
theorem extinctionDualRows_keptTable_some (s : V) (π : Φ s → ℝ≥0∞)
    (w : ∀ x : Σ R : V, Φ R, ReplicatedProduction G Φ x.1 → ℝ≥0∞) (x : Σ R : V, Φ R)
    (e : (keptCopy G Φ κ hκ).Production x) :
    (rootedCopy G Φ s).extinctionDualRows (keptTable κ s π w) (some x) e.1 =
      (keptCopy G Φ κ hκ).extinctionDualRows (fun x e => w x e.1) x e := by
  classical
  have hZ : (rootedCopy G Φ s).extinctionVector (keptTable κ s π w) ∘ some =
      (keptCopy G Φ κ hκ).extinctionVector (fun x e => w x e.1) :=
    funext (extinctionVector_keptTable_some s π w)
  rw [extinctionDualRows_apply, extinctionDualRows_apply, ← hZ]
  change keptTable κ s π w (some x) e.1 * (copyMult G Φ e.1).prod _ / _ = _
  rw [keptTable_some, if_pos e.2, ← prod_comapDomain_copyMult]
  rfl

/-- Off the kept set the named-law rows of the kept table vanish. -/
theorem extinctionDualRows_keptTable_of_not (s : V) (π : Φ s → ℝ≥0∞)
    (w : ∀ x : Σ R : V, Φ R, ReplicatedProduction G Φ x.1 → ℝ≥0∞) (x : Σ R : V, Φ R)
    (e : ReplicatedProduction G Φ x.1) (he : ¬ κ x e) :
    (rootedCopy G Φ s).extinctionDualRows (keptTable κ s π w) (some x) e = 0 := by
  classical
  rw [extinctionDualRows_apply]
  rw [keptTable_some, if_neg he, zero_mul, ENNReal.zero_div]

/-! ### Run masses and unique runs -/

variable (κ) in
/-- A kept set is **deterministic** when every production keeps at most one value tuple at every
copy (the children's values are read from the parent's). -/
def IsDeterministic : Prop :=
  ∀ x (p : G.Production x.1) (c c' : ValueTuple G Φ p), κ x ⟨p, c⟩ → κ x ⟨p, c'⟩ → c = c'

/-- **Run masses at most one**: at a deterministic kept set the fibre mass of every derivation
under the kept table of the unit table — the number of its runs — is at most one. -/
theorem fiberMass_keptTable_one_le_one (hdet : IsDeterministic κ) (s : V) (π : Φ s → ℝ≥0∞)
    {R : V} (τ : G.Derivation R) (a : Φ R) : fiberMass s (keptTable κ s π 1) τ a ≤ 1 := by
  classical
  induction τ with
  | @node R p ch ih =>
    rw [fiberMass_node]
    have hterm : ∀ c : ValueTuple G Φ p, keptTable κ s π 1 (some ⟨R, a⟩) ⟨p, c⟩ *
        ∏ z, fiberMass s (keptTable κ s π 1) (G.childrenEquiv p ch z) (c z) ≤
          if κ ⟨R, a⟩ ⟨p, c⟩ then 1 else 0 := fun c => by
      rw [keptTable_some]
      split_ifs
      · rw [Pi.one_apply, Pi.one_apply, one_mul]
        exact Finset.prod_le_one' fun z _ => ih z.1.1 z.2 (c z)
      · rw [zero_mul]
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    by_cases hc : ∃ c, κ ⟨R, a⟩ ⟨p, c⟩
    · obtain ⟨c₀, hc₀⟩ := hc
      rw [tsum_eq_single c₀ fun c hne => if_neg fun h => hne (hdet ⟨R, a⟩ p c c₀ h hc₀), if_pos hc₀]
    · simp only [not_exists] at hc
      simp [hc]

theorem derivMass_keptTable_one_of_isKept (s : V) (π : Φ s → ℝ≥0∞) :
    ∀ {o : Option (Σ R : V, Φ R)} (τ' : (rootedCopy G Φ s).Derivation o), IsKept κ s τ' →
      (rootedCopy G Φ s).derivMass (keptTable κ s π 1) τ' = 1
  | none, _, h => by rw [IsKept] at h; exact h.elim
  | some x, .node e ch, h => by
    classical
    rw [isKept_node] at h
    rw [derivMass_node]
    rw [keptTable_some, if_pos h.1, Pi.one_apply, Pi.one_apply, one_mul]
    exact Finset.prod_eq_one fun y _ => Finset.prod_eq_one fun k _ =>
      derivMass_keptTable_one_of_isKept s π (ch y k) (h.2 y k)

/-- **Runs are unique at a deterministic kept set**: a derivation of `G` has at most one run from
each value. -/
theorem run_subsingleton (hdet : IsDeterministic κ) (s : V) {R : V} (τ : G.Derivation R)
    (a : Φ R) : Subsingleton (Run κ s τ a) := by
  classical
  refine ⟨fun r₁ r₂ => Subtype.ext ?_⟩
  by_contra hne
  have hsum := tsum_fiber_eq_fiberMass s (keptTable κ s 0 1) τ a
  have hle := fiberMass_keptTable_one_le_one hdet s 0 τ a
  have h2 : (2 : ℝ≥0∞) ≤ ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩),
      (if forget s τ' = τ then (rootedCopy G Φ s).derivMass (keptTable κ s 0 1) τ' else 0) := by
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum {r₁.1, r₂.1})
    rw [Finset.sum_pair hne, if_pos r₁.2.1, if_pos r₂.2.1,
      derivMass_keptTable_one_of_isKept s 0 _ r₁.2.2,
      derivMass_keptTable_one_of_isKept s 0 _ r₂.2.2, one_add_one_eq_two]
  rw [hsum] at h2
  exact absurd (h2.trans hle) (by norm_num)

theorem isKept_of_derivMass_keptTable_ne_zero (s : V) (π : Φ s → ℝ≥0∞)
    {o : Option (Σ R : V, Φ R)} (τ' : (rootedCopy G Φ s).Derivation o)
    (h : (rootedCopy G Φ s).derivMass (keptTable κ s π 1) τ' ≠ 0) (x : Σ R : V, Φ R)
    (hx : o = some x) : IsKept κ s τ' := by
  classical
  induction τ' generalizing x with
  | @node o e ch ih =>
    subst hx
    rw [derivMass_node] at h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
    change keptTable κ s π 1 (some x) e ≠ 0 at h1
    rw [keptTable_some] at h1
    refine (isKept_node s e ch).mpr ⟨by_contra fun hk => h1 (if_neg hk), fun y k => ?_⟩
    cases y with
    | none => exact (Fin.cast (copyMult_none e) k).elim0
    | some y =>
      refine ih (some y) k ?_ y rfl
      have hy : some y ∈ ((rootedCopy G Φ s).mult (some x) e).support :=
        Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt k.2))
      exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp h2 _ hy) k (Finset.mem_univ _)

/-- **A derivation of nonzero run mass has a run.** -/
theorem nonempty_run_of_fiberMass_ne_zero (s : V) (π : Φ s → ℝ≥0∞) {R : V}
    (τ : G.Derivation R) (a : Φ R) (h : fiberMass s (keptTable κ s π 1) τ a ≠ 0) :
    Nonempty (Run κ s τ a) := by
  classical
  rw [← tsum_fiber_eq_fiberMass, Ne, ENNReal.tsum_eq_zero, not_forall] at h
  obtain ⟨τ', hτ'⟩ := h
  by_cases hf : forget s τ' = τ
  · rw [if_pos hf] at hτ'
    exact ⟨⟨τ', hf, isKept_of_derivMass_keptTable_ne_zero s π τ' hτ' ⟨R, a⟩ rfl⟩⟩
  · exact absurd (if_neg hf) hτ'

/-- Forgetting a derivation of the masked synchronised skeleton at a node: the base production,
and at every reference `z` the image of the child at the copy `⟨S, c z⟩` named at `z`. -/
theorem forget_keptEmbed_node (s : V) {x : Σ R : V, Φ R} (e : (keptCopy G Φ κ hκ).Production x)
    (ch : ∀ y, Fin ((keptCopy G Φ κ hκ).mult x e y) → (keptCopy G Φ κ hκ).Derivation y) :
    forget s (keptEmbed s (.node e ch)) = .node e.1.1 ((G.childrenEquiv e.1.1).symm fun z =>
      forget s (keptEmbed s (ch ⟨z.1.1, e.1.2 z⟩
        (fiberEquiv e.1 (some ⟨z.1.1, e.1.2 z⟩) ⟨z, rfl⟩)))) := by
  conv_lhs => unfold keptEmbed forget

omit [∀ R, Nonempty (Φ R)] in
/-- A statement about every child of a kept production follows from the statement at the child
matched with every reference of the base production. -/
theorem forall_keptChild {x : Σ R : V, Φ R} (e : (keptCopy G Φ κ hκ).Production x)
    {P : ∀ y, Fin ((keptCopy G Φ κ hκ).mult x e y) → Prop}
    (h : ∀ z, P ⟨z.1.1, e.1.2 z⟩ (fiberEquiv e.1 (some ⟨z.1.1, e.1.2 z⟩) ⟨z, rfl⟩)) :
    ∀ y k, P y k := by
  intro y k
  rw [← (fiberEquiv e.1 (some y)).apply_symm_apply k]
  generalize (fiberEquiv e.1 (some y)).symm k = w
  obtain ⟨z, hz⟩ := w
  obtain rfl : (⟨z.1.1, e.1.2 z⟩ : Σ R : V, Φ R) = y := Option.some.inj hz
  exact h z

/-- **Forgetting is injective at a deterministic kept set**: two derivations of the masked
synchronised skeleton from one copy with the same forgotten derivation are equal. -/
theorem forget_keptEmbed_injective (hdet : IsDeterministic κ) (s : V) {x : Σ R : V, Φ R} :
    Function.Injective fun σ : (keptCopy G Φ κ hκ).Derivation x => forget s (keptEmbed s σ) := by
  intro σ₁ σ₂ h
  have := (run_subsingleton hdet s (forget s (keptEmbed s σ₂)) x.2).elim
    (⟨keptEmbed s σ₁, h, isKept_keptEmbed s σ₁⟩ : Run κ s _ _)
    ⟨keptEmbed s σ₂, rfl, isKept_keptEmbed s σ₂⟩
  exact keptEmbed_injective s (congrArg Subtype.val this)

/-- **The run-mass size bound at a deterministic kept set**: under the product of a table `w` on `G`
and the kept table of the unit table, the size-weighted total from every copy `⟨R, a⟩` is at most
the size-weighted total of `w` from `R`; any table `w`, no positivity. -/
theorem tsum_derivMass_mul_nodeCount_productTable_keptTable_le (hdet : IsDeterministic κ)
    (s : V) (π : Φ s → ℝ≥0∞) (w : ∀ R, G.Production R → ℝ≥0∞) (R : V) (a : Φ R) :
    ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩),
        (rootedCopy G Φ s).derivMass (productTable Φ s w (keptTable κ s π 1)) τ' *
          (τ'.nodeCount : ℝ≥0∞) ≤
      ∑' τ : G.Derivation R, G.derivMass w τ * (τ.nodeCount : ℝ≥0∞) :=
  tsum_derivMass_mul_nodeCount_productTable_le s w _
    (fun _ τ a => fiberMass_keptTable_one_le_one hdet s π τ a) R a

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
