/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.GrammarOps

/-!
# Depth-limited skeletons: grow, full and ramped, as restrictions along a kept family

Bounded-depth generation is carried here as a STRUCTURE CHANGE on the skeleton, never as an edit
of a probability row. For a bound `K` the rules of `G` are replicated once per depth value
`d ∈ {0, …, K-1}` (the replicating duplication by the constant value family `Fin K`); every copy
carries every replicated production of its base rule. Two kept families on this depth replication
select: the *depth kept set* keeps at a copy `(R, d)` the replicated productions sending every child
occurrence to depth `d + 1`, so at the deepest level `d = K - 1` it keeps exactly the TERMINAL
productions (those referencing no rule); the *full kept set* also drops every terminal production
above the deepest level. The *grow* skeleton is the restriction of the depth replication along the
depth kept set at the start rule at depth `0`, the *full* skeleton the restriction along the full
kept set; the *ramped* family over `K₁ ≤ K ≤ K₂` is the union of these skeletons under a fresh start
rule.

Charges and shares are no part of this file beyond the depth charge (every copy charged as the
production it replicates) and its readings on the grow and full skeletons: the skeleton is handed to
the pricing, which re-charges it by the family in force and re-solves at the shares supplied by the
caller.

## Main definitions

* `Skeleton.depthReplicate` — `G` replicated once per depth value.
* `Skeleton.depthMask`, `Skeleton.fullMask` — the depth kept set and the full kept set on it.
* `Skeleton.depthStart` — the start rule at depth `0`.
* `Skeleton.IsGrowRefused`, `Skeleton.GrowRule`, `Skeleton.growGrammar`, `Skeleton.growStart`,
  `Skeleton.growReachSet` — the grow refusal (the start at depth `0` does not derive within the
  depth kept set) and, at an unrefused bound, the restriction along the depth kept set, its rules,
  its start and its rules as a set.
* `Skeleton.IsFullRefused`, `Skeleton.FullRule`, `Skeleton.fullGrammar`, `Skeleton.fullStart`,
  `Skeleton.fullReachSet` — the same along the full kept set.
* `Skeleton.depthForget`, `Skeleton.depthForgetProduction` — the forgetful maps: a rule `(R, d)` to
  `R`, and a replicated production `⟨p, c⟩` to `p`.
* `Skeleton.depthProductionEquiv` — above the deepest level, the kept productions of `(R, d)` are
  exactly the productions of `R`.
* `Skeleton.depthCopy` — the copy of a production at depth `k` sending every child occurrence to
  depth `k + 1`.
* `Skeleton.depthCharge`, `Skeleton.growCharge`, `Skeleton.fullCharge` — the depth charge on the
  depth replication and its readings on the grow and full skeletons.
* `Skeleton.rampBound`, `Skeleton.rampedGrow`, `Skeleton.rampedFull` — the bounds `K₁, …, K₂` of a
  ramp and, over a nonempty range `K₁ ≤ K₂`, the union of the grow skeletons over them formed from
  one unrefused first bound, and the union of the full skeletons formed when every bound of the
  range is unrefused.

## Main results

* `mem_depthMask` — the kept condition: every child occurrence of the production carries `d + 1`.
* `mem_depthMask_of_last` — at the deepest level the kept productions are exactly the terminal
  ones; `mem_depthMask_iff_const` — above it, the kept productions of `(R, d)` are the
  productions of `R` with every child occurrence at depth `d + 1`, one per production
  (`eq_of_mem_depthMask`).
* `depthReplicate_mult_succ`, `depthReplicate_mult_of_ne`, `depthReplicate_mult_ne_zero` — a
  production of `(R, d)` in the depth kept set references `(S, d + 1)` exactly as its base
  production references `S`, and references no other copy.
* `mem_fullMask`, `fullMask_subset`, `mem_fullMask_of_lt` — the full kept set refines the depth
  kept set, keeps at the deepest level every production the depth kept set keeps there, and drops
  the terminal productions above it.
* `not_isGrowRefused_iff`, `not_isFullRefused_iff` — an unrefused limit is one whose start derives
  within its kept set; `growGrammar_prod_nonempty`, `fullGrammar_prod_nonempty` — every rule of the
  grow and full skeletons keeps a production; `not_isGrowRefused_of_not_isFullRefused`.
* `not_isGrowRefused_of_le` — grow refusal is monotone in the bound (by
  `isMaskProductive_depthMask_of_le`); `not_isGrowRefused_rampBound` — so a grow ramp unrefused at
  its first bound is unrefused at every bound, each of which lies in the range
  (`rampBound_mem_Icc`).

## Modeling decisions

* **A positive bound as `NeZero K`.** The bound is `K : ℕ` with the depth values `Fin K`; that
  the bound is at least one is carried by `[NeZero K]`: it gives every rule a depth value, as the
  replicating duplication asks of its value family, and it makes the start rule at depth `0`
  available. Every object here built on the depth replication takes it.
* **One condition, two clauses.** The kept condition is the single requirement that every child
  occurrence carry the depth `d + 1`. Because a depth value is an element of `Fin K`, this is
  unsatisfiable at `d = K - 1` unless the production has no child occurrence, so the deepest
  level keeps exactly the terminal productions with no separate clause
  (`mem_depthMask_of_last`).
* **The kept family selects; the skeleton is the replication.** `growGrammar` and `fullGrammar`
  are `restrictToKept` of the depth replication along the depth (resp. full) kept set at the start
  rule at depth `0`: the rules reached from it along kept productions all of whose referenced rules
  derive within the kept set, with those productions. Every rule of the result keeps a production.
* **Refusal is the kept refusal, and the skeletons carry its absence.** A depth limit is refused
  exactly when the start rule at depth `0` does not derive within the kept set; the grow and full
  skeletons, their rules and starts take the proof `¬ IsGrowRefused` (resp. `¬ IsFullRefused`). A
  grow ramp takes it at its first bound and obtains it at every larger bound by monotonicity; a
  full ramp takes it at every bound of its range.
* **The full skeleton is a second kept set, not a second pass.** `fullMask` filters the depth kept
  set, so a production kept for the full skeleton is kept for the grow skeleton with the same
  multiplicities; the two restrictions are then independent.
* **The ramp is the union.** `rampedGrow` is the union of the grow skeletons at the bounds
  `K₁, …, K₂` under a fresh start rule, indexed by `Fin (K₂ + 1 - K₁)`; a ramp takes `K₁ ≤ K₂`, so
  the index is nonempty and the fresh start has a production. The start charges and start shares
  of that union are supplied at the pricing, not here.

## Junk values

* No object is formed at `K = 0`: the depth replication, its kept sets, `depthStart`,
  `growGrammar` and `fullGrammar` all take `[NeZero K]`.
* `rampBound` is defined at every pair of bounds; at `K₂ + 1 < K₁` its index type is empty. No
  ramped family is formed there: both take `K₁ ≤ K₂`.

## Scope

Objects, definitional identities, non-emptiness and the monotonicity of grow refusal in the bound.
Nothing here proves that a depth-limited skeleton is admissible or safe, that it is refused exactly
when the base start has no derivation meeting the bound, that forgetting the depth is a bijection
from the derivations of the restricted skeleton onto the base derivations meeting the bound, or
anything about solved charges, probabilities or their behaviour as the bound grows. Full refusal is
not shown monotone here. No share vector is constructed.

## Tags

grammar, depth limit, bounded depth, replicating duplication, kept family, restriction, union
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section DepthLimit

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The depth replication and the depth kept set -/

/-- **The depth replication** of `G` at the bound `K`: the replicating duplication by the constant
value family `Fin K`, so the rules are the pairs `⟨R, d⟩` with `d` a depth value, and every copy
of `R` carries the productions `⟨p, c⟩` of a production `p` of `R` and an assignment `c` of a
depth value to every child occurrence of `p`. -/
abbrev depthReplicate (K : ℕ) [NeZero K] : Skeleton (Σ _ : V, Fin K) :=
  ReplicatingDuplication.replicateGraph G fun _ => Fin K

/-- **The depth kept set**: at the copy `⟨R, d⟩`, the replicated productions `⟨p, c⟩` whose child
occurrences ALL carry the depth `d + 1`. Since a depth value lies in `Fin K`, this asks
`d + 1 < K` as soon as `p` has a child occurrence: at the deepest level `d + 1 = K` only the
productions with no child occurrence — the terminal ones — are kept. -/
def depthMask (K : ℕ) [NeZero K] (x : Σ _ : V, Fin K) :
    Finset ((G.depthReplicate K).Production x) :=
  Finset.univ.filter fun e =>
    ∀ y : Σ S : V, Fin (G.mult x.1 e.1 S), ((e.2 y : Fin K) : ℕ) = (x.2 : ℕ) + 1

/-- Membership in the depth kept set. -/
@[simp]
theorem mem_depthMask {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K}
    (e : (G.depthReplicate K).Production x) :
    e ∈ G.depthMask K x ↔
      ∀ y : Σ S : V, Fin (G.mult x.1 e.1 S), ((e.2 y : Fin K) : ℕ) = (x.2 : ℕ) + 1 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- **At the deepest level** exactly the terminal productions are kept: a production kept at the
depth `d` with `d + 1 = K`, `K` the bound, references no rule. -/
theorem mem_depthMask_of_last {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K} (hx : (x.2 : ℕ) + 1 = K)
    (e : (G.depthReplicate K).Production x) :
    e ∈ G.depthMask K x ↔ ∀ S : V, G.mult x.1 e.1 S = 0 := by
  rw [G.mem_depthMask]
  constructor
  · intro h S
    by_contra hS
    have hpos : 0 < G.mult x.1 e.1 S := Nat.pos_of_ne_zero hS
    have hlt := (e.2 ⟨S, ⟨0, hpos⟩⟩).isLt
    have heq := h ⟨S, ⟨0, hpos⟩⟩
    omega
  · intro h y
    have hlt := y.2.isLt
    have hz := h y.1
    omega

/-- **Above the deepest level** the kept productions of `⟨R, d⟩` are the productions of `R`, each
with every child occurrence sent to the depth `d + 1`: the assignment is forced to be constant. -/
theorem mem_depthMask_iff_const {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K} (hx : (x.2 : ℕ) + 1 < K)
    (e : (G.depthReplicate K).Production x) :
    e ∈ G.depthMask K x ↔ e.2 = fun _ => (⟨(x.2 : ℕ) + 1, hx⟩ : Fin K) := by
  rw [G.mem_depthMask]
  constructor
  · intro h
    funext y
    exact Fin.ext (h y)
  · intro h y
    rw [h]

variable {G} in
/-- **A kept production is determined by the base production it replicates**: the depth kept set
forces every child occurrence to the next level. -/
theorem eq_of_mem_depthMask {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K}
    {e₁ e₂ : (G.depthReplicate K).Production x} (h₁ : e₁ ∈ G.depthMask K x)
    (h₂ : e₂ ∈ G.depthMask K x) (h : e₁.1 = e₂.1) : e₁ = e₂ := by
  obtain ⟨p₁, c₁⟩ := e₁
  obtain ⟨p₂, c₂⟩ := e₂
  simp only at h
  subst h
  have e₁ := (G.mem_depthMask _).1 h₁
  have e₂ := (G.mem_depthMask _).1 h₂
  have hc : c₁ = c₂ := funext fun y => Fin.ext ((e₁ y).trans (e₂ y).symm)
  subst hc
  rfl

/-! ### Forgetting the depth -/

/-- **Forgetting the depth on rules**: the copy `⟨R, d⟩` comes from the rule `R`. -/
def depthForget {K : ℕ} (x : Σ _ : V, Fin K) : V := x.1

/-- **Forgetting the depth on productions**: a replicated production `⟨p, c⟩` at `⟨R, d⟩` comes
from the production `p` of `R`. -/
def depthForgetProduction {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K}
    (e : (G.depthReplicate K).Production x) :
    G.Production x.1 :=
  e.1

/-- **The kept productions of `⟨R, d⟩` above the deepest level are the productions of `R`**:
forgetting the depth is a bijection, its inverse sending `p` to `p` with every child occurrence at
the depth `d + 1`. -/
def depthProductionEquiv {K : ℕ} [NeZero K] (x : Σ _ : V, Fin K) (hx : (x.2 : ℕ) + 1 < K) :
    {e : (G.depthReplicate K).Production x // e ∈ G.depthMask K x} ≃ G.Production x.1 where
  toFun e := e.1.1
  invFun p := ⟨⟨p, fun _ => (⟨(x.2 : ℕ) + 1, hx⟩ : Fin K)⟩, (G.mem_depthMask_iff_const hx _).2 rfl⟩
  left_inv e := Subtype.ext (eq_of_mem_depthMask ((G.mem_depthMask_iff_const hx _).2 rfl) e.2 rfl)
  right_inv _ := rfl

/-- The identification above the deepest level IS forgetting the depth. -/
@[simp]
theorem depthProductionEquiv_apply {K : ℕ} [NeZero K] (x : Σ _ : V, Fin K) (hx : (x.2 : ℕ) + 1 < K)
    (e : {e : (G.depthReplicate K).Production x // e ∈ G.depthMask K x}) :
    G.depthProductionEquiv x hx e = G.depthForgetProduction e.1 := rfl

/-! ### Multiplicities of a kept production -/

variable {G} in
/-- **The multiplicities of a kept production**: a production of `⟨R, d⟩` in the depth kept set
references the copy `⟨S, d + 1⟩` exactly as often as the production it replicates references
`S`. -/
theorem depthReplicate_mult_succ {K : ℕ} [NeZero K] {R : V} {d : Fin K} (hd : (d : ℕ) + 1 < K)
    {e : (G.depthReplicate K).Production ⟨R, d⟩} (he : e ∈ G.depthMask K ⟨R, d⟩) (S : V) :
    (G.depthReplicate K).mult ⟨R, d⟩ e ⟨S, ⟨(d : ℕ) + 1, hd⟩⟩ = G.mult R e.1 S := by
  obtain ⟨p, c⟩ := e
  have hcc : c = fun _ => (⟨(d : ℕ) + 1, hd⟩ : Fin K) := (G.mem_depthMask_iff_const hd _).1 he
  subst hcc
  change (Finset.univ.filter fun _ : Fin (G.mult R p S) =>
      (⟨(d : ℕ) + 1, hd⟩ : Fin K) = ⟨(d : ℕ) + 1, hd⟩).card = G.mult R p S
  simp

variable {G} in
/-- **No other copy is referenced**: a production of `⟨R, d⟩` in the depth kept set references
`⟨S, k⟩` not at all unless `k` is the depth `d + 1`. -/
theorem depthReplicate_mult_of_ne {K : ℕ} [NeZero K] {R : V} {d : Fin K}
    {e : (G.depthReplicate K).Production ⟨R, d⟩} (he : e ∈ G.depthMask K ⟨R, d⟩)
    (S : V) (k : Fin K) (hk : (k : ℕ) ≠ (d : ℕ) + 1) :
    (G.depthReplicate K).mult ⟨R, d⟩ e ⟨S, k⟩ = 0 := by
  obtain ⟨p, c⟩ := e
  have h := (G.mem_depthMask _).1 he
  change (Finset.univ.filter fun i : Fin (G.mult R p S) => c ⟨S, i⟩ = k).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hik
  exact hk (by rw [← hik]; exact h ⟨S, i⟩)

variable {G} in
/-- **A reference of a kept production** goes one level down, to a copy of a rule its base
production references. -/
theorem depthReplicate_mult_ne_zero {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K}
    {e : (G.depthReplicate K).Production x} (he : e ∈ G.depthMask K x) {y : Σ _ : V, Fin K}
    (h : (G.depthReplicate K).mult x e y ≠ 0) :
    (y.2 : ℕ) = (x.2 : ℕ) + 1 ∧ G.mult x.1 e.1 y.1 ≠ 0 := by
  obtain ⟨R, d⟩ := x
  obtain ⟨S, k⟩ := y
  refine ⟨?_, ?_⟩
  · by_contra hk
    exact h (depthReplicate_mult_of_ne he S k hk)
  · intro h0
    obtain ⟨p, c⟩ := e
    have hsum := ReplicatingDuplication.sum_replicateGraph_mult G (fun _ => Fin K) R d p c S
    have hle : (G.depthReplicate K).mult ⟨R, d⟩ ⟨p, c⟩ ⟨S, k⟩ ≤
        ∑ j : Fin K, (G.depthReplicate K).mult ⟨R, d⟩ ⟨p, c⟩ ⟨S, j⟩ :=
      Finset.single_le_sum (f := fun j : Fin K => (G.depthReplicate K).mult ⟨R, d⟩ ⟨p, c⟩ ⟨S, j⟩)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [hsum] at hle
    exact h (Nat.le_zero.1 (hle.trans_eq h0))

/-! ### The depth copy of a production -/

/-- **The copy of a production at depth `k`** sending every child occurrence to depth `k + 1`,
available when that depth exists for every child occurrence. -/
def depthCopy {K : ℕ} [NeZero K] {R : V} (p : G.Production R) (k : Fin K)
    (hk : ∀ _ : (Σ S : V, Fin (G.mult R p S)), (k : ℕ) + 1 < K) :
    (G.depthReplicate K).Production ⟨R, k⟩ :=
  ⟨p, fun y => ⟨(k : ℕ) + 1, hk y⟩⟩

/-- The copy of a production at depth `k` is kept by the depth kept set. -/
theorem depthCopy_mem_depthMask {K : ℕ} [NeZero K] {R : V} (p : G.Production R) (k : Fin K)
    (hk : ∀ _ : (Σ S : V, Fin (G.mult R p S)), (k : ℕ) + 1 < K) :
    G.depthCopy p k hk ∈ G.depthMask K ⟨R, k⟩ :=
  (G.mem_depthMask _).2 fun _ => rfl

/-! ### The full kept set -/

/-- **The full kept set**: the depth kept set with every TERMINAL production (one referencing no
rule) deleted at every depth `d` with `d + 1 < K`, so a production with no child occurrence
survives only at the deepest level. -/
def fullMask (K : ℕ) [NeZero K] (x : Σ _ : V, Fin K) : Finset ((G.depthReplicate K).Production x) :=
  (G.depthMask K x).filter fun e => (x.2 : ℕ) + 1 = K ∨ ∃ S : V, G.mult x.1 e.1 S ≠ 0

/-- Membership in the full kept set. -/
@[simp]
theorem mem_fullMask {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K}
    (e : (G.depthReplicate K).Production x) :
    e ∈ G.fullMask K x ↔
      e ∈ G.depthMask K x ∧ ((x.2 : ℕ) + 1 = K ∨ ∃ S : V, G.mult x.1 e.1 S ≠ 0) :=
  Finset.mem_filter

/-- The full kept set refines the depth kept set. -/
theorem fullMask_subset (K : ℕ) [NeZero K] (x : Σ _ : V, Fin K) :
    G.fullMask K x ⊆ G.depthMask K x :=
  Finset.filter_subset _ _

/-- Above the deepest level the full kept set is the depth kept set without the terminal
productions. -/
theorem mem_fullMask_of_lt {K : ℕ} [NeZero K] {x : Σ _ : V, Fin K} (hx : (x.2 : ℕ) + 1 < K)
    (e : (G.depthReplicate K).Production x) :
    e ∈ G.fullMask K x ↔ e ∈ G.depthMask K x ∧ ∃ S : V, G.mult x.1 e.1 S ≠ 0 := by
  rw [G.mem_fullMask]
  exact and_congr_right fun _ => or_iff_right (by omega)

/-! ### The grow skeleton -/

variable (s : V) (K : ℕ) [NeZero K]

/-- **The start rule of the depth replication**: the start rule of `G` at depth `0`. It does not
read the skeleton, only the start rule and the bound. -/
def depthStart : Σ _ : V, Fin K := ⟨s, 0⟩

/-- **The grow skeleton is refused** at the bound `K` when the start rule at depth `0` does not
derive within the depth kept set of the depth replication. -/
def IsGrowRefused : Prop :=
  ¬ (G.depthReplicate K).IsMaskProductive (G.depthMask K) (depthStart s K)

/-- **The two ways of saying the grow skeleton is formed.** -/
theorem not_isGrowRefused_iff :
    ¬ G.IsGrowRefused s K ↔
      (G.depthReplicate K).IsMaskProductive (G.depthMask K) (depthStart s K) :=
  not_not

variable {G s K} in
/-- At an unrefused bound the start rule at depth `0` derives within the depth kept set. -/
theorem isMaskProductive_of_not_isGrowRefused (hs : ¬ G.IsGrowRefused s K) :
    (G.depthReplicate K).IsMaskProductive (G.depthMask K) (depthStart s K) :=
  (G.not_isGrowRefused_iff s K).1 hs

/-- **The rules of the grow skeleton**, at an unrefused bound: the copies reached from the start
rule at depth `0` along productions of the depth kept set all of whose referenced copies derive
within it. -/
abbrev GrowRule (hs : ¬ G.IsGrowRefused s K) : Type :=
  {x : Σ _ : V, Fin K // x ∈ (G.depthReplicate K).keptReachSet (G.depthMask K) (depthStart s K)
    (isMaskProductive_of_not_isGrowRefused hs)}

/-- **The grow skeleton** at an unrefused bound `K`: the restriction of the depth replication along
the depth kept set at the start rule at depth `0`. -/
noncomputable abbrev growGrammar (hs : ¬ G.IsGrowRefused s K) : Skeleton (G.GrowRule s K hs) :=
  (G.depthReplicate K).restrictToKept (G.depthMask K) (depthStart s K)
    (isMaskProductive_of_not_isGrowRefused hs)

/-- The start rule of the grow skeleton, at an unrefused bound. -/
abbrev growStart (hs : ¬ G.IsGrowRefused s K) : G.GrowRule s K hs :=
  (G.depthReplicate K).keptStart (G.depthMask K) (depthStart s K)
    (isMaskProductive_of_not_isGrowRefused hs)

/-- **The rules of the grow skeleton as a set** of copies, at an unrefused bound. -/
noncomputable abbrev growReachSet (hs : ¬ G.IsGrowRefused s K) : Finset (Σ _ : V, Fin K) :=
  (G.depthReplicate K).keptReachSet (G.depthMask K) (depthStart s K)
    (isMaskProductive_of_not_isGrowRefused hs)

/-- **Every rule of the grow skeleton keeps a production**, at an unrefused bound. -/
theorem growGrammar_prod_nonempty (hs : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hs) :
    Nonempty ((G.growGrammar s K hs).Production x) :=
  (G.depthReplicate K).restrictToKept_prod_nonempty _ _ _ x

/-! ### The full skeleton -/

/-- **The full skeleton is refused** at the bound `K` when the start rule at depth `0` does not
derive within the full kept set of the depth replication. -/
def IsFullRefused : Prop :=
  ¬ (G.depthReplicate K).IsMaskProductive (G.fullMask K) (depthStart s K)

/-- **The two ways of saying the full skeleton is formed.** -/
theorem not_isFullRefused_iff :
    ¬ G.IsFullRefused s K ↔
      (G.depthReplicate K).IsMaskProductive (G.fullMask K) (depthStart s K) :=
  not_not

variable {G s K} in
/-- At an unrefused bound the start rule at depth `0` derives within the full kept set. -/
theorem isMaskProductive_of_not_isFullRefused (hs : ¬ G.IsFullRefused s K) :
    (G.depthReplicate K).IsMaskProductive (G.fullMask K) (depthStart s K) :=
  (G.not_isFullRefused_iff s K).1 hs

/-- **The rules of the full skeleton**, at an unrefused bound: the copies reached from the start
rule at depth `0` along productions of the full kept set all of whose referenced copies derive
within it. -/
abbrev FullRule (hs : ¬ G.IsFullRefused s K) : Type :=
  {x : Σ _ : V, Fin K // x ∈ (G.depthReplicate K).keptReachSet (G.fullMask K) (depthStart s K)
    (isMaskProductive_of_not_isFullRefused hs)}

/-- **The full skeleton** at an unrefused bound `K`: the restriction of the depth replication along
the full kept set at the start rule at depth `0`. -/
noncomputable abbrev fullGrammar (hs : ¬ G.IsFullRefused s K) : Skeleton (G.FullRule s K hs) :=
  (G.depthReplicate K).restrictToKept (G.fullMask K) (depthStart s K)
    (isMaskProductive_of_not_isFullRefused hs)

/-- The start rule of the full skeleton, at an unrefused bound. -/
abbrev fullStart (hs : ¬ G.IsFullRefused s K) : G.FullRule s K hs :=
  (G.depthReplicate K).keptStart (G.fullMask K) (depthStart s K)
    (isMaskProductive_of_not_isFullRefused hs)

/-- **The rules of the full skeleton as a set** of copies, at an unrefused bound. -/
noncomputable abbrev fullReachSet (hs : ¬ G.IsFullRefused s K) : Finset (Σ _ : V, Fin K) :=
  (G.depthReplicate K).keptReachSet (G.fullMask K) (depthStart s K)
    (isMaskProductive_of_not_isFullRefused hs)

/-- **Every rule of the full skeleton keeps a production**, at an unrefused bound. -/
theorem fullGrammar_prod_nonempty (hs : ¬ G.IsFullRefused s K) (x : G.FullRule s K hs) :
    Nonempty ((G.fullGrammar s K hs).Production x) :=
  (G.depthReplicate K).restrictToKept_prod_nonempty _ _ _ x

/-- A full skeleton that is formed has its grow skeleton formed: the full kept set refines the
depth kept set. -/
theorem not_isGrowRefused_of_not_isFullRefused (hs : ¬ G.IsFullRefused s K) :
    ¬ G.IsGrowRefused s K :=
  (G.not_isGrowRefused_iff s K).2
    (SupportFamily.isMaskProductive_mono (G.fullMask_subset K)
      (isMaskProductive_of_not_isFullRefused hs))

end DepthLimit

/-! ### Grow refusal is monotone -/

section Refusal

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Deriving within the depth kept set carries to every larger bound**: a copy `(R, d)` that
derives within the depth kept set at the bound `K₀` derives within it at every bound `K ≥ K₀`. -/
theorem isMaskProductive_depthMask_of_le {K₀ K : ℕ} [NeZero K₀] (hK : K₀ ≤ K)
    {y : Σ _ : V, Fin K₀}
    (hy : (G.depthReplicate K₀).IsMaskProductive (G.depthMask K₀) y) :
    haveI : NeZero K := ⟨by have := NeZero.ne K₀; omega⟩
    (G.depthReplicate K).IsMaskProductive (G.depthMask K) ⟨y.1, Fin.castLE hK y.2⟩ := by
  have : NeZero K := ⟨by have := NeZero.ne K₀; omega⟩
  induction hy with
  | @step y e he _ ih =>
    obtain ⟨R, d⟩ := y
    have hch : ∀ S, G.mult R e.1 S ≠ 0 → (d : ℕ) + 1 < K₀ := by
      intro S hS
      by_contra hlt
      have hlast : (d : ℕ) + 1 = K₀ := by have := d.isLt; omega
      exact hS ((G.mem_depthMask_of_last (x := ⟨R, d⟩) hlast e).1 he S)
    have hk' : ∀ z : (Σ S : V, Fin (G.mult R e.1 S)),
        ((Fin.castLE hK d : Fin K) : ℕ) + 1 < K := fun z =>
      Nat.lt_of_lt_of_le (hch z.1 (Nat.pos_iff_ne_zero.1
        (Nat.lt_of_le_of_lt (Nat.zero_le _) z.2.2))) hK
    refine .step (G.depthCopy e.1 (Fin.castLE hK d) hk')
      (G.depthCopy_mem_depthMask _ _ _) fun U hU => ?_
    obtain ⟨hd, hm⟩ := depthReplicate_mult_ne_zero (G.depthCopy_mem_depthMask _ _ _) hU
    have hlt := hch U.1 hm
    have h := ih ⟨U.1, ⟨(d : ℕ) + 1, hlt⟩⟩ (by
      rw [depthReplicate_mult_succ hlt he U.1]
      exact hm)
    obtain ⟨U1, U2⟩ := U
    have hU2 : U2 = Fin.castLE hK ⟨(d : ℕ) + 1, hlt⟩ := Fin.ext hd
    subst hU2
    exact h

/-- **Grow refusal is monotone in the bound**: a grow skeleton formed at a bound `K₀` is formed at
every bound `K ≥ K₀`. -/
theorem not_isGrowRefused_of_le (s : V) {K₀ K : ℕ} [NeZero K₀] [NeZero K] (hK : K₀ ≤ K)
    (h₀ : ¬ G.IsGrowRefused s K₀) : ¬ G.IsGrowRefused s K := by
  have e : (depthStart s K : Σ _ : V, Fin K) =
      ⟨(depthStart s K₀).1, Fin.castLE hK (depthStart s K₀).2⟩ :=
    Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [depthStart])))
  rw [not_isGrowRefused_iff, e]
  exact isMaskProductive_depthMask_of_le hK (isMaskProductive_of_not_isGrowRefused h₀)

end Refusal

/-! ### The depth charge -/

section Charge

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The depth charge** on the depth replication: every copy of a production charged as the
production it replicates. -/
noncomputable def depthCharge (G : Skeleton V) (γ : G.ProdFun) (K : ℕ) [NeZero K] :
    (G.depthReplicate K).ProdFun :=
  fun x e => γ x.fst (G.depthForgetProduction e)

/-- **The depth charge read on the grow skeleton**, at an unrefused bound. -/
noncomputable def growCharge (G : Skeleton V) (s : V) (γ : G.ProdFun) (K : ℕ) [NeZero K]
    (hs : ¬ G.IsGrowRefused s K) : (G.growGrammar s K hs).ProdFun :=
  (G.depthReplicate K).keptProdFun (G.depthMask K) (depthStart s K)
    (isMaskProductive_of_not_isGrowRefused hs) (G.depthCharge γ K)

/-- **The depth charge read on the full skeleton**, at an unrefused bound. -/
noncomputable def fullCharge (G : Skeleton V) (s : V) (γ : G.ProdFun) (K : ℕ) [NeZero K]
    (hs : ¬ G.IsFullRefused s K) : (G.fullGrammar s K hs).ProdFun :=
  (G.depthReplicate K).keptProdFun (G.fullMask K) (depthStart s K)
    (isMaskProductive_of_not_isFullRefused hs) (G.depthCharge γ K)

end Charge

/-! ### The ramped family -/

section Ramp

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)

/-- **The bounds of a ramp** `K₁ ≤ K ≤ K₂`, indexed by `Fin (K₂ + 1 - K₁)`: the index `i` is the
bound `K₁ + i`. The index type is empty when `K₂ + 1 < K₁`. -/
def rampBound (K₁ K₂ : ℕ) (i : Fin (K₂ + 1 - K₁)) : ℕ := K₁ + (i : ℕ)

/-- Every bound of a ramp starting at a positive bound is positive. -/
instance instNeZeroRampBound (K₁ K₂ : ℕ) [NeZero K₁] (i : Fin (K₂ + 1 - K₁)) :
    NeZero (rampBound K₁ K₂ i) :=
  ⟨by have := NeZero.ne K₁; simp only [rampBound]; omega⟩

/-- **Every bound of a ramp lies in its range** `K₁ ≤ K ≤ K₂`. -/
theorem rampBound_mem_Icc {K₁ K₂ : ℕ} (i : Fin (K₂ + 1 - K₁)) :
    rampBound K₁ K₂ i ∈ Finset.Icc K₁ K₂ := by
  have := i.isLt
  simp only [rampBound, Finset.mem_Icc]
  omega

variable {G} in
/-- **A grow ramp from an unrefused first bound is unrefused at every bound**: grow refusal is
monotone, so when the grow skeleton is formed at `K₁` it is formed at every bound `K₁ + i` of the
ramp. -/
theorem not_isGrowRefused_rampBound {K₁ K₂ : ℕ} [NeZero K₁] (hr : ¬ G.IsGrowRefused s K₁)
    (i : Fin (K₂ + 1 - K₁)) : ¬ G.IsGrowRefused s (rampBound K₁ K₂ i) :=
  not_isGrowRefused_of_le s (Nat.le_add_right K₁ i) hr

/-- **The ramped grow family** over the bounds `K₁ ≤ K ≤ K₂` of a nonempty range `K₁ ≤ K₂`, formed
from one unrefused first bound `K₁` (every larger bound is then unrefused,
`not_isGrowRefused_rampBound`): the union of the grow skeletons at those bounds under a fresh
start rule, whose production at the index `i` references the start rule of the grow skeleton at
the bound `K₁ + i`. -/
noncomputable def rampedGrow (K₁ K₂ : ℕ) [NeZero K₁] (_ : K₁ ≤ K₂)
    (hr : ¬ G.IsGrowRefused s K₁) :
    Skeleton (Option (Σ i : Fin (K₂ + 1 - K₁),
      G.GrowRule s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i))) :=
  haveI : Nonempty (Fin (K₂ + 1 - K₁)) := ⟨⟨0, by omega⟩⟩
  unionGraph (fun i => G.growGrammar s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i))
    (fun i => G.growStart s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i))

/-- **The ramped full family** over the bounds `K₁ ≤ K ≤ K₂` of a nonempty range `K₁ ≤ K₂`, formed
when every bound of the range is unrefused: the union
of the full skeletons at those bounds under a fresh start rule. -/
noncomputable def rampedFull (K₁ K₂ : ℕ) [NeZero K₁] (_ : K₁ ≤ K₂)
    (hr : ∀ (K : ℕ) [NeZero K], K ∈ Finset.Icc K₁ K₂ → ¬ G.IsFullRefused s K) :
    Skeleton (Option (Σ i : Fin (K₂ + 1 - K₁),
      G.FullRule s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i)))) :=
  haveI : Nonempty (Fin (K₂ + 1 - K₁)) := ⟨⟨0, by omega⟩⟩
  unionGraph (fun i => G.fullGrammar s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i)))
    (fun i => G.fullStart s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i)))

end Ramp

end Skeleton

end PricedGrammars
