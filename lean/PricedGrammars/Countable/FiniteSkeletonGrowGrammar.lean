/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.StructureChange.DepthLimit
import PricedGrammars.Countable.FiniteSkeletonReach
import PricedGrammars.StructureChange.DepthLimitConvergence

/-!
# The finite grow grammar as the countable grow grammar

On a finite skeleton `G`, at a start `s` that is productive with `depth s ≤ K`, the finite grow
grammar at the bound `K` (the depth replication on `Σ R, Fin K`, restricted along the depth kept set
from the start at depth `0`) is isomorphic, as a countable skeleton, to the countable grow grammar
of the countable skeleton of `G` at the cap `K`, preconditioned at the copy `(s, 0)`. The rule
`(R, d)` is sent to the copy `(R, d)`; a production is sent to the production of `G` it copies.

The two depth conventions agree: a copy `(R, d)` of the depth replication derives within the
depth kept set exactly when `R` is productive with productive depth `depth R + d ≤ K` (a single
terminal node has depth one), which is the countable condition for a kept copy; a production
survives the finite restriction at `(R, d)` exactly when every child `S` is productive with
`depth S < K − d`, the countable kept condition `IsGrowKept (K − d)`.

## Main definitions

* `Skeleton.growKeptEquiv` — the productions of `(R, d)` kept by the restriction along the depth
  kept set are the productions of `R` kept `K − d` levels above the cap.
* `Skeleton.growRuleEquiv` — the rules of the finite grow grammar are the copies reached from
  `(s, 0)` in the countable grow grammar.
* `Skeleton.growGrammarRuleIso` — the isomorphism of countable skeletons.

## Main results

* `Skeleton.isMaskProductive_depthUnrolled_iff` — `(R, d)` derives within the depth kept set exactly
  when `R` is productive with `depth R + d ≤ K`.
* `Skeleton.not_isGrowRefused_of_isProductive` — the grow grammar is formed at `K` when `s` is
  productive with `depth s ≤ K`.
* `Skeleton.growGrammarRuleIso_ruleEquiv`, `Skeleton.growGrammarRuleIso_productionEquiv` — the
  isomorphism keeps the rule and the depth, and sends a production to the production it copies.

## Modeling decisions

* **The start is not refused.** The countable side is preconditioned at the copy `(s, 0)`, which
  asks `s` productive with `depth s ≤ K`; this is exactly the finite non-refusal.
* **No reach restriction on the countable side.** The countable grow grammar keeps every copy;
  its preconditioning at `(s, 0)` is what matches the finite restriction from the start.

## Scope

* The pricing of the grow grammar (the finite copied charge and KEEP shares against the countable
  grow values) is not carried across the isomorphism here; both theories keep their own proofs.
* At a refused start the finite grow grammar is not formed (it takes the proof that the start
  derives within `K` layers, `Skeleton.not_isGrowRefused_of_isProductive`); nothing is said there.

## Tags

countable skeleton, finite skeleton, grow grammar, depth limit, depth replication, isomorphism
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {K : ℕ}
  [NeZero K]

/-- **The copies deriving within the depth kept set**: the copy
`(R, d)` of the depth replication derives within the depth kept set exactly when `R` is productive
with productive depth `depth R + d ≤ K`. -/
theorem isMaskProductive_depthUnrolled_iff (R : V) (d : Fin K) :
    (G.depthReplicate K).IsMaskProductive (G.depthMask K) ⟨R, d⟩ ↔
      (G.toCountableSkeleton).IsProductive R ∧
        (G.toCountableSkeleton).depth R + d ≤ K := by
  constructor
  · intro h
    have hm := mem_prodStage_of_isMaskProductive_depthUnrolled h
    rw [← prodStage_toCountableSkeleton] at hm
    refine ⟨(G.toCountableSkeleton).isProductive_of_mem_prodStage hm, ?_⟩
    have h2 : (G.toCountableSkeleton).depth R ≤ K - d := (G.toCountableSkeleton).depth_le hm
    have := d.isLt
    omega
  · rintro ⟨hP, hd⟩
    have hm := (G.toCountableSkeleton).mem_prodStage_depth hP
    rw [prodStage_toCountableSkeleton] at hm
    exact isMaskProductive_depthMask_of_mem_prodStage _ hm d hd

omit [DecidableEq V] [NeZero K] in
/-- A child of a production kept `K − d` levels above the cap has its copy at depth `d + 1 < K`. -/
theorem add_one_lt_of_isGrowKept {R : V} {d : ℕ} {p : G.Production R}
    (hp : (G.toCountableSkeleton).IsGrowKept (K - d) p) {S : V} (hS : G.mult R p S ≠ 0) :
    d + 1 < K := by
  obtain ⟨hP, hd⟩ := hp S hS
  have := (G.toCountableSkeleton).depth_pos hP
  omega

/-- **A kept production as a production of the depth replication**: the production of `R` with
every child occurrence sent to the depth `d + 1`. -/
def growKeptLift (R : V) (d : Fin K)
    (p : {p : G.Production R // (G.toCountableSkeleton).IsGrowKept (K - d) p}) :
    (G.depthReplicate K).Production ⟨R, d⟩ :=
  ⟨p.1, fun y => ⟨(d : ℕ) + 1, add_one_lt_of_isGrowKept p.2
      (Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt y.2.isLt))⟩⟩

/-- The lift of a kept production lies in the depth kept set and references only copies that
derive within it. -/
theorem growKeptLift_mem_keptProductiveMask (R : V) (d : Fin K)
    (p : {p : G.Production R // (G.toCountableSkeleton).IsGrowKept (K - d) p}) :
    growKeptLift R d p ∈ (G.depthReplicate K).keptProductiveMask (G.depthMask K) ⟨R, d⟩ := by
  have hm : growKeptLift R d p ∈ G.depthMask K ⟨R, d⟩ := (G.mem_depthMask _).2 fun _ => rfl
  refine ((G.depthReplicate K).mem_keptProductiveMask _).2 ⟨hm, fun S' hS' => ?_⟩
  obtain ⟨S, k⟩ := S'
  by_cases hk : (k : ℕ) = (d : ℕ) + 1
  · have hlt : (d : ℕ) + 1 < K := hk ▸ k.isLt
    obtain rfl : k = ⟨(d : ℕ) + 1, hlt⟩ := Fin.ext hk
    rw [depthReplicate_mult_succ hlt hm] at hS'
    obtain ⟨hP, hd⟩ := p.2 S hS'
    refine (isMaskProductive_depthUnrolled_iff S _).2 ⟨hP, ?_⟩
    simp only
    omega
  · exact absurd (depthReplicate_mult_of_ne hm S k hk) hS'

/-- **The kept productions of a copy**: the productions of `(R, d)` in the depth kept set whose
referenced copies all derive within it (the productions the restriction along the depth kept set
keeps there) are the productions of `R` kept `K − d` levels above the cap, forgetting the depth. -/
def growKeptEquiv (R : V) (d : Fin K) :
    {e : (G.depthReplicate K).Production ⟨R, d⟩ //
      e ∈ (G.depthReplicate K).keptProductiveMask (G.depthMask K) ⟨R, d⟩} ≃
      {p : G.Production R // (G.toCountableSkeleton).IsGrowKept (K - d) p} where
  toFun e := ⟨e.1.1, fun S hS => by
    have he := ((G.depthReplicate K).mem_keptProductiveMask _).1 e.2
    have hd := (G.mem_depthMask e.1).1 he.1
    have hpos : 0 < G.mult R e.1.1 S := Nat.pos_of_ne_zero hS
    have hlt : (d : ℕ) + 1 < K := by
      have := (e.1.2 ⟨S, ⟨0, hpos⟩⟩).isLt
      have := hd ⟨S, ⟨0, hpos⟩⟩
      simp only at this
      omega
    have hgen := he.2 ⟨S, ⟨(d : ℕ) + 1, hlt⟩⟩ (by
      rw [depthReplicate_mult_succ hlt he.1 S]
      exact hS)
    obtain ⟨hP, hdep⟩ := (isMaskProductive_depthUnrolled_iff S _).1 hgen
    refine ⟨hP, ?_⟩
    simp only at hdep
    omega⟩
  invFun p := ⟨growKeptLift R d p, growKeptLift_mem_keptProductiveMask R d p⟩
  left_inv e := by
    obtain ⟨⟨p, c⟩, hg⟩ := e
    have hd := (G.mem_depthMask _).1 (((G.depthReplicate K).mem_keptProductiveMask _).1 hg).1
    refine Subtype.ext ?_
    change (⟨p, _⟩ : (G.depthReplicate K).Production ⟨R, d⟩) = ⟨p, c⟩
    congr 1
    funext y
    exact Fin.ext (hd y).symm
  right_inv _ := rfl

/-- The kept-production bijection forgets the depth. -/
@[simp]
theorem growKeptEquiv_apply (R : V) (d : Fin K)
    (e : {e : (G.depthReplicate K).Production ⟨R, d⟩ //
      e ∈ (G.depthReplicate K).keptProductiveMask (G.depthMask K) ⟨R, d⟩}) :
    (growKeptEquiv R d e).1 = e.1.1 :=
  rfl

/-- **The reference multisets agree**: the countable copy of a kept production references the copy
`(S, k)` as often as the finite one references `⟨S, k⟩`. Here `(R, d)` and `(S, k)` are copies of
the countable grow grammar: `R` and `S` are productive with `depth R + d ≤ K` and `depth S + k ≤ K`.
-/
theorem growGrammar_mult_growKeptEquiv (R : V) (d : Fin K)
    (hx : (G.toCountableSkeleton).IsProductive R ∧
      (G.toCountableSkeleton).depth R + (d : ℕ) ≤ K)
    (e : {e : (G.depthReplicate K).Production ⟨R, d⟩ //
      e ∈ (G.depthReplicate K).keptProductiveMask (G.depthMask K) ⟨R, d⟩}) (S : V) (k : Fin K)
    (hy : (G.toCountableSkeleton).IsProductive S ∧
      (G.toCountableSkeleton).depth S + (k : ℕ) ≤ K) :
    ((G.toCountableSkeleton).growGrammar K).mult ⟨(R, d), hx⟩ (growKeptEquiv R d e)
        ⟨(S, k), hy⟩ =
      (G.depthReplicate K).mult ⟨R, d⟩ e.1 ⟨S, k⟩ := by
  have hm := (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1
  rw [CountableSkeleton.growGrammar_mult_apply]
  by_cases hk : (k : ℕ) = (d : ℕ) + 1
  · have hlt : (d : ℕ) + 1 < K := hk ▸ k.isLt
    obtain rfl : k = ⟨(d : ℕ) + 1, hlt⟩ := Fin.ext hk
    rw [if_pos rfl, depthReplicate_mult_succ hlt hm]
    rfl
  · rw [if_neg hk, depthReplicate_mult_of_ne hm S k hk]

variable (s : V)

/-- The start copy derives within the depth kept set when `s` is productive with
`depth s ≤ K`. -/
theorem isMaskProductive_depthStart
    (hs : (G.toCountableSkeleton).IsProductive s ∧
      (G.toCountableSkeleton).depth s + 0 ≤ K) :
    (G.depthReplicate K).IsMaskProductive (G.depthMask K) (depthStart s K) :=
  (isMaskProductive_depthUnrolled_iff s 0).2 ⟨hs.1, by simpa using hs.2⟩

/-- The grow grammar is formed (not refused) at `K` when `s` is productive with `depth s ≤ K`. -/
theorem not_isGrowRefused_of_isProductive
    (hs : (G.toCountableSkeleton).IsProductive s ∧
      (G.toCountableSkeleton).depth s + 0 ≤ K) :
    ¬ G.IsGrowRefused s K :=
  (G.not_isGrowRefused_iff s K).2 (isMaskProductive_depthStart s hs)

/-- **The rules of the finite grow grammar are the copies reached from `(s, 0)`** in the countable
grow grammar: the rule `(R, d)` is the copy `(R, d)`. Here `s` is productive with `depth s ≤ K`. -/
def growRuleEquiv
    (hs : (G.toCountableSkeleton).IsProductive s ∧
      (G.toCountableSkeleton).depth s + 0 ≤ K) :
    G.GrowRule s K (not_isGrowRefused_of_isProductive s hs) ≃
      {y : (G.toCountableSkeleton).GrowRule K //
        ((G.toCountableSkeleton).growGrammar K).Reach ⟨(s, 0), hs⟩ y} where
  toFun x := ⟨⟨(x.1.1, x.1.2), (isMaskProductive_depthUnrolled_iff _ _).1
      ((G.depthReplicate K).isMaskProductive_of_mem_keptReachSet _ _ x.2)⟩, by
    obtain ⟨x, hx⟩ := x
    have hx' := hx
    rw [mem_keptReachSet] at hx'
    induction hx' with
    | refl =>
      exact Relation.ReflTransGen.refl
    | @step T U hT q hq hm ih =>
      have hTm := ((G.depthReplicate K).mem_keptReachSet _
        (isMaskProductive_depthStart s hs)).2 hT
      have hTg := (G.depthReplicate K).isMaskProductive_of_mem_keptReachSet _ _ hTm
      refine (ih hTm).tail ⟨growKeptEquiv T.1 T.2 ⟨q, hq⟩, ?_⟩
      obtain ⟨S, k⟩ := U
      refine ne_of_eq_of_ne ?_ hm
      exact growGrammar_mult_growKeptEquiv T.1 T.2
        ((isMaskProductive_depthUnrolled_iff _ _).1 hTg) ⟨q, hq⟩ S k _⟩
  invFun y := ⟨⟨y.1.1.1, ⟨y.1.1.2, by
      have := (G.toCountableSkeleton).depth_pos y.1.2.1
      have := y.1.2.2
      omega⟩⟩, by
    obtain ⟨y, hy⟩ := y
    rw [mem_keptReachSet]
    induction hy with
    | refl =>
      convert (CountFlow.UsedReaches.refl : CountFlow.UsedReaches (G.depthReplicate K)
        (fun T q => q ∈ (G.depthReplicate K).keptProductiveMask (G.depthMask K) T)
        (depthStart s K) (depthStart s K)) using 2
      · rfl
      · exact Fin.ext (by simp [depthStart])
    | @tail T U _ hTU ih =>
      obtain ⟨p, hp⟩ := hTU
      have hTK : T.1.2 < K := by
        have := (G.toCountableSkeleton).depth_pos T.2.1
        have := T.2.2
        omega
      have hUK : U.1.2 < K := by
        have := (G.toCountableSkeleton).depth_pos U.2.1
        have := U.2.2
        omega
      refine ih.step ((growKeptEquiv T.1.1 ⟨T.1.2, hTK⟩).symm p).1
        ((growKeptEquiv T.1.1 ⟨T.1.2, hTK⟩).symm p).2 ?_
      have h := growGrammar_mult_growKeptEquiv T.1.1 ⟨T.1.2, hTK⟩ T.2
        ((growKeptEquiv T.1.1 ⟨T.1.2, hTK⟩).symm p) U.1.1 ⟨U.1.2, hUK⟩ U.2
      rw [Equiv.apply_symm_apply] at h
      change (G.depthReplicate K).mult _ _ _ ≠ 0
      rw [← h]
      exact hp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The finite grow grammar is the countable grow grammar** reached from `(s, 0)`: on a skeleton
whose start is productive with `depth s ≤ K`, the countable skeleton of the finite
grow grammar is isomorphic to the countable grow grammar preconditioned at `(s, 0)`. -/
def growGrammarRuleIso
    (hs : (G.toCountableSkeleton).IsProductive s ∧
      (G.toCountableSkeleton).depth s + 0 ≤ K)
    :
    CountableSkeleton.SkeletonRuleIso
      ((G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).toCountableSkeleton)
      (((G.toCountableSkeleton).growGrammar K).precondition ⟨(s, 0), hs⟩) :=
  .ofMultEq (growRuleEquiv s hs) (fun x => growKeptEquiv x.1.1 x.1.2) fun x e z =>
    growGrammar_mult_growKeptEquiv x.1.1 x.1.2 _ e z.1.1 z.1.2 _

/-- The isomorphism keeps the rule and the depth. Here `s` is productive with `depth s ≤ K`. -/
theorem growGrammarRuleIso_ruleEquiv
    (hs : (G.toCountableSkeleton).IsProductive s ∧
      (G.toCountableSkeleton).depth s + 0 ≤ K)
    (x : G.GrowRule s K (not_isGrowRefused_of_isProductive s hs)) :
    ((growGrammarRuleIso s hs).ruleEquiv x).1.1 = (x.1.1, (x.1.2 : ℕ)) :=
  rfl

/-- The isomorphism sends a production to the production of `G` it copies. Here `s` is productive
with `depth s ≤ K`. -/
theorem growGrammarRuleIso_productionEquiv
    (hs : (G.toCountableSkeleton).IsProductive s ∧
      (G.toCountableSkeleton).depth s + 0 ≤ K)
    (x : G.GrowRule s K (not_isGrowRefused_of_isProductive s hs))
    (e : (G.growGrammar s K (not_isGrowRefused_of_isProductive s hs)).Production x) :
    ((growGrammarRuleIso s hs).productionEquiv x e).1 = e.1.1 :=
  rfl

end Skeleton

end PricedGrammars
