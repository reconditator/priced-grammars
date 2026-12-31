/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.ComponentExitDecomposition
public import PricedGrammars.Skeleton.RepeatRulePeeling

/-!
# Peeling a repeated rule off a completed run

A completed run inside a set of rules `D` — a partial derivation from `A` with one distinguished
hole at `R`, its path inside `D`, everything hanging off the path complete — is, when its size is
positive, a first production at `A` (one child occurrence continuing the path, the others complete
derivations) followed by a shorter run. Reading runs this way, a run either contains a completed
return that can be cut out, or it is short:

* a complete derivation hanging off the path repeats a rule: the return peeled off it (the peel
  of `PricedGrammars.Skeleton.RepeatRulePeeling`) sits at a rule reached from a
  reference that
  hangs off a production of `D` beside a reference continuing inside `D`;
* the first rule `A` recurs at a production node further down the path: the stretch between the two
  is a completed return at `A`;
* otherwise the production nodes on the path carry distinct rules and every hanging derivation
  repeats no rule, which bounds the size.

## Main definitions

* `Skeleton.IsHangingTarget` — a rule referenced by a production of a rule of `D` at an
  occurrence other than one continuing inside `D`.
* `Skeleton.runStepBound` — a bound on the size of one production of a run together with the
  complete derivations hanging off it, when none of them repeats a rule.

## Main results

* `BlockLift.Fragment.order_ofDeriv`, `BlockLift.Fragment.nodeProd_ofDeriv` — a complete derivation
  read as a fragment keeps its size and its likelihood.
* `Skeleton.CompletedRun.exists_cons` and `Skeleton.CompletedRun.exists_eq_cons` — runs are built
  from a first production and a shorter run and, at positive size on a grammar whose rules are all
  productive, split into them; a built run splices to a derivation applying the first production,
  with the given complete derivations hanging off it.
* `Skeleton.CompletedRun.exists_split` — on a grammar whose rules are all productive, a run whose
  path passes a production node at `X` splits there into two runs.
* `Skeleton.CompletedRun.peel_or_bound` — **the dichotomy**: on a grammar whose rules are all
  productive, a run either has a completed return of positive size cut out of it (inside the
  component of its rule, that rule in `D` or reached from a hanging target of `D`), leaving a run of
  positive size between the same rules, or its production-node path rules are distinct and its size
  is at most their number times `runStepBound G`.

## Modeling decisions

* **Every rule productive.** The hanging parts are complete derivations.
  Productivity supplies a placeholder derivation where the decomposition needs a total family.
* **Sizes and likelihoods only.** The decomposition is stated through the sizes, the own factors at
  every row assignment and the path rules; no equality of fragments is asserted.

## Scope

Existence only: no canonical cut is chosen, and the dichotomy is not exclusive. The size bound is
crude. Nothing about growth rates is proved here.

## Tags

completed run, completed return, repeated rule, peeling, decomposition
-/

@[expose] public section

namespace PricedGrammars

namespace BlockLift

namespace Fragment

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A complete derivation read as a fragment keeps its size.** -/
theorem order_ofDeriv {R : V} (w : G.Derivation R) :
    (ofDeriv w).order = DerivationLaw.nodeCount w := by
  induction w with
  | @node A p ch ih =>
      rw [ofDeriv_node, order_node, DerivationLaw.nodeCount_node, Fintype.sum_sigma]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun S _ =>
        Finset.sum_congr rfl fun i _ => ih S i)

/-- **A complete derivation read as a fragment keeps its likelihood.** -/
theorem nodeProd_ofDeriv (Q : G.ProdFun) {R : V} (w : G.Derivation R) :
    (ofDeriv w).nodeProd Q = w.prob Q := by
  induction w with
  | @node A p ch ih =>
      rw [ofDeriv_node, nodeProd_node, Skeleton.Derivation.prob_node, Fintype.prod_sigma]
      exact congrArg (Q _ p * ·) (Finset.prod_congr rfl fun S _ =>
        Finset.prod_congr rfl fun i _ => ih S i)

/-- The size of a production node all of whose children but one are complete derivations. -/
theorem order_node_of_ofDeriv [DecidableEq V] {A T : V} (p : G.Production A)
    (i : Fin (G.mult A p T)) (F : ∀ U, Fin (G.mult A p U) → Fragment G U)
    (ch : ∀ U, Fin (G.mult A p U) → G.Derivation U)
    (hF : ∀ (U : V) (j : Fin (G.mult A p U)),
      (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) ≠ ⟨T, i⟩ → F U j = ofDeriv (ch U j)) :
    (Fragment.node p F).order =
      1 + ∑ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)),
        DerivationLaw.nodeCount (ch c.1 c.2) + (F T i).order := by
  rw [order_node, ← Fintype.sum_sigma (fun c : Σ W, Fin (G.mult A p W) => (F c.1 c.2).order),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨T, i⟩ : Σ W, Fin (G.mult A p W)))]
  have : ∑ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)), (F c.1 c.2).order =
      ∑ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)),
        DerivationLaw.nodeCount (ch c.1 c.2) :=
    Finset.sum_congr rfl fun c hc => by
      rw [hF c.1 c.2 (Finset.ne_of_mem_erase hc), order_ofDeriv]
  rw [this]
  ring

/-- The own factor of a production node all of whose children but one are complete
derivations. -/
theorem nodeProd_node_of_ofDeriv [DecidableEq V] (Q : G.ProdFun) {A T : V} (p : G.Production A)
    (i : Fin (G.mult A p T)) (F : ∀ U, Fin (G.mult A p U) → Fragment G U)
    (ch : ∀ U, Fin (G.mult A p U) → G.Derivation U)
    (hF : ∀ (U : V) (j : Fin (G.mult A p U)),
      (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) ≠ ⟨T, i⟩ → F U j = ofDeriv (ch U j)) :
    (Fragment.node p F).nodeProd Q =
      Q A p * (∏ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)),
        (ch c.1 c.2).prob Q) * (F T i).nodeProd Q := by
  rw [nodeProd_node, ← Fintype.prod_sigma (fun c : Σ W, Fin (G.mult A p W) =>
      (F c.1 c.2).nodeProd Q),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨T, i⟩ : Σ W, Fin (G.mult A p W)))]
  have : ∏ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)), (F c.1 c.2).nodeProd Q =
      ∏ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)), (ch c.1 c.2).prob Q :=
    Finset.prod_congr rfl fun c hc => by
      rw [hF c.1 c.2 (Finset.ne_of_mem_erase hc), nodeProd_ofDeriv]
  rw [this]
  ring

end Fragment

end BlockLift

namespace Skeleton

open BlockLift

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A hanging target of a set of rules**: a rule referenced, at some occurrence, by a production
of a rule of `D` that has another occurrence at a rule of `D` — so a path inside `D` can continue
through the second occurrence while a complete derivation from the first hangs off it. -/
def IsHangingTarget (G : Skeleton V) (D : Finset V) (T' : V) : Prop :=
  ∃ W ∈ D, ∃ (p : G.Production W) (T₀ : V) (i₀ : Fin (G.mult W p T₀)) (i' : Fin (G.mult W p T')),
    T₀ ∈ D ∧ (⟨T₀, i₀⟩ : Σ U, Fin (G.mult W p U)) ≠ ⟨T', i'⟩

/-- **A bound on the size of one step of a run** whose hanging derivations repeat no rule: one
production node and at most `maxMult` hanging derivations of at most `repeatFreeBound G (card V)`
nodes each. -/
def runStepBound (G : Skeleton V) : ℕ :=
  1 + G.maxMult * repeatFreeBound G (Fintype.card V)

namespace CompletedRun

variable [DecidableEq V] {D : Finset V}

/-- **Building a run from a first production and a shorter run.** -/
theorem exists_cons {A T R : V} (hA : A ∈ D) (p : G.Production A) (i : Fin (G.mult A p T))
    (ch : ∀ U, Fin (G.mult A p U) → G.Derivation U) (rest : G.CompletedRun D T R) :
    ∃ l : G.CompletedRun D A R,
      l.size = 1 + ∑ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)),
        DerivationLaw.nodeCount (ch c.1 c.2) + rest.size ∧
      (∀ Q : G.ProdFun, l.toFragment.nodeProd Q = Q A p *
        (∏ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)), (ch c.1 c.2).prob Q) *
          rest.toFragment.nodeProd Q) ∧
      l.toFragment.pathRules l.targetHole = A :: rest.toFragment.pathRules rest.targetHole ∧
      ∀ x : G.Derivation R, ∃ chx : ∀ U, Fin (G.mult A p U) → G.Derivation U,
        l.splice x = Derivation.node p chx ∧
        ∀ (U : V) (j : Fin (G.mult A p U)),
          (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) ≠ ⟨T, i⟩ → chx U j = ch U j := by
  obtain ⟨β, u, hs, hpm⟩ := rest
  obtain ⟨F, hFi, hFo⟩ :
      ∃ F : ∀ U, Fin (G.mult A p U) → Fragment G U, F T i = β ∧
        ∀ (U : V) (j : Fin (G.mult A p U)),
          (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) ≠ ⟨T, i⟩ → F U j = Fragment.ofDeriv (ch U j) :=
    ⟨replaceChild (fun U j => Fragment.ofDeriv (ch U j)) i β, replaceChild_self _ i β,
      fun U j h => replaceChild_of_ne _ i β h⟩
  subst hFi
  have hsnk : ∀ (S : V) (z : (Fragment.node p F).Hole S),
      (⟨S, z⟩ : Σ W : V, (Fragment.node p F).Hole W)
        ≠ ⟨R, (⟨T, i, u⟩ : (Fragment.node p F).Hole R)⟩ → False := by
    rintro S ⟨U, j, a⟩ hne
    by_cases hUj : (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) = ⟨T, i⟩
    · obtain ⟨hU, hj⟩ := Sigma.mk.inj hUj
      subst hU
      have hj' : j = i := eq_of_heq hj
      subst hj'
      refine hs S a fun hEq => hne ?_
      exact congrArg (fun z : Σ W : V, (F U j).Hole W =>
        (⟨z.1, ⟨U, j, z.2⟩⟩ : Σ W : V, (Fragment.node p F).Hole W)) hEq
    · have a' : (Fragment.ofDeriv (ch U j)).Hole S := hFo U j hUj ▸ a
      exact (Fragment.isFinished_ofDeriv _ S a').elim
  have hpath : ∀ W ∈ (Fragment.node p F).pathRules
      (⟨T, i, u⟩ : (Fragment.node p F).Hole R), W ∈ D := by
    intro W hW
    rcases List.mem_cons.mp hW with h | h
    · exact h ▸ hA
    · exact hpm W h
  refine ⟨⟨Fragment.node p F, ⟨T, i, u⟩, hsnk, hpath⟩, ?_, fun Q => ?_, ?_, fun x =>
    ⟨fun U j => (F U j).fill fun S s =>
      Fragment.spliceFun (Fragment.node p F) ⟨T, i, u⟩ hsnk x S ⟨U, j, s⟩, rfl,
      fun U j hUj => Fragment.fill_eq_of_eq_ofDeriv (hFo U j hUj) _⟩⟩
  · change (Fragment.node p F).order = _
    rw [Fragment.order_node_of_ofDeriv p i F ch hFo]
    rfl
  · change (Fragment.node p F).nodeProd Q = _
    rw [Fragment.nodeProd_node_of_ofDeriv Q p i F ch hFo]
  · rfl

/-- **Splitting a run of positive size into its first production and a shorter run**, on a
grammar whose rules are all productive. -/
theorem exists_eq_cons (hG : G.Productive) {A R : V} (l : G.CompletedRun D A R)
    (hl : 0 < l.size) :
    ∃ (p : G.Production A) (T : V) (i : Fin (G.mult A p T))
      (ch : ∀ U, Fin (G.mult A p U) → G.Derivation U) (rest : G.CompletedRun D T R),
      l.size = 1 + ∑ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)),
        DerivationLaw.nodeCount (ch c.1 c.2) + rest.size ∧
      (∀ Q : G.ProdFun, l.toFragment.nodeProd Q = Q A p *
        (∏ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)), (ch c.1 c.2).prob Q) *
          rest.toFragment.nodeProd Q) ∧
      l.toFragment.pathRules l.targetHole = A :: rest.toFragment.pathRules rest.targetHole := by
  obtain ⟨β, u, hs, hpm⟩ := l
  cases β with
  | hole _ =>
      exact absurd hl (by simp [CompletedRun.size])
  | node p F =>
      obtain ⟨T, i, u'⟩ := u
      have hfin : ∀ (U : V) (j : Fin (G.mult A p U)),
          (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) ≠ ⟨T, i⟩ → (F U j).IsFinished := by
        intro U j hne S s
        refine hs S ⟨U, j, s⟩ fun hEq => hne ?_
        exact congrArg (fun z : Σ X : V, (Fragment.node p F).Hole X =>
          (⟨z.2.1, z.2.2.1⟩ : Σ X, Fin (G.mult _ p X))) hEq
      let ch : ∀ U, Fin (G.mult A p U) → G.Derivation U := fun U j =>
        if h : (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) = ⟨T, i⟩ then
          (G.nonempty_derivation_of_isProductive (hG U)).some
        else (F U j).fill fun S s => (hfin U j h S s).elim
      have hFo : ∀ (U : V) (j : Fin (G.mult A p U)),
          (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) ≠ ⟨T, i⟩ → F U j = Fragment.ofDeriv (ch U j) := by
        intro U j hne
        simp only [ch, dif_neg hne]
        exact (Fragment.ofDeriv_fill_of_isFinished (F U j) (hfin U j hne) _).symm
      let rest : G.CompletedRun D T R :=
        { toFragment := F T i
          targetHole := u'
          unique_hole := fun S s hne => hs S ⟨T, i, s⟩ (Fragment.hole_ne_of_child_ne hne)
          path_mem := fun W hW => hpm W (List.mem_cons_of_mem _ hW) }
      refine ⟨p, T, i, ch, rest, ?_, fun Q => ?_, rfl⟩
      · change (Fragment.node p F).order = _
        rw [Fragment.order_node_of_ofDeriv p i F ch hFo]
        rfl
      · change (Fragment.node p F).nodeProd Q = _
        rw [Fragment.nodeProd_node_of_ofDeriv Q p i F ch hFo]

omit [DecidableEq V] in
/-- A run of size `0` has no production node on its path. -/
theorem dropLast_pathRules_of_size_eq_zero {A R : V} (l : G.CompletedRun D A R)
    (hl : l.size = 0) : (l.toFragment.pathRules l.targetHole).dropLast = [] := by
  obtain ⟨β, u, hs, hpm⟩ := l
  cases β with
  | hole _ => rfl
  | node p F => exact absurd hl (by simp [CompletedRun.size])

omit [DecidableEq V] in
/-- The own factor of a run of size `0` is `1`. -/
theorem nodeProd_of_size_eq_zero (Q : G.ProdFun) {A R : V} (l : G.CompletedRun D A R)
    (hl : l.size = 0) : l.toFragment.nodeProd Q = 1 := by
  obtain ⟨β, u, hs, hpm⟩ := l
  cases β with
  | hole _ => rfl
  | node p F => exact absurd hl (by simp [CompletedRun.size])

omit [DecidableEq V] in
/-- **Splitting a run at a production node of its path.** On a grammar whose rules
are all productive, a run whose path passes a production node at `X` is a run to `X` followed by a
run of positive size from `X`: the sizes add and the own factors multiply. -/
theorem exists_split (hG : G.Productive) {X : V} :
    ∀ (n : ℕ) {T R : V} (l : G.CompletedRun D T R), l.size ≤ n →
      X ∈ (l.toFragment.pathRules l.targetHole).dropLast →
      ∃ (r₁ : G.CompletedRun D T X) (r₂ : G.CompletedRun D X R), 0 < r₂.size ∧
        l.size = r₁.size + r₂.size ∧
        ∀ Q : G.ProdFun, l.toFragment.nodeProd Q =
          r₁.toFragment.nodeProd Q * r₂.toFragment.nodeProd Q := by
  classical
  intro n
  induction n with
  | zero =>
      intro T R l hl hX
      rw [dropLast_pathRules_of_size_eq_zero l (Nat.le_zero.1 hl)] at hX
      exact absurd hX List.not_mem_nil
  | succ n ih =>
      intro T R l hl hX
      have hpos : 0 < l.size := by
        rcases Nat.eq_zero_or_pos l.size with h | h
        · rw [dropLast_pathRules_of_size_eq_zero l h] at hX
          exact absurd hX List.not_mem_nil
        · exact h
      have hT : T ∈ D := l.path_mem T (Fragment.root_mem_pathRules _ _)
      by_cases hTX : T = X
      · subst hTX
        exact ⟨CompletedRun.bare hT, l, hpos, by simp, fun Q => by
          rw [show (CompletedRun.bare (G := G) hT).toFragment = Fragment.hole T from rfl,
            Fragment.nodeProd_hole, one_mul]⟩
      · obtain ⟨p, T', i, ch, rest, hsize, hprod, hpath⟩ := exists_eq_cons hG l hpos
        have hne : rest.toFragment.pathRules rest.targetHole ≠ [] :=
          List.ne_nil_of_mem (Fragment.root_mem_pathRules _ _)
        rw [hpath, List.dropLast_cons_of_ne_nil hne] at hX
        have hX' : X ∈ (rest.toFragment.pathRules rest.targetHole).dropLast := by
          rcases List.mem_cons.1 hX with h | h
          · exact absurd h.symm hTX
          · exact h
        obtain ⟨r₁', r₂, hr₂, hs', hp'⟩ := ih rest (by omega) hX'
        obtain ⟨r₁, hs₁, hp₁, -, -⟩ := exists_cons hT p i ch r₁'
        refine ⟨r₁, r₂, hr₂, by omega, fun Q => ?_⟩
        rw [hprod, hp', hp₁]
        ring

/-- **A run whose path starts and ends at one rule is a return inside the component of that
rule.** -/
def toReturnComp {X : V} (l : G.CompletedRun D X X) :
    G.CompletedReturn (Condensation.component G X) X where
  toFragment := l.toFragment
  targetHole := l.targetHole
  unique_hole := l.unique_hole
  path_mem W hW := mem_component_of_reflTransGen (Fragment.pathRules_reach l.toFragment l.targetHole
      W
      hW).1
    (Fragment.pathRules_reach l.toFragment l.targetHole W hW).2

/-- **The dichotomy for runs.** On a grammar whose rules are all productive, a run inside `D` either
has a completed return of positive size cut out of it — at a rule `X` that lies in `D` or is reached
from a hanging target of `D`, inside the component of `X` — leaving a run of positive size between
the same rules, with sizes adding and own factors multiplying; or the rules at the production nodes
of its path are distinct and its size is at most their number times `runStepBound G`. -/
theorem peel_or_bound (hG : G.Productive) :
    ∀ (n : ℕ) {A R : V} (l : G.CompletedRun D A R), l.size ≤ n →
      (∃ (X : V) (σ : G.CompletedReturn (Condensation.component G X) X) (l' : G.CompletedRun D A R),
        (X ∈ D ∨ ∃ T', G.IsHangingTarget D T' ∧ Relation.ReflTransGen (Condensation.Refs G) T' X) ∧
        0 < σ.size ∧ 0 < l'.size ∧ l.size = σ.size + l'.size ∧
        ∀ Q : G.ProdFun, l.toFragment.nodeProd Q =
          σ.toFragment.nodeProd Q * l'.toFragment.nodeProd Q) ∨
      (l.size ≤ (l.toFragment.pathRules l.targetHole).dropLast.length * runStepBound G ∧
        (l.toFragment.pathRules l.targetHole).dropLast.Nodup) := by
  intro n
  induction n with
  | zero =>
      intro A R l hl
      have h0 : l.size = 0 := Nat.le_zero.1 hl
      right
      rw [dropLast_pathRules_of_size_eq_zero l h0, h0]
      exact ⟨by simp, List.nodup_nil⟩
  | succ n ih =>
      intro A R l hl
      rcases Nat.eq_zero_or_pos l.size with h0 | hpos
      · right
        rw [dropLast_pathRules_of_size_eq_zero l h0, h0]
        exact ⟨by simp, List.nodup_nil⟩
      have hA : A ∈ D := l.path_mem A (Fragment.root_mem_pathRules _ _)
      obtain ⟨p, T, i, ch, rest, hsize, hprod, hpath⟩ := exists_eq_cons hG l hpos
      have hTD : T ∈ D := rest.path_mem T (Fragment.root_mem_pathRules _ _)
      by_cases hrep : ∃ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)),
          RepeatsRule (ch c.1 c.2)
      · -- a hanging derivation repeats a rule
        obtain ⟨c, hc, hcr⟩ := hrep
        obtain ⟨X, σ, w', hX, hσ, hwn, hwp⟩ := exists_peel_of_repeatsRule (ch c.1 c.2) hcr
        let ch' : ∀ U, Fin (G.mult A p U) → G.Derivation U := replaceChild ch c.2 w'
        obtain ⟨l', hs', hp', -, -⟩ := exists_cons hA p i ch' rest
        have hcne : c ≠ ⟨T, i⟩ := Finset.ne_of_mem_erase hc
        have hoff : ∀ d ∈ (Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W))).erase c,
            ch' d.1 d.2 = ch d.1 d.2 := fun d hd =>
          replaceChild_of_ne ch c.2 w' (Finset.ne_of_mem_erase hd)
        have hcv : ch' c.1 c.2 = w' := replaceChild_self ch c.2 w'
        left
        refine ⟨X, σ, l', ?_, hσ, ?_, ?_, fun Q => ?_⟩
        · refine Or.inr ⟨c.1, ⟨A, hA, p, T, i, c.2, hTD, hcne.symm⟩, ?_⟩
          rcases hX with h | h
          · exact h ▸ .refl
          · exact h.to_reflTransGen
        · omega
        · rw [hsize, hs', ← Finset.add_sum_erase _ _ hc, ← Finset.add_sum_erase _ _ hc, hcv,
            hwn, Finset.sum_congr rfl fun d hd => congrArg DerivationLaw.nodeCount (hoff d hd)]
          ring
        · rw [hprod, hp', ← Finset.mul_prod_erase _ _ hc, ← Finset.mul_prod_erase _ _ hc, hcv,
            hwp Q, Finset.prod_congr rfl fun d hd => congrArg (Derivation.prob Q) (hoff d hd)]
          ring
      · simp only [not_exists, not_and] at hrep
        rcases ih rest (by omega) with ⟨X, σ, rest', hX, hσ, hr', hs, hp⟩ | ⟨hb, hnd⟩
        · -- the rest of the run has a return cut out of it
          obtain ⟨l', hs', hp', -, -⟩ := exists_cons hA p i ch rest'
          left
          refine ⟨X, σ, l', hX, hσ, by omega, by omega, fun Q => ?_⟩
          rw [hprod, hp', hp Q]
          ring
        · have hne : rest.toFragment.pathRules rest.targetHole ≠ [] :=
            List.ne_nil_of_mem (Fragment.root_mem_pathRules _ _)
          by_cases hAm : A ∈ (rest.toFragment.pathRules rest.targetHole).dropLast
          · -- the first rule recurs on the path
            obtain ⟨r₁, r₂, hr₂, hs₂, hp₂⟩ := exists_split hG rest.size rest le_rfl hAm
            obtain ⟨σr, hsσ, hpσ, -, -⟩ := exists_cons hA p i ch r₁
            left
            refine ⟨A, σr.toReturnComp, r₂, Or.inl hA, ?_, hr₂, ?_, fun Q => ?_⟩
            · change 0 < σr.size
              omega
            · change l.size = σr.size + r₂.size
              omega
            · change _ = σr.toFragment.nodeProd Q * _
              rw [hprod, hpσ, hp₂ Q]
              ring
          · right
            rw [hpath, List.dropLast_cons_of_ne_nil hne]
            refine ⟨?_, List.nodup_cons.2 ⟨hAm, hnd⟩⟩
            rw [List.length_cons, add_mul, one_mul, hsize]
            have hsum : ∑ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)),
                DerivationLaw.nodeCount (ch c.1 c.2) ≤
                  G.maxMult * repeatFreeBound G (Fintype.card V) := by
              calc ∑ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)),
                    DerivationLaw.nodeCount (ch c.1 c.2)
                  ≤ ∑ _c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)),
                      repeatFreeBound G (Fintype.card V) :=
                    Finset.sum_le_sum fun c hc =>
                      nodeCount_le_of_not_repeatsRule _ (hrep c hc)
                _ ≤ (∑ U, G.mult A p U) * repeatFreeBound G (Fintype.card V) := by
                    rw [Finset.sum_const, smul_eq_mul]
                    refine Nat.mul_le_mul_right _ ?_
                    refine (Finset.card_erase_le).trans ?_
                    rw [Finset.card_univ, Fintype.card_sigma]
                    simp
                _ ≤ G.maxMult * repeatFreeBound G (Fintype.card V) :=
                    Nat.mul_le_mul_right _ (G.sum_mult_le_maxMult p)
            have hK : 1 + ∑ c ∈ Finset.univ.erase (⟨T, i⟩ : Σ W, Fin (G.mult A p W)),
                DerivationLaw.nodeCount (ch c.1 c.2) ≤ runStepBound G := by
              unfold runStepBound
              omega
            omega

end CompletedRun

end Skeleton

end PricedGrammars
