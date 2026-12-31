/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.PieceTree
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Countable.HubFloorFinishing

/-!
# Bounded blocks at a core rule set: the (rule, delay) process

A countable skeleton has *bounded blocks at `V₀`, of depth at most `n₀`*
(`PricedGrammars.CountableSkeleton.HasBoundedBlocks`) when `V₀` is a finite set of rules and every
production path from a rule outside `V₀` enters `V₀` or ends within `n₀` steps. Cut every
derivation tree at its nodes of rules in `V₀`: each piece is a finite tree of depth at most
`n₀ + 1`, and labelling each hole of a piece by its rule and its delay (its depth in the piece less
one) turns the tree of pieces into a marked branching process with finitely many (rule, delay)
pairs and finitely many children, whose extinction is the finishing of the derivation.

## Main definitions

* `PricedGrammars.CountableSkeleton.HasBoundedBlocks` — bounded blocks at `V₀` of depth `n₀`.
* `PricedGrammars.CountableSkeleton.ruleDelay` — the (rule, delay) label of an address in a piece.

## Main results

* `PricedGrammars.CountableSkeleton.ruleDelay_process_of_hasBoundedBlocks` — with bounded blocks
  and at most `bd` references per production, for every proper law and start: the law of the (rule,
  delay) piece process; every piece finite; labels in `V₀ × {0, …, n₀}`; at most `Σ_{d ≤ n₀ + 1} bd
  ^ d` children per piece; finishing equal to the process's extinction.
* `PricedGrammars.CountableSkeleton.treeLaw_ruleDelay` — the law of the (rule, delay) piece
  process, at every proper law, every rule set `V₀` and every start (no bounded blocks needed).
* `PricedGrammars.CountableSkeleton.extinctionVector_eq_ruleDelay` — under bounded blocks, the
  finishing probability from `s` is the extinction probability of the process from `(s, 0)`.
* `PricedGrammars.CountableSkeleton.generation_killedChildren_eq_empty`,
  `PricedGrammars.CountableSkeleton.mem_extinct_killedChildren`,
  `PricedGrammars.CountableSkeleton.length_le_of_entersAt`,
  `PricedGrammars.CountableSkeleton.finite_holes`,
  `PricedGrammars.CountableSkeleton.mem_of_mem_support_pieceChildren`,
  `PricedGrammars.CountableSkeleton.degree_pieceChildren_le` (at most `bd` references per
  production) — under bounded blocks, on every sample: pieces have depth at most `n₀ + 1`, holes lie
  at depths `1, …, n₀ + 1` and are finitely many, labels lie in `V₀ × {0, …, n₀}`, and the number of
  holes is bounded.
* `PricedGrammars.CountableSkeleton.finite_iff_exists_hasBoundedBlocks` (finitely many productions
  at every rule, every rule reachable from a start),
  `PricedGrammars.CountableSkeleton.finite_of_hasBoundedBlocks`,
  `PricedGrammars.CountableSkeleton.hasBoundedBlocks_univ` — where every rule has finitely many
  productions and is reachable from a start, the class is the finite skeletons, so its content is
  rules with infinitely many productions.
* `PricedGrammars.CountableSkeleton.refs_getElem_of_isNode` — consecutive slots of a node of the
  derivation tree are references.

## Modeling decisions

* "Ends within `n₀` steps" is read literally: a chain of references `R_0 → ⋯ → R_{n₀+1}` with
  `R_0, …, R_{n₀}` outside `V₀` is excluded, so at `n₀ = 0` a rule outside `V₀` has only terminal
  productions.
* The delay of a hole is its depth in the piece less one, in `{0, …, n₀}`; the (rule, delay) label
  reads the rule of the last slot, the root rule `R` of `ruleDelay R` serving only the empty
  address, which is never a hole.
* The process is the piece tree `MarkedGaltonWatson.pieceTree` on the production array, with
  marks the pieces (labelled trees of the region killed at `V₀`), the root labelled `(s, 0)`.
* Rules of any countable type (`Countable V`) where a law is read.

## Scope

* The readings of the finite-type theory stated through generation counts (the finishing
  criterion through the spectral radius of the (rule, delay) mean matrix, the linear
  certificates) are not transferred here: only the identity of the finishing probability with the
  extinction probability of the (rule, delay) process is proved, and the process is not identified
  with a finite-type process of the `MultitypeGaltonWatson` layer.
* No rank-function certificate of bounded blocks is given.
* The readings that name productions or rows are not treated.

## Tags

bounded blocks, core rule set, piece, delay, multitype branching process, finite type
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- `G` has **bounded blocks at `V₀`, of depth at most `n₀`**: `V₀` is finite, and no chain of
references `R_0 → R_1 → ⋯ → R_{n₀+1}` has `R_0, …, R_{n₀}` all outside `V₀` — every production path
from a rule outside `V₀` enters `V₀` or ends within `n₀` steps. -/
def HasBoundedBlocks (V₀ : Set V) (n₀ : ℕ) : Prop :=
  V₀.Finite ∧ ∀ f : ℕ → V, (∀ k ≤ n₀, f k ∉ V₀) → ∃ k ≤ n₀, ¬ G.Refs (f k) (f (k + 1))

/-- The **(rule, delay) label** of an address in a piece: the rule of its last slot and its depth
less one (the root rule `R` is read at the empty address only, where the label is `(R, 0)`). -/
def ruleDelay (R : V) (u : Address V) : V × ℕ := (typeAt R u, u.length - 1)

variable {G}

/-- Consecutive slots of a node of the derivation tree are references. -/
theorem refs_getElem_of_isNode {R : V} {ω : Sample G.Production} :
    ∀ {u : Address V}, IsNode G.mult R ω u → ∀ k (hk : k + 1 < u.length),
      G.Refs (u[k]'(by omega)).1 (u[k + 1]).1
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | x :: y :: r, h, k, hk => by
    rw [isNode_cons] at h
    rcases k with _ | k
    · have h2 := ((isNode_cons _ _ _ _ _).1 h.2).1
      exact ⟨_, Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) h2)⟩
    · exact refs_getElem_of_isNode h.2 k (by simpa using hk)

/-- **Under bounded blocks a long node path meets `V₀`**: a node of the derivation tree at depth at
least `n₀ + 2` has a slot in `V₀` among its first `n₀ + 1`. -/
theorem exists_mem_of_isNode_of_hasBoundedBlocks {V₀ : Set V} {n₀ : ℕ}
    (hB : G.HasBoundedBlocks V₀ n₀) {R : V} {ω : Sample G.Production} {u : Address V}
    (hu : IsNode G.mult R ω u) (hl : n₀ + 2 ≤ u.length) :
    ∃ k, ∃ hk : k ≤ n₀, (u[k]'(by omega)).1 ∈ V₀ := by
  classical
  by_contra hne
  push Not at hne
  set f : ℕ → V := fun k => if hk : k < u.length then (u[k]'hk).1 else R with hf
  obtain ⟨k, hk, hr⟩ := hB.2 f fun k hk => by
    simp only [hf, dif_pos (show k < u.length by omega)]
    exact hne k hk
  apply hr
  simp only [hf, dif_pos (show k < u.length by omega), dif_pos (show k + 1 < u.length by omega)]
  exact refs_getElem_of_isNode hu k (by omega)

/-- **A piece under bounded blocks is shallow**: the tree killed at `V₀` from any rule has no node
at depth `n₀ + 2`, on every sample. -/
theorem generation_killedChildren_eq_empty {V₀ : Set V} {n₀ : ℕ} (hB : G.HasBoundedBlocks V₀ n₀)
    (R : V) (ω : Sample G.Production) :
    generation (killedChildren V₀ G.mult) (n₀ + 2) R ω = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨hl, hn⟩ := mem_generation.1 hu
  obtain ⟨hn, hA⟩ := (isNode_killedChildren_iff V₀).1 hn
  obtain ⟨k, hk, hmem⟩ := exists_mem_of_isNode_of_hasBoundedBlocks hB hn (by omega)
  exact hA _ (List.getElem_mem _) hmem

/-- **Every piece is finite under bounded blocks.** -/
theorem mem_extinct_killedChildren {V₀ : Set V} {n₀ : ℕ} (hB : G.HasBoundedBlocks V₀ n₀) (R : V)
    (ω : Sample G.Production) : ω ∈ Extinct (killedChildren V₀ G.mult) R :=
  ⟨n₀ + 2, generation_killedChildren_eq_empty hB R ω⟩

/-- **The delays are bounded**: under bounded blocks every node of the derivation tree entering
`V₀` at its last slot lies at depth `1, …, n₀ + 1`. -/
theorem length_le_of_entersAt {V₀ : Set V} {n₀ : ℕ} (hB : G.HasBoundedBlocks V₀ n₀) {R : V}
    {ω : Sample G.Production} {u : Address V} (hu : EntersAt V₀ u) (hn : IsNode G.mult R ω u) :
    1 ≤ u.length ∧ u.length ≤ n₀ + 1 := by
  obtain ⟨v, s, rfl, -, hv⟩ := hu
  refine ⟨by simp, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk, hmem⟩ := exists_mem_of_isNode_of_hasBoundedBlocks hB hn (by omega)
  have hkv : k < v.length := by simp at hlt; omega
  rw [List.getElem_append_left hkv] at hmem
  exact hv _ (List.getElem_mem _) hmem

/-- **The holes of a piece are its entrances, finitely many under bounded blocks.** -/
theorem finite_holes {V₀ : Set V} {n₀ : ℕ} (hB : G.HasBoundedBlocks V₀ n₀) (R : V)
    (ω : Sample G.Production) :
    (holes V₀ G.mult (tree (killedChildren V₀ G.mult) R ω)).Finite := by
  classical
  rw [holes_tree_killedChildren]
  refine ((Finset.range (n₀ + 2)).biUnion fun d => generation G.mult d R ω).finite_toSet.subset ?_
  rintro u ⟨he, hn⟩
  have h := length_le_of_entersAt hB he hn
  simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_Iio, Set.mem_iUnion, Finset.mem_coe,
    mem_generation, exists_prop]
  exact ⟨u.length, by omega, rfl, hn⟩

theorem mem_holeFinset_iff {V₀ : Set V} {n₀ : ℕ} (hB : G.HasBoundedBlocks V₀ n₀) {R : V}
    {ω : Sample G.Production} {u : Address V} :
    u ∈ holeFinset V₀ G.mult (tree (killedChildren V₀ G.mult) R ω) ↔
      EntersAt V₀ u ∧ IsNode G.mult R ω u := by
  rw [mem_holeFinset, holes_tree_killedChildren]
  exact ⟨fun h => h.2, fun h => ⟨by simpa [holes_tree_killedChildren] using finite_holes hB R ω,
    h⟩⟩

/-- **Finitely many (rule, delay) pairs**: under bounded blocks, the holes of every piece carry
labels in `V₀ × {0, …, n₀}`. -/
theorem mem_of_mem_support_pieceChildren {V₀ : Set V} {n₀ : ℕ} (hB : G.HasBoundedBlocks V₀ n₀)
    (R R' : V) (w : V × ℕ) (ω : Sample G.Production) {x : V × ℕ}
    (hx : x ∈ (pieceChildren V₀ G.mult (ruleDelay R') w
      (tree (killedChildren V₀ G.mult) R ω)).support) :
    x.1 ∈ V₀ ∧ x.2 ≤ n₀ := by
  classical
  have h := Finsupp.support_finsetSum hx
  simp only [Finset.mem_biUnion] at h
  obtain ⟨u, hu, hx⟩ := h
  have hx' := Finsupp.support_single_subset hx
  rw [Finset.mem_singleton] at hx'
  subst hx'
  obtain ⟨he, hn⟩ := (mem_holeFinset_iff hB).1 hu
  have hl := length_le_of_entersAt hB he hn
  exact ⟨he.typeAt_mem R', by simp only [ruleDelay]; omega⟩

/-- **Finitely many children**: with bounded blocks and at most `bd` references per production,
every piece has at most `Σ_{d ≤ n₀ + 1} bd ^ d` holes. -/
theorem degree_pieceChildren_le {V₀ : Set V} {n₀ : ℕ} (hB : G.HasBoundedBlocks V₀ n₀) {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (R : V) (ℓ : Address V → V × ℕ) (w : V × ℕ)
    (ω : Sample G.Production) :
    (pieceChildren V₀ G.mult ℓ w (tree (killedChildren V₀ G.mult) R ω)).degree ≤
      ∑ d ∈ Finset.range (n₀ + 2), bd ^ d := by
  classical
  rw [pieceChildren, map_sum]
  simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one]
  calc (holeFinset V₀ G.mult (tree (killedChildren V₀ G.mult) R ω)).card
      ≤ ((Finset.range (n₀ + 2)).biUnion fun d => generation G.mult d R ω).card := by
        refine Finset.card_le_card fun u hu => ?_
        obtain ⟨he, hn⟩ := (mem_holeFinset_iff hB).1 hu
        have h := length_le_of_entersAt hB he hn
        simp only [Finset.mem_biUnion, Finset.mem_range, mem_generation]
        exact ⟨u.length, by omega, rfl, hn⟩
    _ ≤ ∑ d ∈ Finset.range (n₀ + 2), (generation G.mult d R ω).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun d _ => card_generation_le_pow hbd d R ω

/-- **The (rule, delay) piece process of a law**: for every proper law `Q`, every core rule set
`V₀` and every start `s`, the tree of the pieces of the derivation tree cut at `V₀`, each hole
labelled by its rule and its delay, has the law of the marked branching process on
(rule, delay) pairs whose type-`(R, d)` marks are the pieces from `R` (the tree killed at `V₀`
under `Q`) and whose children are the holes by (rule, delay). -/
theorem treeLaw_ruleDelay [Countable V] (Q : G.ProperLaw) (V₀ : Set V) (s : V) :
    MarkedGaltonWatson.treeLaw (pieceChildren V₀ G.mult (ruleDelay s))
        (fun w => MarkedGaltonWatson.treeLaw (killedChildren V₀ G.mult) Q.productionMeasure w.1)
        (s, 0) =
      Q.productionArrayLaw.map (pieceTree V₀ G.mult Prod.fst (ruleDelay s) (s, 0)) :=
  treeLaw_pieceChildren Q.productionMeasure measurableChildren_mult (s, 0)

/-- The (rule, delay) label of an address ending in the slot `x` lies over `x.1`. -/
theorem fst_ruleDelay_append (s : V) (v : Address V) (x : V × ℕ) :
    (ruleDelay s (v ++ [x])).1 = x.1 := by
  simp only [ruleDelay, typeAt_append]
  rfl

/-- **Finishing is read on the (rule, delay) process**: under bounded blocks, the finishing
probability of a proper law `Q` from `s` is the extinction probability of its (rule, delay) piece
process from `(s, 0)`. -/
theorem extinctionVector_eq_ruleDelay [Countable V] {V₀ : Set V} {n₀ : ℕ}
    (hB : G.HasBoundedBlocks V₀ n₀) (Q : G.ProperLaw) (s : V) :
    G.extinctionVector Q.rows s =
      markArrayLaw (fun w : V × ℕ =>
          MarkedGaltonWatson.treeLaw (killedChildren V₀ G.mult) Q.productionMeasure w.1)
        (Extinct (pieceChildren V₀ G.mult (ruleDelay s)) (s, 0)) := by
  rw [← productionArrayLaw_extinct]
  exact (markArrayLaw_extinct_pieceChildren Q.productionMeasure measurableChildren_mult
    (κ := Prod.fst) (fst_ruleDelay_append s) (s, 0)
    (ae_of_all _ fun ω u _ _ => mem_extinct_killedChildren hB _ _)).symm

/-- **Bounded blocks give a finite-type, finite-support (rule, delay) process**: with bounded
blocks at `V₀` of depth at most `n₀` and at most `bd` references per production, every proper law
`Q` and start `s` give the marked branching process of (rule, delay) pairs of `treeLaw_ruleDelay`;
every piece is finite; the holes of every piece carry labels in `V₀ × {0, …, n₀}` and number at most
`Σ_{d ≤ n₀ + 1} bd ^ d`; and the finishing probability from `s` is the process's extinction
probability from `(s, 0)`. -/
theorem ruleDelay_process_of_hasBoundedBlocks [Countable V] {V₀ : Set V} {n₀ : ℕ}
    (hB : G.HasBoundedBlocks V₀ n₀) {bd : ℕ} (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw)
    (s : V) :
    MarkedGaltonWatson.treeLaw (pieceChildren V₀ G.mult (ruleDelay s))
        (fun w => MarkedGaltonWatson.treeLaw (killedChildren V₀ G.mult) Q.productionMeasure w.1)
        (s, 0) =
      Q.productionArrayLaw.map (pieceTree V₀ G.mult Prod.fst (ruleDelay s) (s, 0)) ∧
    (∀ R ω, ω ∈ Extinct (killedChildren V₀ G.mult) R) ∧
    (∀ R R' w ω, ∀ x ∈ (pieceChildren V₀ G.mult (ruleDelay R') w
      (tree (killedChildren V₀ G.mult) R ω)).support, x.1 ∈ V₀ ∧ x.2 ≤ n₀) ∧
    (∀ R R' w ω, (pieceChildren V₀ G.mult (ruleDelay R') w
      (tree (killedChildren V₀ G.mult) R ω)).degree ≤ ∑ d ∈ Finset.range (n₀ + 2), bd ^ d) ∧
    G.extinctionVector Q.rows s =
      markArrayLaw (fun w : V × ℕ =>
          MarkedGaltonWatson.treeLaw (killedChildren V₀ G.mult) Q.productionMeasure w.1)
        (Extinct (pieceChildren V₀ G.mult (ruleDelay s)) (s, 0)) :=
  ⟨treeLaw_ruleDelay Q V₀ s, mem_extinct_killedChildren hB,
    fun R R' w ω _ hx => mem_of_mem_support_pieceChildren hB R R' w ω hx,
    fun R R' w ω => degree_pieceChildren_le hB hbd R (ruleDelay R') w ω,
    extinctionVector_eq_ruleDelay hB Q s⟩

/-! ### The class where every rule has finitely many productions -/

/-- A skeleton with finitely many rules has bounded blocks at the set of all its rules. -/
theorem hasBoundedBlocks_univ [Finite V] (n₀ : ℕ) : G.HasBoundedBlocks Set.univ n₀ :=
  ⟨Set.toFinite _, fun _ hf => absurd (Set.mem_univ _) (hf 0 (Nat.zero_le _))⟩

/-- The rules reached from `R₀` by exactly `k` references, where every rule has finitely many
productions, are finitely many. -/
theorem finite_setOf_refsChain (hrow : G.HasFiniteProductions) (R₀ : V) (k : ℕ) :
    {R | ∃ g : ℕ → V, g 0 = R₀ ∧ g k = R ∧ ∀ j < k, G.Refs (g j) (g (j + 1))}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton R₀).subset ?_
    rintro R ⟨g, h0, hk, -⟩
    rw [Set.mem_singleton_iff, ← hk, h0]
  | succ k ih =>
    refine (ih.biUnion (t := fun R => {S | G.Refs R S}) fun R _ => ?_).subset ?_
    · have := hrow R
      refine (Set.finite_iUnion fun p : G.Production R => (G.mult R p).support.finite_toSet).subset
        ?_
      rintro S ⟨p, hp⟩
      exact Set.mem_iUnion.2 ⟨p, Finsupp.mem_support_iff.2 hp⟩
    · rintro R ⟨g, h0, hk, hr⟩
      exact Set.mem_biUnion ⟨g, h0, rfl, fun j hj => hr j (by omega)⟩
        (show G.Refs (g k) R from hk ▸ hr k (by omega))

/-- **Bounded blocks and finitely many rules**: a skeleton with finitely many productions at every
rule, bounded blocks at some `V₀`, and every rule reachable from a start `s` has finitely many
rules. -/
theorem finite_of_hasBoundedBlocks {V₀ : Set V} {n₀ : ℕ} (hB : G.HasBoundedBlocks V₀ n₀)
    (hrow : G.HasFiniteProductions) {s : V} (hs : ∀ R, G.Reach s R) : Finite V := by
  classical
  have claim : ∀ R, G.Reach s R → ∃ R₀ ∈ insert s V₀, ∃ k ≤ n₀ + 1, ∃ g : ℕ → V, g 0 = R₀ ∧
      g k = R ∧ (∀ j < k, G.Refs (g j) (g (j + 1))) ∧ ∀ j, 1 ≤ j → j ≤ k → g j ∉ V₀ := by
    intro R hR
    induction hR with
    | refl => exact ⟨s, Set.mem_insert _ _, 0, by omega, fun _ => s, rfl, rfl, by simp,
        fun j h1 h2 => by omega⟩
    | @tail R R' _ hRR' ih =>
      by_cases hR' : R' ∈ V₀
      · exact ⟨R', Set.mem_insert_of_mem _ hR', 0, by omega, fun _ => R', rfl, rfl, by simp,
          fun j h1 h2 => by omega⟩
      obtain ⟨R₀, hR₀, k, hk, g, h0, hgk, hr, hout⟩ := ih
      set g' : ℕ → V := fun j => if j ≤ k then g j else R' with hg'
      have hr' : ∀ j < k + 1, G.Refs (g' j) (g' (j + 1)) := fun j hj => by
        simp only [hg']
        by_cases hjk : j + 1 ≤ k
        · rw [if_pos (by omega), if_pos hjk]
          exact hr j (by omega)
        · rw [if_pos (by omega), if_neg hjk, show j = k by omega, hgk]
          exact hRR'
      have hout' : ∀ j, 1 ≤ j → j ≤ k + 1 → g' j ∉ V₀ := fun j h1 h2 => by
        simp only [hg']
        by_cases hjk : j ≤ k
        · rw [if_pos hjk]
          exact hout j h1 hjk
        · rw [if_neg hjk]
          exact hR'
      rcases Nat.lt_or_ge k (n₀ + 1) with hlt | hge
      · exact ⟨R₀, hR₀, k + 1, by omega, g', by simp [hg', h0], by simp [hg'], hr', hout'⟩
      · obtain ⟨j, hj, hn⟩ := hB.2 (fun j => g' (j + 1)) fun j hj => hout' (j + 1) (by omega)
          (by omega)
        exact absurd (hr' (j + 1) (by omega)) hn
  refine Set.finite_univ_iff.1 ((((hB.1.insert s).biUnion fun R₀ _ =>
    (Set.finite_lt_nat (n₀ + 2)).biUnion fun k _ =>
      finite_setOf_refsChain hrow R₀ k)).subset fun R _ => ?_)
  obtain ⟨R₀, hR₀, k, hk, g, h0, hgk, hr, -⟩ := claim R (hs R)
  exact Set.mem_biUnion hR₀ (Set.mem_biUnion (show k < n₀ + 2 by omega) ⟨g, h0, hgk, hr⟩)

/-- **With finitely many productions at every rule and every rule reachable from the start, bounded
blocks is finiteness**: such a skeleton has bounded blocks at some finite rule set exactly when it
has finitely many rules. -/
theorem finite_iff_exists_hasBoundedBlocks (hrow : G.HasFiniteProductions) {s : V}
    (hs : ∀ R, G.Reach s R) : Finite V ↔ ∃ V₀ n₀, G.HasBoundedBlocks V₀ n₀ :=
  ⟨fun _ => ⟨Set.univ, 0, hasBoundedBlocks_univ 0⟩,
    fun ⟨_, _, hB⟩ => finite_of_hasBoundedBlocks hB hrow hs⟩

end CountableSkeleton

end PricedGrammars
