/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.Duplication
import PricedGrammars.StructureChange.ReplicatingDuplication

/-!
# Twins merged: the inverse duplication must read the copy

Two twin rules `A → ⟨A⟩ | t` and `B → ⟨B⟩ | t` under a start `s → ⟨A⟩⟨B⟩` merge by a
bisimulation merge onto `[A] → ⟨[A]⟩ | t` under `s → ⟨[A]⟩⟨[A]⟩`. Duplicating `[A]` back must send
the self-occurrence of `[A]`, read in each copy, to that copy itself. An assignment that does not
read the copy (a split) sends it to the same copy in every copy, so at most one copy references
itself, while the twin skeleton has two self-referencing rules: no split of the merged rule is
isomorphic to the twin skeleton, for any merge of the twins and any copy set.

So the inverse duplication in the round trip `Merge.merge_duplicate_keep_pricing` must read the
copy: no split can take its place.

## Main definitions

* `TwinMergeWitness.twinGraph` — the twin skeleton on three rules.
* `TwinMergeWitness.mergedGraph` — the merged skeleton on two rules.
* `TwinMergeWitness.twinMerge` — the merge of the twins, a `Merge`.
* `GrammarCoarsening.Coarsening.ofRefCount` — a coarsening built from a rule map and production
  maps under which every coarse multiplicity counts the fine references over its rule.
* `TwinMergeWitness.twinShares` — disagreeing shares on the twin skeleton: `(3/2, 1/2)` on `A`,
  `(1/2, 3/2)` on `B`, `1` on the start's production.

## Main results

* `TwinMergeWitness.twinMerge_isBisimulation`, `TwinMergeWitness.twinMerge_vmap_eq_iff` — the
  merge is a bisimulation fusing exactly the twins.
* `TwinMergeWitness.isEmpty_iso_duplicate_of_isSplit` — **no split of a rule of a grammar with
  one other rule is isomorphic to the twin skeleton**.
* `TwinMergeWitness.twin_split_witness` — the witness statement: the twins merge by a
  bisimulation merge, and no split of the merged rule of any merge fusing exactly the twins
  returns the twin skeleton.
* `TwinMergeWitness.twinShares_isShareVector` — the disagreeing shares are a share vector.

That a production of a duplicated grammar has as many references as the production it copies
(`Skeleton.sum_duplicate_mult`) is proved in
`PricedGrammars.StructureChange.ReplicatingDuplication`.

## Modeling decisions

* **Counting self-references.** An isomorphism matches rules with a self-referencing production
  and matches the numbers of productions and of references; these three counts decide the
  impossibility, with no reading of the merge's reference bijections.
* **The coarsening from reference counts.** The reference bijection of the witness merge is
  assembled fiber by fiber from equal cardinalities (`Equiv.ofFiberEquiv`), so the concrete merge
  is checked by finite computation on its multiplicities.

## Scope

Apart from the construction `PricedGrammars.GrammarCoarsening.Coarsening.ofRefCount`
and the impossibility below,
this module is a witness: a hand-built skeleton showing that the inverse duplication in
`PricedGrammars.Merge.merge_duplicate_keep_pricing` cannot be replaced by a split; nothing
else here is a result about every admissible grammar.

One concrete skeleton and its merge, and one share vector on it (`twinShares`), about which this
file states only that it is a share vector; no pricing is read here. The impossibility is proved for
every grammar on which the merged rule has a single other rule, which covers every merge fusing
exactly the twins; nothing is said about duplications that read the copy (the one that names each
occurrence's member returns the twins, by the general inverse of a bisimulation merge,
`Merge.inverseDuplicationIso`).

## Tags

witness, twins, split, duplication, bisimulation merge, copy-aware assignment
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GrammarCoarsening

namespace Coarsening

variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V']
variable {G : Skeleton V} {G' : Skeleton V'}

/-- **A coarsening from reference counts**: a rule map and production maps under which every
coarse multiplicity counts the fine references whose rule lies over it; the reference bijection is
assembled fiber by fiber. -/
noncomputable def ofRefCount (vmap : V' → V) (emap : ∀ R' : V', G'.Production R' → G.Production
    (vmap R'))
    (hcount : ∀ (R' : V') (p' : G'.Production R') (T : V),
      G.mult (vmap R') (emap R' p') T =
        Fintype.card {w : Σ S' : V', Fin (G'.mult R' p' S') // vmap w.1 = T}) :
    Coarsening G' G where
  vmap := vmap
  emap := emap
  ref R' p' := Equiv.ofFiberEquiv (f := fun z : Σ S : V, Fin (G.mult (vmap R') (emap R' p') S) =>
      z.1) (g := fun w : Σ S' : V', Fin (G'.mult R' p' S') => vmap w.1) fun T =>
    Fintype.equivOfCardEq (by rw [SplitGrammar.card_refAt, hcount])
  ref_fst R' p' z := Equiv.ofFiberEquiv_map
    (f := fun z : Σ S : V, Fin (G.mult (vmap R') (emap R' p') S) => z.1)
    (g := fun w : Σ S' : V', Fin (G'.mult R' p' S') => vmap w.1) _ z

end Coarsening

end GrammarCoarsening

namespace Skeleton

open SplitGrammar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {F : Type*} [Fintype F] [DecidableEq F]

end Skeleton

namespace TwinMergeWitness

open Skeleton GrammarCoarsening SplitGrammar

/-- **The twin skeleton**: rules `s = 0`, `A = 1`, `B = 2`; `s → ⟨A⟩⟨B⟩` (one production),
`A → ⟨A⟩ | t` and `B → ⟨B⟩ | t` (production `0` the self-reference, production `1` terminal). -/
def twinGraph : Skeleton (Fin 3) where
  Production R := Fin (if R = 0 then 1 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if S = 1 ∨ S = 2 then 1 else 0)
    else if p.val = 0 then (if S = R then 1 else 0) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The merged skeleton**: rules `s = 0` and `[A] = 1`; `s → ⟨[A]⟩⟨[A]⟩`, and
`[A] → ⟨[A]⟩ | t`. -/
def mergedGraph : Skeleton (Fin 2) where
  Production T := Fin (if T = 0 then 1 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult T q S :=
    if T = 0 then (if S = 1 then 2 else 0)
    else if q.val = 0 then (if S = 1 then 1 else 0) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The rule map of the merge of the twins: the start to the start, both twins to the merged rule.
-/
def twinMap (R : Fin 3) : Fin 2 := if R = 0 then 0 else 1

/-- The production counts of a rule of the twin skeleton and of its image in the merged skeleton
agree. -/
theorem twinProduction_eq (R : Fin 3) :
    (if R = 0 then 1 else 2) = (if twinMap R = 0 then 1 else 2) := by
  fin_cases R <;> rfl

/-- The production map of the merge of the twins, from the twin skeleton to the merged skeleton: a
production is sent to the production of the same index. -/
def twinProductionMap (R : Fin 3) : twinGraph.Production R ≃ mergedGraph.Production (twinMap R) :=
  finCongr (twinProduction_eq R)

/-- **The merge of the twins** as a coarsening of the twin skeleton onto the merged skeleton. -/
noncomputable def twinCoarsening : Coarsening twinGraph mergedGraph :=
  Coarsening.ofRefCount twinMap (fun R p => twinProductionMap R p) (by decide)

/-- **The merge of the twins**, from the twin skeleton at its start onto the merged skeleton. -/
noncomputable def twinMerge : Merge twinGraph 0 mergedGraph where
  toCoarsening := twinCoarsening
  vmap_surjective := by
    change Function.Surjective twinMap
    decide
  start_fiber := by
    change ∀ R, twinMap R = twinMap 0 → R = 0
    decide
  emap_onto A q := by
    fin_cases A
    · exact ⟨0, (twinProductionMap 0).symm q,
        congrArg (Sigma.mk _) ((twinProductionMap 0).apply_symm_apply q)⟩
    · exact ⟨1, (twinProductionMap 1).symm q,
        congrArg (Sigma.mk _) ((twinProductionMap 1).apply_symm_apply q)⟩

/-- **The merge of the twins is a bisimulation merge.** -/
theorem twinMerge_isBisimulation : twinMerge.IsBisimulation := fun R =>
  (twinProductionMap R).bijective

/-- **The merge of the twins fuses exactly the twins.** -/
theorem twinMerge_vmap_eq_iff (R S : Fin 3) :
    twinMerge.vmap R = twinMerge.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)) := by
  change twinMap R = twinMap S ↔ _
  revert R S
  decide

/-- **No split of a rule of a grammar with one other rule is isomorphic to the twin skeleton.**
Copies of the duplicated rule all carry its production list, so an isomorphism must send both
twins to copies; each twin references itself, so each of the two copies must reference itself;
but the duplicated rule has a single reference to itself in the production matching the
self-reference, and an assignment that does not read the copy sends that reference to the same
copy in every copy. -/
theorem isEmpty_iso_duplicate_of_isSplit {U : Type} [Fintype U] [DecidableEq U]
    (H : Skeleton U) (A' : U) (hU : ∀ u u' : U, u ≠ A' → u' ≠ A' → u = u')
    (F : Type) [Fintype F] [DecidableEq F]
    (featOut : ∀ (R : U) (p : H.Production R), (Σ S : U, Fin (H.mult R p S)) → F)
    (featSelf : ∀ p : H.Production A', (Σ S : U, Fin (H.mult A' p S)) → F → F)
    (hsplit : IsSplit A' featSelf) :
    IsEmpty (GrammarIso.Iso twinGraph (H.duplicate A' F featOut featSelf)) := by
  refine ⟨fun φ => ?_⟩
  -- production counts
  have hn : ∀ R : Fin 3,
      (H.duplicate A' F featOut featSelf).n (φ.vmap R) = twinGraph.n R := fun R =>
    (Fintype.card_congr (φ.emap R)).symm
  have hn0 : twinGraph.n 0 = 1 := rfl
  have hcopy : ∀ j : F, (H.duplicate A' F featOut featSelf).n (Sum.inr j) = H.n A' := fun _ =>
    rfl
  -- at most one rule of the duplicated alphabet is not a copy
  have hinl : ∀ R R' : Fin 3, ∀ (u : {u : U // u ≠ A'}) (u' : {u : U // u ≠ A'}),
      φ.vmap R = Sum.inl u → φ.vmap R' = Sum.inl u' → R = R' := by
    intro R R' u u' hR hR'
    have huu : u = u' := Subtype.ext (hU u.1 u'.1 u.2 u'.2)
    subst huu
    exact φ.vmap.injective (hR.trans hR'.symm)
  -- the twins are sent to copies
  have hcase : ∀ (R : Fin 3), R ≠ 0 → ∃ j : F, φ.vmap R = Sum.inr j := by
    intro R hR0
    rcases hR : φ.vmap R with u | j
    · exfalso
      obtain ⟨R', hR'R, hR'0⟩ : ∃ R' : Fin 3, R' ≠ R ∧ R' ≠ 0 := by
        fin_cases R
        · exact absurd rfl hR0
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
      rcases h0 : φ.vmap 0 with u0 | j0
      · exact hR0 (hinl R 0 u u0 hR h0)
      rcases hR' : φ.vmap R' with u' | j'
      · exact hR'R (hinl R' R u' u hR' hR)
      have e0 := hn 0
      have e' := hn R'
      rw [h0, hcopy] at e0
      rw [hR', hcopy] at e'
      have : twinGraph.n R' = 1 := (e'.symm.trans e0).trans hn0
      revert this hR'0
      fin_cases R' <;> decide
    · exact ⟨j, rfl⟩
  obtain ⟨j, hj⟩ := hcase 1 (by decide)
  obtain ⟨k, hk⟩ := hcase 2 (by decide)
  have hjk : j ≠ k := fun h => by
    subst h
    exact absurd (φ.vmap.injective (hj.trans hk.symm)) (by decide)
  -- each twin's copy references itself through a reference to the duplicated rule
  have hself : ∀ (R : Fin 3) (i : F), R ≠ 0 → φ.vmap R = Sum.inr i →
      ∃ (q : H.Production A') (x : Σ S : U, Fin (H.mult A' q S)), x.1 = A' ∧ featSelf q x i = i
          := by
    intro R i hR0 hRi
    have hm : ∃ q : (H.duplicate A' F featOut featSelf).Production (φ.vmap R),
        (H.duplicate A' F featOut featSelf).mult (φ.vmap R) q (φ.vmap R) ≠ 0 := by
      refine ⟨φ.emap R ⟨0, by split <;> decide⟩, ?_⟩
      have hmR := φ.mult_eq R ⟨0, by split <;> decide⟩ R
      rw [hmR]
      revert hR0
      fin_cases R <;> decide
    rw [hRi] at hm
    obtain ⟨q, hq⟩ := hm
    have hq' := (duplicate_mult_inr_of_inr H A' featOut featSelf i q i) ▸ hq
    obtain ⟨⟨x, hx1, hx2⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hq')
    exact ⟨q, x, hx1, hx2⟩
  obtain ⟨q, x, hx1, hx2⟩ := hself 1 j (by decide) hj
  obtain ⟨q', x', hx1', hx2'⟩ := hself 2 k (by decide) hk
  -- the productions of the duplicated rule, matched with a twin's, with their reference counts
  have hQ : ∃ e : twinGraph.Production 1 ≃ (H.duplicate A' F featOut featSelf).Production (φ.vmap
      1),
      ∀ p, ∑ Y, (H.duplicate A' F featOut featSelf).mult (φ.vmap 1) (e p) Y =
        ∑ S, twinGraph.mult 1 p S := by
    refine ⟨φ.emap 1, fun p => ?_⟩
    rw [← Fintype.sum_equiv φ.vmap
      (fun S => (H.duplicate A' F featOut featSelf).mult (φ.vmap 1) (φ.emap 1 p) (φ.vmap S)) _
      fun _ => rfl]
    exact Finset.sum_congr rfl fun S _ => φ.mult_eq 1 p S
  rw [hj] at hQ
  obtain ⟨e, he⟩ := hQ
  have htw : ∀ p : twinGraph.Production 1,
      ∑ S, twinGraph.mult 1 p S = if Fin.val p = 0 then 1 else 0 := by decide
  have hr : ∀ r : H.Production A', ∑ T, H.mult A' r T = if Fin.val (e.symm r) = 0
      then 1 else 0 := by
    intro r
    have h := (sum_duplicate_mult A' featOut featSelf (Sum.inr j) (e (e.symm r))).symm.trans
      (he (e.symm r))
    rw [htw] at h
    have hrr : e (e.symm r) = r := e.apply_symm_apply r
    rw [hrr] at h
    exact h
  -- a production of the duplicated rule with a reference has a single one
  have href : ∀ (r : H.Production A') (_ : Σ S : U, Fin (H.mult A' r S)),
      Fin.val (e.symm r) = 0 ∧ ∑ T, H.mult A' r T = 1 := by
    intro r y
    have hy : 0 < ∑ T, H.mult A' r T :=
      lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) y.2.isLt)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y.1))
    rw [hr] at hy ⊢
    by_cases h0 : Fin.val (e.symm r) = 0
    · exact ⟨h0, if_pos h0⟩
    · rw [if_neg h0] at hy
      exact absurd hy (lt_irrefl 0)
  obtain ⟨hq0, hq1⟩ := href q x
  obtain ⟨hq0', -⟩ := href q' x'
  have hqq : q = q' := e.symm.injective (Fin.ext (hq0.trans hq0'.symm))
  subst hqq
  have hsub : Subsingleton (Σ S : U, Fin (H.mult A' q S)) := by
    rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [hq1]
  have hxx : x = x' := Subsingleton.elim x x'
  subst hxx
  exact hjk (hx2.symm.trans ((hsplit q x j k).trans hx2'))


/-- **The twins witness that the inverse duplication must read the copy.** The twins merge by a
bisimulation merge fusing exactly the twins; and for every merge of the twins fusing exactly the
twins, no split of the merged rule — for any copy set and any assignment not reading the copy —
is isomorphic to the twin skeleton. -/
theorem twin_split_witness :
    (∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : Skeleton U)
      (μ : Merge twinGraph 0 H),
      (∀ R S : Fin 3, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) ∧
      μ.IsBisimulation) ∧
    ∀ {U : Type} [Fintype U] [DecidableEq U] (H : Skeleton U)
      (μ : Merge twinGraph 0 H),
      (∀ R S : Fin 3, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) →
        ∀ (F : Type) [Fintype F] [DecidableEq F]
          (featOut : ∀ (R : U) (p : H.Production R), (Σ S : U, Fin (H.mult R p S)) → F)
          (featSelf : ∀ p : H.Production (μ.vmap 1),
            (Σ S : U, Fin (H.mult (μ.vmap 1) p S)) → F → F),
          IsSplit (μ.vmap 1) featSelf →
            IsEmpty (GrammarIso.Iso twinGraph (H.duplicate (μ.vmap 1) F featOut featSelf)) := by
  refine ⟨⟨Fin 2, inferInstance, inferInstance, mergedGraph, twinMerge, twinMerge_vmap_eq_iff,
    twinMerge_isBisimulation⟩, ?_⟩
  intro U _ _ H μ hpat F _ _ featOut featSelf hsplit
  refine isEmpty_iso_duplicate_of_isSplit H (μ.vmap 1) (fun u u' hu hu' => ?_) F featOut
    featSelf hsplit
  have h0 : ∀ v : U, v ≠ μ.vmap 1 → v = μ.vmap 0 := by
    intro v hv
    obtain ⟨R, rfl⟩ := μ.vmap_surjective v
    have h12 : μ.vmap 2 = μ.vmap 1 := (hpat 2 1).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
    fin_cases R
    · rfl
    · exact absurd rfl hv
    · exact absurd h12 hv
  rw [h0 u hu, h0 u' hu']

/-- **Disagreeing shares on the twin skeleton**: `(3/2, 1/2)` on `A = 1`, `(1/2, 3/2)` on `B = 2`,
and `1` on the start's one production. -/
noncomputable def twinShares : PricedGrammars.TwinMergeWitness.twinGraph.ProdFun :=
    fun R p =>
  if R = 1 then (if p.val = 0 then 3 / 2 else 1 / 2)
  else if R = 2 then (if p.val = 0 then 1 / 2 else 3 / 2) else 1

/-- The disagreeing shares on the twin skeleton are a share vector. -/
theorem twinShares_isShareVector : PricedGrammars.TwinMergeWitness.twinGraph.IsShareVector
    PricedGrammars.TwinMergeWitness.twinShares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold twinShares
    split <;> (try split) <;> (try split) <;> norm_num
  · fin_cases R
    · change ∑ _p : Fin 1, (1 : ℝ) = ((Fintype.card (Fin 1) : ℕ) : ℝ)
      simp
    · change ∑ p : Fin 2, (if p.val = 0 then (3 / 2 : ℝ) else 1 / 2) =
        ((Fintype.card (Fin 2) : ℕ) : ℝ)
      rw [Fin.sum_univ_two]
      norm_num
    · change ∑ p : Fin 2, (if p.val = 0 then (1 / 2 : ℝ) else 3 / 2) =
        ((Fintype.card (Fin 2) : ℕ) : ℝ)
      rw [Fin.sum_univ_two]
      norm_num

end TwinMergeWitness

end PricedGrammars
