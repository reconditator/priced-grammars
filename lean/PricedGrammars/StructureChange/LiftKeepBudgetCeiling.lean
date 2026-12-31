/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.LiftBudgetCeiling
import PricedGrammars.Pricing.ChargeCeilingBound
import PricedGrammars.Pricing.ChargeCeilingInvariance
import PricedGrammars.StructureChange.AddedProductions

/-!
# The ceiling of a block lift at every share vector, and a budget at the keep vector

Lifting a finite set `ℬ` of blocks into an admissible grammar `G` gives the skeleton `G[ℬ]`
(`BlockLift.liftGraph`). This file reads the charge ceiling on `G[ℬ]` at an arbitrary share
vector of `G[ℬ]`, and, over a budget of lifts, at the keep vector of a share vector `m` of `G`
(`BlockLift.liftKeepShares`: the old productions keep their shares `m`, each lifted production
enters at share one).

## Main results

* `BlockLift.liftGraph_chargeCeiling_of_isShareVector` — for `G` admissible from `s`, every finite
  fragment set `ℬ` and every share vector `m` of `G[ℬ]`: `ρ(M) ≤ κ(G[ℬ], m)` at every charge
  positive on every production and at the charge of every family holding the skeleton ticket,
  and `κ(G[ℬ], m) ≤ ρ_sel(G[ℬ], m) < 1`.
* `BlockLift.selectionBound_liftKeepShares_eq_of_liftSignature` — for a share vector `m` of `G`,
  lifts with equal signatures have equal selection bounds at their keep vectors.
* `BlockLift.finite_selectionBound_liftKeepShares` — for a share vector `m` of `G`, over the lifts
  by sets of at most `B` members the selection bound at the keep vector takes finitely many values.
* `BlockLift.budget_chargeCeiling_liftKeepShares` — for `G` admissible from `s`, a share vector
  `m` of `G` and a budget `B`: over the lifts by at most `B` blocks of derivations from `s` the
  selection bound at the keep vector has finitely many values and a largest `κ_B(G, m) < 1`,
  attained, which bounds `ρ(M)` at the keep vector of every such lift, at every positive charge
  and at every ticket-holding family's charge.

## Modeling decisions

* "Admissible" is `Skeleton.IsAdmissibleGrammar` at some charge `γ` of `G`; only its
  charge-free clauses (preconditioned at `s`, productive) are used, so the conclusions
  do not depend on `γ`. A family's charge on the lift is `BlockLift.liftFamilyCharge`.
* The keep vector is the `BlockLift.liftKeepShares`; it is a share vector of `G[ℬ]` when
  `m` is one of `G` (`BlockLift.isShareVector_liftKeepShares`). Only shares are chosen; the mean
  matrix reads the pricing output, which is never modified.
* The budget counts members of the block set (`ℬ.card ≤ B`); orders are unrestricted. Finiteness
  comes from the signature `BlockLift.liftSignature`: the selection bound reads the production
  counts, the shares and the referenced sets (`ChargeCeilingInvariance.ceiling_reads`), the keep
  vector gives every lifted production the same share, and a set of at most `B` members has
  signature values at most `B`.

## Scope

The ceiling at a share vector is the lifted skeleton's own at that vector: no ceiling uniform in the
share vector is claimed. The budget statement reads the keep vector of one fixed share vector `m` of
`G`; `κ_B(G, m)` depends on `m` and is not computed or bounded by an explicit expression in `B`. The
budget statements need `G` admissible and `m` a share vector of `G`.

## Tags

block lift, charge ceiling, selection bound, budget, keep vector
-/

@[expose] public section

namespace PricedGrammars

namespace BlockLift

open Skeleton ChargeCeilingBound

/-- **The charge ceiling of a lifted skeleton at a share vector.** Let `G` be admissible from `s` at
some charge. For every finite set `ℬ` of fragments and every share vector `m` of `G[ℬ]`: every
charge positive on every production has `ρ(M) ≤ κ(G[ℬ], m)`, `ρ(M)` the radius of the mean matrix at
that charge and `κ` the ceiling constant, so does the charge of every family holding the skeleton
ticket, and `κ(G[ℬ], m) ≤ ρ_sel(G[ℬ], m) < 1`, `ρ_sel` the selection bound. -/
theorem liftGraph_chargeCeiling_of_isShareVector {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (ℬ : BlockSet G) (m : (liftGraph G ℬ).ProdFun) (hm : (liftGraph G ℬ).IsShareVector m) :
    (∀ γ' : (liftGraph G ℬ).ProdFun, (liftGraph G ℬ).IsPositiveCharge γ' →
      Matrix.realRadius ((liftGraph G ℬ).ceilingMeanMatrix γ' m) ≤ (liftGraph G ℬ).ceilingConst m) ∧
    (∀ F : CostFamily V, F.HasSkeletonTicket →
      Matrix.realRadius ((liftGraph G ℬ).ceilingMeanMatrix (liftFamilyCharge G ℬ F) m) ≤
        (liftGraph G ℬ).ceilingConst m) ∧
    (liftGraph G ℬ).ceilingConst m ≤ (liftGraph G ℬ).selectionBound m ∧
    (liftGraph G ℬ).selectionBound m < 1 := by
  obtain ⟨hpre, hpr⟩ := liftGraph_isPreconditioned_productive G ℬ
    hadm.preconditioned hadm.productive
  obtain ⟨h1, h2, h3⟩ := chargeCeiling (liftGraph G ℬ) hpr m hm
  refine ⟨h1, fun F hF => h1 _ ?_, h2, h3⟩
  rw [liftFamilyCharge_eq]
  exact (hF.isAdmissibleGrammar hpre hpr).charge_pos

section Signature

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **Lifts with the same signature have the same selection bound at the keep vector** of a share
vector `m` of `G`. -/
theorem selectionBound_liftKeepShares_eq_of_liftSignature {m : G.ProdFun}
    (hm : G.IsShareVector m) {ℬ ℬ' : BlockSet G} (h : liftSignature G ℬ = liftSignature G ℬ') :
    (liftGraph G ℬ).selectionBound (liftKeepShares G ℬ m) =
      (liftGraph G ℬ').selectionBound (liftKeepShares G ℬ' m) := by
  let hf : ∀ R, blocksAt G ℬ R ≃ blocksAt G ℬ' R := fun R =>
    Equiv.ofFiberEquiv (f := fun β : blocksAt G ℬ R => frontierSupport G β.1)
      (g := fun β : blocksAt G ℬ' R => frontierSupport G β.1)
      fun T => Fintype.equivOfCardEq (congrFun (congrFun h R) T)
  let e : ∀ R, (liftGraph G ℬ).Production R ≃ (liftGraph G ℬ').Production R := fun R =>
    Equiv.sumCongr (Equiv.refl _) (hf R)
  have hmm : ∀ R (p : (liftGraph G ℬ).Production R),
      liftKeepShares G ℬ' m R (e R p) = liftKeepShares G ℬ m R p := by
    intro R p
    rcases p with p | β
    · exact (liftKeepShares_inl hm R p).trans (liftKeepShares_inl hm R p).symm
    · exact (liftKeepShares_inr hm R (hf R β)).trans (liftKeepShares_inr hm R β).symm
  refine (ChargeCeilingInvariance.ceiling_reads (liftGraph G ℬ) (liftGraph G ℬ') e
    (liftKeepShares G ℬ m) (liftKeepShares G ℬ' m) hmm).1 ?_
  intro R p S
  rcases p with p | β
  · exact Iff.rfl
  · have hmap : frontierSupport G (hf R β).1 = frontierSupport G β.1 :=
      Equiv.ofFiberEquiv_map (f := fun β : blocksAt G ℬ R => frontierSupport G β.1)
        (g := fun β : blocksAt G ℬ' R => frontierSupport G β.1)
        (fun T => Fintype.equivOfCardEq (congrFun (congrFun h R) T)) β
    change β.1.frontierMult S ≠ 0 ↔ (hf R β).1.frontierMult S ≠ 0
    have := congrArg (S ∈ ·) hmap
    simpa [frontierSupport, eq_comm] using this.symm

/-- **Lifts of at most `B` members have finitely many selection bounds at the keep vector** of a
share vector `m` of `G`. -/
theorem finite_selectionBound_liftKeepShares {m : G.ProdFun} (hm : G.IsShareVector m) (B : ℕ) :
    {x : ℝ | ∃ ℬ : BlockSet G, ℬ.card ≤ B ∧
      x = (liftGraph G ℬ).selectionBound (liftKeepShares G ℬ m)}.Finite := by
  classical
  let h : (V → Finset V → Fin (B + 1)) → ℝ := fun t =>
    if hex : ∃ ℬ : BlockSet G, ∀ R T, liftSignature G ℬ R T = t R T then
      (liftGraph G hex.choose).selectionBound (liftKeepShares G hex.choose m)
    else 0
  refine (Set.finite_range h).subset ?_
  rintro x ⟨ℬ, hB, rfl⟩
  have hle : ∀ R T, liftSignature G ℬ R T < B + 1 := fun R T =>
    Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans
      ((Fintype.card_coe _).le.trans ((card_blocksAt_le G ℬ R).trans hB)))
  let t : V → Finset V → Fin (B + 1) := fun R T => ⟨liftSignature G ℬ R T, hle R T⟩
  have hex : ∃ ℬ' : BlockSet G, ∀ R T, liftSignature G ℬ' R T = t R T := ⟨ℬ, fun _ _ => rfl⟩
  refine ⟨t, ?_⟩
  simp only [h, dif_pos hex]
  refine selectionBound_liftKeepShares_eq_of_liftSignature G hm ?_
  funext R T
  exact (hex.choose_spec R T).trans rfl

end Signature

/-- **A finite budget keeps one ceiling at the keep vector.** Let `G` be admissible from `s` at
some charge and `m` a share vector of `G`. Over the lifts of `G` by at most `B` blocks of its
derivations from `s`, whatever their orders, the selection bound at the keep vector of `m` takes
finitely many values; the largest, `κ_B(G, m) < 1`, is attained by one of them and bounds the
radius of the mean matrix at the keep vector of every such lift, at every charge positive on every
production and at the charge of every family holding the skeleton ticket. -/
theorem budget_chargeCeiling_liftKeepShares {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (B : ℕ) :
    {x : ℝ | ∃ ℬ : BlockSet G, ℬ.card ≤ B ∧ IsBlocksOf G ℬ (Set.univ : Set (G.Derivation s)) ∧
        x = (liftGraph G ℬ).selectionBound (liftKeepShares G ℬ m)}.Finite ∧
    ∃ κ : ℝ, κ < 1 ∧
      (∃ ℬ : BlockSet G, ℬ.card ≤ B ∧ IsBlocksOf G ℬ (Set.univ : Set (G.Derivation s)) ∧
        (liftGraph G ℬ).selectionBound (liftKeepShares G ℬ m) = κ) ∧
      ∀ ℬ : BlockSet G, ℬ.card ≤ B → IsBlocksOf G ℬ (Set.univ : Set (G.Derivation s)) →
        (liftGraph G ℬ).selectionBound (liftKeepShares G ℬ m) ≤ κ ∧
        (∀ γ' : (liftGraph G ℬ).ProdFun, (liftGraph G ℬ).IsPositiveCharge γ' →
          Matrix.realRadius ((liftGraph G ℬ).ceilingMeanMatrix γ' (liftKeepShares G ℬ m)) ≤ κ) ∧
        ∀ F : CostFamily V, F.HasSkeletonTicket →
          Matrix.realRadius ((liftGraph G ℬ).ceilingMeanMatrix (liftFamilyCharge G ℬ F)
            (liftKeepShares G ℬ m)) ≤ κ := by
  set X := {x : ℝ | ∃ ℬ : BlockSet G, ℬ.card ≤ B ∧
    IsBlocksOf G ℬ (Set.univ : Set (G.Derivation s)) ∧
      x = (liftGraph G ℬ).selectionBound (liftKeepShares G ℬ m)}
  have hfin : X.Finite := (finite_selectionBound_liftKeepShares G hm B).subset
    fun x ⟨ℬ, hB, _, hx⟩ => ⟨ℬ, hB, hx⟩
  have hne : X.Nonempty :=
    ⟨_, ∅, Nat.zero_le B, fun β hβ => absurd hβ (Finset.notMem_empty β), rfl⟩
  have hceil := fun ℬ : BlockSet G => liftGraph_chargeCeiling_of_isShareVector G s γ hadm ℬ
    (liftKeepShares G ℬ m) (isShareVector_liftKeepShares ℬ hm.1)
  refine ⟨hfin, sSup X, ?_, ?_, fun ℬ hB hℬ => ?_⟩
  · obtain ⟨ℬ, -, -, hx⟩ := hne.csSup_mem hfin
    rw [hx]
    exact (hceil ℬ).2.2.2
  · obtain ⟨ℬ, hB, hℬ, hx⟩ := hne.csSup_mem hfin
    exact ⟨ℬ, hB, hℬ, hx.symm⟩
  · have hle : (liftGraph G ℬ).selectionBound (liftKeepShares G ℬ m) ≤ sSup X :=
      le_csSup hfin.bddAbove ⟨ℬ, hB, hℬ, rfl⟩
    obtain ⟨h1, h2, h3, -⟩ := hceil ℬ
    exact ⟨hle, fun γ' hγ' => (h1 γ' hγ').trans (h3.trans hle),
      fun F hF => (h2 F hF).trans (h3.trans hle)⟩

end BlockLift

end PricedGrammars
