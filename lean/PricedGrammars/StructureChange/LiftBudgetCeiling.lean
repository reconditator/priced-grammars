/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.ChargeCeiling
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.StructureChange.LiftBaseLawWitness
public import PricedGrammars.StructureChange.LiftCharge
public import PricedGrammars.StructureChange.LiftKeepsStructure
import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
import PricedGrammars.Pricing.ChargeCeilingBound
import PricedGrammars.Pricing.ChargeCeilingInvariance
import PricedGrammars.Pricing.OneReferenceCeiling
import PricedGrammars.StructureChange.AddedProductions
import PricedGrammars.StructureChange.LiftLaw

/-!
# The ceiling of a block lift, under a budget and without one

Lifting a finite set `ℬ` of blocks into an admissible grammar `G` gives the skeleton `G[ℬ]`
(`BlockLift.liftGraph`). This file reads the charge ceiling on `G[ℬ]` at equal shares: the
radius `ρ(M)` of the mean matrix of the pricing output at the from-zero solve
(`Skeleton.ceilingMeanMatrix`), the ceiling constant `κ` (`Skeleton.ceilingConst`)
and the selection bound `ρ_sel` (`Skeleton.selectionBound`). On one lift the ceiling holds
with `ρ_sel < 1`; over all lifts by at most `B` blocks the selection bound takes finitely many
values, so one ceiling below one serves the whole budget; without a budget no ceiling below one
holds, as the chain lifts of the one-rule cyclic grammar `s → ⟨s⟩ | e` show.

## Main definitions

* `BlockLift.frontierSupport` — the rules a fragment's frontier references.
* `BlockLift.liftSignature` — per rule and per set of rules, the number of blocks of `ℬ` rooted at
  the rule whose frontier references exactly that set.
* `BlockLift.stayChain` — the chain block of order `k` on the one-rule cyclic grammar
  `BlockLift.stayWitness`.
* `BlockLift.stayChainBlocks` — the chain blocks of orders `2, …, L`.

## Main results

* `BlockLift.liftGraph_chargeCeiling` — for `G` admissible from `s` and every finite fragment set
  `ℬ`, at equal shares on `G[ℬ]`: `ρ(M) ≤ κ` at every charge positive on every production and at
  the charge of every family holding the skeleton ticket, and `κ ≤ ρ_sel < 1`.
* `BlockLift.selectionBound_liftGraph_eq_of_liftSignature` — lifts of the same `G` with equal
  signatures have equal selection bounds at equal shares.
* `BlockLift.finite_selectionBound_liftGraph` — over the lifts by sets of at most `B` members the
  selection bound at equal shares takes finitely many values (no hypothesis on `G`).
* `BlockLift.budget_chargeCeiling` — for `G` admissible from `s` and every budget `B`, over the
  lifts by at most `B` blocks of derivations from `s` the selection bound at equal shares has
  finitely many values and a largest `κ_B < 1`, attained, which bounds `ρ(M)` of every such lift at
  every positive charge and at every ticket-holding family's charge.
* `BlockLift.selectionBound_unit_eq`, `BlockLift.ceilingConst_unit_eq` — on a one-rule skeleton
  the selection bound at equal shares is the fraction of productions referencing the rule; when the
  skeleton is productive, so is the ceiling constant.
* `BlockLift.le_realRadius_ceilingMeanMatrix_unit` — on a productive one-rule skeleton the radius at
  the charge `t` on the productions referencing nothing and `1` elsewhere is at least `(1 − 1/t)`
  times that fraction, for every `t ≥ 1`.
* `BlockLift.stayChainBlocks_ceiling`, `BlockLift.stayChain_noCeiling`,
  `BlockLift.stayChain_noCeiling_of_eq` — witness: on
  `s → ⟨s⟩ | e` the chain lift of orders `2, …, L` (`L ≥ 1`) has `L` stays, and its selection bound
  and ceiling constant at equal shares are both `L/(L + 1)`; so for every `c < 1` some lift by
  blocks of derivations has selection bound above `c`.

## Modeling decisions

* The lifted skeleton is `BlockLift.liftGraph`, at every finite fragment set; members of order
  below two are dropped by `BlockLift.blocksAt`. A family's charge on the lift is
  `BlockLift.liftFamilyCharge`. The share vector is `Skeleton.equalShares` throughout.
* "Admissible" is `Skeleton.IsAdmissibleGrammar` at some charge `γ` of `G`; only its
  charge-free clauses (preconditioned at `s`, productive) are used, so the conclusions do
  not depend on `γ`.
* The budget counts members of the block set (`ℬ.card ≤ B`); orders are unrestricted. Finiteness
  comes from the signature: the selection bound reads the production counts and the referenced
  sets only (`ChargeCeilingInvariance.ceiling_reads`), and a set of at most `B` members has
  signature values at most `B`.
* The ceiling constant is a real supremum over charges; on the one-rule skeleton it is approached
  from below as the charge of the productions referencing nothing grows. Its value there is the case
  of one rule of `Skeleton.ceilingConst_eq_selectionBound`. Only charges and shares are chosen; the
  mean matrix reads the pricing output, which is never modified.

## Scope

The single-lift and budget statements need `G` admissible, and the budget statement reads the
selection bound at equal shares only; it does not compute `κ_B` or bound it by an explicit
expression in `B`. The one-rule results are tools for the witness. The witness shows that no ceiling
below one holds over all lifts of one grammar; it states nothing about the radius at any fixed
charge.

## Tags

block lift, charge ceiling, selection bound, budget, witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

open Skeleton ChargeCeilingBound

/-! ### The ceiling of one lift -/

/-- **The charge ceiling of a lifted skeleton.** Let `G` be admissible from `s` at some charge. For
every finite set `ℬ` of fragments, at equal shares on `G[ℬ]`: every charge positive on every
production has `ρ(M) ≤ κ(G[ℬ])`, `ρ(M)` the radius of the mean matrix at that charge and `κ` the
ceiling constant, so does the charge of every family holding the skeleton ticket, and
`κ(G[ℬ]) ≤ ρ_sel(G[ℬ]) < 1`, `ρ_sel` the selection bound. -/
theorem liftGraph_chargeCeiling {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (ℬ : BlockSet G) :
    (∀ γ' : (liftGraph G ℬ).ProdFun, (liftGraph G ℬ).IsPositiveCharge γ' →
      Matrix.realRadius ((liftGraph G ℬ).ceilingMeanMatrix γ' (liftGraph G ℬ).equalShares) ≤
        (liftGraph G ℬ).ceilingConst (liftGraph G ℬ).equalShares) ∧
    (∀ F : CostFamily V, F.HasSkeletonTicket →
      Matrix.realRadius ((liftGraph G ℬ).ceilingMeanMatrix (liftFamilyCharge G ℬ F)
          (liftGraph G ℬ).equalShares) ≤
        (liftGraph G ℬ).ceilingConst (liftGraph G ℬ).equalShares) ∧
    (liftGraph G ℬ).ceilingConst (liftGraph G ℬ).equalShares ≤
      (liftGraph G ℬ).selectionBound (liftGraph G ℬ).equalShares ∧
    (liftGraph G ℬ).selectionBound (liftGraph G ℬ).equalShares < 1 := by
  obtain ⟨hpre, hpr⟩ := liftGraph_isPreconditioned_productive G ℬ
    hadm.preconditioned hadm.productive
  obtain ⟨h1, h2, h3⟩ := chargeCeiling_equalShares (liftGraph G ℬ) hpr
  refine ⟨h1, fun F hF => h1 _ ?_, h2, h3⟩
  rw [liftFamilyCharge_eq]
  exact (hF.isAdmissibleGrammar hpre hpr).charge_pos

/-! ### What the selection bound of a lift reads -/

section Signature

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- The **referenced set of a fragment**: the rules its frontier references. -/
noncomputable def frontierSupport {R : V} (β : Fragment G R) : Finset V :=
  Finset.univ.filter fun S => β.frontierMult S ≠ 0

/-- The **signature of a block set**: at each rule `R` and each set `T` of rules, the number of
blocks of `ℬ` rooted at `R` whose frontier references exactly the rules of `T`. -/
noncomputable def liftSignature (ℬ : BlockSet G) (R : V) (T : Finset V) : ℕ :=
  Fintype.card {β : blocksAt G ℬ R // frontierSupport G β.1 = T}

/-- **Lifts with the same signature have the same selection bound** at equal shares. -/
theorem selectionBound_liftGraph_eq_of_liftSignature {ℬ ℬ' : BlockSet G}
    (h : liftSignature G ℬ = liftSignature G ℬ') :
    (liftGraph G ℬ).selectionBound (liftGraph G ℬ).equalShares =
      (liftGraph G ℬ').selectionBound (liftGraph G ℬ').equalShares := by
  let hf : ∀ R, blocksAt G ℬ R ≃ blocksAt G ℬ' R := fun R =>
    Equiv.ofFiberEquiv (f := fun β : blocksAt G ℬ R => frontierSupport G β.1)
      (g := fun β : blocksAt G ℬ' R => frontierSupport G β.1)
      fun T => Fintype.equivOfCardEq (congrFun (congrFun h R) T)
  let e : ∀ R, (liftGraph G ℬ).Production R ≃ (liftGraph G ℬ').Production R := fun R =>
    Equiv.sumCongr (Equiv.refl _) (hf R)
  have hmm : ∀ R (p : (liftGraph G ℬ).Production R),
      (liftGraph G ℬ').equalShares R (e R p) = (liftGraph G ℬ).equalShares R p :=
    fun _ _ => rfl
  refine (ChargeCeilingInvariance.ceiling_reads (liftGraph G ℬ) (liftGraph G ℬ') e
    (liftGraph G ℬ).equalShares (liftGraph G ℬ').equalShares hmm).1 ?_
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

/-- **Lifts of at most `B` members have finitely many selection bounds** at equal shares. -/
theorem finite_selectionBound_liftGraph (B : ℕ) :
    {x : ℝ | ∃ ℬ : BlockSet G, ℬ.card ≤ B ∧
      x = (liftGraph G ℬ).selectionBound (liftGraph G ℬ).equalShares}.Finite := by
  classical
  let h : (V → Finset V → Fin (B + 1)) → ℝ := fun t =>
    if hex : ∃ ℬ : BlockSet G, ∀ R T, liftSignature G ℬ R T = t R T then
      (liftGraph G hex.choose).selectionBound (liftGraph G hex.choose).equalShares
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
  refine selectionBound_liftGraph_eq_of_liftSignature G ?_
  funext R T
  exact (hex.choose_spec R T).trans rfl

end Signature

/-! ### One ceiling for a budget -/

/-- **A finite budget keeps one ceiling.** Let `G` be admissible from `s` at some charge. Over the
lifts of `G` by at most `B` blocks of its derivations from `s`, whatever their orders, the
selection bound at equal shares takes finitely many values; the largest, `κ_B < 1`, is attained by
one of them and bounds the radius of the mean matrix at equal shares of every such lift, at every
charge positive on every production and at the charge of every family holding the skeleton
ticket. -/
theorem budget_chargeCeiling {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (B : ℕ) :
    {x : ℝ | ∃ ℬ : BlockSet G, ℬ.card ≤ B ∧ IsBlocksOf G ℬ (Set.univ : Set (G.Derivation s)) ∧
        x = (liftGraph G ℬ).selectionBound (liftGraph G ℬ).equalShares}.Finite ∧
    ∃ κ : ℝ, κ < 1 ∧
      (∃ ℬ : BlockSet G, ℬ.card ≤ B ∧ IsBlocksOf G ℬ (Set.univ : Set (G.Derivation s)) ∧
        (liftGraph G ℬ).selectionBound (liftGraph G ℬ).equalShares = κ) ∧
      ∀ ℬ : BlockSet G, ℬ.card ≤ B → IsBlocksOf G ℬ (Set.univ : Set (G.Derivation s)) →
        (liftGraph G ℬ).selectionBound (liftGraph G ℬ).equalShares ≤ κ ∧
        (∀ γ' : (liftGraph G ℬ).ProdFun, (liftGraph G ℬ).IsPositiveCharge γ' →
          Matrix.realRadius ((liftGraph G ℬ).ceilingMeanMatrix γ' (liftGraph G ℬ).equalShares) ≤ κ)
              ∧
        ∀ F : CostFamily V, F.HasSkeletonTicket →
          Matrix.realRadius ((liftGraph G ℬ).ceilingMeanMatrix (liftFamilyCharge G ℬ F)
            (liftGraph G ℬ).equalShares) ≤ κ := by
  set X := {x : ℝ | ∃ ℬ : BlockSet G, ℬ.card ≤ B ∧
    IsBlocksOf G ℬ (Set.univ : Set (G.Derivation s)) ∧
      x = (liftGraph G ℬ).selectionBound (liftGraph G ℬ).equalShares}
  have hfin : X.Finite := (finite_selectionBound_liftGraph G B).subset
    fun x ⟨ℬ, hB, _, hx⟩ => ⟨ℬ, hB, hx⟩
  have hne : X.Nonempty :=
    ⟨_, ∅, Nat.zero_le B, fun β hβ => absurd hβ (Finset.notMem_empty β), rfl⟩
  refine ⟨hfin, sSup X, ?_, ?_, fun ℬ hB hℬ => ?_⟩
  · obtain ⟨ℬ, -, -, hx⟩ := hne.csSup_mem hfin
    rw [hx]
    exact (liftGraph_chargeCeiling G s γ hadm ℬ).2.2.2
  · obtain ⟨ℬ, hB, hℬ, hx⟩ := hne.csSup_mem hfin
    exact ⟨ℬ, hB, hℬ, hx.symm⟩
  · have hle : (liftGraph G ℬ).selectionBound (liftGraph G ℬ).equalShares ≤ sSup X :=
      le_csSup hfin.bddAbove ⟨ℬ, hB, hℬ, rfl⟩
    obtain ⟨h1, h2, h3, -⟩ := liftGraph_chargeCeiling G s γ hadm ℬ
    exact ⟨hle, fun γ' hγ' => (h1 γ' hγ').trans (h3.trans hle),
      fun F hF => (h2 F hF).trans (h3.trans hle)⟩

/-! ### A one-rule skeleton: the ceiling is the stay fraction -/

section OneRule

variable (G : Skeleton Unit)

/-- **The selection bound of a one-rule skeleton** at equal shares is the fraction of its
productions that reference the rule. -/
theorem selectionBound_unit_eq :
    G.selectionBound G.equalShares =
      ((Finset.univ.filter fun p => G.mult () p () ≠ 0).card : ℝ) / (G.n () : ℝ) := by
  have hval : ∀ σ : (R : Unit) → G.Production R → Unit,
      Matrix.realRadius (G.selMatrixAt σ G.equalShares) =
        ((Finset.univ.filter fun p => G.mult () p () ≠ 0).card : ℝ) / (G.n () : ℝ) := by
    intro σ
    rw [Matrix.realRadius_unit
      (G.selMatrixAt_nonneg σ (m := G.equalShares) (fun _ _ => zero_le_one) () ()),
      selMatrixAt_apply]
    have hset : ReferenceSelection.selSet G σ () () =
        Finset.univ.filter fun p => G.mult () p () ≠ 0 := by
      ext p
      simp [ReferenceSelection.mem_selSet]
    rw [hset, ← Finset.sum_div]
    simp [equalShares, unitCharge]
  have hsel : ReferenceSelection.IsSel G fun _ _ => () := by
    intro R p ⟨S, h1⟩
    exact h1
  have : Nonempty {σ : (R : Unit) → G.Production R → Unit // ReferenceSelection.IsSel G σ} := ⟨⟨_,
      hsel⟩⟩
  rw [selectionBound_eq]
  simp only [hval]
  exact ciSup_const

/-- **The ceiling constant of a one-rule skeleton** at equal shares is the fraction of its
productions that reference the rule. Here `G` is productive. -/
theorem ceilingConst_unit_eq (hpr : G.Productive) :
    G.ceilingConst G.equalShares =
      ((Finset.univ.filter fun p => G.mult () p () ≠ 0).card : ℝ) / (G.n () : ℝ) :=
  (ceilingConst_eq_selectionBound hpr oneReference_of_subsingleton isShareVector_equalShares).trans
    (selectionBound_unit_eq G)

/-- **The stay fraction is approached from below**: on a one-rule skeleton the charge `t` on the
productions referencing nothing and `1` on the others puts the radius of the mean matrix at equal
shares at least `(1 − 1/t)` times the fraction of productions referencing the rule, for every
`t ≥ 1`. Here `G` is productive. -/
theorem le_realRadius_ceilingMeanMatrix_unit (hpr : G.Productive) {t : ℝ} (ht : 1 ≤ t) :
    ((Finset.univ.filter fun p => G.mult () p () ≠ 0).card : ℝ) / (G.n () : ℝ) * (1 - 1 / t) ≤
      Matrix.realRadius (G.ceilingMeanMatrix (fun _ p => if G.mult () p () = 0 then t else 1)
        G.equalShares) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using Matrix.realRadius_nonneg _
  rw [← ceilingConst_unit_eq G hpr, ceilingConst_eq_realRadius_referenceMatrix hpr
    oneReference_of_subsingleton isShareVector_equalShares, mul_comm]
  refine mul_realRadius_referenceMatrix_le_realRadius hpr oneReference_of_subsingleton
    isShareVector_equalShares (fun _ p => ?_) one_pos ht (fun _ p _ h => ?_) (fun _ p h => ?_)
  · split_ifs <;> linarith
  · rw [if_neg h]
  · rw [if_pos (h ())]

end OneRule

/-! ### Without a budget: the chain lifts of the one-rule cyclic grammar -/

/-- **The chain block of order `k`** on the one-rule cyclic grammar `s → ⟨s⟩ | e` (`stayWitness`,
the stay production `true`): `k` stay nodes, one below the other, ending in a hole at `s`. -/
def stayChain : ℕ → Fragment stayWitness ()
  | 0 => .hole ()
  | k + 1 => .node true fun _ _ => stayChain k

/-- The chain block of order `k` on the one-rule cyclic grammar has order `k`. -/
theorem order_stayChain (k : ℕ) : (stayChain k).order = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm : stayWitness.mult () true () = 1 := rfl
    simp only [stayChain, Fragment.order]
    simp [hm, ih]
    omega

/-- The chain block of every order on the one-rule cyclic grammar references the rule once, at its
hole. -/
theorem frontierMult_stayChain (k : ℕ) (S : Unit) : (stayChain k).frontierMult S = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm : stayWitness.mult () true () = 1 := rfl
    simp only [stayChain, Fragment.frontierMult]
    simp [hm, ih]

/-- The chain block of order `k` on the one-rule cyclic grammar matches the derivation with `k`
self-references. -/
theorem matches_stayChain (k : ℕ) : (stayChain k).Matches (chainDeriv k) := by
  induction k with
  | zero => exact Fragment.Matches.hole _
  | succ k ih => exact Fragment.Matches.node true fun _ _ => ih

/-- The chain blocks of distinct orders on the one-rule cyclic grammar are distinct. -/
theorem stayChain_injective : Function.Injective stayChain := fun j k h => by
  rw [← order_stayChain j, ← order_stayChain k, h]

/-- **The chain lift** of the one-rule cyclic grammar: the chain blocks of orders `2, …, L`. -/
def stayChainBlocks (L : ℕ) : BlockSet stayWitness :=
  (Finset.Icc 2 L).map ⟨fun k => (⟨(), stayChain k⟩ : Σ R : Unit, Fragment stayWitness R),
    fun _ _ h => stayChain_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)⟩

/-- Membership in the chain lift of the one-rule cyclic grammar: the chain blocks of orders
`2, …, L`. -/
theorem mem_stayChainBlocks {L : ℕ} {β : Σ R : Unit, Fragment stayWitness R} :
    β ∈ stayChainBlocks L ↔ ∃ k : ℕ, 2 ≤ k ∧ k ≤ L ∧ β = ⟨(), stayChain k⟩ := by
  simp only [stayChainBlocks, Finset.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨k, h1, h2, rfl⟩
  · rintro ⟨k, h1, h2, rfl⟩
    exact ⟨k, ⟨h1, h2⟩, rfl⟩

/-- The chain lift is a set of blocks of the derivations of the one-rule cyclic grammar. -/
theorem isBlocksOf_stayChainBlocks (L : ℕ) :
    IsBlocksOf stayWitness (stayChainBlocks L) (Set.univ : Set (stayWitness.Derivation ())) := by
  intro β hβ
  obtain ⟨k, hk, -, rfl⟩ := mem_stayChainBlocks.1 hβ
  refine ⟨?_, chainDeriv k, Set.mem_univ _, Fragment.OccursIn.here (matches_stayChain k)⟩
  change 2 ≤ (stayChain k).order
  rw [order_stayChain]
  exact hk

/-- The blocks of the chain lift of the one-rule cyclic grammar at the rule are the chain blocks of
orders `2, …, L`. -/
theorem blocksAt_stayChainBlocks (L : ℕ) :
    blocksAt stayWitness (stayChainBlocks L) () =
      (Finset.Icc 2 L).map ⟨stayChain, stayChain_injective⟩ := by
  ext β
  rw [mem_blocksAt, mem_stayChainBlocks, Finset.mem_map]
  constructor
  · rintro ⟨⟨k, h1, h2, hk⟩, -⟩
    exact ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, (eq_of_heq (Sigma.mk.inj_iff.1 hk).2).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    refine ⟨⟨k, h1, h2, rfl⟩, ?_⟩
    change 2 ≤ (stayChain k).order
    rw [order_stayChain]
    exact h1

/-- **The chain lift of order `L`** of the one-rule cyclic grammar, for `L ≥ 1`: its rule has `L`
productions referencing it and one referencing nothing, so at equal shares its selection bound and
its ceiling constant are both `L/(L + 1)`. -/
theorem stayChainBlocks_ceiling {L : ℕ} (hL : 1 ≤ L) :
    (Condensation.stayFace (liftGraph stayWitness (stayChainBlocks L)) ()).card = L ∧
    (liftGraph stayWitness (stayChainBlocks L)).selectionBound
        (liftGraph stayWitness (stayChainBlocks L)).equalShares = L / (L + 1) ∧
    (liftGraph stayWitness (stayChainBlocks L)).ceilingConst
        (liftGraph stayWitness (stayChainBlocks L)).equalShares = L / (L + 1) := by
  set G' := liftGraph stayWitness (stayChainBlocks L)
  have hfr : ∀ β : blocksAt stayWitness (stayChainBlocks L) (), β.1.frontierMult () = 1 := by
    rintro ⟨β, hmem⟩
    rw [blocksAt_stayChainBlocks, Finset.mem_map] at hmem
    obtain ⟨k, -, hk⟩ := hmem
    change β.frontierMult () = 1
    rw [← hk]
    exact frontierMult_stayChain k ()
  set x : G'.Production () := Sum.inl (show stayWitness.Production () from false)
  have hzero : (Finset.univ.filter fun p => G'.mult () p () = 0) = {x} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_singleton]
    rcases p with (_ | _) | β
    · exact ⟨fun _ => rfl, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩
    · exact ⟨fun h => absurd h.2 one_ne_zero,
        fun h => absurd (Sum.inl.inj h) (by decide : (true : Bool) ≠ false)⟩
    · refine ⟨fun h => absurd h.2 ?_, fun h => absurd h Sum.inr_ne_inl⟩
      change β.1.frontierMult () ≠ 0
      rw [hfr β]
      exact one_ne_zero
  have hn : G'.n () = L + 1 := by
    rw [liftGraph_n, blocksAt_stayChainBlocks, Finset.card_map, Nat.card_Icc]
    change Fintype.card Bool + _ = _
    rw [Fintype.card_bool]
    omega
  have hk : (Finset.univ.filter fun p => G'.mult () p () ≠ 0).card = L := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun p : G'.Production () => G'.mult () p () = 0)
    rw [hzero, Finset.card_singleton, Finset.card_univ] at h
    change 1 + _ = G'.n () at h
    change (Finset.univ.filter fun p => ¬ G'.mult () p () = 0).card = L
    omega
  have hface : Condensation.stayFace G' () = Finset.univ.filter fun p => G'.mult () p () ≠ 0 := by
    ext p
    simp only [Condensation.mem_stayFace, Condensation.IsStay, Condensation.mem_component_self,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟩, h⟩
      exact h
    · intro h
      exact ⟨(), h⟩
  have hpr := liftGraph_productive stayWitness (stayChainBlocks L)
    RigidSelfLoopWitness.skeleton_productive
  refine ⟨hface ▸ hk, ?_, ?_⟩
  · rw [selectionBound_unit_eq G', hk, hn]
    push_cast
    rfl
  · rw [ceilingConst_unit_eq G' hpr, hk, hn]
    push_cast
    rfl

/-- **An unbounded budget keeps no ceiling below one.** On the one-rule cyclic grammar
`s → ⟨s⟩ | e`, for every `L ≥ 1` the chain blocks of orders `2, …, L` are blocks of its derivations,
the stay face of the lifted rule has `L` productions, and at equal shares the selection bound and
the ceiling constant of the lift are both `L/(L + 1)`; so for every `c < 1` some lift by blocks of
derivations has selection bound above `c`. -/
theorem stayChain_noCeiling :
    (∀ L : ℕ, 1 ≤ L → ∃ ℬ : BlockSet stayWitness,
      (∀ β, β ∈ ℬ ↔ ∃ k : ℕ, 2 ≤ k ∧ k ≤ L ∧ β = ⟨(), stayChain k⟩) ∧
      IsBlocksOf stayWitness ℬ (Set.univ : Set (stayWitness.Derivation ())) ∧
      (Condensation.stayFace (liftGraph stayWitness ℬ) ()).card = L ∧
      (liftGraph stayWitness ℬ).selectionBound (liftGraph stayWitness ℬ).equalShares =
        L / (L + 1) ∧
      (liftGraph stayWitness ℬ).ceilingConst (liftGraph stayWitness ℬ).equalShares =
        L / (L + 1)) ∧
    ∀ c : ℝ, c < 1 → ∃ ℬ : BlockSet stayWitness,
      IsBlocksOf stayWitness ℬ (Set.univ : Set (stayWitness.Derivation ())) ∧
      c < (liftGraph stayWitness ℬ).selectionBound (liftGraph stayWitness ℬ).equalShares := by
  refine ⟨fun L hL => ⟨stayChainBlocks L, fun _ => mem_stayChainBlocks,
    isBlocksOf_stayChainBlocks L, stayChainBlocks_ceiling hL⟩, fun c hc => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - c))
  refine ⟨stayChainBlocks (N + 1), isBlocksOf_stayChainBlocks _, ?_⟩
  rw [(stayChainBlocks_ceiling (Nat.le_add_left 1 N)).2.1]
  have h1c : 0 < 1 - c := by linarith
  have hN' : 1 < (1 - c) * N := by rwa [div_lt_iff₀ h1c, mul_comm] at hN
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- **An unbounded budget keeps no ceiling below one, for any function obeying the recursion of the
chain blocks**: at `0` it is the hole and at `k + 1` a stay node above its value at `k`, on the
one-rule cyclic grammar. For every `L ≥ 1` its values at `2, …, L` are blocks of the derivations,
the stay face of the lifted rule has `L` productions, and at equal shares the selection bound and
the ceiling constant of the lift are both `L/(L + 1)`; so for every `c < 1` some lift by blocks of
derivations has selection bound above `c` at equal shares. -/
theorem stayChain_noCeiling_of_eq (chain : ℕ → Fragment stayWitness ())
    (h0 : chain 0 = .hole ()) (hs : ∀ k, chain (k + 1) = .node true fun _ _ => chain k) :
    (∀ L : ℕ, 1 ≤ L → ∃ ℬ : BlockSet stayWitness,
      (∀ β, β ∈ ℬ ↔ ∃ k : ℕ, 2 ≤ k ∧ k ≤ L ∧ β = ⟨(), chain k⟩) ∧
      IsBlocksOf stayWitness ℬ (Set.univ : Set (stayWitness.Derivation ())) ∧
      (Condensation.stayFace (liftGraph stayWitness ℬ) ()).card = L ∧
      (liftGraph stayWitness ℬ).selectionBound (liftGraph stayWitness ℬ).equalShares =
        L / (L + 1) ∧
      (liftGraph stayWitness ℬ).ceilingConst (liftGraph stayWitness ℬ).equalShares =
        L / (L + 1)) ∧
    ∀ c : ℝ, c < 1 → ∃ ℬ : BlockSet stayWitness,
      IsBlocksOf stayWitness ℬ (Set.univ : Set (stayWitness.Derivation ())) ∧
      c < (liftGraph stayWitness ℬ).selectionBound (liftGraph stayWitness ℬ).equalShares := by
  have hc : chain = stayChain := by
    funext k
    induction k with
    | zero => exact h0
    | succ k ih => rw [hs, ih]; rfl
  subst hc
  exact stayChain_noCeiling

end BlockLift

end PricedGrammars
