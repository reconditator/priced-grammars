/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.MaskShares
public import PricedGrammars.StructureChange.CarriedTriple
public import PricedGrammars.StructureChange.LiftCharge
public import PricedGrammars.StructureChange.ReplicatingWitnesses
public import PricedGrammars.StructureChange.StructureChangeInverses
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.StructureChange.ChangeEmphasisVanishing
import PricedGrammars.StructureChange.DuplicationCutWitness
import PricedGrammars.StructureChange.KeepRoundTripPricing
import PricedGrammars.StructureChange.LiftKeepsStructure
import PricedGrammars.StructureChange.ReplicatingDerivationCount
import PricedGrammars.StructureChange.SkeletonIsoPricing

/-!
# Two share vectors that a re-based charge moves

Under the Diversity family a change can move the charge of a production it does not touch, because
the charge reads the export of what stands below. The share vector at which the changed grammar
keeps the old law then differs from the old shares, even at a rule whose productions are the old
ones. Both witnesses use the chain `s → ⟨T⟩ | c`, `T → ⟨R⟩ | b`, `R → a | a'`.

* **An annotation.** Give `R` two values. The start has one replica of each of its productions, and
  the refined shares of equal shares are equal there. But where the base row of the start keeps its
  old values `(3/4, 1/4)`, the share of `s → ⟨T⟩` is `3/5` of the share of `s → c`.
* **A lift.** Lift the block `T → ⟨R⟩`, `R → a`. On the lifted grammar masked to the inherited
  productions, the equal shares do not price to the old law.

## Main results

* `ShareRowWitnesses.annotated_start_row` — the annotation.
* `ShareRowWitnesses.chart_eq`, `ShareRowWitnesses.lift_keep_ne` — the lift: the chain at equal
  shares has different charts at its own Diversity charge and at the charge of the lift, so equal
  shares do not price the masked lift to the old law.

## Modeling decisions

* The annotation is read at the base, the cut pricing at the Diversity charge, as
  `ReplicatingWitnesses.replicaChain_witness` is; the lift at the whole pricing, as the reading of
  the old law on a lift is.

## Scope

One grammar and two changes of it. Which changes move a share vector in general is not treated here.

## Tags

witness, share vector, annotation, block lift, Diversity family
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ShareRowWitnesses

open Skeleton ReplicatingDuplication ReplicatingDerivationCount ReplicatingWitnesses
  ReplicatingAnnotation ProdCorrespondence

/-! ### The annotation -/

/-- A production of the start of the chain has one value tuple when `R` has two values and the other
rules one: it does not reference `R`. -/
theorem tuple_eq (p : Fin 2) (c c' : ValueTuple replicaChainGraph replicaChainValues (R := 0) p) :
    c = c' := by
  funext ⟨S, i⟩
  have hS : S ≠ 2 := by
    rintro rfl
    have h : (i : ℕ) < 0 := Nat.lt_of_lt_of_eq i.isLt (if_neg (by simp))
    exact absurd h (Nat.not_lt_zero _)
  fin_cases S
  · exact Subsingleton.elim (α := Fin 1) _ _
  · exact Subsingleton.elim (α := Fin 1) _ _
  · exact absurd rfl hS

/-- Every production of the start of the annotated chain is an exit: it references nothing in the
start's own component. -/
theorem isExit_start (e : (replicateGraph replicaChainGraph replicaChainValues).Production ⟨0, 0⟩) :
    Condensation.IsExit (replicateGraph replicaChainGraph replicaChainValues) ⟨0, 0⟩ e := by
  rintro ⟨S, hS, hm⟩
  have hA := isAcyclicBelow_of_isAcyclic _
    (isAcyclic_replicate _ replicaChainValues chain_isAcyclic)
    (productive_replicate _ replicaChainValues chain_productive)
  exact not_mem_component_of_mult_ne_zero_of_isAcyclicComponent _
    ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent _ _).1 (hA _) _
      (self_mem_downClosure_singleton _ _)) hm hS

/-- The count below the replica of `s → c` in the annotated chain is one at any export vector: it
references nothing. -/
theorem below_replica_one (pool : (Σ R : Fin 3, replicaChainValues R) → ℝ)
    (c : ValueTuple replicaChainGraph replicaChainValues (R := 0) (1 : Fin 2)) :
    Condensation.below (replicateGraph replicaChainGraph replicaChainValues) pool ⟨0, 0⟩
      ⟨(1 : Fin 2), c⟩ = 1 := by
  refine Finset.prod_eq_one fun x _ => ?_
  have h : (replicateGraph replicaChainGraph replicaChainValues).mult ⟨0, 0⟩ ⟨(1 : Fin 2), c⟩ x =
      0 := by
    obtain ⟨S, k⟩ := x
    refine (replicateGraph_mult replicaChainGraph replicaChainValues (0 : Fin 3) 0 (1 : Fin 2) c S
      k).trans (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ => ?_))
    have h0 : replicaChainGraph.mult 0 (1 : Fin 2) S = 0 := by fin_cases S <;> rfl
    have h : (i : ℕ) < 0 := Nat.lt_of_lt_of_eq i.isLt h0
    exact absurd h (Nat.not_lt_zero _)
  rw [h, pow_zero]

/-- **The start of the annotated chain.** Annotate `R` by two values on `s → ⟨T⟩ | c`,
`T → ⟨R⟩ | b`, `R → a | a'`. The refined shares of equal shares are equal shares at the start. But
at every share vector at which the base, the cut pricing at the Diversity charge of the annotated
chain, gives the start its old base row, `3/4` on the replica of `s → ⟨T⟩`, the share of that
replica is `3/5` of the share of the replica of `s → c`. -/
theorem annotated_start_row :
    (∀ e, (eraseCoarsening replicaChainGraph replicaChainValues).tiedShareLift
      replicaChainGraph.equalShares ⟨0, 0⟩ e = 1) ∧
    ∀ m : (replicateGraph replicaChainGraph replicaChainValues).ProdFun,
      (replicateGraph replicaChainGraph replicaChainValues).IsShareVector m →
      ∀ (c : ValueTuple replicaChainGraph replicaChainValues (R := 0) (0 : Fin 2))
        (c' : ValueTuple replicaChainGraph replicaChainValues (R := 0) (1 : Fin 2)),
        (replicateGraph replicaChainGraph replicaChainValues).diversityRows
            (replicateGraph replicaChainGraph replicaChainValues).diversityExportVector m ⟨0, 0⟩
              ⟨(0 : Fin 2), c⟩ = 3 / 4 →
          m ⟨0, 0⟩ ⟨(0 : Fin 2), c⟩ = 3 / 5 * m ⟨0, 0⟩ ⟨(1 : Fin 2), c'⟩ := by
  have hbij : Function.Bijective
      ((eraseCoarsening replicaChainGraph replicaChainValues).emap ⟨0, 0⟩) :=
    ⟨fun x y h => by
      obtain ⟨p, c⟩ := x
      obtain ⟨q, c'⟩ := y
      obtain rfl : p = q := h
      rw [tuple_eq p c c'], fun p => ⟨⟨p, fun _ => ⟨0, Nat.succ_pos _⟩⟩, rfl⟩⟩
  constructor
  · intro e
    have hcard : (Nat.card {q : (replicateGraph replicaChainGraph replicaChainValues).Production
        ⟨0, 0⟩ // (eraseCoarsening replicaChainGraph replicaChainValues).emap ⟨0, 0⟩ q =
          (eraseCoarsening replicaChainGraph replicaChainValues).emap ⟨0, 0⟩ e} : ℝ) = 1 := by
      rw [Nat.cast_eq_one, Nat.card_eq_one_iff_exists]
      exact ⟨⟨e, rfl⟩, fun y => Subtype.ext (hbij.1 y.2)⟩
    have hn : ((replicateGraph replicaChainGraph replicaChainValues).n ⟨0, 0⟩ : ℝ) =
        replicaChainGraph.n 0 := by
      exact_mod_cast Fintype.card_congr (Equiv.ofBijective _ hbij)
    have h0 : (replicaChainGraph.n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (n_ne_zero _ _)
    exact (congrArg₂ (fun a b : ℝ => 1 * a / ((replicaChainGraph.n 0 : ℝ) * b)) hn hcard).trans
      (by rw [one_mul, mul_one, div_self h0])
  · intro m hm c c' h
    have hG' := productive_replicate _ replicaChainValues chain_productive
    have hsum := ((diversityRows_isProperLaw_and_summable _ hG'
      (replicateGraph replicaChainGraph replicaChainValues).diversityExportVector_pos hm).1).2
        ⟨0, 0⟩
    have hsplit : ∀ f : (replicateGraph replicaChainGraph replicaChainValues).Production ⟨0, 0⟩ →
        ℝ, ∑ e, f e = f ⟨(0 : Fin 2), c⟩ + f ⟨(1 : Fin 2), c'⟩ := by
      intro f
      let E := Equiv.ofBijective _ hbij
      refine (E.symm.sum_comp f).symm.trans ((Fin.sum_univ_two fun p : Fin 2 =>
        f (E.symm p)).trans ?_)
      have e0 : E.symm (0 : Fin 2) = ⟨(0 : Fin 2), c⟩ := E.symm_apply_eq.2 rfl
      have e1 : E.symm (1 : Fin 2) = ⟨(1 : Fin 2), c'⟩ := E.symm_apply_eq.2 rfl
      exact congrArg₂ (fun a b => f a + f b) e0 e1
    rw [hsplit, h] at hsum
    have h1 := diversityRows_eq_of_isExit (G := replicateGraph replicaChainGraph replicaChainValues)
      (replicateGraph replicaChainGraph replicaChainValues).diversityExportVector m
      (isExit_start ⟨(1 : Fin 2), c'⟩)
    have h0 := diversityRows_eq_of_isExit (G := replicateGraph replicaChainGraph replicaChainValues)
      (replicateGraph replicaChainGraph replicaChainValues).diversityExportVector m
      (isExit_start ⟨(0 : Fin 2), c⟩)
    rw [below_replica_one, mul_one] at h1
    rw [replicaChain_below_replica] at h0
    set W := (replicateGraph replicaChainGraph replicaChainValues).diversityChargedLfp
      (replicateGraph replicaChainGraph replicaChainValues).diversityExportVector m ⟨0, 0⟩
    set n := ((replicateGraph replicaChainGraph replicaChainValues).n ⟨0, 0⟩ : ℝ)
    set x := m ⟨0, 0⟩ ⟨(0 : Fin 2), c⟩
    set y := m ⟨0, 0⟩ ⟨(1 : Fin 2), c'⟩
    have hy : y * (W / n) = 1 / 4 := by
      rw [← mul_div_assoc]
      exact h1.symm.trans (by linarith)
    have hx : x * (W / n) = 3 / 20 := by
      have h5 : x * W * 5 / n = 5 * (x * (W / n)) := by ring
      have h2 : x * W * 5 / n = 3 / 4 := h0.symm.trans h
      linarith
    have hW : W / n ≠ 0 := fun h0 => by rw [h0, mul_zero] at hy; norm_num at hy
    exact mul_right_cancel₀ hW (by rw [hx, mul_assoc, hy]; norm_num)

/-! ### The lift -/

/-- **The lifted block** of the chain, `T → ⟨R⟩`, `R → a`: two production nodes, no hole. -/
def block : BlockLift.Fragment replicaChainGraph 1 :=
  .node (0 : Fin 2) (fun S => match S with
    | 0 => fun i => (i : Fin 0).elim0
    | 1 => fun i => (i : Fin 0).elim0
    | 2 => fun _ => .node (0 : Fin 2) (fun S j => match S with
      | 0 => (j : Fin 0).elim0
      | 1 => (j : Fin 0).elim0
      | 2 => (j : Fin 0).elim0))

/-- The block set of the chain that holds the lifted block alone; its lift is the lifted chain. -/
def blocks : BlockLift.BlockSet replicaChainGraph := {⟨1, block⟩}

/-- The lifted block is a block of its block set, rooted at `T`. -/
theorem block_mem : block ∈ BlockLift.blocksAt replicaChainGraph blocks 1 := by
  rw [BlockLift.mem_blocksAt]
  exact ⟨Finset.mem_singleton_self _, by decide⟩

/-- The lifted block is the only one of its block set: a block of the set is rooted at `T` and is
the lifted block. -/
theorem eq_block {R : Fin 3} (β : BlockLift.blocksAt replicaChainGraph blocks R) :
    R = 1 ∧ HEq β.1 block := by
  obtain ⟨β, hβ⟩ := β
  have h := Finset.mem_singleton.1 ((BlockLift.mem_blocksAt _).1 hβ).1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  exact ⟨rfl, h2⟩

/-- The count below a production of the chain at any export vector: `pool T` on `s → ⟨T⟩`,
`pool R` on `T → ⟨R⟩`, one elsewhere. -/
theorem chain_below (pool : Fin 3 → ℝ) (R : Fin 3) (p : Fin 2) :
    Condensation.below replicaChainGraph pool R p =
      if p = 0 then ![pool 1, pool 2, 1] R else 1 := by
  have hA := isAcyclicBelow_of_isAcyclic _ chain_isAcyclic chain_productive
  have hout : ∀ (R S : Fin 3) (p : Fin 2), replicaChainGraph.mult R p S ≠ 0 →
      S ∉ Condensation.component replicaChainGraph R := fun R S p h =>
    not_mem_component_of_mult_ne_zero_of_isAcyclicComponent _
      ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent _ _).1 (hA R) _
        (self_mem_downClosure_singleton _ _)) h
  have h1 : (1 : Fin 3) ∉ Condensation.component replicaChainGraph 0 :=
    hout 0 1 0 (by change (1 : ℕ) ≠ 0; decide)
  have h2 : (2 : Fin 3) ∉ Condensation.component replicaChainGraph 1 :=
    hout 1 2 0 (by change (1 : ℕ) ≠ 0; decide)
  have hm : ∀ S : Fin 3, replicaChainGraph.mult R p S =
      if R ≠ 2 ∧ p = 0 ∧ S.val = R.val + 1 then 1 else 0 := fun _ => rfl
  unfold Condensation.below
  rw [Finset.prod_filter, Fin.prod_univ_three, hm 0, hm 1, hm 2]
  fin_cases R <;> fin_cases p <;> simp [h1, h2]

/-- The pricing of the chain at a charge that is `d > 0` on `s → ⟨T⟩`, `1/2` on `T → ⟨R⟩` and one
elsewhere, at equal shares, puts `(d + 6/5)/(d + 11/5)` on `s → c`. -/
theorem chain_chart (δ : replicaChainGraph.ProdFun) (d : ℝ) (hd : 0 < d)
    (hδ : ∀ (R : Fin 3) (p : Fin 2), δ R p = if p = 0 then ![d, 1 / 2, 1] R else 1) :
    replicaChainGraph.chart δ replicaChainGraph.equalShares 0 (1 : Fin 2) =
      (d + 6 / 5) / (d + 11 / 5) := by
  let Γ : Fin 3 → ℝ := ![2 * (d + 6 / 5) / (d + 11 / 5), 6 / 5, 1]
  have hpos : replicaChainGraph.IsPositiveCharge δ := fun R p => by
    rw [hδ R p]
    split_ifs
    · fin_cases R <;> simp [hd]
    · exact one_pos
  have hpc : ∀ (R : Fin 3) (p : Fin 2), replicaChainGraph.prodCharge δ Γ (R := R) p =
      if p = 0 then ![d + 6 / 5, 3 / 2, 1] R else 1 := fun R p => by
    unfold prodCharge
    rw [hδ R p, Fin.sum_univ_three]
    fin_cases R <;> fin_cases p <;> simp [replicaChainGraph, Γ]
    norm_num
  have hn : ∀ R, (replicaChainGraph.n R : ℝ) = 2 := fun R => by
    rw [show replicaChainGraph.n R = 2 from Fintype.card_fin 2]; norm_num
  have hfix : replicaChainGraph.IsNonnegFixedPoint δ replicaChainGraph.equalShares Γ := by
    refine ⟨fun R => ?_, fun R => ?_⟩
    · fin_cases R
      · change 0 ≤ 2 * (d + 6 / 5) / (d + 11 / 5)
        positivity
      · change (0 : ℝ) ≤ 6 / 5
        norm_num
      · exact zero_le_one
    unfold chargedPhiAtShares
    rw [hn]
    have hs : (∑ p : replicaChainGraph.Production R, replicaChainGraph.equalShares R p *
        (replicaChainGraph.prodCharge δ Γ p)⁻¹) =
          (![d + 6 / 5, 3 / 2, 1] R)⁻¹ + 1 := by
      refine (Fin.sum_univ_two fun p : Fin 2 => replicaChainGraph.equalShares R p *
        (replicaChainGraph.prodCharge δ Γ (R := R) p)⁻¹).trans ?_
      rw [hpc R 0, hpc R 1]
      simp [equalShares, unitCharge]
    rw [hs]
    have h1 : d + 6 / 5 ≠ 0 := by positivity
    have h2 : d + 11 / 5 ≠ 0 := by positivity
    fin_cases R
    · simp only [Γ, Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp [Γ]; norm_num
    · simp [Γ]; norm_num
  refine (congrFun (congrFun (ChargedLfp.chart_eq_pricingOutput hpos (fun _ _ => one_pos) hfix)
    0) (1 : Fin 2)).trans ((pricingOutput_apply _ _ _ _ _ _).trans ?_)
  have h2 : d + 11 / 5 ≠ 0 := by positivity
  rw [hpc 0 1, hn, if_neg (by decide)]
  change 1 * (2 * (d + 6 / 5) / (d + 11 / 5)) / (2 * 1) = _
  field_simp

/-- The Diversity exports of the chain: `3` at `T`, `2` at `R`. -/
theorem chain_exports : replicaChainGraph.diversityExportVector 1 = 3 ∧
    replicaChainGraph.diversityExportVector 2 = 2 := by
  refine ⟨replicaChain_witness.1, ?_⟩
  rw [diversityExportVector_eq_n_of_forall_mult_eq_zero _ chain_productive (fun p S => if_neg
    fun h => h.1 rfl)]
  exact congrArg Nat.cast (Fintype.card_fin 2)

/-- The Diversity exports of the lifted chain: `4` at `T`, `2` at `R`. -/
theorem lift_exports :
    (BlockLift.liftGraph replicaChainGraph blocks).diversityExportVector 1 = 4 ∧
    (BlockLift.liftGraph replicaChainGraph blocks).diversityExportVector 2 = 2 := by
  have hG := BlockLift.liftGraph_productive replicaChainGraph blocks chain_productive
  have hac : ∀ R, Condensation.IsAcyclicComponent
      (BlockLift.liftGraph replicaChainGraph blocks) R := fun R =>
    (BlockLift.isAcyclicComponent_liftGraph_iff replicaChainGraph blocks R).2
      ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent _ _).1
        (isAcyclicBelow_of_isAcyclic _ chain_isAcyclic chain_productive R) _
          (self_mem_downClosure_singleton _ _))
  have hex : ∀ R, Condensation.IsAllExit (BlockLift.liftGraph replicaChainGraph blocks) R := by
    rintro R p ⟨S, hS, hm⟩
    exact not_mem_component_of_mult_ne_zero_of_isAcyclicComponent _ (hac R) hm hS
  have hsum : ∀ (R : Fin 3) (pool : Fin 3 → ℝ),
      ∑ e, Condensation.below (BlockLift.liftGraph replicaChainGraph blocks) pool R e =
        ![pool 1, pool 2, 1] R + 1 +
          ∑ β : BlockLift.blocksAt replicaChainGraph blocks R,
            Condensation.below (BlockLift.liftGraph replicaChainGraph blocks) pool R (.inr β) := by
    intro R pool
    refine (Fintype.sum_sum_type _).trans (congrArg (· + _) ?_)
    refine (Fin.sum_univ_two fun p : Fin 2 =>
      Condensation.below (BlockLift.liftGraph replicaChainGraph blocks) pool R (.inl p)).trans ?_
    have h : ∀ p : Fin 2, Condensation.below (BlockLift.liftGraph replicaChainGraph blocks) pool R
        (.inl p) = if p = 0 then ![pool 1, pool 2, 1] R else 1 := fun p =>
      (BlockLift.below_liftGraph_inl replicaChainGraph blocks pool _).trans (chain_below pool R p)
    rw [h 0, h 1]
    rfl
  have h2 : (BlockLift.liftGraph replicaChainGraph blocks).diversityExportVector 2 = 2 := by
    rw [ParentSplitWitness.diversityExportVector_eq_sum_below_of_isAllExit _ hG (hex 2), hsum]
    have : IsEmpty (BlockLift.blocksAt replicaChainGraph blocks 2) :=
      ⟨fun β => absurd (eq_block β).1 (by decide)⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    change (1 : ℝ) + 1 + 0 = 2
    norm_num
  refine ⟨?_, h2⟩
  rw [ParentSplitWitness.diversityExportVector_eq_sum_below_of_isAllExit _ hG (hex 1), hsum]
  have hu : ∀ β : BlockLift.blocksAt replicaChainGraph blocks 1, β = ⟨block, block_mem⟩ := fun β =>
    Subtype.ext (eq_of_heq (eq_block β).2)
  rw [Fintype.sum_eq_single (⟨block, block_mem⟩ : BlockLift.blocksAt replicaChainGraph blocks 1)
    fun β h => absurd (hu β) h, BlockLift.below_liftGraph_inr]
  have h0 : ∀ S, block.frontierMult S = 0 := by decide
  simp only [h0, pow_zero, Finset.prod_const_one, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [h2]
  norm_num

/-- The chain at equal shares puts `23/38` on `s → c` at its own Diversity charge, and `29/49` at
the charge the Diversity family has on its productions in the lifted chain. -/
theorem chart_eq :
    replicaChainGraph.chart ((diversityFamily (Fin 3)).charge replicaChainGraph)
        replicaChainGraph.equalShares 0 (1 : Fin 2) = 23 / 38 ∧
    replicaChainGraph.chart
        (fun R p => BlockLift.liftFamilyCharge replicaChainGraph blocks (diversityFamily (Fin 3)) R
          (.inl p)) replicaChainGraph.equalShares 0 (1 : Fin 2) = 29 / 49 := by
  constructor
  · refine (chain_chart _ (1 / 3) (by norm_num) fun R p => ?_).trans (by norm_num)
    change replicaChainGraph.diversityCharge R p = _
    refine (congrArg Inv.inv (chain_below replicaChainGraph.diversityExportVector R p)).trans ?_
    rw [chain_exports.1, chain_exports.2]
    fin_cases R <;> fin_cases p <;> simp
  · refine (chain_chart _ (1 / 4) (by norm_num) fun R p => ?_).trans (by norm_num)
    change (BlockLift.liftGraph replicaChainGraph blocks).diversityCharge R (.inl p) = _
    refine (congrArg Inv.inv ((BlockLift.below_liftGraph_inl replicaChainGraph blocks _ _).trans
      (chain_below (BlockLift.liftGraph replicaChainGraph blocks).diversityExportVector R
        p))).trans ?_
    rw [lift_exports.1, lift_exports.2]
    fin_cases R <;> fin_cases p <;> simp

open scoped Classical in
/-- **The lifted chain.** Lift the block `T → ⟨R⟩`, `R → a` on `s → ⟨T⟩ | c`, `T → ⟨R⟩ | b`,
`R → a | a'`, under the Diversity family. On the lift masked to its inherited productions, at the
charge the family has on the lift, equal shares do not price to the law of the chain at equal
shares. -/
theorem lift_keep_ne :
    ((BlockLift.liftGraph replicaChainGraph blocks).maskSub ⟨fun R =>
        Finset.univ.filter fun e : (BlockLift.liftGraph replicaChainGraph blocks).Production R =>
          e.isLeft, BlockLift.isKeptSet_inherited replicaChainGraph blocks⟩).chart
      ((BlockLift.liftGraph replicaChainGraph blocks).maskCharge
        (BlockLift.liftFamilyCharge replicaChainGraph blocks (diversityFamily (Fin 3))) ⟨fun R =>
        Finset.univ.filter fun e : (BlockLift.liftGraph replicaChainGraph blocks).Production R =>
          e.isLeft, BlockLift.isKeptSet_inherited replicaChainGraph blocks⟩)
      (fun R e => Sum.elim (replicaChainGraph.equalShares R) (fun _ => 0) e.1) ≠
    fun R e => Sum.elim (replicaChainGraph.chart
      ((diversityFamily (Fin 3)).charge replicaChainGraph) replicaChainGraph.equalShares R)
        (fun _ => 0) e.1 := by
  intro h
  have h1 := ((BlockLift.liftMaskSkeletonIso replicaChainGraph blocks 0).chargedLfp_chart_eq
    (γ := fun R p => BlockLift.liftFamilyCharge replicaChainGraph blocks (diversityFamily (Fin 3)) R
      (.inl p)) (m := replicaChainGraph.equalShares)
    (γ' := (BlockLift.liftGraph replicaChainGraph blocks).maskCharge
      (BlockLift.liftFamilyCharge replicaChainGraph blocks (diversityFamily (Fin 3))) _)
    (m' := fun R e => Sum.elim (replicaChainGraph.equalShares R) (fun _ => 0) e.1)
    (fun _ _ => rfl) (fun _ _ => rfl)).2 0 (1 : Fin 2)
  have h2 := h1.symm.trans (congrFun (congrFun h 0)
    ((BlockLift.liftMaskSkeletonIso replicaChainGraph blocks 0).productionEquiv 0 (1 : Fin 2)))
  have h3 := chart_eq.2.symm.trans (h2.trans chart_eq.1)
  norm_num at h3

end ShareRowWitnesses

end PricedGrammars
