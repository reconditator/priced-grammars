/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairStart
public import PricedGrammars.Countable.RecursiveMarkovChainReturnVisits
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.NonnegMatrix.LumpedRealRadius
import PricedGrammars.Classical.Topology.BrouwerConvex
import PricedGrammars.Countable.FiniteRuleChart
import PricedGrammars.Countable.FiniteRuleFinishing

/-!
# When a chain on finitely many vertices returns with probability one

A chain on finitely many vertices returns with probability one from every vertex iff its system of
equations has a solution with unit rows, zero at the pairs that are not returnable, whose matrix of
the visits has spectral radius at most one. At a positive charge it returns with probability one
from every vertex at finite expected charge iff there is such a solution with spectral radius below
one. No irreducibility is asked of the chain. The *rate* of a finite nonnegative matrix is its
spectral radius (`Matrix.realRadius`).

## Main results

* `RecursiveMarkovChain.returns_iff_exists_unitReturnTable` — the criterion of return with
  probability one.
* `RecursiveMarkovChain.returns_from_iff_exists_unitReturnTable` — the same from one start, when
  every vertex is reached from it.
* `RecursiveMarkovChain.returns_finite_iff_exists_unitReturnTable` — the criterion of return with
  probability one at finite expected charge, at every positive charge.
* `RecursiveMarkovChain.returningCharge_ne_top_of_isPositiveCharge` — where the chain returns with
  probability one, the expected charge is finite at every positive charge or at none.
* `RecursiveMarkovChain.IsUnitReturnTable.returns_iff` — any one unit return table decides whether
  the chain returns with probability one: the matrix of the visits at it has rate at most one iff
  the chain does so from every vertex.
* `RecursiveMarkovChain.IsReturnTable.eq_returnProb_iff_realRadius` — a return table with finite
  entries is the table of the return probabilities iff the mean matrix of its law has rate at most
  one.
* `RecursiveMarkovChain.exists_isUnitReturnTable` — a unit return table exists as soon as an outlet
  is returnable from every vertex.

## Modeling decisions

* The rate is read at a unit return table, which need not be the table of the return probabilities;
  the verdict is the same at every one.
* The matrices are read in `ℝ`: their entries are finite because the tables have finite entries.

## Scope

Finitely many vertices, any number of outlets. The statements say when a table is the right one;
they give no method to find one and no bound on the work.

## References

* Q.-M. He, Classification of Markov processes of matrix M/G/1 type with a tree structure and its
  applications to the MMAP[K]/G[K]/1 queue, Stochastic Models 16(5), 2000: a criterion of this form
  for irreducible chains with a tree structure.

## Tags

recursive Markov chain, return with probability one, unit return table, matrix of the visits,
spectral radius
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt}

theorem meanMatrix_returnPairSkeleton_ne_top [Countable V] (Q : 𝔠.returnPairSkeleton.ProperLaw)
    (r q : 𝔠.ReturnPair) : 𝔠.returnPairSkeleton.meanMatrix Q.rows r q ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := 2) (by norm_num) ?_
  calc 𝔠.returnPairSkeleton.meanMatrix Q.rows r q
      ≤ ∑' p, Q.rows r p * 2 := ENNReal.tsum_le_tsum fun p =>
        mul_le_mul_right (by exact_mod_cast returnMult_le_two _ _ _ _) _
    _ = 2 := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]

theorem visitKernel_ne_top [Finite V] {t : V → V → ℝ≥0∞} (hfin : ∀ v x, t v x ≠ ⊤) (v w : V) :
    𝔠.visitKernel t v w ≠ ⊤ := by
  unfold visitKernel
  split
  · exact PMF.apply_ne_top _ _
  · exact ENNReal.zero_ne_top
  · refine ENNReal.add_ne_top.2 ⟨by split_ifs <;> simp, ?_⟩
    have := Fintype.ofFinite V
    rw [tsum_fintype]
    exact (ENNReal.sum_lt_top.2 fun y _ => by
      split_ifs
      · exact (hfin _ _).lt_top
      · exact ENNReal.zero_lt_top).ne

section Finite

variable [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **A strictly positive law on the returnable pairs of a finite chain finishes exactly when its
mean matrix has rate at most one.** -/
theorem isFinishing_iff_realRadius_le_one_returnPairSkeleton
    {Q : 𝔠.returnPairSkeleton.ProperLaw} (hQ : IsPositiveLaw Q) :
    𝔠.returnPairSkeleton.IsFinishing Q.rows ↔
      (𝔠.returnPairSkeleton.meanMatrix Q.rows).toMatrix.realRadius ≤ 1 := by
  rw [isFinishing_iff_forall_localRate_le_one productive_returnPairSkeleton hQ]
  simp only [localRate]
  rw [← iSup_le_iff,
    NonnegKernel.iSup_convergenceNorm_eq_ofReal_realRadius (meanMatrix_returnPairSkeleton_ne_top Q),
    ENNReal.ofReal_le_one]

open scoped Classical in
/-- **Which return table is the table of the return probabilities**: at finitely many vertices, a
finite return table `t` is the table of the return probabilities exactly when the mean matrix of the
law of `t` on the returnable pairs has rate at most one. No condition is put on the row sums. -/
theorem IsReturnTable.eq_returnProb_iff_realRadius {t : V → V → ℝ≥0∞} (ht : 𝔠.IsReturnTable t)
    (hfin : ∀ v x, t v x ≠ ⊤) :
    t = 𝔠.returnProb ↔
      (𝔠.returnPairSkeleton.meanMatrix (ht.tableLaw hfin).rows).toMatrix.realRadius ≤ 1 := by
  rw [← ht.isFinishing_tableLaw_iff hfin,
    isFinishing_iff_realRadius_le_one_returnPairSkeleton (ht.isPositiveLaw_tableLaw hfin)]

open scoped Classical in
/-- **The rate on the pairs is the rate on the vertices**: at a unit return table `t` of a finite
chain, the mean matrix of the law of `t` on the returnable pairs and the matrix of the visits `M_t`
on the vertices have the same spectral radius. -/
theorem IsUnitReturnTable.realRadius_eq {t : V → V → ℝ≥0∞} (ht : 𝔠.IsUnitReturnTable t) :
    (𝔠.returnPairSkeleton.meanMatrix (ht.tableLaw ht.ne_top).rows).toMatrix.realRadius =
      (𝔠.visitKernel t).toMatrix.realRadius := by
  have hw : ∀ v (r : 𝔠.ReturnPair), pairWeight t v r ≠ ⊤ := fun v r => by
    unfold pairWeight; split_ifs
    · exact ht.ne_top _ _
    · exact ENNReal.zero_ne_top
  refine Matrix.realRadius_eq_of_mul_eq_mul (L := Matrix.of fun v r => (pairWeight t v r).toReal)
    (NonnegKernel.toMatrix_nonneg _) (NonnegKernel.toMatrix_nonneg _)
    (fun _ _ => ENNReal.toReal_nonneg) ?_ (fun r => ⟨r.1.1, ?_⟩) fun v => ?_
  · ext v q
    have h := congrFun (ht.outletSum_meanMatrix (Pi.single q 1)) v
    simp only [Matrix.mul_apply, Matrix.of_apply, NonnegKernel.toMatrix_apply]
    simp only [outletSum, NonnegKernel.smul_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      tsum_fintype, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (hw _ _)
        (meanMatrix_returnPairSkeleton_ne_top _ _ _),
      ENNReal.toReal_sum fun w _ => ENNReal.mul_ne_top (visitKernel_ne_top ht.ne_top _ _)
        (hw _ _)] at h'
    simpa only [ENNReal.toReal_mul] using h'
  · refine ENNReal.toReal_pos ?_ (hw _ _)
    unfold pairWeight
    rw [if_pos rfl]
    exact ht.ne_zero_iff.2 r.2
  · obtain ⟨x, hx⟩ : ∃ x, t v x ≠ 0 := by
      by_contra hne
      push Not at hne
      exact one_ne_zero ((ht.tsum_eq v).symm.trans (ENNReal.tsum_eq_zero.2 hne))
    refine ⟨⟨(v, x), ht.canReturnBy v x hx⟩, ENNReal.toReal_pos ?_ (hw _ _)⟩
    unfold pairWeight
    rw [if_pos rfl]
    exact hx

/-- **The verdict is the same at every unit return table**: a finite chain returns with probability
one from every vertex exactly when the matrix of the visits read at any one unit return table has
rate at most one. -/
theorem IsUnitReturnTable.returns_iff {t : V → V → ℝ≥0∞} (ht : 𝔠.IsUnitReturnTable t) :
    (∀ v, ∑' x, 𝔠.returnProb v x = 1) ↔ (𝔠.visitKernel t).toMatrix.realRadius ≤ 1 := by
  classical
  rw [← ht.eq_returnProb_iff, ht.toIsReturnTable.eq_returnProb_iff_realRadius ht.ne_top,
    ht.realRadius_eq]

/-- **When a finite chain with several outlets returns with probability one**: a recursive Markov
chain with finitely many vertices, any number of outlets and no condition of irreducibility returns
with probability one from every vertex exactly when its system of equations has a solution whose
rows sum to one, which is zero at the pairs that are not returnable, and at which the matrix of the
visits has rate at most one. That solution is then the table of the return probabilities
(`IsUnitReturnTable.returns_iff`, `IsUnitReturnTable.eq_returnProb_iff`). -/
theorem returns_iff_exists_unitReturnTable :
    (∀ v, ∑' x, 𝔠.returnProb v x = 1) ↔
      ∃ t : V → V → ℝ≥0∞, 𝔠.IsUnitReturnTable t ∧ (𝔠.visitKernel t).toMatrix.realRadius ≤ 1 := by
  constructor
  · intro h
    have ht := isUnitReturnTable_returnProb h
    exact ⟨_, ht, ht.returns_iff.1 h⟩
  · rintro ⟨t, ht, h⟩
    exact ht.returns_iff.2 h

/-- **When a chain returns with probability one from one start.** When every vertex is reached from
`s`, the chain returns with probability one from `s` iff its system of equations has a unit return
table whose matrix of the visits has spectral radius at most one. -/
theorem returns_from_iff_exists_unitReturnTable {s : V} (hs : ∀ v, 𝔠.ReachedFrom s v) :
    ∑' x, 𝔠.returnProb s x = 1 ↔
      ∃ t : V → V → ℝ≥0∞, 𝔠.IsUnitReturnTable t ∧ (𝔠.visitKernel t).toMatrix.realRadius ≤ 1 :=
  (tsum_returnProb_eq_one_iff_forall_reachedFrom.trans
    ⟨fun h v => h v (hs v), fun h v _ => h v⟩).trans returns_iff_exists_unitReturnTable

open scoped Classical in
/-- **When a finite chain returns at finite expected charge**: at a charge positive on the
returnable pairs, a finite chain returns with probability one from every vertex with returning runs
of finite expected charge exactly when its system of equations has a unit return table at which the
matrix of the visits has rate less than one. -/
theorem returns_finite_iff_exists_unitReturnTable
    {γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0}
    (hγ : 𝔠.returnPairSkeleton.IsPositiveCharge γ) :
    ((∀ v, ∑' x, 𝔠.returnProb v x = 1) ∧ ∀ v, 𝔠.returningCharge γ v ≠ ⊤) ↔
      ∃ t : V → V → ℝ≥0∞, 𝔠.IsUnitReturnTable t ∧ (𝔠.visitKernel t).toMatrix.realRadius < 1 := by
  have key : ∀ (ht : 𝔠.IsUnitReturnTable 𝔠.returnProb),
      𝔠.returnPairSkeleton.HasFiniteExpectedCharge γ 𝔠.pairLaw.rows ↔
        (𝔠.visitKernel 𝔠.returnProb).toMatrix.realRadius < 1 := by
    intro ht
    rw [← ht.realRadius_eq, tableLaw_returnProb_rows,
      hasFiniteExpectedCharge_iff_of_finite hγ 𝔠.pairLaw]
    refine ⟨fun h => h.2.1, fun h => ⟨meanMatrix_returnPairSkeleton_ne_top _, h, fun r => ?_⟩⟩
    rw [chargePerNode_apply]
    have : Finite (𝔠.returnPairSkeleton.Production r) :=
      inferInstanceAs (Finite {s : Option V // 𝔠.IsReturnStep r.1.1 r.1.2 s})
    have := Fintype.ofFinite (𝔠.returnPairSkeleton.Production r)
    rw [tsum_fintype]
    exact (ENNReal.sum_lt_top.2 fun p _ =>
      ENNReal.mul_lt_top (PMF.apply_ne_top (𝔠.pairLaw.productionLaw r) p).lt_top
        ENNReal.coe_lt_top).ne
  constructor
  · rintro ⟨h1, h2⟩
    have ht := isUnitReturnTable_returnProb h1
    exact ⟨_, ht, (key ht).1 (hasFiniteExpectedCharge_pairLaw h2)⟩
  · rintro ⟨t, ht, h⟩
    have h1 := ht.returns_iff.2 h.le
    obtain rfl := ht.eq_returnProb_iff.2 h1
    refine ⟨h1, fun v => ?_⟩
    unfold returningCharge
    rw [tsum_fintype]
    exact (ENNReal.sum_lt_top.2 fun x _ => ENNReal.mul_lt_top (returnProb_ne_top _ _).lt_top
      ((key ht).2 h _).lt_top).ne

end Finite

/-- **A unit return table always exists**: in a finite chain every vertex of which has a returnable
outlet, the system of equations has a unit return table, whether or not the chain returns with
probability one. -/
theorem exists_isUnitReturnTable [Finite V] (h : ∀ v, ∃ x, 𝔠.CanReturnBy v x) :
    ∃ t : V → V → ℝ≥0∞, 𝔠.IsUnitReturnTable t := by
  classical
  have := Fintype.ofFinite V
  let K : Set (V → V → ℝ) :=
    {t | ∀ v, (∀ x, 0 ≤ t v x) ∧ ∑ x, t v x = 1 ∧ ∀ x, ¬𝔠.CanReturnBy v x → t v x = 0}
  let F : (V → V → ℝ) → V → V → ℝ := fun t v x =>
    match 𝔠.kind v with
    | .outlet => if x = v then 1 else 0
    | .ordinary => ∑ w, (𝔠.transition v w).toReal * t w x
    | .call => ∑ y, t (𝔠.inlet v) y * t (𝔠.returnVertex v y) x
  have hconv : Convex ℝ K := by
    intro t ht u hu a b ha hb hab v
    obtain ⟨h1, h2, h3⟩ := ht v
    obtain ⟨h4, h5, h6⟩ := hu v
    refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
    · have := mul_nonneg ha (h1 x)
      have := mul_nonneg hb (h4 x)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h2, h5, mul_one, hab]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3 x hx, h6 x hx, mul_zero, add_zero]
  have hcomp : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → V → ℝ)) (b := 1)) ?_ ?_
    · have : K = (⋂ v, ⋂ x, {t : V → V → ℝ | 0 ≤ t v x}) ∩ ((⋂ v, {t | ∑ x, t v x = 1}) ∩
          ⋂ v, ⋂ x, ⋂ _ : ¬𝔠.CanReturnBy v x, {t | t v x = 0}) := by
        ext t
        simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨fun h => ⟨fun v => (h v).1, fun v => (h v).2.1, fun v => (h v).2.2⟩,
          fun h v => ⟨h.1 v, h.2.1 v, h.2.2 v⟩⟩
      rw [this]
      refine (isClosed_iInter fun v => isClosed_iInter fun x =>
        isClosed_le continuous_const (by fun_prop)).inter
        ((isClosed_iInter fun v => isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_iInter fun v => isClosed_iInter fun x => isClosed_iInter fun _ =>
            isClosed_eq (by fun_prop) continuous_const))
    · intro t ht
      refine ⟨fun v x => (ht v).1 x, fun v x => ?_⟩
      exact (Finset.single_le_sum (fun y _ => (ht v).1 y) (Finset.mem_univ x)).trans_eq
        (ht v).2.1
  have hne : K.Nonempty := by
    choose o ho using h
    refine ⟨fun v x => if x = o v then 1 else 0, fun v => ⟨fun x => ?_, by simp, fun x hx => ?_⟩⟩
    · dsimp only; split_ifs <;> norm_num
    · exact if_neg fun h' => hx (by rw [h']; exact ho v)
  have hF : Continuous F := by
    refine continuous_pi fun v => continuous_pi fun x => ?_
    simp only [F]
    cases 𝔠.kind v <;> fun_prop
  have hsum1 : ∀ v, ∑ w, (𝔠.transition v w).toReal = 1 := by
    intro v
    rw [← ENNReal.toReal_sum fun w _ => PMF.apply_ne_top _ _,
      ← tsum_fintype (L := .unconditional V),
      PMF.tsum_coe, ENNReal.toReal_one]
  have hmaps : Set.MapsTo F K K := by
    intro t ht v
    simp only [F]
    rcases hk : 𝔠.kind v with _ | _ | _
    · refine ⟨fun x => ?_, by simp, fun x hx => if_neg fun h' =>
        hx ((canReturnBy_outlet_iff hk).2 h')⟩
      dsimp only; split_ifs <;> norm_num
    · refine ⟨fun x => Finset.sum_nonneg fun w _ =>
        mul_nonneg ENNReal.toReal_nonneg ((ht w).1 x), ?_, fun x hx => ?_⟩
      · dsimp only
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, (ht _).2.1, mul_one, hsum1]
      · refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hw : 𝔠.transition v w = 0
        · rw [hw, ENNReal.toReal_zero, zero_mul]
        · rw [(ht w).2.2 x fun h' => hx (.ordinary hk hw h'), mul_zero]
    · refine ⟨fun x => Finset.sum_nonneg fun y _ => mul_nonneg ((ht _).1 y) ((ht _).1 x), ?_,
        fun x hx => ?_⟩
      · dsimp only
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, (ht _).2.1, mul_one]
      · refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : 𝔠.CanReturnBy (𝔠.inlet v) y
        · rw [(ht _).2.2 x fun h' => hx (.call hk (mem_outlets_of_canReturnBy hy) hy h'), mul_zero]
        · rw [(ht _).2.2 y hy, zero_mul]
  obtain ⟨t, ht, hfix⟩ := hconv.exists_fixedPoint_of_isCompact hcomp hne hF.continuousOn hmaps
  have hfix' : ∀ v x, F t v x = t v x := fun v x => congrFun (congrFun hfix v) x
  have h0 : ∀ v x, 0 ≤ t v x := fun v => (ht v).1
  have hsupp : ∀ v x, ENNReal.ofReal (t v x) ≠ 0 → 𝔠.CanReturnBy v x := by
    intro v x hx
    by_contra hr
    exact hx (by rw [(ht v).2.2 x hr, ENNReal.ofReal_zero])
  refine ⟨fun v x => ENNReal.ofReal (t v x), ⟨⟨fun v hv x _ => ?_, fun x hx => ?_,
    fun x hx y _ hne => ?_, fun c hc x _ => ?_⟩, hsupp⟩, fun v => ?_⟩
  · rw [← hfix' v x]
    simp only [F, hv]
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg (h0 _ _),
      tsum_fintype]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  · rw [← hfix' x x]; simp [F, hx]
  · by_contra h'
    exact hne ((canReturnBy_outlet_iff hx).1 (hsupp _ _ h'))
  · rw [← hfix' c x]
    simp only [F, hc]
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (h0 _ _) (h0 _ _)]
    refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset
      (s := 𝔠.outlets (𝔠.routine (𝔠.inlet c)))
      (f := fun y => ENNReal.ofReal (t (𝔠.inlet c) y) *
        ENNReal.ofReal (t (𝔠.returnVertex c y) x)) fun y hy =>
      mem_outlets_of_canReturnBy (hsupp _ _ (mul_ne_zero_iff.1 hy).1)).symm
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun y _ => ENNReal.ofReal_mul (h0 _ _)
  · rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 v x, (ht v).2.1,
      ENNReal.ofReal_one]

/-- **Finite expected charge does not depend on the positive charge**, for a chain on finitely many
vertices that returns with probability one from every vertex. -/
theorem returningCharge_ne_top_of_isPositiveCharge [Finite V]
    (h1 : ∀ v, ∑' x, 𝔠.returnProb v x = 1)
    {γ γ' : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0}
    (hγ : 𝔠.returnPairSkeleton.IsPositiveCharge γ) (hγ' : 𝔠.returnPairSkeleton.IsPositiveCharge γ')
    (h : ∀ v, 𝔠.returningCharge γ v ≠ ⊤) (v : V) : 𝔠.returningCharge γ' v ≠ ⊤ := by
  classical
  let _ := Fintype.ofFinite V
  exact ((returns_finite_iff_exists_unitReturnTable hγ').2
    ((returns_finite_iff_exists_unitReturnTable hγ).1 ⟨h1, h⟩)).2 v

end RecursiveMarkovChain

end PricedGrammars
