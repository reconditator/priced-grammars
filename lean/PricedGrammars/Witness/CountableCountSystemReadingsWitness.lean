/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountableKilledWalkWitness
public import PricedGrammars.Witness.CountableRootlessFlowWitness
public import PricedGrammars.Witness.CountableWalkInvariantMeasureWitness
import PricedGrammars.Countable.DerivationLawIdentification

/-!
# The count system and the finite total on the walk witnesses

Where the tree-law visitation `Gr_Q(s, ·)` is positive and finite and the expected charge `y` is
finite at every rule, the count system at a law's expected uses `Gr_Q(s, R)·Q(p|R)` has as its
finite solutions the fibre `y + 𝔥`, over the finite harmonic functions `𝔥` of the mean matrix
(`CountableSkeleton.countSystem_expectedUses`). Read on three witnesses at the unit charge:

* on the killed walk (`R_0 → ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩ | a` at `(2/5, 3/5)`,
  `(2/5, 2/5, 1/5)`) the harmonic function `𝔥(n) = 2^n − 2^{−n}/4` gives a second solution
  `y + 𝔥`; and the flow `(Gr_Q(s, ·) + 𝔥)·Q` shows that the finite total in the linear sentence
  about expected uses cannot be dropped: the skeleton is linear and productive, the law strictly
  positive, the flow conserves flow with the law's rows, its total is infinite, and its rule
  masses are not the tree-law visitation;
* on the rootless flow (`s → ⟨R_n⟩` at `2^{−n−1}`, `R_n → a | ⟨R_{n−1}⟩`, `R_0 → a`) the only
  finite harmonic function is `0`, so the count system at the expected uses has `y` as its only
  finite solution;
* on the walk at `(mw, pw) = (4/5, 1/2)` the harmonic function `2^n` gives a second solution from
  every start.

On the inexact chain (`R_n → a | ⟨R_{n+1}⟩`, law `(1/2, 1/2)`, solved charge `2 + 2^n`) the
tree-law visitation form `Σ_R Gr_P(s, R)·d(R)` of the expected charge is `2`, against the solved
charge `3` at `R_0`.

## Main results

* `KilledWalkWitness.infiniteTotal_counterexample_pos` — the finite total is needed: a strictly
  positive conserving flow of infinite total that is not the visitation.
* `KilledWalkWitness.countSystem_not_unique` — `y + 𝔥` solves the count system, and `y + 𝔥 ≠ y`.
* `RootlessFlowWitness.countSystem_unique` — the count system has `y` as its only finite solution.
* `WalkInvariantMeasureWitness.countSystem_not_unique` — `y + 2^n` solves the count system, and
  differs from `y`, from every start.
* `InexactChainWitness.tsum_treeLawVisitation_mul_chargePerNode_halfLaw` — `Σ_R Gr_P(s, R)·d(R) = 2`
  while `x(R_0) = 3`.

## Modeling decisions

* The count vectors are the laws' expected uses `Gr_Q(s, R)·Q(p|R)`, with `Gr_Q(s, ·)` the tree-law
  visitation from the start; the laws are given, and no row is formed from counts.
* All values are exact.

## Scope

* Witness facts only; the general statements are in the count-system and tree-law visitation
  modules.

## Tags

witness, countable skeleton, count system, tree-law visitation, harmonic function, flow
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace KilledWalkWitness

theorem treeLawVisitation_ne_zero (n : ℕ) : killedWalk.treeLawVisitation walkLaw.rows 0 n ≠ 0 := by
  induction n with
  | zero => exact treeLawVisitation_self_ne_zero _ _
  | succ n ih =>
    refine treeLawVisitation_ne_zero_of_meanMatrix_ne_zero ih ?_
    rw [meanMatrix_walkLaw_apply]
    simp

theorem expectedCharge_ne_top (n : ℕ) :
    killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows n ≠ ⊤ := by
  rw [expectedCharge_unitCharge, expectedSize_walkLaw]
  exact ENNReal.ofReal_ne_top

/-- **The finite total cannot be dropped from the linear sentence on expected uses**: the killed
walk is linear and productive, its law strictly positive, and the strictly positive flow
`(Gr_Q(R_0, ·) + 𝔥)·Q`, with `𝔥(n) = 2^n − 2^{−n}/4`, has the law's rows, conserves flow with root
mass `𝟙_{R_0}` and has infinite total, while its rule masses are not the visitation. -/
theorem infiniteTotal_counterexample_pos :
    killedWalk.RefsBoundedBy 1 ∧ killedWalk.Productive ∧ IsPositiveLaw walkLaw ∧
      (∀ R p, flow R p = killedWalk.ruleMass flow R * walkLaw.rows R p) ∧
      (∀ R (p : killedWalk.Production R), 0 < flow R p) ∧
      killedWalk.ConservesFlow flow (Pi.single 0 1) ∧
      ∑' R, killedWalk.ruleMass flow R = ⊤ ∧
      killedWalk.ruleMass flow ≠ killedWalk.treeLawVisitation walkLaw.rows 0 := by
  refine ⟨fun n p => ?_, fun n => ?_, fun n p => ?_, fun n p => ?_, flow_pos, conservesFlow_flow,
    tsum_ruleMass_flow, fun h => ?_⟩
  · cases n with
    | zero =>
      change Fin 2 at p
      fin_cases p <;> simp [refCount, killedWalk, mult]
    | succ n =>
      change Fin 3 at p
      fin_cases p <;> simp [refCount, killedWalk, mult]
  · cases n with
    | zero =>
      exact .step (show killedWalk.Production 0 from (1 : Fin 2)) fun S hS => by
        simp [killedWalk, mult] at hS
    | succ n =>
      exact .step (show killedWalk.Production (n + 1) from (2 : Fin 3)) fun S hS => by
        simp [killedWalk, mult] at hS
  · have h := ENNReal.coe_pos.2 (lawRow_pos n p)
    rw [← walkLaw_rows, ProperLaw.rows_apply] at h
    exact h
  · rw [ruleMass_flow]; rfl
  · have h0 := congrFun h 0
    rw [ruleMass_flow] at h0
    have h1 : harmonicFn 0 = 0 := by
      have := (ENNReal.add_right_inj (KilledWalkWitness.treeLawVisitation_ne_top 0)).1 (h0.trans
          (add_zero _).symm)
      exact this
    exact (harmonicFn_pos 0).ne' h1

/-- **The count system at the expected uses has a second solution on the killed walk**: at the unit
charge and the counts `v_{R_0}(R)·Q(p|R)`, `y + 𝔥` is a finite solution, and `y + 𝔥 ≠ y`, where `y`
is the expected charge and `𝔥(n) = 2^n − 2^{−n}/4`. -/
theorem countSystem_not_unique :
    killedWalk.IsCountSystemSolution killedWalk.unitCharge
        (fun R p => killedWalk.treeLawVisitation walkLaw.rows 0 R * walkLaw.rows R p)
        (killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows + harmonicFn) ∧
      (∀ R, (killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows + harmonicFn) R ≠
        ⊤) ∧
      killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows + harmonicFn ≠
        killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows := by
  have himg := countSystem_expectedUses_eq_image (γ := killedWalk.unitCharge) walkLaw
    treeLawVisitation_ne_zero KilledWalkWitness.treeLawVisitation_ne_top expectedCharge_ne_top
  have hmem : killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows + harmonicFn ∈
      (killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows + ·) ''
        {h | (killedWalk.meanMatrix walkLaw.rows).IsHarmonic h ∧ ∀ R, h R ≠ ⊤} :=
    ⟨harmonicFn, ⟨isHarmonic_harmonicFn, fun _ => ENNReal.ofReal_ne_top⟩, rfl⟩
  rw [← himg] at hmem
  refine ⟨hmem.1, hmem.2, fun h => ?_⟩
  have h0 := congrFun h 0
  rw [Pi.add_apply] at h0
  have h1 : harmonicFn 0 = 0 :=
    (ENNReal.add_right_inj (expectedCharge_ne_top 0)).1 (h0.trans (add_zero _).symm)
  exact (harmonicFn_pos 0).ne' h1

end KilledWalkWitness

namespace RootlessFlowWitness

/-- **The count system at the expected uses is unique on the rootless flow**: at the unit charge
and the counts `Gr_Q(s, R)·Q(p|R)`, the expected charge `y` is the only solution finite at every
rule (the only finite harmonic function is `0`). -/
theorem countSystem_unique (x : Option ℕ → ℝ≥0∞)
    (hx : rootlessSkeleton.IsCountSystemSolution rootlessSkeleton.unitCharge
      (fun R p => rootlessSkeleton.treeLawVisitation rootlessLaw.rows none R * rootlessLaw.rows R p)
          x)
    (hfin : ∀ R, x R ≠ ⊤) :
    x = rootlessSkeleton.expectedCharge rootlessSkeleton.unitCharge rootlessLaw.rows := by
  have hv0 : ∀ R, rootlessSkeleton.treeLawVisitation rootlessLaw.rows none R ≠ 0 := fun R => by
    rw [treeLawVisitation_rootlessLaw]; exact (visitFn_pos R).ne'
  have hys : rootlessSkeleton.expectedCharge rootlessSkeleton.unitCharge rootlessLaw.rows
      none ≠ ⊤ := by
    rw [expectedCharge_unitCharge, expectedSize_rootlessLaw]
    exact ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)
  have hy : ∀ R, rootlessSkeleton.expectedCharge rootlessSkeleton.unitCharge
      rootlessLaw.rows R ≠ ⊤ := fun R =>
    expectedCharge_ne_top_of_treeLawVisitation_ne_zero _ _ hys (hv0 R)
  exact (countSystem_expectedUses_unique_iff (γ := rootlessSkeleton.unitCharge) rootlessLaw hv0
    RootlessFlowWitness.treeLawVisitation_ne_top hy).2 (fun h hh _ => eq_zero_of_isHarmonic hh) x hx
        hfin

end RootlessFlowWitness

namespace WalkInvariantMeasureWitness

open SurvivingOutputWitness

theorem treeLawVisitation_ne_zero (s n : ℤ) : binaryWalk.treeLawVisitation walkLaw.rows s n ≠ 0
    := by
  have hK : ∀ m k : ℤ, k - m = 1 ∨ k - m = -1 → binaryWalk.meanMatrix walkLaw.rows m k ≠ 0 :=
    fun m k h => by rw [meanMatrix_walkLaw_apply, if_pos h]; simp
  have hup : ∀ j : ℕ, binaryWalk.treeLawVisitation walkLaw.rows s (s + j) ≠ 0 ∧
      binaryWalk.treeLawVisitation walkLaw.rows s (s - j) ≠ 0 := by
    intro j
    induction j with
    | zero => simpa using treeLawVisitation_self_ne_zero walkLaw.rows s
    | succ j ih =>
      refine ⟨treeLawVisitation_ne_zero_of_meanMatrix_ne_zero ih.1
          (hK _ _ (Or.inl (by push_cast; ring))),
        treeLawVisitation_ne_zero_of_meanMatrix_ne_zero ih.2 (hK _ _ (Or.inr (by push_cast; ring)))⟩
  rcases le_total s n with h | h
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have := (hup j).1
    rwa [← hj, add_sub_cancel] at this
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have := (hup j).2
    rwa [← hj, sub_sub_cancel] at this

theorem expectedCharge_ne_top (n : ℤ) :
    binaryWalk.expectedCharge binaryWalk.unitCharge walkLaw.rows n ≠ ⊤ := by
  rw [expectedCharge_unitCharge, expectedSize_walkLaw]
  exact ENNReal.ofNat_ne_top

/-- **The count system at the expected uses has a second solution on the walk** at
`(mw, pw) = (4/5, 1/2)`: from every start `s`, at the unit charge and the counts
`Gr_Q(s, R)·Q(p|R)`, `y + 2^n` is a finite solution, and `y + 2^n ≠ y`, where `y` is the expected
charge. -/
theorem countSystem_not_unique (s : ℤ) :
    binaryWalk.IsCountSystemSolution binaryWalk.unitCharge
        (fun R p => binaryWalk.treeLawVisitation walkLaw.rows s R * walkLaw.rows R p)
        (binaryWalk.expectedCharge binaryWalk.unitCharge walkLaw.rows + twoPow) ∧
      (∀ R, (binaryWalk.expectedCharge binaryWalk.unitCharge walkLaw.rows + twoPow) R ≠ ⊤) ∧
      binaryWalk.expectedCharge binaryWalk.unitCharge walkLaw.rows + twoPow ≠
        binaryWalk.expectedCharge binaryWalk.unitCharge walkLaw.rows := by
  have htw : ∀ n, twoPow n ≠ ⊤ := fun n => twoPow_mem_invariantMeasureCone.2 n
  have himg := countSystem_expectedUses_eq_image (γ := binaryWalk.unitCharge) walkLaw
    (treeLawVisitation_ne_zero s) (WalkInvariantMeasureWitness.treeLawVisitation_ne_top s)
        expectedCharge_ne_top
  have hmem : binaryWalk.expectedCharge binaryWalk.unitCharge walkLaw.rows + twoPow ∈
      (binaryWalk.expectedCharge binaryWalk.unitCharge walkLaw.rows + ·) ''
        {h | (binaryWalk.meanMatrix walkLaw.rows).IsHarmonic h ∧ ∀ R, h R ≠ ⊤} :=
    ⟨twoPow, ⟨isHarmonic_twoPow, htw⟩, rfl⟩
  rw [← himg] at hmem
  refine ⟨hmem.1, hmem.2, fun h => ?_⟩
  have h0 := congrFun h 0
  rw [Pi.add_apply] at h0
  have h1 : twoPow 0 = 0 :=
    (ENNReal.add_right_inj (expectedCharge_ne_top 0)).1 (h0.trans (add_zero _).symm)
  simp [twoPow] at h1

end WalkInvariantMeasureWitness

namespace InexactChainWitness

/-- **The tree-law visitation form of the expected charge on the inexact chain**:
`Σ_R v_{R_0}(R)·d(R) = 2` at the law `(1/2, 1/2)` and the unit charge, while the solved charge of
its profile is `x(R_0) = 3`. -/
theorem tsum_treeLawVisitation_mul_chargePerNode_halfLaw :
    ∑' R, passStop.treeLawVisitation halfLaw.rows 0 R *
        passStop.chargePerNode passStop.unitCharge halfLaw.rows R = 2 ∧
      solvedCharge 0 = 3 := by
  refine ⟨?_, by norm_num [solvedCharge]⟩
  rw [← expectedCharge_eq_tsum_treeLawVisitation_mul, expectedCharge_halfLaw]

end InexactChainWitness

end CountableSkeleton

end PricedGrammars
