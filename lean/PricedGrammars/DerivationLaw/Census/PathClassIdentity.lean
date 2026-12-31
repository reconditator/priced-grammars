/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.PathClassStrata
public import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic

/-!
# The growth rate of the derivation strata where every production carries at most one reference

The stratum sums from a start count the derivations of each size, weighted by the powered
probability of the derivation. Their growth rate is the pressure. This module identifies that growth
rate, on a productive skeleton at strictly positive rows and at every nonnegative order, with the
logarithm of the spectral radius of the powered transfer matrix on the rules the start reaches,
whenever every production of every rule the start reaches carries at most one reference occurrence
and that radius is positive.

The route is a Cauchy–Hadamard argument. The stratum sums are the powers of the powered transfer
matrix against the exit weight, so their generating series is the resolvent of the block on the
reach: it converges strictly below the reciprocal of the block's radius and diverges strictly
above it, and a sequence whose power series has that radius of convergence grows at the logarithm
of the radius. The size decay rate is the same statement at order one, where the powered transfer
matrix is the mean matrix, read with a cyclic component in the reach to keep the radius positive.

## Main results

* `PathClassPressure.pressure_eq_log_componentRadius` — the identity: the growth rate of the
  stratum sums is the logarithm of the block's radius.
* `PathClassPressure.sizeDecayRate_eq_neg_log_componentRadius` — the same at order one, in the
  decay-rate form.
* `PathClassPressure.componentRadius_pos_of_not_isAcyclicBelow` — a cyclic component in the reach
  makes the block's radius positive.

## Modeling decisions

* **The radius is read on the reach**, as `Matrix.componentRadius` of the powered transfer matrix on
  the
  down-closure of the start; the down-closure is closed under references, so the block's powers
  are the matrix's powers out of it.
* **Two general facts come from other modules.** The Cauchy–Hadamard step (a sequence whose power
  series converges below a threshold's reciprocal and diverges above it grows at the logarithm of
  the threshold) is `PathClassPressure.expGrowthSup_eq_log_of_tsum` of `GradedMass`; strict
  positivity of the priced rows is `Skeleton.isPositiveLaw_of_isDrawnRows` of
  `PricedGrammars.Pricing.ComponentPassSolve`. Both are used here.
* **Positivity of the radius is a hypothesis**, not a conclusion: at an acyclic reach the strata
  vanish past a finite size and the growth rate is `⊥`, where no logarithm is read. The second
  statement supplies that positivity from a cyclic component in the reach.
* **The law is strictly positive.** The priced rows are positive at every production of
  a rule that has one, which is what makes each rule's derivations carry positive weight; without
  it the strata can vanish and the growth rate is `⊥` while the radius is positive.

## Scope

The identity is proved only under the one-reference hypothesis on the reach; nothing here bounds
the growth rate against the radius when a production carries two references, in either direction.
The order is nonnegative throughout. No claim is made about the value of the growth rate at an
order where the radius vanishes, about convergence of the strata themselves, or about a rate of
convergence.

## Tags

skeleton, derivation, stratum sum, pressure, spectral radius, reach, Cauchy–Hadamard
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace PathClassPressure

/-! ### Positivity and closure on the reach -/

variable {V : Type*} [Fintype V] [DecidableEq V]

open Skeleton SingleReferenceStrata

omit [DecidableEq V] in
/-- At a strictly positive assignment the powered transfer matrix is positive along a
reference. -/
lemma poweredMatrix_pos {G : Skeleton V} {Q : G.ProdFun}
    (hQpos : ∀ R (p : G.Production R), 0 < Q R p) (β : ℝ) {R S : V} (h : Condensation.Refs G R S) :
    0 < G.poweredMatrix Q β R S := by
  obtain ⟨p, hp⟩ := h
  rw [poweredMatrix_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun q : G.Production R => Q R q ^ β * (G.mult R q S : ℝ))
    (fun q _ => mul_nonneg (Real.rpow_nonneg (hQpos R q).le β) (Nat.cast_nonneg _))
    (Finset.mem_univ p))
  exact mul_pos (Real.rpow_pos_of_pos (hQpos R p) β)
    (by exact_mod_cast Nat.pos_of_ne_zero hp)

/-- At a strictly positive assignment, reachability in the dependency graph gives a positive entry
in a power of the powered transfer matrix. -/
lemma exists_pow_pos_of_reach {G : Skeleton V} {Q : G.ProdFun}
    (hQpos : ∀ R (p : G.Production R), 0 < Q R p) (β : ℝ) {R S : V}
    (h : Condensation.ReachByStep G R S) :
    ∃ k : ℕ, k ≠ 0 ∧ 0 < (G.poweredMatrix Q β ^ k) R S := by
  have hnn := poweredMatrix_nonneg (G := G) (Q := Q) (fun R p => (hQpos R p).le) β
  induction h with
  | single hRS => exact ⟨1, one_ne_zero, by rw [pow_one]; exact poweredMatrix_pos hQpos β hRS⟩
  | tail _ hTS ih =>
      obtain ⟨k, -, hk⟩ := ih
      refine ⟨k + 1, Nat.succ_ne_zero k, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hk (poweredMatrix_pos hQpos β hTS))
        (Finset.single_le_sum
          (fun j _ => mul_nonneg (Matrix.pow_apply_nonneg hnn k _ j) (hnn j _))
          (Finset.mem_univ _))

/-- The down-closure of a rule is forward-closed for the powered transfer matrix. -/
lemma forwardClosed_downClosure {G : Skeleton V} (Q : G.ProdFun) (β : ℝ) (s : V) :
    (G.poweredMatrix Q β).ForwardClosed ((Condensation.downClosure G s : Finset V) : Set V) := by
  intro i hi j hj
  by_contra hnot
  rw [poweredMatrix_eq_zero_of_notMem (Finset.mem_coe.1 hi) (by simpa using hnot)] at hj
  exact lt_irrefl _ hj

/-- **Productivity gives a size at which the exit-weighted powers are positive**, at every rule of
the reach, when every production of every rule of the reach carries at most one reference. Here `G`
is productive, `Q` is strictly positive and `β ≥ 0`. -/
lemma exists_pow_mulVec_exitWeight_pos {G : Skeleton V} {Q : G.ProdFun}
    (hprod : G.Productive) (hQpos : ∀ R (p : G.Production R), 0 < Q R p) {β : ℝ} (hβ : 0 ≤ β)
    {s : V} (hpath : Condensation.IsPathClassFrom G s) {i : V}
    (hi : i ∈ Condensation.downClosure G s) :
    ∃ k : ℕ, 0 < (G.poweredMatrix Q β ^ k *ᵥ exitWeight G Q β) i := by
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive (hprod i)
  have hne : DerivationLaw.nodeCount τ ≠ 0 := by
    cases τ with
    | node p ch => rw [DerivationLaw.nodeCount_node]; omega
  obtain ⟨n, hn⟩ : ∃ n, DerivationLaw.nodeCount τ = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hne)).symm⟩
  refine ⟨n, ?_⟩
  have hpos : 0 < G.strataSum Q i (n + 1) β := by
    rw [strataSum_eq]
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
    rw [if_pos hn]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hQpos τ))
      ENNReal.ofReal_ne_top
  rw [strataSum_succ_eq_mulVec (fun R p => (hQpos R p).le) hβ hpath n hi] at hpos
  exact ENNReal.ofReal_pos.1 hpos

/-! ### The path-class identity -/

/-- The generating series of the stratum sums in `z`, read through the powers of the transfer
matrix. Here `Q` is nonnegative, `0 ≤ β`, `0 ≤ z`, and every production of every rule in the
down-closure of `s` carries at most one reference. -/
lemma tsum_pow_strataSum {G : Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {β : ℝ} (hβ : 0 ≤ β) {s : V}
    (hpath : Condensation.IsPathClassFrom G s) {z : ℝ} (hz : 0 ≤ z) :
    ∑' n : ℕ, ENNReal.ofReal z ^ n * G.strataSum Q s n β
      = ∑' n : ℕ, ENNReal.ofReal
          (z ^ (n + 1) * (G.poweredMatrix Q β ^ n *ᵥ exitWeight G Q β) s) := by
  have hs : s ∈ Condensation.downClosure G s := (Condensation.mem_downClosure G s s).2 (Or.inl rfl)
  rw [tsum_eq_zero_add' (f := fun n : ℕ => ENNReal.ofReal z ^ n * G.strataSum Q s n β)
    ENNReal.summable]
  rw [strataSum_zero, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [strataSum_succ_eq_mulVec hQ hβ hpath n hs, ENNReal.ofReal_mul (pow_nonneg hz _),
    ENNReal.ofReal_pow hz]

/-- **The path-class identity.** When every production of every rule the start reaches carries at
most one reference, the growth rate of the stratum sums at a nonnegative order is the logarithm of
the spectral radius of the powered transfer matrix on the reach, wherever that radius is positive.
Here `G` is productive and the weights `Q` are strictly positive. -/
theorem pressure_eq_log_componentRadius {G : Skeleton V} {Q : G.ProdFun}
    (hprod : G.Productive) (hQpos : ∀ R (p : G.Production R), 0 < Q R p) {β : ℝ} (hβ : 0 ≤ β)
    {s : V} (hpath : Condensation.IsPathClassFrom G s)
    (hrho : 0 < componentRadius (G.poweredMatrix Q β) (Condensation.downClosure G s)) :
    G.pressure Q s β
      = ((Real.log (componentRadius (G.poweredMatrix Q β)
          (Condensation.downClosure G s)) : ℝ) : EReal) := by
  set A := G.poweredMatrix Q β with hA
  set C := Condensation.downClosure G s with hC
  set b := exitWeight G Q β with hb
  have hQ : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQpos R p).le
  have hAnn : ∀ i j, 0 ≤ A i j := poweredMatrix_nonneg hQ β
  have hbnn : ∀ j, 0 ≤ b j := exitWeight_nonneg hQ β
  have hfc : A.ForwardClosed ((C : Finset V) : Set V) := forwardClosed_downClosure Q β s
  have hs : s ∈ C := (Condensation.mem_downClosure G s s).2 (Or.inl rfl)
  have hreach : ∀ i ∈ C, ∃ k : ℕ, 0 < (A ^ k) s i := by
    intro i hi
    rcases (Condensation.mem_downClosure G s i).1 hi with rfl | h
    · exact ⟨0, by simp⟩
    · obtain ⟨k, -, hk⟩ := exists_pow_pos_of_reach hQpos β h
      exact ⟨k, hk⟩
  have hexit : ∀ i ∈ C, ∃ k : ℕ, 0 < (A ^ k *ᵥ b) i := fun i hi =>
    exists_pow_mulVec_exitWeight_pos hprod hQpos hβ hpath hi
  have hnetop : ∀ n : ℕ, G.strataSum Q s n β ≠ ⊤ := by
    intro n
    cases n with
    | zero => rw [strataSum_zero]; exact ENNReal.zero_ne_top
    | succ m => rw [strataSum_succ_eq_mulVec hQ hβ hpath m hs]; exact ENNReal.ofReal_ne_top
  rw [pressure_eq]
  refine expGrowthSup_eq_log_of_tsum hnetop hrho ?_ ?_
  · intro z hz hzr
    have hsum : Summable fun n : ℕ => z ^ n * (A ^ n *ᵥ b) s :=
      Matrix.summable_mul_pow_mulVec_of_componentRadius hAnn hfc b hz.le hzr hs
    have hsum' : Summable fun n : ℕ => z ^ (n + 1) * (A ^ n *ᵥ b) s := by
      refine (hsum.mul_left z).congr fun n => ?_
      rw [pow_succ]
      ring
    rw [tsum_pow_strataSum hQ hβ hpath hz.le,
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (pow_nonneg hz.le _)
          (Matrix.mulVec_nonneg (fun i j => Matrix.pow_apply_nonneg hAnn n i j) hbnn s)) hsum']
    exact ENNReal.ofReal_ne_top
  · intro z hz hzr
    by_contra hcon
    rw [tsum_pow_strataSum hQ hβ hpath hz.le] at hcon
    have hsumreal : Summable fun n : ℕ =>
        (ENNReal.ofReal (z ^ (n + 1) * (A ^ n *ᵥ b) s)).toReal := ENNReal.summable_toReal hcon
    have hsum' : Summable fun n : ℕ => z ^ (n + 1) * (A ^ n *ᵥ b) s := by
      refine hsumreal.congr fun n => ?_
      exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hz.le _)
        (Matrix.mulVec_nonneg (fun i j => Matrix.pow_apply_nonneg hAnn n i j) hbnn s))
    have hsum : Summable fun n : ℕ => z ^ n * (A ^ n *ᵥ b) s := by
      refine (hsum'.mul_left z⁻¹).congr fun n => ?_
      rw [pow_succ]
      field_simp
    exact absurd (Matrix.mul_componentRadius_le_one hAnn hfc hbnn hz hreach hexit hsum)
      (not_le.2 hzr)

/-! ### The size decay rate on the path class -/

/-- **A cyclic component in the reach makes the block radius positive** at a strictly positive
assignment. -/
lemma componentRadius_pos_of_not_isAcyclicBelow {G : Skeleton V} {Q : G.ProdFun}
    (hQpos : ∀ R (p : G.Production R), 0 < Q R p) (β : ℝ) {s : V}
    (h : ¬ Condensation.IsAcyclicBelow G s) :
    0 < componentRadius (G.poweredMatrix Q β) (Condensation.downClosure G s) := by
  rw [Condensation.IsAcyclicBelow] at h
  push Not at h
  obtain ⟨S, hS, hnot⟩ := h
  obtain ⟨k, hk, hpos⟩ :=
    exists_pow_pos_of_reach hQpos β (Condensation.reach_self_of_not_isAcyclicComponent G hnot)
  exact Matrix.componentRadius_pos_of_pow_pos
    (poweredMatrix_nonneg (fun R p => (hQpos R p).le) β) (forwardClosed_downClosure Q β s) hS hk
    hpos

/-- **The size decay rate on the path class** is minus the logarithm of the spectral radius of the
mean matrix on the reach, whenever a cyclic component is reachable. Here `G` is productive and `Q`
strictly positive. -/
theorem sizeDecayRate_eq_neg_log_componentRadius {G : Skeleton V} {Q : G.ProdFun}
    (hprod : G.Productive) (hQpos : ∀ R (p : G.Production R), 0 < Q R p) {s : V}
    (hpath : Condensation.IsPathClassFrom G s) (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    G.sizeDecayRate Q s
      = ((-Real.log (componentRadius (G.meanMatrix Q)
          (Condensation.downClosure G s)) : ℝ) : EReal) := by
  have hrho : 0 < componentRadius (G.poweredMatrix Q 1) (Condensation.downClosure G s) :=
    componentRadius_pos_of_not_isAcyclicBelow hQpos 1 hcyc
  rw [sizeDecayRate_eq, pressure_eq_log_componentRadius hprod hQpos zero_le_one hpath hrho,
    poweredMatrix_one, EReal.coe_neg]

end PathClassPressure

namespace Skeleton

/-! ### The least output of the rows of a priced law -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The least output of a priced law is strictly positive.** -/
theorem leastCharge_pos_of_isDrawnRows [Nonempty ((R : V) × G.Production R)]
    {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q) : 0 < G.leastCharge Q :=
  (G.leastCharge_pos_iff Q).2 fun R p => Skeleton.isPositiveLaw_of_isDrawnRows hQ R p

end Skeleton

end PricedGrammars
