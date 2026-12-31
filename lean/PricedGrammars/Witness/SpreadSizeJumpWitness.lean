/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
public import PricedGrammars.Sweep.KeptDrawRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapSpreadSize
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Sweep.Ramp.RampSweepBaseFacts
import PricedGrammars.Sweep.Ramp.SizeCapSpreadSizeAtBudget
import PricedGrammars.Witness.TiedBranchEdgeWitness
import PricedGrammars.Witness.TiedBranchRadiusWitness
import PricedGrammars.Witness.TiedBranchSizeWitness
import PricedGrammars.Witness.TiedBranchThresholdWitness

/-!
# A budget where the spread size jumps, and two repeat measures with one gradient bound

`sps_h(X)` (`PricedGrammars.CappedRamp.spreadSize`) is the least expected size of a law that keeps
the base's shares within every size and puts at most the share `h` on its derivations heavier than
`1/X`. At a gradient bound of at most one the cost at the budget `δ` is logarithmic if and only if
`sps_δ` is (`PricedGrammars.Skeleton.ratioCap_sweep_log_iff_spreadSize_le_log`).

The first grammar is `S → x⟨S⟩ | ⟨A⟩ | ⟨B⟩ | c`, `A → a⟨A⟩ | d`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e`, at the
rows `(1/2, 1/6, 1/6, 1/6)`, `(1/2, 1/2)`, `(1/4, 1/4, 1/2)`. Of the mass of size `n` the `n`
derivations that never visit `B` carry the share `n/(2n − 1)`, which falls to one half and stays
above it. At a share above one half a size of the order of `ln X` suffices. At one half every law
carries an excess of about one over its size on few derivations, and `sps_{1/2}(X)` is at least
`X^{1/5}/11`. So, at a gradient bound of at most one, the cost is logarithmic at every budget
between one half and one, and at least a power of the count at one half.

On the tied-branch grammar `S → ⟨A⟩ | ⟨B⟩` the exact measure and the kept-draw measure at `Λ`
(`PricedGrammars.Ramp.keptDrawMeasure`: each draw kept with probability `1/Λ`, the run charged `Λ²`
times the expected repeats among the kept) both have gradient bound at most `Λ`. At a budget between
`π_A` and `Λ·π_A` the first is logarithmic and the second at least of the order of the square root
of the count.

## Main results

* `PricedGrammars.SpreadSizeJumpWitness.measure_class`,
  `PricedGrammars.SpreadSizeJumpWitness.measure_size` — the masses of the classes and of the sizes.
* `PricedGrammars.SpreadSizeJumpWitness.spreadSize_le_log`,
  `PricedGrammars.SpreadSizeJumpWitness.rpow_le_spreadSize_half` — the spread size is at most
  logarithmic at every share above one half, and at least `X^{1/5}/11` at one half.
* `PricedGrammars.SpreadSizeJumpWitness.sweep_log_of_half_lt`,
  `PricedGrammars.SpreadSizeJumpWitness.rpow_le_sweep_half` — the cost of the sweep: logarithmic at
  every budget between one half and one where the gradient bound is at most one, at least
  `i^{1/10}/44` at one half at every repeat measure.
* `PricedGrammars.TiedBranchSize.tie_linear_le_spreadSize` — on the tied-branch grammar the spread
  size is linear below `π_A`;
  `PricedGrammars.TiedBranchSize.tie_keptDraw_sweep_ge_sqrt` — the cost at the kept-draw measure.
* `PricedGrammars.TiedBranchSize.exists_tie_rows` — the bases of the tie exist;
  `PricedGrammars.TiedBranchSize.tie_two_orders_at_one_bound` — two repeat measures with gradient
  bound at most `Λ`, one base, one budget, two orders of the cost.

## Modeling decisions

* **The bases** are named by their rows. In the first grammar the start references itself. Sizes are
  node counts.
* `PricedGrammars.SpreadSizeJumpWitness.classSum` sums a row assignment over the derivations of a
  given size and number of applications of `B`; at the constant assignment `1` it counts them.

## Scope

Two grammars. The exponents `1/5`, `1/10` and `1/2` are lower bounds; the order of the cost at the
budget one half, and at the kept-draw measure, is not determined here.

## Tags

witness, budget, spread size, jump, gradient bound, expected size, logarithmic cost
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace SpreadSizeJumpWitness

open Skeleton DerivationLaw Condensation ClassInvariantLaw CappedRamp StageClock Occupancy

/-! ### Sums over the derivations below one production -/

section Generic

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- Below a production with no reference there is one derivation. -/
theorem tsum_children_childless {R : V} (p : G.Production R) (h : ∀ U, G.mult R p U = 0)
    (F : G.Derivation R → ℝ≥0∞) :
    ∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
      F (.node p fun U i => c ⟨U, i⟩) = F (childlessDeriv p h) := by
  have : IsEmpty (Σ U, Fin (G.mult R p U)) := ⟨fun c => Fin.elim0 (Fin.cast (h c.1) c.2)⟩
  rw [tsum_congr fun c => congrArg F (node_eq_childlessDeriv p h _)]
  exact tsum_eq_single (fun x => isEmptyElim x) fun c hc => absurd (Subsingleton.elim _ _) hc

variable [DecidableEq V]

/-- Below a production with one reference the derivations are those of the referenced rule. -/
theorem tsum_children_single {R S : V} (p : G.Production R) (h : ∀ U, U ≠ S → G.mult R p U = 0)
    (hS : G.mult R p S = 1) (F : G.Derivation R → ℝ≥0∞) :
    ∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
      F (.node p fun U i => c ⟨U, i⟩) = ∑' σ : G.Derivation S, F (singleChildDeriv p h σ) := by
  let u : Unique (Σ U, Fin (G.mult R p U)) :=
    ⟨⟨⟨S, ⟨0, by omega⟩⟩⟩, fun c => eq_single_occurrence h hS c⟩
  rw [tsum_congr fun c => congrArg F (node_eq_singleChildDeriv p h hS _)]
  exact (Equiv.piUnique fun x : (Σ U, Fin (G.mult R p U)) => G.Derivation x.1).tsum_eq
    fun σ => F (singleChildDeriv p h σ)

theorem visitCount_childlessDeriv (T : V) {R : V} (p : G.Production R)
    (h : ∀ U, G.mult R p U = 0) :
    (childlessDeriv p h).visitCount T = if R = T then 1 else 0 := by
  have : IsEmpty (Σ U, Fin (G.mult R p U)) := ⟨fun c => Fin.elim0 (Fin.cast (h c.1) c.2)⟩
  rw [Derivation.visitCount, childlessDeriv, Derivation.labels_node, Finset.univ_eq_empty,
    Finset.sum_empty, ← zero_add (if R = T then 1 else 0), Multiset.count_cons]
  simp [eq_comm]

theorem visitCount_singleChildDeriv (T : V) {R S : V} (p : G.Production R)
    (h : ∀ U, U ≠ S → G.mult R p U = 0) (hS : G.mult R p S = 1) (σ : G.Derivation S) :
    (singleChildDeriv p h σ).visitCount T = σ.visitCount T + if R = T then 1 else 0 := by
  have hl : (singleChildDeriv p h σ).labels = R ::ₘ σ.labels := by
    rw [singleChildDeriv, Derivation.labels_node, Fintype.sum_eq_single ⟨S, ⟨0, by omega⟩⟩
      fun c hc => absurd (eq_single_occurrence h hS c) hc]
    simp
  rw [Derivation.visitCount, hl, Multiset.count_cons, Derivation.visitCount]
  simp [eq_comm]

/-- The mass, at the row assignment `Q`, of the derivations from `R` with `n` nodes and `k`
applications of the rule `T`. -/
noncomputable def classSum (G : Skeleton V) (T : V) (Q : G.ProdFun) (R : V) (n k : ℕ) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R,
    if nodeCount τ = n ∧ τ.visitCount T = k then ENNReal.ofReal (τ.prob Q) else 0

theorem classSum_zero (T : V) (Q : G.ProdFun) (R : V) (k : ℕ) : classSum G T Q R 0 k = 0 :=
  ENNReal.tsum_eq_zero.2 fun τ => if_neg fun h => by have := one_le_nodeCount τ; omega

/-- The part of a class sum below a production with one reference. Here `Q(p|R)` is nonnegative. -/
theorem tsum_single_class {T R S : V} {Q : G.ProdFun} (p : G.Production R) (hQ : 0 ≤ Q R p)
    (h : ∀ U, U ≠ S → G.mult R p U = 0) (hS : G.mult R p S = 1) (n k : ℕ) :
    ∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
      (if nodeCount (Derivation.node p fun U i => c ⟨U, i⟩) = n + 1 ∧
          (Derivation.node p fun U i => c ⟨U, i⟩).visitCount T = k + (if R = T then 1 else 0)
        then ENNReal.ofReal ((Derivation.node p fun U i => c ⟨U, i⟩).prob Q) else 0) =
      ENNReal.ofReal (Q R p) * classSum G T Q S n k := by
  rw [tsum_children_single p h hS fun τ => if nodeCount τ = n + 1 ∧
    τ.visitCount T = k + (if R = T then 1 else 0) then ENNReal.ofReal (τ.prob Q) else 0, classSum,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun σ => ?_
  rw [nodeCount_singleChildDeriv p h hS, visitCount_singleChildDeriv T p h hS,
    prob_singleChildDeriv Q p h hS, ENNReal.ofReal_mul hQ]
  by_cases hc : nodeCount σ = n ∧ σ.visitCount T = k
  · rw [if_pos hc, if_pos ⟨by omega, by omega⟩]
  · rw [if_neg hc, if_neg fun h' => hc ⟨by omega, by omega⟩, mul_zero]

/-- The part of a class sum below a production with no reference. -/
theorem tsum_childless_class {T R : V} {Q : G.ProdFun} (p : G.Production R)
    (h : ∀ U, G.mult R p U = 0) (n k : ℕ) :
    ∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
      (if nodeCount (Derivation.node p fun U i => c ⟨U, i⟩) = n + 1 ∧
          (Derivation.node p fun U i => c ⟨U, i⟩).visitCount T = k + (if R = T then 1 else 0)
        then ENNReal.ofReal ((Derivation.node p fun U i => c ⟨U, i⟩).prob Q) else 0) =
      if n = 0 ∧ k = 0 then ENNReal.ofReal (Q R p) else 0 := by
  rw [tsum_children_childless p h fun τ => if nodeCount τ = n + 1 ∧
    τ.visitCount T = k + (if R = T then 1 else 0) then ENNReal.ofReal (τ.prob Q) else 0,
    nodeCount_childlessDeriv, visitCount_childlessDeriv, prob_childlessDeriv]
  by_cases hc : n = 0 ∧ k = 0
  · rw [if_pos hc, if_pos ⟨by omega, by omega⟩]
  · rw [if_neg hc, if_neg fun h' => hc ⟨by omega, by omega⟩]

/-- One step of a class sum: the root's production, then the derivations below it. -/
theorem classSum_eq_sum (T : V) (Q : G.ProdFun) (R : V) (n k : ℕ) :
    classSum G T Q R n k = ∑ p : G.Production R,
      ∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
        (if nodeCount (Derivation.node p fun U i => c ⟨U, i⟩) = n ∧
            (Derivation.node p fun U i => c ⟨U, i⟩).visitCount T = k
          then ENNReal.ofReal ((Derivation.node p fun U i => c ⟨U, i⟩).prob Q) else 0) :=
  tsum_derivation_offspring _ _ fun _ _ => rfl

end Generic

/-! ### The grammar -/

/-- **The grammar**: `S → x⟨S⟩ | ⟨A⟩ | ⟨B⟩ | c`, `A → a⟨A⟩ | d`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e`, with
`S = 0`, `A = 1`, `B = 2` and the productions numbered in the order written. -/
abbrev skeleton : Skeleton (Fin 3) where
  Production R := Fin (![4, 2, 3] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ S = 0) ∨ (R = 0 ∧ p.val = 1 ∧ S = 1) ∨
      (R = 0 ∧ p.val = 2 ∧ S = 2) ∨ (R = 1 ∧ p.val = 0 ∧ S = 1) ∨ (R = 2 ∧ p.val ≤ 1 ∧ S = 2)
    then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The rows**: `(1/2, 1/6, 1/6, 1/6)` at `S`, `(1/2, 1/2)` at `A`, `(1/4, 1/4, 1/2)` at `B`. -/
noncomputable def rows : skeleton.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then 1 / 2 else 1 / 6)
  else if R = 1 then 1 / 2 else (if p.val ≤ 1 then 1 / 4 else 1 / 2)

theorem isPositiveLaw_rows : skeleton.IsPositiveLaw rows := fun R p => by
  unfold rows; split_ifs <;> norm_num

theorem isProperLaw_rows : skeleton.IsProperLaw rows := by
  refine ⟨fun R p => (isPositiveLaw_rows R p).le, fun R => ?_⟩
  fin_cases R
  · refine (Fin.sum_univ_four fun p : Fin 4 => rows 0 p).trans ?_
    norm_num [rows]
  · refine (Fin.sum_univ_two fun p : Fin 2 => rows 1 p).trans ?_
    norm_num [rows]
  · refine (Fin.sum_univ_three fun p : Fin 3 => rows 2 p).trans ?_
    norm_num [rows, Fin.ext_iff]

theorem isSubcriticalLaw_rows : skeleton.IsSubcriticalLaw rows := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt isProperLaw_rows.1 (d := fun _ => 1)
    (fun _ => one_pos) fun R => ?_
  simp only [Matrix.mulVec, dotProduct, meanMatrix, Matrix.of_apply, Fin.sum_univ_three, mul_one]
  fin_cases R
  · change (∑ p : Fin 4, rows 0 p * (skeleton.mult 0 p 0 : ℝ)) +
      (∑ p : Fin 4, rows 0 p * (skeleton.mult 0 p 1 : ℝ)) +
      (∑ p : Fin 4, rows 0 p * (skeleton.mult 0 p 2 : ℝ)) < 1
    simp only [Fin.sum_univ_four]; norm_num [rows]
  · change (∑ p : Fin 2, rows 1 p * (skeleton.mult 1 p 0 : ℝ)) +
      (∑ p : Fin 2, rows 1 p * (skeleton.mult 1 p 1 : ℝ)) +
      (∑ p : Fin 2, rows 1 p * (skeleton.mult 1 p 2 : ℝ)) < 1
    simp only [Fin.sum_univ_two]; norm_num [rows]
  · change (∑ p : Fin 3, rows 2 p * (skeleton.mult 2 p 0 : ℝ)) +
      (∑ p : Fin 3, rows 2 p * (skeleton.mult 2 p 1 : ℝ)) +
      (∑ p : Fin 3, rows 2 p * (skeleton.mult 2 p 2 : ℝ)) < 1
    simp only [Fin.sum_univ_three]; norm_num [rows]; norm_num [Fin.ext_iff]

theorem skeleton_productive : skeleton.Productive := by
  refine (absorbing_iff_productive skeleton).1 fun R => ?_
  fin_cases R
  · exact ⟨childlessDeriv (R := 0) (3 : Fin 4) (by decide)⟩
  · exact ⟨childlessDeriv (R := 1) (1 : Fin 2) (by decide)⟩
  · exact ⟨childlessDeriv (R := 2) (2 : Fin 3) (by decide)⟩

theorem not_isAcyclicBelow_zero : ¬ IsAcyclicBelow skeleton 0 := fun h =>
  (h 0 ((mem_downClosure skeleton 0 0).2 (Or.inl rfl))).2 ⟨(0 : Fin 4), by decide⟩

/-! ### The classes -/

/-- A choice between a real number and zero, in `ℝ≥0∞`. -/
theorem ite_ofReal (p : Prop) [Decidable p] (a : ℝ) :
    (if p then ENNReal.ofReal a else 0) = ENNReal.ofReal (if p then a else 0) := by
  split_ifs <;> simp

theorem classSum_two_zero (Q : skeleton.ProdFun) (n : ℕ) : classSum skeleton 2 Q 2 n 0 = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun τ => if_neg fun h => ?_
  have : 0 < τ.visitCount 2 := by
    cases τ with
    | node p ch =>
      rw [Derivation.visitCount, Derivation.labels_node]
      simp
  omega

theorem classSum_two_succ {Q : skeleton.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (n k : ℕ) :
    classSum skeleton 2 Q 2 (n + 1) (k + 1) =
      ENNReal.ofReal (Q 2 (0 : Fin 3)) * classSum skeleton 2 Q 2 n k +
        ENNReal.ofReal (Q 2 (1 : Fin 3)) * classSum skeleton 2 Q 2 n k +
          if n = 0 ∧ k = 0 then ENNReal.ofReal (Q 2 (2 : Fin 3)) else 0 := by
  rw [classSum_eq_sum]
  refine (Fin.sum_univ_three _).trans ?_
  rw [← tsum_single_class (T := 2) (G := skeleton) (R := 2) (S := 2) (0 : Fin 3) (hQ _ _)
      (by decide) (by decide) n k,
    ← tsum_single_class (T := 2) (G := skeleton) (R := 2) (S := 2) (1 : Fin 3) (hQ _ _)
      (by decide) (by decide) n k,
    ← tsum_childless_class (T := 2) (G := skeleton) (R := 2) (2 : Fin 3) (by decide) n k]
  rfl

theorem classSum_one_succ {Q : skeleton.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (n k : ℕ) :
    classSum skeleton 2 Q 1 (n + 1) k =
      ENNReal.ofReal (Q 1 (0 : Fin 2)) * classSum skeleton 2 Q 1 n k +
          if n = 0 ∧ k = 0 then ENNReal.ofReal (Q 1 (1 : Fin 2)) else 0 := by
  rw [classSum_eq_sum]
  refine (Fin.sum_univ_two _).trans ?_
  rw [← tsum_single_class (T := 2) (G := skeleton) (R := 1) (S := 1) (0 : Fin 2) (hQ _ _)
      (by decide) (by decide) n k,
    ← tsum_childless_class (T := 2) (G := skeleton) (R := 1) (1 : Fin 2) (by decide) n k]
  rfl

theorem classSum_start_succ {Q : skeleton.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (n k : ℕ) :
    classSum skeleton 2 Q 0 (n + 1) k =
      ENNReal.ofReal (Q 0 (0 : Fin 4)) * classSum skeleton 2 Q 0 n k +
        ENNReal.ofReal (Q 0 (1 : Fin 4)) * classSum skeleton 2 Q 1 n k +
          ENNReal.ofReal (Q 0 (2 : Fin 4)) * classSum skeleton 2 Q 2 n k +
            if n = 0 ∧ k = 0 then ENNReal.ofReal (Q 0 (3 : Fin 4)) else 0 := by
  rw [classSum_eq_sum]
  refine (Fin.sum_univ_four _).trans ?_
  rw [← tsum_single_class (T := 2) (G := skeleton) (R := 0) (S := 0) (0 : Fin 4) (hQ _ _)
      (by decide) (by decide) n k,
    ← tsum_single_class (T := 2) (G := skeleton) (R := 0) (S := 1) (1 : Fin 4) (hQ _ _)
      (by decide) (by decide) n k,
    ← tsum_single_class (T := 2) (G := skeleton) (R := 0) (S := 2) (2 : Fin 4) (hQ _ _)
      (by decide) (by decide) n k,
    ← tsum_childless_class (T := 2) (G := skeleton) (R := 0) (3 : Fin 4) (by decide) n k]
  rfl

/-- The class sums of `B` at the rows: size `n` has `n` applications of `B` and mass `2^{-n}`. -/
theorem classSum_two (n k : ℕ) : classSum skeleton 2 rows 2 n k =
    ENNReal.ofReal (if k = n ∧ 1 ≤ n then (1 / 2) ^ n else 0) := by
  induction n generalizing k with
  | zero => rw [classSum_zero]; simp
  | succ n ih =>
    cases k with
    | zero => rw [classSum_two_zero]; simp
    | succ k =>
      have h0 : rows 2 (0 : Fin 3) = 1 / 4 := by norm_num [rows, Fin.ext_iff]
      have h1 : rows 2 (1 : Fin 3) = 1 / 4 := by norm_num [rows, Fin.ext_iff]
      have h2 : rows 2 (2 : Fin 3) = 1 / 2 := by norm_num [rows, Fin.ext_iff]
      rw [classSum_two_succ isProperLaw_rows.1, ih, h0, h1, h2, ite_ofReal,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · by_cases hk : k = 0 <;> simp [hk]
      · by_cases hk : k = n
        · rw [if_pos ⟨hk, hn⟩, if_neg (by omega), if_pos ⟨by omega, by omega⟩]; ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring

/-- The class sums of `A` at the rows: size `n ≥ 1` has mass `2^{-n}` and never visits `B`. -/
theorem classSum_one (n k : ℕ) : classSum skeleton 2 rows 1 n k =
    ENNReal.ofReal (if k = 0 ∧ 1 ≤ n then (1 / 2) ^ n else 0) := by
  induction n generalizing k with
  | zero => rw [classSum_zero]; simp
  | succ n ih =>
    have h0 : rows 1 (0 : Fin 2) = 1 / 2 := by norm_num [rows, Fin.ext_iff]
    have h1 : rows 1 (1 : Fin 2) = 1 / 2 := by norm_num [rows, Fin.ext_iff]
    rw [classSum_one_succ isProperLaw_rows.1, ih, h0, h1, ite_ofReal,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · by_cases hk : k = 0 <;> simp [hk]
    · by_cases hk : k = 0
      · rw [if_pos ⟨hk, hn⟩, if_neg (by omega), if_pos ⟨hk, by omega⟩]; ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring

/-- **The classes from the start at the rows.** At size `n` the derivations that never visit `B`
have mass `n·2^{-n}/3`; those that apply `B` exactly `k` times, `1 ≤ k < n`, have mass `2^{-n}/3`.
-/
theorem classSum_start (n k : ℕ) : classSum skeleton 2 rows 0 n k =
    ENNReal.ofReal
      (if k = 0 then n * (1 / 2) ^ n / 3 else if k < n then (1 / 2) ^ n / 3 else 0) := by
  induction n generalizing k with
  | zero => rw [classSum_zero]; simp
  | succ n ih =>
    have h0 : rows 0 (0 : Fin 4) = 1 / 2 := by norm_num [rows]
    have h1 : rows 0 (1 : Fin 4) = 1 / 6 := by norm_num [rows]
    have h2 : rows 0 (2 : Fin 4) = 1 / 6 := by norm_num [rows, Fin.ext_iff]
    have h3 : rows 0 (3 : Fin 4) = 1 / 6 := by norm_num [rows, Fin.ext_iff]
    rw [classSum_start_succ isProperLaw_rows.1, ih, classSum_one, classSum_two, h0, h1, h2, h3,
      ite_ofReal, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    push_cast
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · by_cases hk : k = 0
      · simp [hk]; norm_num
      · simp [hk]
    · by_cases hk : k = 0
      · subst hk
        rw [if_pos rfl, if_pos ⟨rfl, hn⟩, if_neg (by omega), if_neg (by omega), if_pos rfl]
        ring
      · rw [if_neg hk, if_neg (show ¬(k = 0 ∧ 1 ≤ n) by omega),
          if_neg (show ¬(n = 0 ∧ k = 0) by omega), if_neg hk]
        rcases lt_trichotomy k n with h | h | h
        · rw [if_pos h, if_neg (show ¬(k = n ∧ 1 ≤ n) by omega),
            if_pos (show k < n + 1 by omega)]
          ring
        · rw [if_neg (show ¬k < n by omega), if_pos (show k = n ∧ 1 ≤ n from ⟨h, hn⟩),
            if_pos (show k < n + 1 by omega)]
          ring
        · rw [if_neg (show ¬k < n by omega), if_neg (show ¬(k = n ∧ 1 ≤ n) by omega),
            if_neg (show ¬k < n + 1 by omega)]
          ring

/-- Every derivation has likelihood one at the constant assignment `1`. -/
theorem prob_one {R : Fin 3} (τ : skeleton.Derivation R) : τ.prob (fun _ _ => 1) = 1 := by
  induction τ with
  | node p ch ih =>
    rw [Derivation.prob_node, one_mul]
    exact Finset.prod_eq_one fun x _ => ih x.1 x.2

/-- One derivation of `A` of every size. -/
theorem classSum_one_count (n : ℕ) : classSum skeleton 2 (fun _ _ => 1) 1 n 0 =
    ENNReal.ofReal (if 1 ≤ n then 1 else 0) := by
  induction n with
  | zero => rw [classSum_zero]; simp
  | succ n ih =>
    rw [classSum_one_succ (fun _ _ => zero_le_one), ih]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [if_pos (show 1 ≤ n from hn), if_neg (show ¬(n = 0 ∧ 0 = 0) by omega),
        if_pos (show 1 ≤ n + 1 by omega)]
      simp

/-- **The derivations that never visit `B` number `n` at size `n`.** -/
theorem classSum_start_count (n : ℕ) : classSum skeleton 2 (fun _ _ => 1) 0 n 0 = n := by
  induction n with
  | zero => rw [classSum_zero]; simp
  | succ n ih =>
    rw [classSum_start_succ (fun _ _ => zero_le_one), ih, classSum_one_count, classSum_two_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [if_pos (show 1 ≤ n from hn), if_neg (show ¬(n = 0 ∧ 0 = 0) by omega)]
      simp

/-- A derivation of `B` has size `n` equal to its applications of `B` and likelihood `2·4^{-n}` at
`rows`. -/
theorem prob_two (n : ℕ) (σ : skeleton.Derivation 2) (hn : nodeCount σ = n) :
    σ.visitCount 2 = n ∧ σ.prob rows = 2 * (1 / 4) ^ n := by
  have h0 : rows 2 (0 : Fin 3) = 1 / 4 := by norm_num [rows, Fin.ext_iff]
  have h1 : rows 2 (1 : Fin 3) = 1 / 4 := by norm_num [rows, Fin.ext_iff]
  have h2 : rows 2 (2 : Fin 3) = 1 / 2 := by norm_num [rows, Fin.ext_iff]
  induction n using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    have key : ∀ (p : skeleton.Production 2) (h : ∀ U, U ≠ 2 → skeleton.mult 2 p U = 0)
        (hS : skeleton.mult 2 p 2 = 1) (ρ : skeleton.Derivation 2), rows 2 p = 1 / 4 →
        nodeCount (singleChildDeriv p h ρ) = n →
        (singleChildDeriv p h ρ).visitCount 2 = n ∧
          (singleChildDeriv p h ρ).prob rows = 2 * (1 / 4) ^ n := fun p h hS ρ hp hn => by
      rw [nodeCount_singleChildDeriv p h hS] at hn
      obtain ⟨i1, i2⟩ := ih (nodeCount ρ) (by omega) ρ rfl
      rw [visitCount_singleChildDeriv 2 p h hS, prob_singleChildDeriv rows p h hS, i1, i2, hp, ← hn,
        if_pos rfl, pow_add]
      exact ⟨by omega, by ring⟩
    cases σ with
    | node p ch =>
      have hp : p = (0 : Fin 3) ∨ p = (1 : Fin 3) ∨ p = (2 : Fin 3) := by
        have : p.val < 3 := p.isLt
        rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have hst : p = (0 : Fin 3) ∨ p = (1 : Fin 3) → (∀ U, U ≠ 2 → skeleton.mult 2 p U = 0) ∧
          skeleton.mult 2 p 2 = 1 ∧ rows 2 p = 1 / 4 := fun h => by
        rcases h with rfl | rfl
        · exact ⟨by decide, by decide, h0⟩
        · exact ⟨by decide, by decide, h1⟩
      rcases or_assoc.2 hp with hp | hp
      · obtain ⟨a1, a2, a3⟩ := hst hp
        rw [node_eq_singleChildDeriv p a1 a2 ch] at hn ⊢
        exact key p a1 a2 _ a3 hn
      · have a1 : ∀ U, skeleton.mult 2 p U = 0 := by subst hp; decide
        have a2 : rows 2 p = 1 / 2 := by subst hp; exact h2
        rw [node_eq_childlessDeriv p a1 ch] at hn ⊢
        rw [nodeCount_childlessDeriv] at hn
        rw [visitCount_childlessDeriv, prob_childlessDeriv, a2, ← hn]
        norm_num

/-- A derivation of `A` never visits `B`. -/
theorem visitCount_one (σ : skeleton.Derivation 1) : σ.visitCount 2 = 0 := by
  by_contra hne
  have h : classSum skeleton 2 (fun _ _ => 1) 1 (nodeCount σ) (σ.visitCount 2) = 0 := by
    have : ∀ n k : ℕ, k ≠ 0 → classSum skeleton 2 (fun _ _ => 1) 1 n k = 0 := fun n k hk => by
      induction n with
      | zero => exact classSum_zero _ _ _ _
      | succ n ih =>
        rw [classSum_one_succ (fun _ _ => zero_le_one), ih, if_neg (by omega), mul_zero, add_zero]
    exact this _ _ hne
  have h1 := ENNReal.tsum_eq_zero.1 h σ
  rw [if_pos ⟨rfl, rfl⟩, prob_one] at h1
  simp at h1

/-- **A derivation from the start of size `n` that applies `B` `v ≥ 1` times** has likelihood
`(2/3)·2^{-(n + v)}` at `rows`. -/
theorem prob_start (n : ℕ) (σ : skeleton.Derivation 0) (hn : nodeCount σ = n)
    (hv : σ.visitCount 2 ≠ 0) :
    σ.prob rows = 2 / 3 * (1 / 2) ^ (n + σ.visitCount 2) := by
  have h0 : rows 0 (0 : Fin 4) = 1 / 2 := by norm_num [rows]
  have h2 : rows 0 (2 : Fin 4) = 1 / 6 := by norm_num [rows, Fin.ext_iff]
  induction n using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    cases σ with
    | node p ch =>
      have hp : p = (0 : Fin 4) ∨ p = (1 : Fin 4) ∨ p = (2 : Fin 4) ∨ p = (3 : Fin 4) := by
        have : p.val < 4 := p.isLt
        rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3) with h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
      rcases hp with hp | hp | hp | hp
      · have a1 : ∀ U, U ≠ 0 → skeleton.mult 0 p U = 0 := by subst hp; decide
        have a2 : skeleton.mult 0 p 0 = 1 := by subst hp; decide
        have a3 : rows 0 p = 1 / 2 := by subst hp; exact h0
        rw [node_eq_singleChildDeriv p a1 a2 ch] at hn hv ⊢
        set ρ := ch 0 ⟨0, by omega⟩
        rw [nodeCount_singleChildDeriv _ _ a2] at hn
        rw [visitCount_singleChildDeriv 2 _ _ a2, if_neg (by decide), add_zero] at hv ⊢
        rw [prob_singleChildDeriv rows _ _ a2, ih _ (by omega) ρ rfl hv, a3, ← hn]
        ring
      · have a1 : ∀ U, U ≠ 1 → skeleton.mult 0 p U = 0 := by subst hp; decide
        have a2 : skeleton.mult 0 p 1 = 1 := by subst hp; decide
        rw [node_eq_singleChildDeriv p a1 a2 ch] at hv
        rw [visitCount_singleChildDeriv 2 _ _ a2, visitCount_one] at hv
        exact absurd (by decide) hv
      · have a1 : ∀ U, U ≠ 2 → skeleton.mult 0 p U = 0 := by subst hp; decide
        have a2 : skeleton.mult 0 p 2 = 1 := by subst hp; decide
        have a3 : rows 0 p = 1 / 6 := by subst hp; exact h2
        rw [node_eq_singleChildDeriv p a1 a2 ch] at hn hv ⊢
        set ρ := ch 2 ⟨0, by omega⟩
        rw [nodeCount_singleChildDeriv _ _ a2] at hn
        obtain ⟨i1, i2⟩ := prob_two _ ρ rfl
        rw [visitCount_singleChildDeriv 2 _ _ a2, if_neg (by decide), add_zero,
          prob_singleChildDeriv rows _ _ a2, i1, i2, a3, ← hn,
          show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow]
        ring
      · have a1 : ∀ U, skeleton.mult 0 p U = 0 := by subst hp; decide
        rw [node_eq_childlessDeriv p a1 ch, visitCount_childlessDeriv] at hv
        exact absurd (by decide) hv

/-! ### The base law of the classes -/

/-- A law is the sum of its masses over the fibres of a number. -/
theorem measure_eq_tsum_fibre {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] (Q : Measure T) (f : T → ℕ) (B : Set T) :
    Q B = ∑' n, Q {τ | f τ = n ∧ τ ∈ B} := by
  rw [← measure_iUnion (fun n n' hne => ?_) fun n => MeasurableSet.of_discrete]
  · congr 1; ext τ; simp
  · exact Set.disjoint_left.2 fun τ h1 h2 => hne (h1.1.symm.trans h2.1)

variable {Pm : ProbabilityMeasure (skeleton.Derivation 0)}

/-- **The masses of the classes.** At size `n` the derivations that never visit `B` have mass
`n·2^{-n}/3`, those that apply `B` exactly `k` times, `1 ≤ k < n`, have mass `2^{-n}/3`, and those
with `k ≥ n`, `k ≥ 1`, have mass zero. Here the law is that of the derivations from `S` at `rows`.
-/
theorem measure_class (hPm : (Pm : Measure (skeleton.Derivation 0)) =
      skeleton.derivationMeasure rows isProperLaw_rows 0) (n k : ℕ) :
    (Pm : Measure (skeleton.Derivation 0)) {τ | τ.visitCount 2 = k ∧ nodeCount τ = n} =
      ENNReal.ofReal
        (if k = 0 then n * (1 / 2) ^ n / 3 else if k < n then (1 / 2) ^ n / 3 else 0) := by
  classical
  rw [← classSum_start, classSum,
    ← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
  refine tsum_congr fun τ => ?_
  rw [Set.indicator_apply, hPm, RootConditioning.derivationMeasure_singleton _ isProperLaw_rows
    isSubcriticalLaw_rows]
  exact if_congr And.comm rfl rfl

/-- **The mass of a size**: `(2n − 1)·2^{-n}/3`. Here the law is that of the derivations from `S` at
`rows`, and `n ≥ 1`. -/
theorem measure_size (hPm : (Pm : Measure (skeleton.Derivation 0)) =
      skeleton.derivationMeasure rows isProperLaw_rows 0) {n : ℕ} (hn : 1 ≤ n) :
    (Pm : Measure (skeleton.Derivation 0)) (nodeCount ⁻¹' {n}) =
      ENNReal.ofReal ((2 * n - 1) * (1 / 2) ^ n / 3) := by
  rw [measure_eq_tsum_fibre _ (fun τ : skeleton.Derivation 0 => τ.visitCount 2)]
  refine (tsum_congr fun k => measure_class hPm n k).trans ?_
  rw [tsum_eq_sum (s := Finset.range n) fun k hk => ?_, ← ENNReal.ofReal_sum_of_nonneg
    fun k _ => by positivity]
  · congr 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ', if_pos rfl, Finset.sum_congr rfl fun k hk =>
      (if_neg (Nat.succ_ne_zero k)).trans (if_pos (by have := Finset.mem_range.1 hk; omega)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  · have := Finset.mem_range.not.1 hk
    rw [if_neg (by omega), if_neg (by omega), ENNReal.ofReal_zero]

/-! ### Every share above one half: logarithmic -/

/-- **Above one half the spread size is logarithmic**: at most `a ln X + b` for every `X ≥ 1`. Here
the law is that of the derivations from `S` at `rows`. -/
theorem spreadSize_le_log (hPm : (Pm : Measure (skeleton.Derivation 0)) =
      skeleton.derivationMeasure rows isProperLaw_rows 0) {h : ℝ} (hh : 1 / 2 < h) :
    ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → spreadSize (Pm : Measure (skeleton.Derivation 0)) nodeCount h X ≤
      ENNReal.ofReal (a * Real.log X + b) := by
  obtain ⟨-, -, -, t, M, ht, hM0, hM⟩ := ramp_sweep_base_facts skeleton_productive isProperLaw_rows
    isPositiveLaw_rows isSubcriticalLaw_rows Pm hPm not_isAcyclicBelow_zero
  set μ : Measure (skeleton.Derivation 0) := (Pm : Measure (skeleton.Derivation 0))
  have hmean : ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (M / t) := by
    rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ht))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← lintegral_const_mul _ (by measurability)]
    refine (lintegral_mono fun τ => ?_).trans hM
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ht.le]
    exact ENNReal.ofReal_le_ofReal (by have := Real.add_one_le_exp (t * nodeCount τ); linarith)
  set ε : ℝ := 2 * h - 1 with hε
  have hε0 : 0 < ε := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / Real.log 2 / ε, (1 + h) / ε + 1 + M / t, fun X hX => ?_⟩
  set K : ℕ := ⌈Real.log X / Real.log 2⌉₊ with hK
  have hKX : X ≤ 2 ^ K := by
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow]
    exact (div_le_iff₀ hl2).1 (Nat.le_ceil _)
  have hKle : (K : ℝ) ≤ Real.log X / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hX) hl2.le)).le
  set n : ℕ := ⌈(K + h) / ε⌉₊ with hn
  have hn0 : (K + h) / ε ≤ n := Nat.le_ceil _
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnle : (n : ℝ) ≤ (K + h) / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hw : 0 < (1 / 2 : ℝ) ^ n / 3 := by positivity
  have hmass := measure_size hPm hn1
  refine (spreadSize_le_of_size μ nodeCount hX (n := n) ?_ ?_).trans ?_
  · rw [hmass]
    exact (ENNReal.ofReal_pos.2 (by have : 0 < 2 * (n : ℝ) - 1 := by linarith
                                    positivity)).ne'
  · -- the heavy derivations have at most `K` applications of `B`
    calc μ {τ | nodeCount τ = n ∧ μ (nodeCount ⁻¹' {n}) < ENNReal.ofReal X * μ {τ}}
        ≤ μ (⋃ k ∈ Finset.range (K + 1), {τ | τ.visitCount 2 = k ∧ nodeCount τ = n}) := by
          refine measure_mono fun τ hτ => ?_
          obtain ⟨hτn, hτh⟩ := hτ
          simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, exists_prop]
          refine ⟨_, ?_, rfl, hτn⟩
          by_contra hcon
          have hv : τ.visitCount 2 ≠ 0 := by omega
          rw [hmass, hPm, RootConditioning.derivationMeasure_singleton _ isProperLaw_rows
            isSubcriticalLaw_rows, prob_start n τ hτn hv, ← ENNReal.ofReal_mul (by linarith),
            ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by
              have : 0 < 2 * (n : ℝ) - 1 := by linarith
              positivity)] at hτh
          have h1 : (1 / 2 : ℝ) ^ (n + τ.visitCount 2) ≤ (1 / 2) ^ (n + (K + 1)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have h2 : X * (1 / 2) ^ K ≤ 1 := by
            rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
            exact hKX
          have h3 : X * (2 / 3 * (1 / 2) ^ (n + τ.visitCount 2)) ≤ (1 / 2) ^ n / 3 :=
            calc _ ≤ X * (2 / 3 * (1 / 2) ^ (n + (K + 1))) := by gcongr
              _ = X * (1 / 2) ^ K * ((1 / 2) ^ n / 3) := by ring
              _ ≤ _ := mul_le_of_le_one_left hw.le h2
          have h4 : (1 / 2 : ℝ) ^ n / 3 ≤ (2 * n - 1) * (1 / 2) ^ n / 3 := by nlinarith
          linarith
      _ ≤ ∑ k ∈ Finset.range (K + 1), μ {τ | τ.visitCount 2 = k ∧ nodeCount τ = n} :=
          measure_biUnion_finset_le _ _
      _ ≤ ENNReal.ofReal ((K + n) * ((1 / 2) ^ n / 3)) := by
          rw [Finset.sum_congr rfl fun k _ => measure_class hPm n k,
            ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_range_succ', if_pos rfl]
          have : ∑ k ∈ Finset.range K, (if k + 1 = 0 then (n : ℝ) * (1 / 2) ^ n / 3 else
              if k + 1 < n then (1 / 2) ^ n / 3 else 0) ≤ K * ((1 / 2) ^ n / 3) := by
            refine (Finset.sum_le_card_nsmul _ _ ((1 / 2) ^ n / 3) fun k _ => ?_).trans_eq
              (by rw [Finset.card_range, nsmul_eq_mul])
            rw [if_neg (Nat.succ_ne_zero k)]
            split_ifs
            · exact le_rfl
            · exact hw.le
          linarith
      _ ≤ _ := by
          rw [hmass, ← ENNReal.ofReal_mul (by linarith)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : K + h ≤ n * ε := (div_le_iff₀ hε0).1 hn0
          have h2 : (K : ℝ) + n ≤ h * (2 * n - 1) := by rw [hε] at h1; linarith
          calc _ ≤ h * (2 * n - 1) * ((1 / 2) ^ n / 3) := by gcongr
            _ = _ := by ring
  · have hnn : 0 ≤ M / t := by positivity
    calc _ ≤ ENNReal.ofReal n + ENNReal.ofReal (M / t) := by
          rw [ENNReal.ofReal_natCast]; gcongr
      _ = ENNReal.ofReal (n + M / t) := (ENNReal.ofReal_add (Nat.cast_nonneg _) hnn).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (K + h) / ε ≤ (Real.log X / Real.log 2 + 1 + h) / ε := by gcongr
          have h2 : (Real.log X / Real.log 2 + 1 + h) / ε =
              1 / Real.log 2 / ε * Real.log X + (1 + h) / ε := by ring
          linarith

/-! ### The share one half: a power -/

/-- **The mass of a set with few outcomes at every size.** Let the measure `Q` give at most the mass
`h` to its outcomes heavier than `1/X`, let the integral of the size be at most `E` (the expected
size, where `Q` is a probability), and let `V` have at most `c` outcomes of size below `K`. Then
`Q(V) ≤ h + c/X + E/K`. Here `X` and `K` are positive and `h`, `E` and `c` nonnegative. -/
theorem toReal_measure_le_of_count {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] (Q : Measure T) (sz : T → ℕ) (V : Set T) {h X E c : ℝ}
    (hh : 0 ≤ h) (hX : 0 < X) (hE : 0 ≤ E) (hc : 0 ≤ c)
    (hheavy : Q {τ | 1 < ENNReal.ofReal X * Q {τ}} ≤ ENNReal.ofReal h)
    (hmean : ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q ≤ ENNReal.ofReal E) {K : ℕ} (hK : 0 < K)
    (hcount : ∑' τ, {τ | τ ∈ V ∧ sz τ < K}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤ ENNReal.ofReal c) :
    (Q V).toReal ≤ h + c / X + E / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set H : Set T := {τ | 1 < ENNReal.ofReal X * Q {τ}} with hH
  have hsub : V ⊆ H ∪ ({τ | τ ∈ V ∧ sz τ < K} \ H) ∪ {τ | (K : ℝ≥0∞) ≤ sz τ} := fun τ hτ => by
    by_cases h1 : τ ∈ H
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : sz τ < K
      · exact Or.inl (Or.inr ⟨⟨hτ, h2⟩, h1⟩)
      · exact Or.inr (by simpa using h2)
  have hlight : Q ({τ | τ ∈ V ∧ sz τ < K} \ H) ≤ ENNReal.ofReal (c / X) := by
    rw [← Measure.tsum_indicator_apply_singleton Q _ MeasurableSet.of_discrete,
      ENNReal.ofReal_div_of_pos hX, ENNReal.div_eq_inv_mul]
    refine le_trans (ENNReal.tsum_le_tsum fun τ => ?_)
      (ENNReal.tsum_mul_left.trans_le (mul_le_mul_right hcount _))
    by_cases hτ : τ ∈ {τ | τ ∈ V ∧ sz τ < K} \ H
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ.1, mul_one]
      have h1 : ENNReal.ofReal X * Q {τ} ≤ 1 := not_lt.1 hτ.2
      rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hX))
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h1
    · rw [Set.indicator_of_notMem hτ]; exact zero_le
  have hlong : Q {τ | (K : ℝ≥0∞) ≤ sz τ} ≤ ENNReal.ofReal (E / K) := by
    rw [ENNReal.ofReal_div_of_pos hK', ENNReal.ofReal_natCast,
      ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hK.ne')) (Or.inl (by simp)), mul_comm]
    exact (mul_meas_ge_le_lintegral₀ (Measurable.of_discrete.aemeasurable) _).trans hmean
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hh (by positivity)]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hheavy hlight)) hlong))

/-- Below size `K` at most `K²` derivations never visit `B`. -/
theorem noVisit_count (K : ℕ) :
    ∑' τ, {τ : skeleton.Derivation 0 | τ ∈ {τ : skeleton.Derivation 0 | τ.visitCount 2 = 0} ∧
      nodeCount τ < K}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤ ENNReal.ofReal ((K : ℝ) ^ 2) := by
  classical
  calc _ ≤ ∑' τ : skeleton.Derivation 0, ∑ n ∈ Finset.range K,
          (if nodeCount τ = n ∧ τ.visitCount 2 = 0 then
            ENNReal.ofReal (τ.prob fun _ _ => 1) else 0) := by
        refine ENNReal.tsum_le_tsum fun τ => ?_
        by_cases hτ : τ ∈ {τ : skeleton.Derivation 0 | τ ∈ {τ : skeleton.Derivation 0 |
            τ.visitCount 2 = 0} ∧ nodeCount τ < K}
        · rw [Set.indicator_of_mem hτ]
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun n =>
            if nodeCount τ = n ∧ τ.visitCount 2 = 0 then ENNReal.ofReal (τ.prob fun _ _ => 1)
              else 0) (fun _ _ => zero_le) (Finset.mem_range.2 hτ.2))
          rw [if_pos ⟨rfl, hτ.1⟩, prob_one, ENNReal.ofReal_one]
        · rw [Set.indicator_of_notMem hτ]; exact zero_le
    _ = ∑ n ∈ Finset.range K, (n : ℝ≥0∞) := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun n _ => classSum_start_count n
    _ ≤ ∑ _n ∈ Finset.range K, (K : ℝ≥0∞) := Finset.sum_le_sum fun n hn => by
        exact_mod_cast (Finset.mem_range.1 hn).le
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_pow
          (Nat.cast_nonneg _), ENNReal.ofReal_natCast, sq]

/-- **A law of the size family puts more than one half on the derivations that never visit `B`**, by
an excess that its short derivations pay: `1/2 + Q(size ≤ L)/(4L)`. Here `Q` is a member of the
family, the family is that of the law of the derivations from `S` at `rows`, and `L ≥ 1`. -/
theorem half_add_le_noVisit (hPm : (Pm : Measure (skeleton.Derivation 0)) =
      skeleton.derivationMeasure rows isProperLaw_rows 0) {Q : Measure (skeleton.Derivation 0)}
    (hQ : IsMember (Pm : Measure (skeleton.Derivation 0)) nodeCount Q) {L : ℕ} (hL : 1 ≤ L) :
    1 / 2 + 1 / (4 * L) * (Q {τ | nodeCount τ ≤ L}).toReal ≤
      (Q {τ : skeleton.Derivation 0 | τ.visitCount 2 = 0}).toReal := by
  have := hQ.isProbabilityMeasure
  obtain ⟨d, -, hd⟩ := hQ.measure_eq_density_mul
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have key : ENNReal.ofReal (1 / 2) * Q Set.univ + ENNReal.ofReal (1 / (4 * L)) *
      Q {τ | nodeCount τ ≤ L} ≤ Q {τ : skeleton.Derivation 0 | τ.visitCount 2 = 0} := by
    rw [measure_eq_tsum_fibre Q nodeCount Set.univ,
      measure_eq_tsum_fibre Q nodeCount {τ | nodeCount τ ≤ L},
      measure_eq_tsum_fibre Q nodeCount {τ : skeleton.Derivation 0 | τ.visitCount 2 = 0},
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ B : Set (skeleton.Derivation 0), {τ | nodeCount τ = 0 ∧ τ ∈ B} = ∅ := fun B => by
        ext τ
        have := one_le_nodeCount τ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        omega
      rw [h0, h0, h0]
      simp
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : 0 < 2 * (n : ℝ) - 1 := by linarith
      have hw : 0 < (1 / 2 : ℝ) ^ n / 3 := by positivity
      have e1 : Q {τ | nodeCount τ = n ∧ τ ∈ (Set.univ : Set (skeleton.Derivation 0))} =
          d n * ENNReal.ofReal ((2 * n - 1) * (1 / 2) ^ n / 3) := by
        rw [hd n _ fun τ hτ => hτ.1, ← measure_size hPm hn]
        exact congrArg _ (congrArg _ (Set.ext fun τ => and_iff_left trivial))
      have e2 : Q {τ | nodeCount τ = n ∧ τ ∈ {τ : skeleton.Derivation 0 | nodeCount τ ≤ L}} ≤
          d n * ENNReal.ofReal (if n ≤ L then (2 * n - 1) * (1 / 2) ^ n / 3 else 0) := by
        split_ifs with h
        · rw [← e1]; exact measure_mono fun τ hτ => ⟨hτ.1, trivial⟩
        · refine (measure_mono_null (t := ∅) (fun τ hτ => ?_) measure_empty).trans_le zero_le
          have h1 : nodeCount τ = n := hτ.1
          have h2 : nodeCount τ ≤ L := hτ.2
          exact h (h1 ▸ h2)
      have e3 : Q {τ | nodeCount τ = n ∧ τ ∈ {τ : skeleton.Derivation 0 | τ.visitCount 2 = 0}} =
          d n * ENNReal.ofReal (n * (1 / 2) ^ n / 3) := by
        rw [hd n _ fun τ hτ => hτ.1]
        congr 1
        refine Eq.trans ?_ ((measure_class hPm n 0).trans (by rw [if_pos rfl]))
        exact congrArg _ (Set.ext fun τ => And.comm)
      rw [e1, e3]
      refine (add_le_add le_rfl (mul_le_mul_right e2 _)).trans ?_
      rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (1 / (4 * L))), ← mul_add,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by split_ifs <;> positivity)]
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
      split_ifs with h
      · have hnL : (n : ℝ) ≤ L := by exact_mod_cast h
        have h1 : 1 / (4 * (L : ℝ)) * (2 * n - 1) ≤ 1 / 2 := by
          rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
        nlinarith
      · nlinarith
  have h1 := ENNReal.toReal_mono (measure_ne_top Q _) key
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, measure_univ, ENNReal.toReal_one, mul_one,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)] at h1

/-- **At one half the spread size is at least a power**: `sps_{1/2}(X) ≥ X^{1/5}/11`. Here the law
is that of the derivations from `S` at `rows`, and `X > 0`. -/
theorem rpow_le_spreadSize_half (hPm : (Pm : Measure (skeleton.Derivation 0)) =
      skeleton.derivationMeasure rows isProperLaw_rows 0) {X : ℝ} (hX : 0 < X) :
    ENNReal.ofReal (X ^ (1 / 5 : ℝ) / 11) ≤
      spreadSize (Pm : Measure (skeleton.Derivation 0)) nodeCount (1 / 2) X := by
  refine le_iInf fun Q => le_iInf fun hQ => le_iInf fun hheavy => ?_
  have := hQ.isProbabilityMeasure
  by_cases htop : ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q = ⊤
  · rw [htop]; exact le_top
  set E : ℝ := (∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q).toReal with hE
  have hEeq : ENNReal.ofReal E = ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q := ENNReal.ofReal_toReal htop
  have hE1 : 1 ≤ E := by
    have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q := by
      calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Q := by simp
        _ ≤ _ := lintegral_mono fun τ => Nat.one_le_cast.2 (one_le_nodeCount τ)
    simpa using ENNReal.toReal_mono htop h1
  set L : ℕ := ⌈2 * E⌉₊ with hL
  have hL0 : 2 * E ≤ L := Nat.le_ceil _
  have hL1 : (L : ℝ) ≤ 2 * E + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hLn : 1 ≤ L := by exact_mod_cast (by linarith : (1 : ℝ) ≤ L)
  set K : ℕ := ⌈48 * E ^ 2⌉₊ with hK
  have hK0 : 48 * E ^ 2 ≤ K := Nat.le_ceil _
  have hK1 : (K : ℝ) ≤ 48 * E ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
  have hKn : 0 < K := by exact_mod_cast (by linarith : (0 : ℝ) < K)
  -- half of the draws are short
  have hshort : 1 / 2 ≤ (Q {τ | nodeCount τ ≤ L}).toReal := by
    have h1 : Q {τ : skeleton.Derivation 0 | (L : ℝ≥0∞) ≤ nodeCount τ} ≤
        ENNReal.ofReal (1 / 2) := by
      have h2 := mul_meas_ge_le_lintegral₀ (μ := Q) (f := fun τ : skeleton.Derivation 0 =>
        (nodeCount τ : ℝ≥0∞)) (Measurable.of_discrete.aemeasurable) L
      rw [← hEeq, mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by simpa using
        (Nat.one_le_iff_ne_zero.1 hLn))) (Or.inl (by simp)), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_div_of_pos (by linarith)] at h2
      rw [ENNReal.ofReal_natCast] at h2
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : Q {τ | nodeCount τ ≤ L}ᶜ ≤ ENNReal.ofReal (1 / 2) :=
      (measure_mono fun τ hτ => by
        have : ¬ nodeCount τ ≤ L := hτ
        simpa using (not_le.1 this).le).trans h1
    have h4 := prob_add_prob_compl (μ := Q) (s := {τ | nodeCount τ ≤ L}) MeasurableSet.of_discrete
    have h5 := congrArg ENNReal.toReal h4
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h5
    have h6 := ENNReal.toReal_le_of_le_ofReal (by norm_num) h3
    linarith
  have hlow := half_add_le_noVisit hPm hQ hLn
  have hup := toReal_measure_le_of_count Q nodeCount {τ : skeleton.Derivation 0 |
    τ.visitCount 2 = 0} (by norm_num) hX (by linarith) (by positivity) hheavy hEeq.ge hKn
    (noVisit_count K)
  have hL2 : 1 / (24 * E) ≤ 1 / (4 * L) * (Q {τ | nodeCount τ ≤ L}).toReal :=
    calc 1 / (24 * E) = 1 / (4 * (3 * E)) * (1 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  have hK2 : E / K ≤ 1 / (48 * E) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have hsum : 1 / (24 * E) = 1 / (48 * E) + 1 / (48 * E) := by field_simp; norm_num
  have h1 : 1 / (48 * E) ≤ (K : ℝ) ^ 2 / X := by linarith
  have h2 : X ≤ (11 * E) ^ 5 := by
    rw [div_le_div_iff₀ (by positivity) hX] at h1
    have h3 : (K : ℝ) ^ 2 ≤ (49 * E ^ 2) ^ 2 := by gcongr; linarith
    calc X ≤ (K : ℝ) ^ 2 * (48 * E) := by linarith
      _ ≤ (49 * E ^ 2) ^ 2 * (48 * E) := by gcongr
      _ = 115248 * E ^ 5 := by ring
      _ ≤ 161051 * E ^ 5 := by gcongr; norm_num
      _ = _ := by ring
  rw [← hEeq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by norm_num), mul_comm E]
  calc X ^ (1 / 5 : ℝ) ≤ ((11 * E) ^ 5) ^ (1 / 5 : ℝ) := by gcongr
    _ = 11 * E := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-! ### The sweep at the jump -/

/-- A bound up to a constant, absorbed by half of a number that grows without bound. -/
theorem eventually_le_of_le_add {f : ℕ → ℝ} {g : ℕ → ℝ≥0∞} {D : ℕ} (hf : Tendsto f atTop atTop)
    (h : ∀ᶠ i in atTop, ENNReal.ofReal (2 * f i) ≤ g i + D) :
    ∀ᶠ i in atTop, ENNReal.ofReal (f i) ≤ g i := by
  filter_upwards [h, hf.eventually_ge_atTop (D : ℝ)] with i hi hD
  have h1 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  rw [two_mul, ENNReal.ofReal_add (h1.trans hD) (h1.trans hD)] at hi
  have h2 : (D : ℝ≥0∞) ≤ ENNReal.ofReal (f i) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hD
  exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top D)).1
    ((add_le_add le_rfl h2).trans hi)

/-- **At every budget between one half and one the cost is logarithmic**, at every repeat measure
whose gradient bound is at most one, every ratio cap and on every slack clock. Here the law is that
of the derivations from `S` at `rows`, and the tolerance is positive. -/
theorem sweep_log_of_half_lt (hPm : (Pm : Measure (skeleton.Derivation 0)) =
      skeleton.derivationMeasure rows isProperLaw_rows 0)
    (C : RatioCap.{0} (skeleton.Derivation 0)) (R : RepeatMeasure (skeleton.Derivation 0))
    (hΛ : ∀ {ι : Type} (F : DrawFamily (skeleton.Derivation 0) ι) (m : ℕ), R.bound F m ≤ 1)
    {δ : ℝ} (hδ : 1 / 2 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) :
    ∃ A : ℝ, ∀ᶠ i : ℕ in atTop, ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
      ∂(stageLaws C Pm nodeCount R δ η N (stageOf N i) : Measure (skeleton.Derivation 0)) ≤
        ENNReal.ofReal (A * Real.log i) :=
  (ratioCap_sweep_log_iff_spreadSize_le_log skeleton_productive isProperLaw_rows isPositiveLaw_rows
    isSubcriticalLaw_rows Pm hPm not_isAcyclicBelow_zero C R hΛ (by linarith) hδ1 hη hN).2
    (spreadSize_le_log hPm hδ)

/-- **At the budget one half the cost is at least a power**: at every repeat measure, every ratio
cap and on every slack clock the law of the draw of index `i` has expected size at least
`i^{1/10}/44` for all large `i`. Here the law is that of the derivations from `S` at `rows`, and the
tolerance is positive. -/
theorem rpow_le_sweep_half (hPm : (Pm : Measure (skeleton.Derivation 0)) =
      skeleton.derivationMeasure rows isProperLaw_rows 0)
    (C : RatioCap.{0} (skeleton.Derivation 0)) (R : RepeatMeasure (skeleton.Derivation 0))
    {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) :
    ∀ᶠ i : ℕ in atTop, ENNReal.ofReal ((i : ℝ) ^ (1 / 10 : ℝ) / 44) ≤ ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
      ∂(stageLaws C Pm nodeCount R (1 / 2) η N (stageOf N i) :
        Measure (skeleton.Derivation 0)) := by
  obtain ⟨D, hD⟩ := ratioCap_stageLaws_size_ge_spreadSize_budget skeleton_productive
    isProperLaw_rows isPositiveLaw_rows isSubcriticalLaw_rows Pm hPm not_isAcyclicBelow_zero
  refine eventually_le_of_le_add (D := D) (((tendsto_rpow_atTop (by norm_num)).comp
    tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)) ?_
  filter_upwards [hD C R (1 / 2) η (by norm_num) (by norm_num) hη N σ hN, eventually_gt_atTop 0]
    with i hi hi0
  have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    ((rpow_le_spreadSize_half hPm (by positivity)).trans hi)
  have h1 : (√(i : ℝ) / 2) ^ (1 / 5 : ℝ) = (i : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (1 / 5 : ℝ) := by
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul
      hi0'.le]
    norm_num
  have h2 : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 5 : ℝ) ≤ 1)
  have h3 : (i : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (i : ℝ) ^ (1 / 10 : ℝ) / 2 ^ (1 / 5 : ℝ) := by gcongr
  rw [h1]
  linarith

end SpreadSizeJumpWitness

namespace TiedBranchSize

open Skeleton TiedBranchWitness DerivationLaw StageClock ClassInvariantLaw Occupancy CappedRamp

open SpreadSizeJumpWitness (toReal_measure_le_of_count eventually_le_of_le_add)

/-! ### One gradient bound, two orders -/

section Tie

/-- Rows of the tie exist: for `π_A, a ∈ (0, 1)` the rows `(π_A, 1 − π_A)`, `(a, 1 − a)` and
`(a/2, a/2, (1 − a)/3 ×3)` are proper, strictly positive and subcritical. -/
theorem exists_tie_rows {πA a : ℝ} (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ P : skeleton.ProdFun, skeleton.IsProperLaw P ∧ skeleton.IsPositiveLaw P ∧
      skeleton.IsSubcriticalLaw P ∧
      (∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA) ∧
      (∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a) ∧
      ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3 := by
  have hpos : skeleton.IsPositiveLaw (TiedBranchRadius.startRows πA a a) := fun R p => by
    rw [TiedBranchRadius.startRows]
    split_ifs <;> linarith
  have h0 : ∀ p : skeleton.Production 0, TiedBranchRadius.startRows πA a a 0 p =
      if p.val = 0 then πA else 1 - πA := fun p => by
    rw [TiedBranchRadius.startRows, if_pos rfl]
  have h1 : ∀ p : skeleton.Production 1, TiedBranchRadius.startRows πA a a 1 p =
      if p.val = 0 then a else 1 - a := fun p => by
    rw [TiedBranchRadius.startRows, if_neg (by decide), if_pos rfl]
  have h2 : ∀ p : skeleton.Production 2, TiedBranchRadius.startRows πA a a 2 p =
      if p.val ≤ 1 then a / 2 else (1 - a) / 3 := fun p => by
    rw [TiedBranchRadius.startRows, if_neg (by decide), if_neg (by decide)]
  refine ⟨_, ⟨fun R p => (hpos R p).le, fun R => ?_⟩, hpos, ?_, h0, h1, h2⟩
  · rcases (by omega : R.val = 0 ∨ R.val = 1 ∨ R.val = 2) with h | h | h
    · rw [Fin.ext h (b := 0), sum_production_zero, h0, h0]
      norm_num [toOne, toTwo]
    · rw [Fin.ext h (b := 1), sum_production_one, h1, h1]
      norm_num [stayOne, exitOne]
    · rw [Fin.ext h (b := 2), sum_production_two, h2, h2, h2, h2, h2]
      norm_num [stayTwoA, stayTwoB, exitTwoA, exitTwoB, exitTwoC]
      ring
  · refine isSubcriticalLaw_of_meanMatrix_mulVec_lt (fun R p => (hpos R p).le)
      (d := fun R => if R = 0 then 2 else 1) (fun R => by split_ifs <;> norm_num) fun R => ?_
    simp only [Matrix.mulVec, dotProduct, meanMatrix, Matrix.of_apply, Fin.sum_univ_three,
      Finset.sum_mul]
    fin_cases R
    · change (∑ p : Fin 2, TiedBranchRadius.startRows πA a a 0 p * (skeleton.mult 0 p 0 : ℝ)
        * (if (0 : Fin 3) = 0 then 2 else 1)) +
      (∑ p : Fin 2, TiedBranchRadius.startRows πA a a 0 p * (skeleton.mult 0 p 1 : ℝ)
        * (if (1 : Fin 3) = 0 then 2 else 1)) +
      (∑ p : Fin 2, TiedBranchRadius.startRows πA a a 0 p * (skeleton.mult 0 p 2 : ℝ)
        * (if (2 : Fin 3) = 0 then 2 else 1)) < if (0 : Fin 3) = 0 then 2 else 1
      simp only [Fin.sum_univ_two]
      norm_num [TiedBranchRadius.startRows, Fin.ext_iff]
    · change (∑ p : Fin 2, TiedBranchRadius.startRows πA a a 1 p * (skeleton.mult 1 p 0 : ℝ)
        * (if (0 : Fin 3) = 0 then 2 else 1)) +
      (∑ p : Fin 2, TiedBranchRadius.startRows πA a a 1 p * (skeleton.mult 1 p 1 : ℝ)
        * (if (1 : Fin 3) = 0 then 2 else 1)) +
      (∑ p : Fin 2, TiedBranchRadius.startRows πA a a 1 p * (skeleton.mult 1 p 2 : ℝ)
        * (if (2 : Fin 3) = 0 then 2 else 1)) < if (1 : Fin 3) = 0 then 2 else 1
      simp only [Fin.sum_univ_two]
      norm_num [TiedBranchRadius.startRows, Fin.ext_iff]
      linarith
    · change (∑ p : Fin 5, TiedBranchRadius.startRows πA a a 2 p * (skeleton.mult 2 p 0 : ℝ)
        * (if (0 : Fin 3) = 0 then 2 else 1)) +
      (∑ p : Fin 5, TiedBranchRadius.startRows πA a a 2 p * (skeleton.mult 2 p 1 : ℝ)
        * (if (1 : Fin 3) = 0 then 2 else 1)) +
      (∑ p : Fin 5, TiedBranchRadius.startRows πA a a 2 p * (skeleton.mult 2 p 2 : ℝ)
        * (if (2 : Fin 3) = 0 then 2 else 1)) < if (2 : Fin 3) = 0 then 2 else 1
      simp only [Fin.sum_univ_five]
      norm_num [TiedBranchRadius.startRows, Fin.ext_iff]
      linarith

variable {πA a : ℝ} {P : skeleton.ProdFun} {Pm : ProbabilityMeasure (skeleton.Derivation 0)}

/-- **Below the tie the spread size is linear**: `sps_h(X) ≥ (π_A − h)² X / 6` at every share
`0 ≤ h < π_A`. Here `X > 0`, and the law is that of the derivations from `S` under a proper,
strictly positive, subcritical `P` with rows `(π_A, 1 − π_A)`, `(a, 1 − a)` and
`(a/2, a/2, (1 − a)/3 ×3)`, `π_A` and `a` in `(0, 1)`. -/
theorem tie_linear_le_spreadSize (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    {h X : ℝ} (hh : 0 ≤ h) (hhπ : h < πA) (hX : 0 < X) :
    ENNReal.ofReal ((πA - h) ^ 2 / 6 * X) ≤
      spreadSize (Pm : Measure (skeleton.Derivation 0)) nodeCount h X := by
  refine le_iInf fun Q => le_iInf fun hQ => le_iInf fun hheavy => ?_
  have := hQ.isProbabilityMeasure
  by_cases htop : ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q = ⊤
  · rw [htop]; exact le_top
  set E : ℝ := (∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q).toReal with hE
  have hEeq : ENNReal.ofReal E = ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q := ENNReal.ofReal_toReal htop
  have hE1 : 1 ≤ E := by
    have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂Q := by
      calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Q := by simp
        _ ≤ _ := lintegral_mono fun τ => Nat.one_le_cast.2 (one_le_nodeCount τ)
    simpa using ENNReal.toReal_mono htop h1
  set θ : ℝ := πA - h with hθ
  have hθ0 : 0 < θ := sub_pos.2 hhπ
  have hθ1 : θ ≤ 1 := by linarith
  set K : ℕ := ⌈2 * E / θ⌉₊ with hK
  have hq : 1 ≤ E / θ := by rw [one_le_div hθ0]; linarith
  have hK0 : 2 * (E / θ) ≤ K := by rw [← mul_div_assoc]; exact Nat.le_ceil _
  have hK1 : (K : ℝ) ≤ 3 * (E / θ) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * E / θ)).le
    have h2 : 2 * E / θ = 2 * (E / θ) := mul_div_assoc _ _ _
    linarith
  have hKn : 0 < K := by exact_mod_cast (by linarith : (0 : ℝ) < K)
  have hup := toReal_measure_le_of_count Q nodeCount
    {τ : skeleton.Derivation 0 | τ ∉ {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2}}
    hh hX (by linarith) (Nat.cast_nonneg K) hheavy hEeq.ge hKn
    (by rw [ENNReal.ofReal_natCast]; exact tie_noVisit_count K)
  have hlow : πA ≤ (Q {τ : skeleton.Derivation 0 |
      τ ∉ {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2}}).toReal := by
    have h1 := ENNReal.toReal_le_of_le_ofReal (by linarith)
      (tie_member_visit_le hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm
        ((isMember_truncatedSize_top_iff _ _ _).2 hQ))
    have h2 := congrArg ENNReal.toReal (prob_add_prob_compl (μ := Q)
      (s := {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2}) MeasurableSet.of_discrete)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
    have h3 : (Q {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2}ᶜ).toReal = (Q
      {τ : skeleton.Derivation 0 | τ ∉ {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2}}).toReal :=
      rfl
    linarith
  have h1 : E / K ≤ θ / 2 := by
    rw [div_le_iff₀ (by linarith)]
    calc E = θ / 2 * (2 * (E / θ)) := by field_simp
      _ ≤ _ := by gcongr
  have h2 : θ / 2 ≤ 3 * (E / θ) / X := le_trans (by linarith) (div_le_div_of_nonneg_right hK1 hX.le)
  rw [le_div_iff₀ hX] at h2
  rw [← hEeq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc θ ^ 2 / 6 * X = θ / 3 * (θ / 2 * X) := by ring
    _ ≤ θ / 3 * (3 * (E / θ)) := by gcongr
    _ = E := by field_simp

/-- **At the kept-draw measure the tie costs a power below `Λ·π_A`**: at every budget `δ < Λ·π_A`
the law of the draw of index `i` has expected size at least `c √i` for all large `i`. Here `Λ ≥ 1`,
`0 < δ < 1`, the tolerance is positive, the clock has slack, and the law is that of the derivations
from `S` under a proper, strictly positive, subcritical `P` with rows `(π_A, 1 − π_A)`, `(a, 1 − a)`
and `(a/2, a/2, (1 − a)/3 ×3)`, `π_A` and `a` in `(0, 1)`. -/
theorem tie_keptDraw_sweep_ge_sqrt (C : RatioCap.{0} (skeleton.Derivation 0))
    (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδΛ : δ < Λ * πA) {η : ℝ}
    (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ᶠ i : ℕ in atTop,
      ENNReal.ofReal (c * √i) ≤ ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
        ∂(stageLaws C Pm nodeCount (Ramp.keptDrawMeasure Λ hΛ) δ η N (stageOf N i) :
          Measure (skeleton.Derivation 0)) := by
  obtain ⟨D, hD⟩ := ratioCap_stageLaws_size_ge_spreadSize_div skeleton_productive hPp hPpos hPsub Pm
    hPm not_isAcyclicBelow_zero
  have hΛ0 : 0 < Λ := by linarith
  have hh : δ / Λ < πA := by rw [div_lt_iff₀ hΛ0, mul_comm]; exact hδΛ
  have hθ : 0 < πA - δ / Λ := sub_pos.2 hh
  have hc : 0 < (πA - δ / Λ) ^ 2 / (24 * √Λ) := by positivity
  refine ⟨_, hc, fun N σ hN => eventually_le_of_le_add (D := D) (((Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc)) ?_⟩
  filter_upwards [hD C (Ramp.keptDrawMeasure Λ hΛ) Λ hΛ (fun F _ m Q hQ X hX =>
    Ramp.keptDrawMeasure_heavy_le_mul_stagePart hΛ F m Q hX) δ η hδ hδ1 hη N σ hN,
    eventually_gt_atTop 0] with i hi hi0
  have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
  refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans ((tie_linear_le_spreadSize hπ0 hπ1 ha0 ha1
    hPp hPpos hPsub hS hA hB hPm (by positivity) hh (by positivity)).trans hi)
  rw [Real.sqrt_div hi0'.le]
  field_simp
  ring

/-- **The gradient bound does not decide the order of the cost.** On the tied-branch grammar with
start row `(π_A, 1 − π_A)`, at `Λ > 1` and a budget `π_A ≤ δ < 1` with `δ < Λ·π_A`, the exact
measure and the kept-draw measure at `Λ` both have gradient bound at most `Λ`. At the exact measure
the expected size of the stage laws used below draw `n` is at most `C₀ ln n`; at the kept-draw
measure that of the draw of index `i` is at least `c √i`, on every slack clock and for all large `n`
and `i`. Here the tolerance is positive, and the law is that of the derivations from `S` under a
proper, strictly positive, subcritical `P` with rows `(π_A, 1 − π_A)`, `(a, 1 − a)` and
`(a/2, a/2, (1 − a)/3 ×3)`, `π_A` and `a` in `(0, 1)`. -/
theorem tie_two_orders_at_one_bound (C : RatioCap.{0} (skeleton.Derivation 0))
    (hπ0 : 0 < πA) (hπ1 : πA < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then πA else 1 - πA)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then a / 2 else (1 - a) / 3)
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    {Λ : ℝ} (hΛ : 1 < Λ) {δ : ℝ} (hδ : πA ≤ δ) (hδ1 : δ < 1) (hδΛ : δ < Λ * πA) {η : ℝ}
    (hη : 0 < η) :
    (∀ {ι : Type} (F : DrawFamily (skeleton.Derivation 0) ι) (m : ℕ),
      (Ramp.exactMeasure : RepeatMeasure (skeleton.Derivation 0)).bound F m ≤ Λ ∧
        (Ramp.keptDrawMeasure Λ hΛ.le : RepeatMeasure (skeleton.Derivation 0)).bound F m ≤ Λ) ∧
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop, ∀ i < n, ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
        ∂(stageLaws C Pm nodeCount Ramp.exactMeasure δ η N (stageOf N i) :
          Measure (skeleton.Derivation 0)) ≤ ENNReal.ofReal (C₀ * Real.log n)) ∧
      ∀ᶠ i : ℕ in atTop, ENNReal.ofReal (c * √i) ≤ ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
        ∂(stageLaws C Pm nodeCount (Ramp.keptDrawMeasure Λ hΛ.le) δ η N (stageOf N i) :
          Measure (skeleton.Derivation 0)) := by
  refine ⟨fun F m => ⟨(Ramp.bound_exactMeasure F m).le.trans hΛ.le,
    (Ramp.bound_keptDrawMeasure hΛ.le F m).le⟩, ?_⟩
  obtain ⟨_, C₀, _, hC₀, h1⟩ := tie_sweep_log_of_le C Ramp.exactMeasure
    (fun F m => (Ramp.bound_exactMeasure F m).le) hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB Pm hPm
    hδ hδ1 hη
  obtain ⟨c, hc, h2⟩ := tie_keptDraw_sweep_ge_sqrt C hπ0 hπ1 ha0 ha1 hPp hPpos hPsub hS hA hB hPm
    hΛ.le (hπ0.trans_le hδ) hδ1 hδΛ hη
  exact ⟨c, C₀, hc, hC₀, fun N σ hN =>
    ⟨(h1 N σ hN).mono fun n hn i hi => (hn.2.1 i hi).2, h2 N σ hN⟩⟩

end Tie

end TiedBranchSize

end PricedGrammars

end
