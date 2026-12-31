/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.RecursiveMarkovChainReturnVisits
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Classical.NonnegKernel.ScaledRadius
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Countable.RecursiveMarkovChainUnitReturnTableFinite

/-!
# Recursive Markov chains on finitely many vertices given by their rows

A recursive Markov chain on finitely many vertices is given here by its rows as numbers. At a
positive charge of the steps, a nonnegative table with unit rows that satisfies the inequalities of
the chain's system of equations, together with a nonnegative solution of the equations of the
expected charge read at that table, proves that the chain returns with probability one and gives the
return probabilities and the expected charges.

## Main definitions

* `RecursiveMarkovChain.Rows`, `RecursiveMarkovChain.Rows.program` — the rows and the chain.
* `RecursiveMarkovChain.Rows.ret` — the return probability as a real number.
* `RecursiveMarkovChain.toRows` — the rows of a chain on finitely many vertices, as numbers.
* `RecursiveMarkovChain.chargeOfSteps` — a charge given by a number for every step.
* `RecursiveMarkovChain.vertexShare` — the share of a step at a vertex: the part of the expected
  charge of the run that goes through it.

## Main results

* `RecursiveMarkovChain.Rows.returns_of_table` — at a positive charge of the steps, a table with
  unit rows that satisfies the inequalities of the system and a solution of the equations of the
  expected charge show that the chain returns with probability one, and give the return
  probabilities and the expected charges.
* `RecursiveMarkovChain.Rows.ret_le` — a nonnegative table that satisfies the inequalities of the
  system bounds the return probabilities.
* `RecursiveMarkovChain.Rows.isReturnSolution_ofReal` — a nonnegative table of real numbers that
  satisfies the equations and is zero off the outlets solves the system of equations of the chain
  of the rows.
* `RecursiveMarkovChain.Rows.visitKernel_mulVec_ordinary`, `visitKernel_mulVec_outlet`,
  `visitKernel_mulVec_call` — the matrix of the visits applied to a nonnegative vector, as finite
  sums of real numbers.
* `RecursiveMarkovChain.Rows.realRadius_visitKernel_eq_one` — the matrix of the visits has rate
  (spectral radius, `Matrix.realRadius`) one when it does not decrease some nonzero nonnegative
  vector and, at every `σ > 1`, sends some positive vector strictly below `σ` times itself.
* `RecursiveMarkovChain.toRows_program` — the chain of the rows of a chain is the chain.
* `RecursiveMarkovChain.IsReturnSupersolution.returns_of_eq` — the same with tables in
  `[0, ∞]`: a super-solution with unit rows and a finite solution of the equations of the expected
  charge, at a charge with a floor.

## Modeling decisions

* The rows of all vertices are given, those of calls and outlets included; the latter are not read.
* `Rows.program` is the chain of the rows; `RecursiveMarkovChain.toRows` reads the rows of any chain
  on finitely many vertices.
* `RecursiveMarkovChain.vertexShare` is a reading of the expected charge at the steps of an ordinary
  vertex; no pricing on the vertices stands behind it.

## Scope

Finitely many vertices. The tables are given and checked; how to find one is not treated here.

## Tags

recursive Markov chain, return probability, expected charge, super-solution, matrix of the visits
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*}

/-- The steps of a recursive Markov chain on finitely many vertices, with its rows as numbers. -/
structure Rows (V : Type*) [Fintype V] (Rt : Type*) where
  /-- The routine of a vertex. -/
  routine : V → Rt
  /-- The kind of a vertex. -/
  kind : V → VertexKind
  /-- The entry of the row of `v` at `w`. -/
  row : V → V → ℝ≥0
  /-- The inlet of a call. -/
  inlet : V → V
  /-- The return vertex of a call at an outlet. -/
  returnVertex : V → V → V
  /-- Every row sums to one. -/
  sum_row : ∀ v, ∑ w, row v w = 1
  /-- The row of an ordinary vertex stays in its routine. -/
  row_routine : ∀ v, kind v = .ordinary → ∀ w, row v w ≠ 0 → routine w = routine v
  /-- A return vertex lies in the routine of its call vertex. -/
  returnVertex_routine : ∀ c, kind c = .call → ∀ x, kind x = .outlet →
    routine x = routine (inlet c) → routine (returnVertex c x) = routine c

/-- **A finite solution of the charge equation is the expected charge.** On finitely many vertices
let `t` be a super-solution of the chain's system of equations with rows summing to one, and `y` a
finite solution of `y = d + M_t y`, where `d` is the charge of a visit and the charge has a floor.
Then the chain returns with probability one from every vertex, `t` is its table of return
probabilities and `y` its expected charge. -/
theorem IsReturnSupersolution.returns_of_eq [Finite V] {𝔠 : RecursiveMarkovChain V Rt}
    {γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0} (hγ : 𝔠.vertexSkeleton.HasChargeFloor γ)
    {t : V → V → ℝ≥0∞} (hu : 𝔠.IsReturnSupersolution t) (ht1 : ∀ v, ∑' x, t v x = 1)
    {y : V → ℝ≥0∞} (hy : ∀ v, y v ≠ ⊤)
    (h : y = 𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows + 𝔠.visitKernel t • y) :
    (∀ v, ∑' x, 𝔠.returnProb v x = 1) ∧ t = 𝔠.returnProb ∧
      𝔠.returningCharge (𝔠.pairCharge γ) = y := by
  classical
  let _ := Fintype.ofFinite V
  set d := 𝔠.vertexSkeleton.chargePerNode γ 𝔠.vertexLaw.rows with hd
  obtain ⟨h1, hle, -⟩ := returns_of_certificate hγ hu hy h.ge
  have h2 : t = 𝔠.returnProb := by
    funext v x
    refine le_antisymm (not_lt.1 fun hlt => ?_) (hle v x)
    exact absurd ((h1 v).trans (ht1 v).symm) (ENNReal.tsum_lt_tsum
      (by rw [h1 v]; exact ENNReal.one_ne_top) (hle v) hlt).ne
  refine ⟨h1, h2, ?_⟩
  rw [returningCharge_eq_potential h1, ← h2]
  obtain ⟨c, hc, hfl⟩ := hγ
  have hcd : ∀ v, (c : ℝ≥0∞) ≤ d v := by
    intro v
    rw [hd, chargePerNode_apply]
    calc (c : ℝ≥0∞) = ∑' p, 𝔠.vertexLaw.rows v p * c := by
          rw [ENNReal.tsum_mul_right, 𝔠.vertexLaw.tsum_rows, one_mul]
      _ ≤ _ := ENNReal.tsum_le_tsum fun p =>
          mul_le_mul_right (ENNReal.coe_le_coe.2 (hfl v p)) _
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hpot : (𝔠.visitKernel t).potential d ≤ y := NonnegKernel.potential_le_of_le _ h.ge
  refine (NonnegKernel.eq_potential_of_le_smul h (c := (∑ v, y v) / c) (x := d) ?_
    (fun v => ?_) fun v => ?_).symm
  · exact ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun v _ => hy v) hc0
  · calc y v ≤ ∑ v, y v := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ v)
      _ = (∑ v, y v) / c * c := (ENNReal.div_mul_cancel hc0 ENNReal.coe_ne_top).symm
      _ ≤ _ := mul_le_mul_right (hcd v) _
  · exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top (hy v) (hpot v))

/-- The charge on the vertex skeleton given by a number for every step `v → w` of an ordinary
vertex and, at an outlet or a call `v`, by the number at `(v, v)`. -/
def chargeOfSteps {V Rt : Type*} [Countable V] (𝔠 : RecursiveMarkovChain V Rt) (g : V → V → ℝ≥0)
    (v : V) (p : 𝔠.vertexSkeleton.Production v) : ℝ≥0 := g v p.1

/-- **The share of a step of a chain, read on its vertices**: at an ordinary vertex `v` and a step
to `w`, the part of the expected charge of the run from `v` that goes through the step. It is the
probability of the step times the sum of its charge and the expected charge of the returning runs
from `w`, divided by that from `v` (`RecursiveMarkovChain.returningCharge`); it is that part where
the chain returns with probability one, and there it is `0` where the charge from `v` is zero or
infinite. -/
def vertexShare {V Rt : Type*} [Countable V] (𝔠 : RecursiveMarkovChain V Rt) (g : V → V → ℝ≥0)
    (v w : V) : ℝ≥0∞ :=
  𝔠.transition v w * (g v w + 𝔠.returningCharge (𝔠.pairCharge (chargeOfSteps 𝔠 g)) w) /
    𝔠.returningCharge (𝔠.pairCharge (chargeOfSteps 𝔠 g)) v

namespace Rows

variable [Fintype V]

variable (A : Rows V Rt)

/-- The chain of the rows. -/
def program : RecursiveMarkovChain V Rt where
  routine := A.routine
  kind := A.kind
  transition v := PMF.ofFintype (fun w => (A.row v w : ℝ≥0∞)) (by exact_mod_cast A.sum_row v)
  inlet := A.inlet
  returnVertex := A.returnVertex
  transition_routine v hv w hw := A.row_routine v hv w (by
    intro h0; exact hw (by simp [h0]))
  returnVertex_routine := A.returnVertex_routine

theorem program_transition (v w : V) : A.program.transition v w = (A.row v w : ℝ≥0∞) := rfl

/-- The probability of returning by `x` from `v`, as a real number. -/
def ret (v x : V) : ℝ := (A.program.returnProb v x).toReal

theorem ret_nonneg (v x : V) : 0 ≤ A.ret v x := ENNReal.toReal_nonneg

theorem ofReal_ret (v x : V) : ENNReal.ofReal (A.ret v x) = A.program.returnProb v x :=
  ENNReal.ofReal_toReal (returnProb_ne_top _ _)

theorem ret_le_one (v x : V) : A.ret v x ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; exact returnProb_le_one _ _)

theorem ret_ordinary {v : V} (hv : A.kind v = .ordinary) (x : V) :
    A.ret v x = ∑ w, (A.row v w : ℝ) * A.ret w x := by
  unfold ret
  rw [returnProb_ordinary (𝔠 := A.program) hv, tsum_fintype, ENNReal.toReal_sum fun w _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (returnProb_ne_top _ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ENNReal.toReal_mul, program_transition, ENNReal.coe_toReal]

open scoped Classical in
theorem ret_outlet {v : V} (hv : A.kind v = .outlet) (x : V) :
    A.ret v x = if x = v then 1 else 0 := by
  unfold ret
  rw [returnProb_outlet (𝔠 := A.program) hv]
  split_ifs <;> simp

theorem ret_call {c : V} (hc : A.kind c = .call) (x : V) :
    A.ret c x = ∑ y, A.ret (A.inlet c) y * A.ret (A.returnVertex c y) x := by
  unfold ret
  rw [returnProb_call (𝔠 := A.program) hc, tsum_fintype, ENNReal.toReal_sum fun w _ =>
    ENNReal.mul_ne_top (returnProb_ne_top _ _) (returnProb_ne_top _ _)]
  exact Finset.sum_congr rfl fun w _ => ENNReal.toReal_mul

/-- No run returns by a vertex that is no outlet. -/
theorem ret_eq_zero_of_kind {x : V} (hx : A.kind x ≠ .outlet) (v : V) : A.ret v x = 0 := by
  unfold ret
  rw [returnProb_eq_zero fun h => hx h.kind, ENNReal.toReal_zero]

/-- A table of nonnegative numbers that satisfies the inequalities of the system is a
super-solution. -/
theorem isReturnSupersolution_ofReal {u : V → V → ℝ} (hu0 : ∀ v x, 0 ≤ u v x)
    (hord : ∀ v, A.kind v = .ordinary → ∀ x, ∑ w, (A.row v w : ℝ) * u w x ≤ u v x)
    (hout : ∀ x, A.kind x = .outlet → 1 ≤ u x x)
    (hcall : ∀ c, A.kind c = .call → ∀ x,
      ∑ y, u (A.inlet c) y * u (A.returnVertex c y) x ≤ u c x) :
    A.program.IsReturnSupersolution fun v x => ENNReal.ofReal (u v x) := by
  refine ⟨fun v hv x _ => ?_, fun x hx => ?_, fun c hc x _ => ?_⟩
  · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (hord v hv x))
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun w => (A.row v w : ℝ) * u w x)
      fun w _ => mul_nonneg (A.row v w).2 (hu0 w x), tsum_fintype]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rfl
  · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hout x hx)
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hcall c hc x))
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hu0 _ y) (hu0 _ x)]
    simp_rw [ENNReal.ofReal_mul (hu0 _ _)]
    refine le_trans (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun y => ENNReal.ofReal (u (A.inlet c) y) * ENNReal.ofReal (u (A.returnVertex c y) x)) ?_
    rw [tsum_fintype]

/-- **The return probabilities are at most every nonnegative table of real numbers that satisfies
the inequalities of the system.** -/
theorem ret_le {u : V → V → ℝ} (hu0 : ∀ v x, 0 ≤ u v x)
    (hord : ∀ v, A.kind v = .ordinary → ∀ x, ∑ w, (A.row v w : ℝ) * u w x ≤ u v x)
    (hout : ∀ x, A.kind x = .outlet → 1 ≤ u x x)
    (hcall : ∀ c, A.kind c = .call → ∀ x,
      ∑ y, u (A.inlet c) y * u (A.returnVertex c y) x ≤ u c x) (v x : V) :
    A.ret v x ≤ u v x := by
  exact ENNReal.toReal_le_of_le_ofReal (hu0 v x)
    ((A.isReturnSupersolution_ofReal hu0 hord hout hcall).returnProb_le v x)

theorem tsum_returnProb_eq_ofReal (v : V) :
    ∑' x, A.program.returnProb v x = ENNReal.ofReal (∑ x, A.ret v x) := by
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun x _ => A.ret_nonneg v x]
  exact Finset.sum_congr rfl fun x _ => (A.ofReal_ret v x).symm

/-- A table of nonnegative numbers that satisfies the equations of the system and is zero off the
outlets of the routine is a solution of the chain's system of equations. -/
theorem isReturnSolution_ofReal {u : V → V → ℝ} (hu0 : ∀ v x, 0 ≤ u v x)
    (hz : ∀ v x, x ∉ A.program.outlets (A.routine v) → u v x = 0)
    (hord : ∀ v, A.kind v = .ordinary → ∀ x, ∑ w, (A.row v w : ℝ) * u w x = u v x)
    (hout : ∀ x, A.kind x = .outlet → u x x = 1)
    (hout' : ∀ x, A.kind x = .outlet → ∀ y, y ≠ x → u x y = 0)
    (hcall : ∀ c, A.kind c = .call → ∀ x,
      ∑ y, u (A.inlet c) y * u (A.returnVertex c y) x = u c x) :
    A.program.IsReturnSolution fun v x => ENNReal.ofReal (u v x) := by
  refine ⟨fun v hv x _ => ?_, fun x hx => ?_, fun x hx y _ hne => ?_, fun c hc x _ => ?_⟩
  · rw [← hord v hv x, tsum_fintype, ENNReal.ofReal_sum_of_nonneg
      (f := fun w => (A.row v w : ℝ) * u w x) fun w _ => mul_nonneg (A.row v w).2 (hu0 w x)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rfl
  · rw [hout x hx, ENNReal.ofReal_one]
  · rw [hout' x hx y hne, ENNReal.ofReal_zero]
  · rw [← hcall c hc x, ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hu0 _ y) (hu0 _ x)]
    refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset
      (s := A.program.outlets (A.program.routine (A.program.inlet c)))
      (f := fun y => ENNReal.ofReal (u (A.inlet c) y) *
        ENNReal.ofReal (u (A.returnVertex c y) x)) fun y hy => ?_).symm
    · rw [tsum_fintype]
      exact Finset.sum_congr rfl fun y _ => ENNReal.ofReal_mul (hu0 _ _)
    · by_contra h
      exact (mul_ne_zero_iff.1 hy).1 (by
        rw [show u (A.inlet c) y = 0 from hz _ _ h, ENNReal.ofReal_zero])

/-! ### The matrix of the visits at a table of real numbers -/

section Visits

variable {u : V → V → ℝ} {w : V → ℝ}

theorem visitKernel_mulVec (u : V → V → ℝ) (hw : ∀ v, 0 ≤ w v) (v : V) :
    (A.program.visitKernel fun v x => ENNReal.ofReal (u v x)).toMatrix.mulVec w v =
      ((A.program.visitKernel (fun v x => ENNReal.ofReal (u v x)) •
        fun v => ENNReal.ofReal (w v)) v).toReal := by
  rw [NonnegKernel.smul_apply, tsum_fintype, ENNReal.toReal_sum fun y _ =>
    ENNReal.mul_ne_top (visitKernel_ne_top (fun _ _ => ENNReal.ofReal_ne_top) _ _)
      ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw y)]
  rfl

/-- The matrix of the visits applied to a nonnegative vector, at an ordinary vertex. -/
theorem visitKernel_mulVec_ordinary (hw : ∀ v, 0 ≤ w v) {v : V} (hv : A.kind v = .ordinary) :
    (A.program.visitKernel fun v x => ENNReal.ofReal (u v x)).toMatrix.mulVec w v =
      ∑ y, (A.row v y : ℝ) * w y := by
  rw [A.visitKernel_mulVec u hw, visitKernel_smul_ordinary (𝔠 := A.program) hv, tsum_fintype,
    ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw y), program_transition, ENNReal.coe_toReal]

/-- The matrix of the visits applied to a nonnegative vector, at an outlet. -/
theorem visitKernel_mulVec_outlet (hw : ∀ v, 0 ≤ w v) {v : V} (hv : A.kind v = .outlet) :
    (A.program.visitKernel fun v x => ENNReal.ofReal (u v x)).toMatrix.mulVec w v = 0 := by
  rw [A.visitKernel_mulVec u hw, visitKernel_smul_outlet (𝔠 := A.program) hv, ENNReal.toReal_zero]

/-- The matrix of the visits read at a nonnegative table, applied to a nonnegative vector, at a
call. -/
theorem visitKernel_mulVec_call (hu0 : ∀ v x, 0 ≤ u v x) (hw : ∀ v, 0 ≤ w v) {c : V}
    (hc : A.kind c = .call) :
    (A.program.visitKernel fun v x => ENNReal.ofReal (u v x)).toMatrix.mulVec w c =
      w (A.inlet c) + ∑ y, u (A.inlet c) y * w (A.returnVertex c y) := by
  rw [A.visitKernel_mulVec u hw, visitKernel_smul_call (𝔠 := A.program) hc, tsum_fintype,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun y _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  refine congrArg₂ _ (ENNReal.toReal_ofReal (hw _)) (Finset.sum_congr rfl fun y _ => ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hu0 _ _)]
  exact congrArg _ (ENNReal.toReal_ofReal (hw _))

/-- **Rate one from two vectors**: the matrix of the visits read at `u` has rate one if it does not
decrease some nonzero nonnegative vector and, at every `σ > 1`, sends some positive vector strictly
below `σ` times itself. -/
theorem realRadius_visitKernel_eq_one [DecidableEq V] {f : V → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hf0 : f ≠ 0)
    (hfix : ∀ v, f v ≤
      (A.program.visitKernel fun v x => ENNReal.ofReal (u v x)).toMatrix.mulVec f v)
    (h : ∀ σ : ℝ, 1 < σ → ∃ w : V → ℝ, (∀ v, 0 < w v) ∧ ∀ v,
      (A.program.visitKernel fun v x => ENNReal.ofReal (u v x)).toMatrix.mulVec w v < σ * w v) :
    (A.program.visitKernel fun v x => ENNReal.ofReal (u v x)).toMatrix.realRadius = 1 := by
  refine le_antisymm (le_of_forall_gt fun σ hσ => ?_) ?_
  · exact (Matrix.realRadius_lt_iff_exists_pos_mulVec_lt (NonnegKernel.toMatrix_nonneg _)
      (zero_lt_one.trans hσ)).2 (h σ hσ)
  · exact Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg (NonnegKernel.toMatrix_nonneg _) hf hf0
      zero_le_one fun v => by rw [one_mul]; exact hfix v

end Visits

variable {A}

theorem chargePerNode_ordinary {v : V} (hv : A.kind v = .ordinary) (g : V → V → ℝ≥0) :
    A.program.vertexSkeleton.chargePerNode (chargeOfSteps A.program g) A.program.vertexLaw.rows v =
      ENNReal.ofReal (∑ w, (A.row v w : ℝ) * g v w) := by
  have h1 : ∀ p, A.program.vertexLaw.rows v p = A.program.transition v p.1 := fun p =>
    if_pos (show A.program.kind v = .ordinary from hv)
  rw [chargePerNode_apply]
  simp_rw [h1]
  refine (tsum_subtype_eq_of_support_subset (s := {w | A.program.IsVertexStep v w})
    (f := fun w => A.program.transition v w * (g v w : ℝ≥0∞))
    fun w hw => Or.inl ⟨hv, (mul_ne_zero_iff.1 hw).1⟩).trans ?_
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (f := fun w => (A.row v w : ℝ) * g v w)
    fun w _ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]
  rfl

/-- **Return with probability one, return probabilities and expected charge, checked on finite sums
of real numbers.** Let `t` be a nonnegative table with rows summing to one that satisfies the
inequalities of the system, and `y` a nonnegative solution of the charge equation read at `t`, at a
positive charge of the steps `g`. Then the chain returns with probability one from every vertex, by
`x` from `v` with probability `t v x`, and its expected charge from `v` is `y v`. -/
theorem returns_of_table {g : V → V → ℝ≥0} (hg : ∀ v w, 0 < g v w) {t : V → V → ℝ}
    (ht0 : ∀ v x, 0 ≤ t v x) (ht1 : ∀ v, ∑ x, t v x = 1)
    (hord : ∀ v, A.kind v = .ordinary → ∀ x, ∑ w, (A.row v w : ℝ) * t w x ≤ t v x)
    (hout : ∀ x, A.kind x = .outlet → 1 ≤ t x x)
    (hcall : ∀ c, A.kind c = .call → ∀ x,
      ∑ y, t (A.inlet c) y * t (A.returnVertex c y) x ≤ t c x)
    {y : V → ℝ} (hy0 : ∀ v, 0 ≤ y v)
    (yord : ∀ v, A.kind v = .ordinary → ∑ w, (A.row v w : ℝ) * (g v w + y w) = y v)
    (yout : ∀ x, A.kind x = .outlet → (g x x : ℝ) = y x)
    (ycall : ∀ c, A.kind c = .call →
      g c c + (y (A.inlet c) + ∑ x, t (A.inlet c) x * y (A.returnVertex c x)) = y c) :
    (∀ v, ∑' x, A.program.returnProb v x = 1) ∧ (∀ v x, A.ret v x = t v x) ∧
      ∀ v, A.program.returningCharge (A.program.pairCharge (chargeOfSteps A.program g)) v =
        ENNReal.ofReal (y v) := by
  classical
  have hfl : A.program.vertexSkeleton.HasChargeFloor (chargeOfSteps A.program g) := by
    obtain ⟨a, ha, h⟩ := Finite.exists_pos_le_of_forall_pos
      (f := fun q : V × V => g q.1 q.2) fun q => hg _ _
    exact ⟨a, ha, fun v p => h (v, p.1)⟩
  obtain ⟨h1, h2, h3⟩ := (A.isReturnSupersolution_ofReal ht0 hord hout hcall).returns_of_eq hfl
    (fun v => by
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => ht0 v x, ht1,
        ENNReal.ofReal_one])
    (y := fun v => ENNReal.ofReal (y v)) (fun v => ENNReal.ofReal_ne_top) (by
      funext v
      rw [Pi.add_apply]
      cases hk : A.kind v with
      | ordinary =>
        rw [chargePerNode_ordinary hk, visitKernel_smul_ordinary (𝔠 := A.program) hk, tsum_fintype,
          ← yord v hk]
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ENNReal.ofReal_add
          (Finset.sum_nonneg fun w _ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
          (Finset.sum_nonneg fun w _ => mul_nonneg (NNReal.coe_nonneg _) (hy0 w)),
          ENNReal.ofReal_sum_of_nonneg (f := fun w => (A.row v w : ℝ) * y w)
            fun w _ => mul_nonneg (NNReal.coe_nonneg _) (hy0 w)]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
        rfl
      | outlet =>
        rw [chargePerNode_vertexLaw_of_not_ordinary (𝔠 := A.program) _
          (by change A.kind v ≠ _; rw [hk]; decide)
          ⟨v, Or.inr ⟨by change A.kind v ≠ _; rw [hk]; decide, rfl⟩⟩,
          visitKernel_smul_outlet (𝔠 := A.program) hk, add_zero, ← yout v hk,
          ENNReal.ofReal_coe_nnreal]
        rfl
      | call =>
        rw [chargePerNode_vertexLaw_of_not_ordinary (𝔠 := A.program) _
          (by change A.kind v ≠ _; rw [hk]; decide)
          ⟨v, Or.inr ⟨by change A.kind v ≠ _; rw [hk]; decide, rfl⟩⟩,
          visitKernel_smul_call (𝔠 := A.program) hk, tsum_fintype, ← ycall v hk,
          ENNReal.ofReal_add (NNReal.coe_nonneg _) (add_nonneg (hy0 _)
            (Finset.sum_nonneg fun x _ => mul_nonneg (ht0 _ x) (hy0 _))),
          ENNReal.ofReal_add (hy0 _)
            (Finset.sum_nonneg fun x _ => mul_nonneg (ht0 _ x) (hy0 _)),
          ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (ht0 _ x) (hy0 _),
          ENNReal.ofReal_coe_nnreal]
        simp_rw [ENNReal.ofReal_mul (ht0 _ _)]
        rfl)
  refine ⟨h1, fun v x => ?_, fun v => congrFun h3 v⟩
  unfold ret
  rw [← congrFun (congrFun h2 v) x, ENNReal.toReal_ofReal (ht0 v x)]

end Rows

section ToRows

variable {𝔠 : RecursiveMarkovChain V Rt} [Fintype V]

variable (𝔠) in
/-- The rows of a chain on finitely many vertices, as numbers. -/
def toRows : Rows V Rt where
  routine := 𝔠.routine
  kind := 𝔠.kind
  row v w := (𝔠.transition v w).toNNReal
  inlet := 𝔠.inlet
  returnVertex := 𝔠.returnVertex
  sum_row v := by
    have h := (𝔠.transition v).tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toNNReal_sum fun w _ => PMF.apply_ne_top _ _, h, ENNReal.toNNReal_one]
  row_routine v hv w hw :=
    𝔠.transition_routine v hv w fun h => hw (by rw [h, ENNReal.toNNReal_zero])
  returnVertex_routine := 𝔠.returnVertex_routine

/-- **The chain of the rows of a chain is the chain**: reading the rows of `𝔠` as numbers and
forming their chain gives back `𝔠`. -/
theorem toRows_program : 𝔠.toRows.program = 𝔠 := by
  have h : 𝔠.toRows.program.transition = 𝔠.transition := by
    funext v
    exact PMF.ext fun w => ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
  cases 𝔠
  simp only [toRows, Rows.program] at h ⊢
  congr

end ToRows

end RecursiveMarkovChain

end PricedGrammars
