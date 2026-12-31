/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Skeleton.GrammarSkeleton
import Mathlib.Algebra.Order.Ring.Star

/-!
# The tilt operator

The measure-free part of the tilt family: the defining tree system, the
tilted assignment it induces, monotone convergence of its Kleene iteration, and properness and
positivity of the tilted assignment. Everything here is elementary.

For a real row `prob` on a skeleton `G` (nonnegative where a lemma says so) and a
multiplier `z ≥ 0` standing for `e^θ`, the **tilt operator** is

  `T_z(Z)(R) = Σ_{p ∈ out(R)} prob(p|R) · z · Π_S Z(S)^{c_p(S)}`.

## Main definitions

* `tiltOp` — the tilt operator `T_z` above.
* `tiltProb` — the tilted assignment `P_z` it induces.
* `tiltMean` — the **tilted mean matrix** `M_z = meanMatrix(P_z)`.
* `tiltStar` — the supremum of the Kleene iteration of `T_z` from `0`; the least fixed point
  of `T_z` when a finite post-fixed point dominates.

## Main results

* `tiltOp_mono`, `tiltOp_mono_z` — monotone in `Z` (at `z ≥ 0`) and in `z` on the nonnegative
  orthant, for a nonnegative row (`T_z` is polynomial, so no division enters).
* `tiltIter_monotone`, `tendsto_tiltIter`, `tiltOp_tiltStar`, `tiltStar_least`, `tiltStar_le`
  — for a nonnegative row and `z ≥ 0` the Kleene iteration from `0` is monotone increasing,
  and when a finite nonnegative post-fixed point dominates it converges to the least fixed
  point `tiltStar`, which lies below that post-fixed point.
* `sum_tiltProb` — **properness**: at a rule where a fixed point `Z` is nonzero,
  `Σ_p P_z(p|R) = 1`; pure algebra.
* `tiltProb_nonneg`, `tiltProb_pos` — nonnegativity of `P_z` at a nonnegative row, `z ≥ 0` and a
  nonnegative vector, and strict positivity at a strictly positive row, `z > 0` and a strictly
  positive vector.
* `tiltStar_nonneg_of_nonneg`, `tiltOp_mul_one` — the Kleene limit is nonnegative for nonnegative
  coefficients and `z ≥ 0` whether or not the iterates are bounded, and the multiplier `z` can be
  folded into the coefficients.

## Modeling decisions

* **The input is a probability row.** `tiltOp` and `tiltProb` take an arbitrary real row
  `prob` on a `Skeleton` and a multiplier `z ≥ 0` (standing for `e^θ`);
  nonnegativity of the row is a hypothesis of the lemmas. `tiltProb` is
  computed from its input row `prob` by the factor `z·Π_S Z(S)^{c_p(S)}/Z(R)`; it is not the
  pricing output of a charge and a share vector, and no charge or share vector produces `prob`
  in this file.
* Vectors are real-valued; `tiltStar` is the supremum of the Kleene
  iteration from `0`.

## Scope

The assignment `tiltProb` is a function of its input row `prob`, not the pricing output of a
charge and a share vector; no share vector reproducing it is constructed here. Convergence of the
Kleene iteration and the fixed-point property of `tiltStar` need a dominating finite post-fixed
point, whose existence is not proved here. No spectral bound on the tilted mean matrix `tiltMean`
is proved in this module. The derivative `𝔼_θ|τ| = d/dθ ln Z_θ` is not formalized.

## Implementation notes

* The generating function of the node count, `DerivationLaw.mgf` (valued in `ℝ≥0∞`), is
  bounded by any tilt supersolution (`DerivationLaw.mgf_le`,
  `DerivationLaw.mgf_ne_top`); its identification with `tiltStar` is not stated here.

## Tags

skeleton, tilt operator, exponential tilting, least fixed point
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Definitions: the tilt operator, tilted assignment, tilted mean matrix -/

/-- **The tilt operator** (with `z = e^θ`):
`T_z(Z)(R) = Σ_p prob(p|R)·z·Π_S Z(S)^{c_p(S)}`. -/
noncomputable def tiltOp (prob : ∀ R, G.Production R → ℝ) (z : ℝ) (Z : V → ℝ) (R : V) :
    ℝ :=
  ∑ p : G.Production R, prob R p * z * ∏ S, (Z S) ^ (G.mult R p S)

/-- **The tilted assignment**:
`P_z(p|R) = prob(p|R)·z·Π_S Z(S)^{c_p(S)} / Z(R)`. JUNK VALUE: `0` where `Z(R) = 0`. -/
noncomputable def tiltProb (prob : ∀ R, G.Production R → ℝ) (z : ℝ) (Z : V → ℝ) :
    ∀ R, G.Production R → ℝ :=
  fun R p => prob R p * z * (∏ S, (Z S) ^ (G.mult R p S)) / Z R

/-- **The tilted mean matrix** `M_z[R,S] = Σ_p P_z(p|R)·c_p(S)` — the mean
matrix of the tilted assignment (`meanMatrix` of `tiltProb`). -/
noncomputable def tiltMean (prob : ∀ R, G.Production R → ℝ) (z : ℝ) (Z : V → ℝ) :
    Matrix V V ℝ :=
  G.meanMatrix (G.tiltProb prob z Z)

/-- The Kleene limit `⨆ k, T_z^[k] 0` of `T_z` from `0` (the vector `Z_θ`); for a nonnegative row
`prob` and `z ≥ 0` it is the least fixed point of `T_z` when a nonnegative post-fixed point
dominates (see `tiltOp_tiltStar`, `tiltStar_least`). JUNK VALUE: `0` at a rule where the iterates
are unbounded above. -/
noncomputable def tiltStar (prob : ∀ R, G.Production R → ℝ) (z : ℝ) (R : V) : ℝ :=
  ⨆ k, ((G.tiltOp prob z)^[k] (0 : V → ℝ)) R

/-! ### The height product `Π_S Z(S)^{c_p(S)}` -/

/-- The height product is nonnegative for a nonnegative vector. -/
lemma heightProd_nonneg {Z : V → ℝ} (hZ : ∀ S, 0 ≤ Z S) {R : V} (p : G.Production R) :
    0 ≤ ∏ S, (Z S) ^ (G.mult R p S) :=
  Finset.prod_nonneg fun S _ => pow_nonneg (hZ S) _

/-- The height product is positive for a positive vector. -/
lemma heightProd_pos {Z : V → ℝ} (hZ : ∀ S, 0 < Z S) {R : V} (p : G.Production R) :
    0 < ∏ S, (Z S) ^ (G.mult R p S) :=
  Finset.prod_pos fun S _ => pow_pos (hZ S) _

/-- The height product is monotone in the vector on the nonnegative orthant. -/
lemma heightProd_mono {Z Z' : V → ℝ} (hZ : ∀ S, 0 ≤ Z S) (hZZ : ∀ S, Z S ≤ Z' S)
    {R : V} (p : G.Production R) :
    (∏ S, (Z S) ^ (G.mult R p S)) ≤ ∏ S, (Z' S) ^ (G.mult R p S) :=
  Finset.prod_le_prod (fun S _ => pow_nonneg (hZ S) _)
    (fun S _ => pow_le_pow_left₀ (hZ S) (hZZ S) _)

/-! ### Monotonicity of the operator -/

/-- `T_z` is nonnegative on the nonnegative orthant. Here the row `prob` is nonnegative and `z ≥ 0`.
-/
lemma tiltOp_nonneg {prob : ∀ R, G.Production R → ℝ} {z : ℝ} (hprob : ∀ R p, 0 ≤ prob R p)
    (hz : 0 ≤ z) {Z : V → ℝ} (hZ : ∀ S, 0 ≤ Z S) (R : V) :
    0 ≤ G.tiltOp prob z Z R := by
  unfold tiltOp
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (hprob R p) hz) (G.heightProd_nonneg hZ p)

/-- **Monotonicity in `Z`**: `T_z` is order-preserving on `[0,∞)^V`. Here the row `prob` is
nonnegative and `z ≥ 0`. -/
lemma tiltOp_mono {prob : ∀ R, G.Production R → ℝ} {z : ℝ} (hprob : ∀ R p, 0 ≤ prob R p)
    (hz : 0 ≤ z) {Z Z' : V → ℝ} (hZ : ∀ S, 0 ≤ Z S) (hZZ : ∀ S, Z S ≤ Z' S)
    (R : V) : G.tiltOp prob z Z R ≤ G.tiltOp prob z Z' R := by
  unfold tiltOp
  refine Finset.sum_le_sum fun p _ => ?_
  exact mul_le_mul_of_nonneg_left (G.heightProd_mono hZ hZZ p)
    (mul_nonneg (hprob R p) hz)

/-- **Monotonicity in `z`** (the tilt ray is increasing in `θ`): for a fixed nonnegative `Z`,
`T_z(Z)` is nondecreasing in `z`. Here the row `prob` is nonnegative. -/
lemma tiltOp_mono_z {prob : ∀ R, G.Production R → ℝ} (hprob : ∀ R p, 0 ≤ prob R p)
    {Z : V → ℝ} (hZ : ∀ S, 0 ≤ Z S) {z z' : ℝ} (hzz : z ≤ z')
    (R : V) : G.tiltOp prob z Z R ≤ G.tiltOp prob z' Z R := by
  unfold tiltOp
  refine Finset.sum_le_sum fun p _ => ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hzz (hprob R p)) (G.heightProd_nonneg hZ p)

/-! ### The Kleene iteration from `0` -/

section Kleene

variable {prob : ∀ R, G.Production R → ℝ} {z : ℝ}
  (hprob : ∀ R p, 0 ≤ prob R p) (hz : 0 ≤ z)

include hprob hz

/-- Every iterate `T_z^[k] 0` is nonnegative. Here the row `prob` is nonnegative and `z ≥ 0`. -/
lemma zero_le_tiltIter (k : ℕ) (R : V) :
    0 ≤ ((G.tiltOp prob z)^[k] (0 : V → ℝ)) R := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact G.tiltOp_nonneg hprob hz (fun S => ih S) R

/-- One step of the trajectory is nondecreasing. Here the row `prob` is nonnegative and `z ≥ 0`. -/
lemma tiltIter_le_succ (k : ℕ) (R : V) :
    ((G.tiltOp prob z)^[k] (0 : V → ℝ)) R
      ≤ ((G.tiltOp prob z)^[k+1] (0 : V → ℝ)) R := by
  induction k generalizing R with
  | zero =>
      simp only [Function.iterate_zero, id]
      exact G.tiltOp_nonneg hprob hz (fun _ => le_refl 0) R
  | succ k ih =>
      conv_lhs => rw [Function.iterate_succ_apply' (n := k)]
      conv_rhs => rw [Function.iterate_succ_apply' (n := k+1)]
      exact G.tiltOp_mono hprob hz (fun S => G.zero_le_tiltIter hprob hz k S)
        (fun S => ih S) R

/-- **The Kleene iteration from `0` is monotone increasing** (the algebraic half of the
monotone-convergence engine). Here the row `prob` is nonnegative and `z ≥ 0`. -/
lemma tiltIter_monotone (R : V) :
    Monotone (fun k => ((G.tiltOp prob z)^[k] (0 : V → ℝ)) R) :=
  monotone_nat_of_le_succ (fun k => G.tiltIter_le_succ hprob hz k R)

/-- The trajectory stays below any nonnegative post-fixed point of `T_z`. Here the row `prob` is
nonnegative and `z ≥ 0`. -/
lemma tiltIter_le_postfixed {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hTb : ∀ R, G.tiltOp prob z b R ≤ b R) (k : ℕ) (R : V) :
    ((G.tiltOp prob z)^[k] (0 : V → ℝ)) R ≤ b R := by
  induction k generalizing R with
  | zero => simpa using hb R
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (G.tiltOp_mono hprob hz
        (fun S => G.zero_le_tiltIter hprob hz k S) (fun S => ih S) R) (hTb R)

/-- **Leastness.** `tiltStar` is below every nonnegative fixed point of `T_z` (so, when it is itself
a fixed point, it is the LEAST one). Here the row `prob` is nonnegative and `z ≥ 0`. -/
lemma tiltStar_least {Y : V → ℝ} (hY : ∀ S, 0 ≤ Y S)
    (hYfix : ∀ R, G.tiltOp prob z Y R = Y R) (R : V) :
    G.tiltStar prob z R ≤ Y R := by
  have hiter : ∀ k, ∀ S, ((G.tiltOp prob z)^[k] (0 : V → ℝ)) S ≤ Y S := by
    intro k
    induction k with
    | zero => simpa using hY
    | succ k ih =>
        intro S
        rw [Function.iterate_succ_apply']
        exact le_trans (G.tiltOp_mono hprob hz
          (fun T => G.zero_le_tiltIter hprob hz k T) (fun T => ih T) S)
          (le_of_eq (hYfix S))
  exact ciSup_le fun k => hiter k R

end Kleene

/-! ### Convergence to the least fixed point under a dominating post-fixed point -/

section Bounded

variable {prob : ∀ R, G.Production R → ℝ} {z : ℝ}
  (hprob : ∀ R p, 0 ≤ prob R p) (hz : 0 ≤ z)
  {b : V → ℝ} (hb : ∀ S, 0 ≤ b S) (hTb : ∀ R, G.tiltOp prob z b R ≤ b R)

include hprob hz hb hTb

/-- The trajectory at each rule is bounded above by `b`. Here the row `prob` is nonnegative, `z ≥ 0`
and `b ≥ 0` satisfies `T_z(b) ≤ b`. -/
lemma bddAbove_tiltIter (R : V) :
    BddAbove (Set.range (fun k => ((G.tiltOp prob z)^[k] (0 : V → ℝ)) R)) :=
  ⟨b R, by rintro _ ⟨k, rfl⟩; exact G.tiltIter_le_postfixed hprob hz hb hTb k R⟩

/-- **Convergence** (algebraic form): when a finite post-fixed point dominates, the Kleene iteration
converges coordinatewise to `tiltStar`. Here the row `prob` is nonnegative, `z ≥ 0` and `b ≥ 0`
satisfies `T_z(b) ≤ b`. -/
lemma tendsto_tiltIter (R : V) :
    Tendsto (fun k => ((G.tiltOp prob z)^[k] (0 : V → ℝ)) R) atTop
      (𝓝 (G.tiltStar prob z R)) := by
  have := tendsto_atTop_ciSup (G.tiltIter_monotone hprob hz R)
    (G.bddAbove_tiltIter hprob hz hb hTb R)
  simpa [tiltStar] using this

/-- Upper bound `tiltStar ≤ b`, for a nonnegative row, `z ≥ 0` and a nonnegative `b` with `tiltOp
prob z b ≤ b`. -/
lemma tiltStar_le (R : V) : G.tiltStar prob z R ≤ b R :=
  ciSup_le fun k => G.tiltIter_le_postfixed hprob hz hb hTb k R

/-- `tiltStar` is nonnegative. Here the row `prob` is nonnegative, `z ≥ 0` and `b ≥ 0` satisfies
`T_z(b) ≤ b`. -/
lemma tiltStar_nonneg (R : V) : 0 ≤ G.tiltStar prob z R :=
  le_trans (G.zero_le_tiltIter hprob hz 0 R)
    (le_ciSup (G.bddAbove_tiltIter hprob hz hb hTb R) 0)

/-- **`tiltStar` is a fixed point of `T_z`** (the continuity step: `T_z` is polynomial, hence
continuous along the convergent trajectory). Combined with `tiltStar_least`, `tiltStar` is the least
fixed point. Here the row `prob` is nonnegative, `z ≥ 0` and `b ≥ 0` satisfies `T_z(b) ≤ b`. -/
lemma tiltOp_tiltStar (R : V) :
    G.tiltOp prob z (G.tiltStar prob z) R = G.tiltStar prob z R := by
  have hconv : ∀ S, Tendsto (fun k => ((G.tiltOp prob z)^[k] (0 : V → ℝ)) S)
      atTop (𝓝 (G.tiltStar prob z S)) :=
    fun S => G.tendsto_tiltIter hprob hz hb hTb S
  -- `T_z(iterate k) R → T_z(tiltStar) R`
  have hLHS : Tendsto (fun k => G.tiltOp prob z ((G.tiltOp prob z)^[k] (0 : V → ℝ)) R)
      atTop (𝓝 (G.tiltOp prob z (G.tiltStar prob z) R)) := by
    -- finite sum of finite products of powers, all continuous
    have hterm : ∀ p : G.Production R, Tendsto
        (fun k => prob R p * z
          * ∏ S, (((G.tiltOp prob z)^[k] (0 : V → ℝ)) S) ^ (G.mult R p S))
        atTop (𝓝 (prob R p * z * ∏ S, (G.tiltStar prob z S) ^ (G.mult R p S))) :=
      fun p => (tendsto_finsetProd Finset.univ
        (fun S _ => (hconv S).pow (G.mult R p S))).const_mul (prob R p * z)
    have hsum : Tendsto
        (fun k => ∑ p : G.Production R, prob R p * z
          * ∏ S, (((G.tiltOp prob z)^[k] (0 : V → ℝ)) S) ^ (G.mult R p S))
        atTop (𝓝 (∑ p : G.Production R, prob R p * z
          * ∏ S, (G.tiltStar prob z S) ^ (G.mult R p S))) :=
      tendsto_finsetSum _ (fun p _ => hterm p)
    have hrw : ∀ Y : V → ℝ, G.tiltOp prob z Y R
        = ∑ p : G.Production R, prob R p * z * ∏ S, (Y S) ^ (G.mult R p S) := fun Y => rfl
    simp only [hrw]
    exact hsum
  have hshift : Tendsto
      (fun k => G.tiltOp prob z ((G.tiltOp prob z)^[k] (0 : V → ℝ)) R)
      atTop (𝓝 (G.tiltStar prob z R)) := by
    have heq : (fun k => G.tiltOp prob z ((G.tiltOp prob z)^[k] (0 : V → ℝ)) R)
        = fun k => ((G.tiltOp prob z)^[k+1] (0 : V → ℝ)) R := by
      funext k; rw [Function.iterate_succ_apply']
    rw [heq]
    exact (hconv R).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hLHS hshift

end Bounded

/-! ### Properness and positivity of the tilted assignment -/

/-- `P_z(p|R) ≥ 0` at a nonnegative vector `Z`. Here the row `prob` is nonnegative and `z ≥ 0`. -/
lemma tiltProb_nonneg {prob : ∀ R, G.Production R → ℝ} {z : ℝ} (hprob : ∀ R p, 0 ≤ prob R p)
    (hz : 0 ≤ z) {Z : V → ℝ} (hZ : ∀ S, 0 ≤ Z S) {R : V} (p : G.Production R) :
    0 ≤ G.tiltProb prob z Z R p := by
  rw [tiltProb]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (hprob R p) hz) (G.heightProd_nonneg hZ p)) (hZ R)

/-- **Strict positivity of `P_z`** at a strictly positive vector `Z`: `P_z(p|R) > 0`. Here the row
`prob` is strictly positive and `z > 0`. -/
lemma tiltProb_pos {prob : ∀ R, G.Production R → ℝ} {z : ℝ} (hprob : ∀ R p, 0 < prob R p)
    (hz : 0 < z) {Z : V → ℝ} (hZ : ∀ S, 0 < Z S) {R : V} (p : G.Production R) :
    0 < G.tiltProb prob z Z R p := by
  rw [tiltProb]
  exact div_pos (mul_pos (mul_pos (hprob R p) hz) (G.heightProd_pos hZ p)) (hZ R)

/-- **Properness**: at a vector `Z` fixed by `T_z` at the rule `R` and nonzero there,
`Σ_p P_z(p|R) = 1` — this is the defining fixed-point equation divided by `Z(R)`. -/
lemma sum_tiltProb {prob : ∀ R, G.Production R → ℝ} {z : ℝ} {Z : V → ℝ} {R : V}
    (hZR : Z R ≠ 0) (hZfix : G.tiltOp prob z Z R = Z R) :
    ∑ p : G.Production R, G.tiltProb prob z Z R p = 1 := by
  have hop : ∑ p : G.Production R, prob R p * z * ∏ S, (Z S) ^ (G.mult R p S) = Z R := by
    have h : G.tiltOp prob z Z R
        = ∑ p : G.Production R, prob R p * z * ∏ S, (Z S) ^ (G.mult R p S) := by
      rfl
    rw [← h]; exact hZfix
  have hsplit : ∑ p : G.Production R, G.tiltProb prob z Z R p
      = (∑ p : G.Production R, prob R p * z * ∏ S, (Z S) ^ (G.mult R p S)) / Z R := by
    simp only [tiltProb, Finset.sum_div]
  rw [hsplit, hop, div_self hZR]

section KleeneLimit

variable [DecidableEq V]

/-! ### The Kleene limit without a bound, and folding the multiplier -/

open scoped ENNReal in
/-- The Kleene limit of the tilt system with nonnegative coefficients and `z ≥ 0` is nonnegative,
whether or not the iterates are bounded (an unbounded real supremum reads `0`). -/
theorem tiltStar_nonneg_of_nonneg {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {a : G.ProdFun}
    (ha : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ a R p) {z : ℝ} (hz : (0 : ℝ) ≤ z) (R : V) : (0 :
        ℝ) ≤
    G.tiltStar a z R :=
  Real.iSup_nonneg fun k => G.zero_le_tiltIter ha hz k R

open scoped ENNReal in
/-- The tilt operator at a multiplier `z` is the tilt operator at multiplier one with `z` folded
into the coefficients. -/
theorem tiltOp_mul_one {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    (a : G.ProdFun) (z : ℝ) : G.tiltOp (fun T p ↦ z * a T p) (1 : ℝ) = G.tiltOp a z := by
  funext Y R
  unfold tiltOp
  exact Finset.sum_congr rfl fun p _ => by ring

end KleeneLimit

end Skeleton

end PricedGrammars
