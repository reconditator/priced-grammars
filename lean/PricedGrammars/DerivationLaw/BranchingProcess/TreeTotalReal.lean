/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem
public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem

/-!
# The tree system read in real arithmetic

The tree total `Z_w` of a coefficient table `w` (`TreeSystem.treeTotal`) lives in `[0, ∞]` and
solves the tree system `Y = T_w(Y)` (`TreeSystem.treeStep`) as its least solution. The real solvers
work instead with the real tree operator `DerivationLaw.weightedTreeOp` and its solve from zero,
`DerivationLaw.weightedTreeStar`. This module connects the two readings for a finite
coefficient table: the extended operator sends a finite vector to its real-arithmetic value; a
nonnegative real supersolution bounds the tree total, which is then finite; and where the tree
total is finite at every rule, its real part is the real solve — the supremum of the real
iteration from zero, and the least nonnegative real solution and supersolution of the tree
system.

## Main results

* `TreeSystem.treeStep_toReal` — for a finite table and a finite vector, the tree operator's real
  part is the real tree operator at the real parts; `TreeSystem.treeStep_ofReal` is the same
  reading for a nonnegative real table and a nonnegative real vector.
* `TreeSystem.treeTotal_le_ofReal_of_postfixed` — **finiteness from a real supersolution**: for a
  finite table, every `b ≥ 0` with `T_w(b) ≤ b` in real arithmetic has `Z_w ≤ b`;
  `TreeSystem.treeTotal_ne_top_of_postfixed` — so `Z_w` is finite at every rule;
  `TreeSystem.treeTotal_ofReal_le_ofReal_of_postfixed` — the same for a nonnegative real table.
* `TreeSystem.forall_treeTotal_ne_top_iff` — for a finite table, `Z_w` is finite at every rule
  exactly when the real tree system has a nonnegative real supersolution.
* `TreeSystem.toReal_treeTotal` — **the real reading**: for a finite table with `Z_w` finite at
  every rule, the real part of `Z_w` is `DerivationLaw.weightedTreeStar` at the real table;
  `TreeSystem.toReal_treeTotal_ofReal` — the same for a nonnegative real table.
* `TreeSystem.toReal_treeTotal_eq_iSup_iterate` — under the same hypotheses, the real part of `Z_w`
  is the supremum of the real iteration `Y_0 = 0`, `Y_{n+1} = T_w(Y_n)`.
* `TreeSystem.isLeast_toReal_treeTotal` and `TreeSystem.isLeast_toReal_treeTotal_supersolution` —
  under the same hypotheses, the real part of `Z_w` is the least nonnegative real solution, and the
  least nonnegative real supersolution, of the tree system.
* `TreeSystem.treeStep_one` and `TreeSystem.treeTotal_le_one_of_sum_le_one` — **the
  unit vector**: at the all-ones vector the tree operator returns a rule's coefficient row sum, and
  a table whose row sums are at most one has `Z_w ≤ 1` at every rule (no finiteness assumed).

## Modeling decisions

* The real table of a finite coefficient table `w` is `fun T p => (w T p).toReal`; the real
  part of a vector is taken coordinatewise. For a nonnegative real table `c` the extended table
  is `fun T p => ENNReal.ofReal (c T p)`; both directions are provided because the real solvers
  are stated at real coefficients and the tree total at extended ones.
* Both operators read the same sum `Σ_p w(p) Π_S Y(S)^{c_p(S)}` at every rule, so the
  conventions agree on every skeleton.
* `DerivationLaw.weightedTreeStar` is a real supremum of the iterates from zero; a real
  supremum of an unbounded family carries a junk value. Every statement here that reads it
  assumes `Z_w` finite at every rule (or a real supersolution, which implies it), under which
  the family is bounded and the supremum is the genuine one.

## Scope

* Finiteness of the coefficient table is assumed in every real reading: an infinite
  coefficient has no real counterpart.
* The real reading of the tree total (`TreeSystem.toReal_treeTotal` and its companions) is stated
  only when `Z_w` is finite at EVERY rule. Finiteness on a set of rules closed under
  references, with the tree total infinite elsewhere, is not treated here.
* Convergence of the real iteration (as a limit, rather than a supremum) is not stated here.
* Uniqueness of the real solution is not claimed: the real part of `Z_w` is the least
  nonnegative real solution, and the tree system may have others.
* The unit-vector bound is one-sided: nothing is stated at a row sum above one.

## Tags

tree system, least fixed point, real reading, supersolution, coefficient table
-/

@[expose] public section

open scoped BigOperators ENNReal

open Filter Topology

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace TreeSystem

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The operator in real arithmetic -/

/-- **The real reading of the tree operator**: for a finite coefficient table and a finite
vector, the real part of `T_w(Y)` is the real tree operator at the real parts. -/
theorem treeStep_toReal (w : ∀ T : V, G.Production T → ℝ≥0∞) (hw : ∀ T p, w T p ≠ ⊤)
    {Y : V → ℝ≥0∞} (hY : ∀ S, Y S ≠ ⊤) (R : V) :
    (treeStep w Y R).toReal
      = weightedTreeOp G (fun T p => (w T p).toReal) (fun S => (Y S).toReal) R := by
  rw [treeStep_apply w Y, weightedTreeOp_apply _ _ _,
    ENNReal.toReal_sum fun p _ => ENNReal.mul_ne_top (hw R p)
      (ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (hY S))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_pow]

/-- **The tree operator at nonnegative real data**: for a nonnegative real table `c` and a
nonnegative real vector `b`, the tree operator of the extended table at the extended vector is
the extended value of the real tree operator. -/
theorem treeStep_ofReal (c : ∀ T : V, G.Production T → ℝ) (hc : ∀ T p, 0 ≤ c T p) {b : V → ℝ}
    (hb : ∀ S, 0 ≤ b S) (R : V) :
    treeStep (fun T p => ENNReal.ofReal (c T p)) (fun S => ENNReal.ofReal (b S)) R
      = ENNReal.ofReal (weightedTreeOp G c b R) := by
  rw [treeStep_apply _ _, weightedTreeOp_apply _ _ _,
    ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg (hc R p) (Finset.prod_nonneg fun S _ => pow_nonneg (hb S) _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul (hc R p),
    ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (hb S) _]
  exact congrArg _ (Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (hb S) _).symm)

/-! ### Finiteness from a real supersolution -/

/-- **Finiteness from a real supersolution, at a nonnegative real table**: every nonnegative
real `b` with `T_c(b) ≤ b` in real arithmetic bounds the tree total of the extended table. -/
theorem treeTotal_ofReal_le_ofReal_of_postfixed (c : ∀ T : V, G.Production T → ℝ)
    (hc : ∀ T p, 0 ≤ c T p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hTb : ∀ R, weightedTreeOp G c b R ≤ b R) (R : V) :
    treeTotal (fun T p => ENNReal.ofReal (c T p)) R ≤ ENNReal.ofReal (b R) :=
  treeTotal_le_of_treeStep_le _ (fun S => by
    rw [treeStep_ofReal c hc hb S]
    exact ENNReal.ofReal_le_ofReal (hTb S)) R

/-- **Finiteness from a real supersolution**: for a finite coefficient table, every
nonnegative real `b` with `T_w(b) ≤ b` in real arithmetic has `Z_w ≤ b` at every rule. -/
theorem treeTotal_le_ofReal_of_postfixed (w : ∀ T : V, G.Production T → ℝ≥0∞) (hw : ∀ T p, w T p ≠
    ⊤)
    {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hTb : ∀ R, weightedTreeOp G (fun T p => (w T p).toReal) b R ≤ b R) (R : V) :
    treeTotal w R ≤ ENNReal.ofReal (b R) := by
  have e : (fun T p => ENNReal.ofReal (w T p).toReal) = w := by
    funext T p
    exact ENNReal.ofReal_toReal (hw T p)
  have h := treeTotal_ofReal_le_ofReal_of_postfixed _ (fun T p => ENNReal.toReal_nonneg) hb hTb R
  rwa [e] at h

/-- For a finite coefficient table, a nonnegative real supersolution of the tree system makes
the tree total finite at every rule. -/
theorem treeTotal_ne_top_of_postfixed (w : ∀ T : V, G.Production T → ℝ≥0∞) (hw : ∀ T p, w T p ≠ ⊤)
    {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hTb : ∀ R, weightedTreeOp G (fun T p => (w T p).toReal) b R ≤ b R) (R : V) :
    treeTotal w R ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (treeTotal_le_ofReal_of_postfixed w hw hb hTb R)

/-! ### The real reading of the tree total -/

/-- For a finite table with the tree total finite at every rule, the real part of the tree
total solves the real tree system. -/
theorem weightedTreeOp_toReal_treeTotal (w : ∀ T : V, G.Production T → ℝ≥0∞) (hw : ∀ T p, w T p ≠ ⊤)
    (hfin : ∀ S, treeTotal w S ≠ ⊤) (R : V) :
    weightedTreeOp G (fun T p => (w T p).toReal) (fun S => (treeTotal w S).toReal) R
      = (treeTotal w R).toReal := by
  rw [← treeStep_toReal w hw hfin R, treeStep_treeTotal]

/-- **The real reading**: for a finite coefficient table whose tree total is finite at every
rule, the real part of the tree total is the real solve of the tree system at the real
table. -/
theorem toReal_treeTotal (w : ∀ T : V, G.Production T → ℝ≥0∞) (hw : ∀ T p, w T p ≠ ⊤)
    (hfin : ∀ S, treeTotal w S ≠ ⊤) (R : V) :
    (treeTotal w R).toReal = weightedTreeStar G (fun T p => (w T p).toReal) R := by
  have hc : ∀ T (p : G.Production T), 0 ≤ (w T p).toReal := fun _ _ => ENNReal.toReal_nonneg
  have hb : ∀ S, 0 ≤ (treeTotal w S).toReal := fun _ => ENNReal.toReal_nonneg
  have hpost := fun S => (weightedTreeOp_toReal_treeTotal w hw hfin S).le
  refine le_antisymm ?_ (weightedTreeStar_le_of_postfixed G _ hc hb hpost R)
  have h0 := weightedTreeStar_nonneg_of_postfixed G _ hc hb hpost
  have hfix := weightedTreeOp_weightedTreeStar G _ hc hb hpost
  exact ENNReal.toReal_le_of_le_ofReal (h0 R)
    (treeTotal_le_ofReal_of_postfixed w hw h0 (fun S => (hfix S).le) R)

/-- **The real reading, at a nonnegative real table**: where the tree total of the extended
table is finite at every rule, its real part is the real solve at `c`. -/
theorem toReal_treeTotal_ofReal (c : ∀ T : V, G.Production T → ℝ) (hc : ∀ T p, 0 ≤ c T p)
    (hfin : ∀ S, treeTotal (fun T p => ENNReal.ofReal (c T p)) S ≠ ⊤) (R : V) :
    (treeTotal (fun T p => ENNReal.ofReal (c T p)) R).toReal = weightedTreeStar G c R := by
  have e : (fun T (p : G.Production T) => (ENNReal.ofReal (c T p)).toReal) = c := by
    funext T p
    exact ENNReal.toReal_ofReal (hc T p)
  rw [toReal_treeTotal _ (fun _ _ => ENNReal.ofReal_ne_top) hfin R, e]

/-- **The real iteration's supremum**: for a finite table whose tree total is finite at every
rule, the real part of the tree total is the supremum of the real iteration from zero. -/
theorem toReal_treeTotal_eq_iSup_iterate (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (hw : ∀ T p, w T p ≠ ⊤) (hfin : ∀ S, treeTotal w S ≠ ⊤) (R : V) :
    (treeTotal w R).toReal
      = ⨆ n : ℕ, (weightedTreeOp G (fun T p => (w T p).toReal))^[n] 0 R :=
  toReal_treeTotal w hw hfin R

/-- **Least nonnegative real solution**: for a finite table whose tree total is finite at every
rule, the real part of the tree total solves the real tree system and lies below every
nonnegative real solution. -/
theorem isLeast_toReal_treeTotal (w : ∀ T : V, G.Production T → ℝ≥0∞) (hw : ∀ T p, w T p ≠ ⊤)
    (hfin : ∀ S, treeTotal w S ≠ ⊤) :
    IsLeast {Y : V → ℝ | (∀ S, 0 ≤ Y S) ∧
        ∀ R, weightedTreeOp G (fun T p => (w T p).toReal) Y R = Y R}
      (fun R => (treeTotal w R).toReal) :=
  ⟨⟨fun _ => ENNReal.toReal_nonneg, weightedTreeOp_toReal_treeTotal w hw hfin⟩,
    fun _ hY R => ENNReal.toReal_le_of_le_ofReal (hY.1 R)
      (treeTotal_le_ofReal_of_postfixed w hw hY.1 (fun S => (hY.2 S).le) R)⟩

/-- **Least nonnegative real supersolution**: for a finite table whose tree total is finite at
every rule, the real part of the tree total is a supersolution of the real tree system and lies
below every nonnegative real supersolution. -/
theorem isLeast_toReal_treeTotal_supersolution (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (hw : ∀ T p, w T p ≠ ⊤) (hfin : ∀ S, treeTotal w S ≠ ⊤) :
    IsLeast {Y : V → ℝ | (∀ S, 0 ≤ Y S) ∧
        ∀ R, weightedTreeOp G (fun T p => (w T p).toReal) Y R ≤ Y R}
      (fun R => (treeTotal w R).toReal) :=
  ⟨⟨fun _ => ENNReal.toReal_nonneg, fun S => (weightedTreeOp_toReal_treeTotal w hw hfin S).le⟩,
    fun _ hY R => ENNReal.toReal_le_of_le_ofReal (hY.1 R)
      (treeTotal_le_ofReal_of_postfixed w hw hY.1 hY.2 R)⟩

/-- **Finiteness is solvability in real arithmetic**: for a finite coefficient table, the tree
total is finite at every rule exactly when the real tree system has a nonnegative real
supersolution. -/
theorem forall_treeTotal_ne_top_iff (w : ∀ T : V, G.Production T → ℝ≥0∞) (hw : ∀ T p, w T p ≠ ⊤) :
    (∀ S, treeTotal w S ≠ ⊤) ↔ ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧
      ∀ R, weightedTreeOp G (fun T p => (w T p).toReal) b R ≤ b R :=
  ⟨fun hfin => ⟨_, (isLeast_toReal_treeTotal_supersolution w hw hfin).1⟩,
    fun ⟨_, hb, hTb⟩ S => treeTotal_ne_top_of_postfixed w hw hb hTb S⟩

/-! ### The unit vector -/

/-- At the all-ones vector the tree operator returns a rule's coefficient row sum, at every rule. -/
theorem treeStep_one (w : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    : treeStep w 1 R = ∑ p : G.Production R, w R p := by
  rw [treeStep_apply w 1]
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]

/-- **The unit-vector bound**: a coefficient table whose row sums are at most one at every rule has
tree total at most one at every rule. No finiteness is assumed. -/
theorem treeTotal_le_one_of_sum_le_one (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (hw : ∀ R, ∑ p : G.Production R, w R p ≤ 1) (R : V) : treeTotal w R ≤ 1 :=
  treeTotal_le_of_treeStep_le w (Y := 1) (fun S => by
    rw [treeStep_one w, Pi.one_apply]
    exact hw S) R

end TreeSystem

end PricedGrammars
