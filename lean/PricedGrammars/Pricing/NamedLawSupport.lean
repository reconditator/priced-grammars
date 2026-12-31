/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.Pricing.NamedLawDoor
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.MaskShares
import PricedGrammars.Pricing.PreconditionPricing

/-!
# Tree totals on a mask; the named law of a weight table with zeros

A coefficient table `w` with values in `[0, ∞]` has a tree total `Z_w(R) = Σ_τ Π_{u ∈ τ} w(p_u)`
over the derivations from `R` (`TreeSystem.treeTotal`). This module reads tree totals across two
changes of skeleton, and uses them to place the named law of a weight table that vanishes on
some productions.

* **On a mask.** Keeping only the productions of a kept set `A` gives the masked skeleton
  `G.maskSub A`. The tree total of the masked
  skeleton at the restricted table is the tree total of `G` at the table set to zero off `A`;
  in particular a table that already vanishes off `A` has the same tree total on both.
* **On the preconditioned skeleton.** At every rule the start reaches, the preconditioned
  skeleton has the tree total of `G`.
* **The kept probability.** The probability under rows `Q` that a derivation applies only kept
  productions (`Skeleton.keptProb`) is the tree total of the rows set to zero off the kept set,
  hence at a kept set the tree total of the rows on the masked skeleton, and the least solution of
  its fixed-point system (the tree system at the rows zeroed off the kept set).
* **The named law with zeros.** For nonnegative weights `ω` with a positive tree total at every
  rule and a finite size-weighted total `Σ_τ |τ| Π ω` from every rule, the named
  rows `namedRows ω` (the named law, `Π ω / Z_ω(R)` on each derivation) form a proper and
  subcritical law, positive exactly where `ω` is. Its support `G_ω = G.maskSub (G.supportOf ω _)`
  keeps a production at every rule and is productive; the named law read on `G_ω` is the named
  law of `ω` computed on `G_ω`; and at every positive charge on `G_ω` exactly one share vector of
  `G_ω` prices to it. The same holds on `G_ω` preconditioned at any start.

## Main results

* `TreeSystem.treeTotal_maskSub` — tree totals on the masked skeleton of a kept set are tree
  totals of `G` at the table zeroed off the kept set;
  `TreeSystem.treeTotal_maskSub_of_eq_zero` — the same total when the table vanishes off it.
* `TreeSystem.isMaskProductive_of_treeTotal_ne_zero` — a rule of nonzero tree total is productive
  through the productions on which the table does not vanish;
  `TreeSystem.isKeptSet_supportMask_of_treeTotal` — so a table of nonzero tree total at every
  rule has a kept set for its support.
* `TreeSystem.treeTotal_precondition` — tree totals on the preconditioned skeleton are those of `G`.
* `Skeleton.keptProb_eq_treeTotal` — the kept probability as a tree total of `G`.
* `Skeleton.isLeast_keptProb` — the kept probability is the least fixed point in `V → [0, ∞]` of
  the tree operator at the rows zeroed off the kept set (every row assignment, every skeleton).
* `NamedLaw.door_nonneg` — on a skeleton, for weights `ω ≥ 0` with
  `Z_ω(R) ≠ 0` and a finite size-weighted total at every rule: the named law is proper,
  subcritical and positive exactly on `{ω > 0}`; `G_ω` is productive; the named
  law on `G_ω` is the restriction of the named law; that restriction is proper, strictly
  positive and subcritical on `G_ω`; and at every positive charge on `G_ω` exactly one share
  vector of `G_ω` prices to it.
* `NamedLaw.door_nonneg_precondition` — the same law and the same uniqueness on `G_ω`
  preconditioned at a start `s`, at every positive charge there.

## Modeling decisions

* The weights `ω` are a real production function; they enter tree totals through
  `ENNReal.ofReal`, and the named law is the `namedRows ω`, whose normaliser is the
  size transform at `x = 1`, equal to the tree total `Z_ω` at nonnegative weights. The
  normaliser and the size-weighted total are written out as these sums, not through named
  wrappers.
* The support is the `supportMask ω` (the productions with `ω(p) > 0`) and the
  restriction to it the `supportRestrict`. Nothing is renormalised or floored on the
  support: the law on `G_ω` is the ambient named law read there, and it coincides with the named
  law computed on `G_ω` because the normalisers agree (`TreeSystem.treeTotal_maskSub_of_eq_zero`).
* The named law is only named: the object the pricing installs is the share vector the chart
  of `G_ω` reads off it at a charge, supplied by the chart bijection
  (`existsUnique_chart_eq_of_isSubcriticalLaw`).
* The masked-skeleton results take a kept set (a family keeping a production at every
  rule): a rule whose productions were all removed would become a rule with no
  production. Under the hypotheses of `NamedLaw.door_nonneg` the support is a kept set
  (`TreeSystem.isKeptSet_supportMask_of_treeTotal`), and the statements name it through that
  proof.
* Subcriticality on `G_ω` is read from the mean matrix: extending the restricted law by zero
  returns the ambient law, so the two mean matrices coincide.

## Scope

* `NamedLaw.door_nonneg` does not assume `G` productive; productivity of `G_ω` follows
  from the positive tree totals.
* The positivity of `Z_ω` and the finiteness of the size-weighted total are assumed at every
  rule, not only at a start; a reading from the start alone is not stated here.
* The share-vector clause is uniqueness and existence on `G_ω` (and on its preconditioning) at
  charges positive on that skeleton; nothing is claimed about share vectors of `G` itself.
* Strict positivity of the weights is not assumed. The statement for strictly positive weights
  read on `G` itself, without passing to the support skeleton, is not made here.

## Tags

tree total, mask, preconditioning, kept probability, named law, weight table, support
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw PricedGrammars.ScoreTransform

namespace PricedGrammars

namespace TreeSystem

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Tree totals on a mask -/

open Classical in
/-- The tree operator of the masked skeleton of a kept set at the restricted table is the tree
operator of `G` at the table zeroed off the kept set. -/
theorem treeStep_maskSub (A : G.KeptSet) (w : ∀ T : V, G.Production T → ℝ≥0∞) :
    treeStep (G := G.maskSub A) (fun T p => w T p.1)
      = treeStep (fun T p => if p ∈ A T then w T p else 0) := by
  funext Y R
  rw [treeStep_apply _ _, treeStep_apply _ _]
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact Finset.sum_attach (A R) fun p => w R p * ∏ S, Y S ^ G.mult R p S

open Classical in
/-- **Tree totals on a mask**: for a kept set, the tree total of the masked skeleton at the
restricted table is the tree total of `G` at the table zeroed off the kept set. -/
theorem treeTotal_maskSub (A : G.KeptSet) (w : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) :
    treeTotal (G := G.maskSub A) (fun T p => w T p.1) R
      = treeTotal (fun T p => if p ∈ A T then w T p else 0) R := by
  rw [treeTotal_eq_iSup_iterate, treeTotal_eq_iSup_iterate, treeStep_maskSub A w]

/-- **A table vanishing off a kept set has the same tree total on the masked skeleton**. -/
theorem treeTotal_maskSub_of_eq_zero (A : G.KeptSet) {w : ∀ T : V, G.Production T → ℝ≥0∞}
    (hw : ∀ T (p : G.Production T), p ∉ A T → w T p = 0) (R : V) :
    treeTotal (G := G.maskSub A) (fun T p => w T p.1) R = treeTotal w R := by
  classical
  rw [treeTotal_maskSub A w]
  congr 1
  funext T p
  split_ifs with hp
  · rfl
  · exact (hw T p hp).symm

/-- **A rule of positive tree total derives through the productions the table does not kill**:
if `w` vanishes off `A` and `Z_w(R) ≠ 0`, then `R` is productive using the productions of `A`
only. -/
theorem isMaskProductive_of_treeTotal_ne_zero (A : ∀ R, Finset (G.Production R))
    {w : ∀ T : V, G.Production T → ℝ≥0∞} (hw : ∀ T (p : G.Production T), p ∉ A T → w T p = 0) {R :
        V}
    (hR : treeTotal w R ≠ 0) : G.IsMaskProductive A R := by
  have key : ∀ (n : ℕ) (R : V), treeTotalAt w n R ≠ 0 → G.IsMaskProductive A R := by
    intro n
    induction n with
    | zero =>
        intro R hR
        exact absurd (treeTotalAt_zero w) hR
    | succ n ih =>
        intro R hR
        rw [treeTotalAt_succ w, treeStep_apply w _] at hR
        obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
        have hwp : w R p ≠ 0 := left_ne_zero_of_mul hp
        have hprod := right_ne_zero_of_mul hp
        rw [Finset.prod_ne_zero_iff] at hprod
        refine .step p (by_contra fun hA => hwp (hw R p hA)) fun S hS => ih S ?_
        intro h0
        exact hprod S (Finset.mem_univ S) (by rw [h0]; exact zero_pow hS)
  rw [treeTotal_eq_iSup_treeTotalAt] at hR
  obtain ⟨n, hn⟩ : ∃ n, treeTotalAt w n R ≠ 0 := by
    by_contra hcon
    exact hR (ENNReal.iSup_eq_zero.2 fun n => not_not.1 fun h => hcon ⟨n, h⟩)
  exact key n R hn

/-- **The support of a table of nonzero tree total at every rule is a kept set**: every rule
keeps a production of positive value. -/
theorem isKeptSet_supportMask_of_treeTotal {ω : G.ProdFun}
    (hlive : ∀ R, treeTotal (fun T p => ENNReal.ofReal (ω T p)) R ≠ 0) :
    G.IsKeptSet (G.supportMask ω) := fun R =>
  G.nonempty_unmasked_of_isMaskProductive _
    (isMaskProductive_of_treeTotal_ne_zero (G.supportMask ω) (fun T p hp => by
      rw [ENNReal.ofReal_eq_zero]
      exact not_lt.1 fun h => hp ((G.mem_supportMask ω p).2 h)) (hlive R))

/-! ### Tree totals on the preconditioned skeleton -/

/-- The tree operator of the preconditioned skeleton at the restricted table and the restricted
argument is the tree operator of `G`, at every rule the start reaches. -/
theorem treeStep_precondition (s : V) (w : ∀ T : V, G.Production T → ℝ≥0∞) (Y : V → ℝ≥0∞)
    (R : {R : V // R ∈ G.reachSet s}) :
    treeStep (G := G.precondition s) (fun T p => w T.1 p) (fun S => Y S.1) R
      = treeStep w Y R.1 := by
  rw [treeStep_apply _ _, treeStep_apply _ _]
  refine Finset.sum_congr rfl fun p _ => congrArg (w R.1 p * ·) ?_
  refine (Finset.prod_subtype (G.reachSet s) (fun _ => Iff.rfl)
    (fun S => Y S ^ G.mult R.1 p S)).symm.trans ?_
  refine Finset.prod_subset (Finset.subset_univ _) fun S _ hS => ?_
  have hm : G.mult R.1 p S = 0 := by
    by_contra hm
    exact hS ((G.mem_reachSet).2
      (G.reach_of_reach_of_mult_ne_zero ((G.mem_reachSet).1 R.2) p hm))
  rw [hm, pow_zero]

/-- **Tree totals on the preconditioned skeleton**: at every rule the start reaches, the tree
total of the preconditioned skeleton at the restricted table is the tree total of `G`. -/
theorem treeTotal_precondition (s : V) (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (R : {R : V // R ∈ G.reachSet s}) :
    treeTotal (G := G.precondition s) (fun T p => w T.1 p) R = treeTotal w R.1 := by
  have hit : ∀ n : ℕ, (treeStep (G := G.precondition s) (fun T p => w T.1 p))^[n] 0
      = fun R => (treeStep w)^[n] 0 R.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        funext R
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact treeStep_precondition s w _ R
  rw [treeTotal_eq_iSup_iterate, treeTotal_eq_iSup_iterate]
  exact iSup_congr fun n => congrFun (hit n) R

end TreeSystem

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The kept probability as a tree total -/

open Classical in
/-- The kept weight of a derivation is its accumulated factor at the rows zeroed off the kept
set. -/
theorem keptMass_eq_derivFactor (Q : G.ProdFun) (A : ∀ R, Finset (G.Production R)) :
    ∀ {R : V} (τ : G.Derivation R),
      G.keptMass Q A τ
        = derivFactor (fun T p => if p ∈ A T then ENNReal.ofReal (Q T p) else 0) τ
  | R, .node p ch => by
      rw [keptMass_node, derivFactor_node]
      exact congrArg _ (Finset.prod_congr rfl fun c _ => keptMass_eq_derivFactor Q A _)

open Classical in
/-- **The kept probability is a tree total**: the probability, under rows `Q`, that a derivation
from `R` applies only kept productions is the tree total at the rows zeroed off the kept set. -/
theorem keptProb_eq_treeTotal (Q : G.ProdFun) (A : ∀ R, Finset (G.Production R)) (R : V) :
    G.keptProb Q A R
      = TreeSystem.treeTotal (fun T p => if p ∈ A T then ENNReal.ofReal (Q T p) else 0) R :=
  tsum_congr fun τ => keptMass_eq_derivFactor Q A τ

end Skeleton

namespace NamedLaw

open Skeleton BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The named law of a weight table with zeros -/

/-- **The named law of a weight table with zeros, read on its support.** On a skeleton,
let `ω ≥ 0` have a nonzero tree total and a finite size-weighted total `Σ_τ |τ| Π ω` from
every rule. Then the named law `namedRows ω` is proper and subcritical and is positive exactly
where `ω` is; the support skeleton `G_ω` keeps a production at every rule and is productive; the
named law of `ω` computed on `G_ω` is the named law read there, which is a proper, strictly
positive, subcritical law of `G_ω`; and at every positive charge on `G_ω` exactly one share
vector of `G_ω` prices to it. -/
theorem door_nonneg [DecidableEq V] {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (hlive : ∀ R, TreeSystem.treeTotal (fun T p => ENNReal.ofReal (ω T p)) R ≠ 0)
    (hsize : ∀ R, ∑' τ : G.Derivation R,
      (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob ω) ≠ ⊤) :
    G.IsProperLaw (G.namedRows ω) ∧
    (∀ R (p : G.Production R), 0 < G.namedRows ω R p ↔ 0 < ω R p) ∧
    G.IsSubcriticalLaw (G.namedRows ω) ∧
    (G.maskSub (G.supportOf ω (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).Productive ∧
    (G.maskSub (G.supportOf ω (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).namedRows
        (G.supportRestrict ω ω (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))
      = G.supportRestrict ω (G.namedRows ω)
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive) ∧
    (G.maskSub (G.supportOf ω (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).IsProperLaw
      (G.supportRestrict ω (G.namedRows ω)
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive)) ∧
    (G.maskSub (G.supportOf ω
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).IsPositiveLaw
      (G.supportRestrict ω (G.namedRows ω)
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive)) ∧
    (G.maskSub (G.supportOf ω
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).IsSubcriticalLaw
      (G.supportRestrict ω (G.namedRows ω)
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive)) ∧
    ∀ γ : (G.maskSub (G.supportOf ω
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).ProdFun,
      (G.maskSub (G.supportOf ω
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).IsPositiveCharge γ →
      ∃! m, (G.maskSub (G.supportOf ω
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).IsShareVector m ∧
        (G.maskSub (G.supportOf ω
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).chart γ m
          = G.supportRestrict ω (G.namedRows ω)
            (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive) := by
  set w : ∀ T : V, G.Production T → ℝ≥0∞ := fun T p => ENNReal.ofReal (ω T p) with hwdef
  have hK : G.IsKeptSet (G.supportMask ω) := TreeSystem.isKeptSet_supportMask_of_treeTotal hlive
  set A := G.supportOf ω hK with hAdef
  have hZ : ∀ S, sizeTransform G ω 1 S = TreeSystem.treeTotal w S := fun S =>
    TreeSystem.sizeTransform_one_eq_treeTotal ω hω S
  have hne : ∀ S, sizeTransform G ω 1 S ≠ 0 := fun S => by rw [hZ]; exact hlive S
  have hfin : ∀ S, sizeTransform G ω 1 S ≠ ⊤ := fun S => by
    refine ne_top_of_le_ne_top (hsize S) ?_
    rw [hZ, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal ω hω S]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    have h1 : (1 : ℝ≥0∞) ≤ (nodeCount τ : ℝ≥0∞) := by
      exact_mod_cast Skeleton.one_le_nodeCount τ
    calc ENNReal.ofReal (τ.prob ω) = 1 * ENNReal.ofReal (τ.prob ω) := (one_mul _).symm
      _ ≤ _ := by gcongr
  -- the law on `G`
  have hP : G.IsProperLaw (G.namedRows ω) :=
    isProperLaw_sizeTiltRows hω zero_le_one hfin hne
  have hmass : ∀ T, ∑' τ : G.Derivation T,
      ENNReal.ofReal (τ.prob (G.namedRows ω)) = 1 :=
    tsum_ofReal_prob_sizeTiltRows zero_le_one hfin hne
  have hsub : G.IsSubcriticalLaw (G.namedRows ω) := by
    refine isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top hP hmass fun T => ?_
    have h := sizeTiltExpectedSize_eq_tsum (Q := ω) zero_le_one hfin hne T
    rw [← namedRows] at h
    rw [← h, sizeTiltExpectedSize]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.div_ne_top (hsize T) (hne T)
  have hzero : ∀ R (p : G.Production R), ¬ 0 < ω R p → ω R p = 0 := fun R p h =>
    le_antisymm (not_lt.1 h) (hω R p)
  have hiff : ∀ R (p : G.Production R), 0 < G.namedRows ω R p ↔ 0 < ω R p := by
    intro R p
    constructor
    · intro h
      by_contra h'
      rw [namedRows_apply, hzero R p h', zero_mul, zero_div] at h
      exact lt_irrefl _ h
    · intro h
      have hZr : ∀ S, 0 < (sizeTransform G ω 1 S).toReal := fun S =>
        ENNReal.toReal_pos (hne S) (hfin S)
      rw [namedRows_apply]
      exact div_pos (mul_pos h (Finset.prod_pos fun S _ => pow_pos (hZr S) _)) (hZr R)
  -- the support
  have hw0 : ∀ T (p : G.Production T), p ∉ A T → w T p = 0 := fun T p hp => by
    rw [hwdef, ENNReal.ofReal_eq_zero]
    exact not_lt.1 fun h => hp ((G.mem_supportMask ω p).2 h)
  have hmp : ∀ R, G.IsMaskProductive (G.supportMask ω) R := fun R =>
    TreeSystem.isMaskProductive_of_treeTotal_ne_zero _ hw0 (hlive R)
  have hprodH : (G.maskSub A).Productive := fun R =>
    G.isProductive_maskSub_of_isMaskProductive A (hmp R)
  -- the normaliser on the support
  have hZH : ∀ S, sizeTransform (G.maskSub A) (G.supportRestrict ω ω hK) 1 S
      = sizeTransform G ω 1 S := fun S => by
    rw [TreeSystem.sizeTransform_one_eq_treeTotal (G.supportRestrict ω ω hK)
      (fun T (p : (G.maskSub A).Production T) => hω T p.1) S, hZ S]
    exact TreeSystem.treeTotal_maskSub_of_eq_zero A hw0 S
  have hfinH : ∀ S, sizeTransform (G.maskSub A) (G.supportRestrict ω ω hK) 1 S ≠ ⊤ :=
    fun S => by rw [hZH]; exact hfin S
  have hneH : ∀ S, sizeTransform (G.maskSub A) (G.supportRestrict ω ω hK) 1 S ≠ 0 :=
    fun S => by rw [hZH]; exact hne S
  have hrows : (G.maskSub A).namedRows (G.supportRestrict ω ω hK)
      = G.supportRestrict ω (G.namedRows ω) hK := by
    funext R p
    rw [namedRows_apply]
    change _ = G.namedRows ω R p.1
    rw [namedRows_apply]
    simp only [hZH]
    rfl
  -- the law on the support
  have hPH : (G.maskSub A).IsProperLaw (G.supportRestrict ω (G.namedRows ω) hK) := by
    rw [← hrows]
    exact isProperLaw_sizeTiltRows (fun T (p : (G.maskSub A).Production T) => hω T p.1)
      zero_le_one hfinH hneH
  have hposH : (G.maskSub A).IsPositiveLaw (G.supportRestrict ω (G.namedRows ω) hK) := by
    rw [← hrows]
    exact isPositiveLaw_sizeTiltRows
      (fun T (p : (G.maskSub A).Production T) => (G.mem_supportMask ω p.1).1 p.2) one_pos hfinH hneH
  have hext : G.maskExtend A (G.supportRestrict ω (G.namedRows ω) hK) = G.namedRows ω := by
    classical
    funext R p
    by_cases h : p ∈ A R
    · rw [G.maskExtend_of_mem _ _ h]; rfl
    · rw [maskExtend, dif_neg h, namedRows_apply,
        hzero R p fun h' => h ((G.mem_supportMask ω p).2 h'), zero_mul, zero_div]
  have hsubH : (G.maskSub A).IsSubcriticalLaw (G.supportRestrict ω (G.namedRows ω) hK) := by
    change spectralRadius ℂ (((G.maskSub A).meanMatrix
      (G.supportRestrict ω (G.namedRows ω) hK)).map Complex.ofReal) < 1
    rw [← G.meanMatrix_maskExtend, hext]
    exact hsub
  exact ⟨hP, hiff, hsub, hprodH, hrows, hPH, hposH, hsubH, fun γ hγ =>
    existsUnique_chart_eq_of_isSubcriticalLaw hprodH hPH hposH hsubH hγ⟩

/-- **The named law of a weight table with zeros, on the preconditioned support.** For weights
`ω ≥ 0` with a nonzero tree total and a finite size-weighted total at every rule, and for any start
`s`, the support skeleton `G_ω` preconditioned at `s` is productive, the named law read on its rules
is proper, strictly positive and subcritical there, and at every positive charge on it exactly one
share vector prices to that law. -/
theorem door_nonneg_precondition [DecidableEq V] {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (hlive : ∀ R, TreeSystem.treeTotal (fun T p => ENNReal.ofReal (ω T p)) R ≠ 0)
    (hsize : ∀ R, ∑' τ : G.Derivation R,
      (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob ω) ≠ ⊤) (s : V) :
    ((G.maskSub (G.supportOf ω
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).precondition s).Productive ∧
    ((G.maskSub (G.supportOf ω
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).precondition s).IsProperLaw
      ((G.maskSub (G.supportOf ω
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).restrictProdFun s
        (G.supportRestrict ω (G.namedRows ω)
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))) ∧
    ((G.maskSub (G.supportOf ω
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).precondition s).IsPositiveLaw
      ((G.maskSub (G.supportOf ω
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).restrictProdFun s
        (G.supportRestrict ω (G.namedRows ω)
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))) ∧
    ((G.maskSub (G.supportOf ω
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).precondition s).IsSubcriticalLaw
      ((G.maskSub (G.supportOf ω
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).restrictProdFun s
        (G.supportRestrict ω (G.namedRows ω)
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))) ∧
    ∀ γ : ((G.maskSub (G.supportOf ω
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).precondition s).ProdFun,
      ((G.maskSub (G.supportOf ω
        (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).precondition s).IsPositiveCharge
        γ →
      ∃! m, ((G.maskSub (G.supportOf ω
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).precondition s).IsShareVector
          m ∧
        ((G.maskSub (G.supportOf ω
          (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).precondition s).chart γ m
          = (G.maskSub (G.supportOf ω
              (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive))).restrictProdFun s
              (G.supportRestrict ω (G.namedRows ω)
                (TreeSystem.isKeptSet_supportMask_of_treeTotal hlive)) := by
  obtain ⟨-, -, -, hprodH, -, hPH, hposH, hsubH, -⟩ := door_nonneg hω hlive hsize
  have hK : G.IsKeptSet (G.supportMask ω) := TreeSystem.isKeptSet_supportMask_of_treeTotal hlive
  set H := G.maskSub (G.supportOf ω hK) with hHdef
  set L := G.supportRestrict ω (G.namedRows ω) hK with hLdef
  have hprod' : (H.precondition s).Productive := H.productive_precondition s fun R _ => hprodH R
  have hP' : (H.precondition s).IsProperLaw (H.restrictProdFun s L) :=
    ⟨fun R p => hPH.1 R.1 p, fun R => hPH.2 R.1⟩
  have hpos' : (H.precondition s).IsPositiveLaw (H.restrictProdFun s L) :=
    fun R p => hposH R.1 p
  have hsub' : (H.precondition s).IsSubcriticalLaw (H.restrictProdFun s L) := by
    have : Nonempty {R : V // R ∈ H.reachSet s} := ⟨H.reachStart s⟩
    change spectralRadius ℂ (((H.precondition s).meanMatrix (H.restrictProdFun s L)).map
      Complex.ofReal) < 1
    rw [ImportedLaw.meanMatrix_precondition]
    exact lt_of_le_of_lt (Matrix.spectralRadius_submatrix_le
      (H.meanMatrix_nonneg hPH.1) Subtype.val_injective) hsubH
  exact ⟨hprod', hP', hpos', hsub', fun γ hγ =>
    existsUnique_chart_eq_of_isSubcriticalLaw hprod' hP' hpos' hsub' hγ⟩

end NamedLaw

open PricedGrammars.BranchingGap PricedGrammars.NamedLaw in
open scoped Topology in
/-- **Tree totals on the preconditioned support.** At a proper `P`, a weight table vanishing
off the productions `P` uses has, at every rule of the support of `P` preconditioned at `s`, the
tree total it has on the whole skeleton. -/
theorem Skeleton.treeTotal_restrict_supportMask {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P : G.ProdFun} (hPp : G.IsProperLaw P) (s : V)
    {w : G.ProdFun} (hw : ∀ (T : V) (p : G.Production T), ¬(0 : ℝ) < P T p → w T p = (0 : ℝ))
    (R : ↥((G.maskSub hPp.support).reachSet s)) : PricedGrammars.NamedLaw.treeTotal
    ((G.maskSub hPp.support).restrictProdFun s (G.supportRestrict P w hPp.isKeptSet_supportMask))
    R = PricedGrammars.NamedLaw.treeTotal w (↑R : V) := by
  refine (TreeSystem.treeTotal_precondition (G := G.maskSub hPp.support) s
    (fun T (p : (G.maskSub hPp.support).Production T) => ENNReal.ofReal (w T p.1)) R).trans ?_
  refine TreeSystem.treeTotal_maskSub_of_eq_zero hPp.support
    (w := fun T p => ENNReal.ofReal (w T p)) (fun T p hp => ?_) R.1
  rw [hw T p fun h => hp ((G.mem_supportMask P p).2 h), ENNReal.ofReal_zero]

open MeasureTheory Finset Classical in
/-- **The kept probability is the least solution of its fixed-point system**: among all fixed
points in `V → [0, ∞]` of the tree operator at the rows zeroed off the kept set, the kept
probability is the least. -/
theorem Skeleton.isLeast_keptProb {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    (Q : G.ProdFun) (K : (R : V) → Finset (G.Production R)) : IsLeast {Y |
    PricedGrammars.TreeSystem.treeStep (fun T p ↦ if p ∈ K T then ENNReal.ofReal (Q T p) else (0 :
    ENNReal)) Y = Y} (G.keptProb Q K) := by
  rw [show G.keptProb Q K = _ from funext (keptProb_eq_treeTotal Q K)]
  exact TreeSystem.isLeast_treeTotal _

end PricedGrammars
