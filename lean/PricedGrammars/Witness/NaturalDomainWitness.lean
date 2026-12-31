/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Collision.InferenceLawWitness
public import PricedGrammars.Pricing.NaturalDomain
public import PricedGrammars.Witness.ConditionedImportWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.Collision.SelfLoopPoweredSumsWitness
import PricedGrammars.Pricing.NaturalDomainInterior
import PricedGrammars.Pricing.NaturalDomainLines
import PricedGrammars.StructureChange.LiftBaseLawWitness
import PricedGrammars.Witness.SizeTargetWitness

/-!
# Witnesses for the natural domain

Six witnesses on three grammars for the natural domain `D_s` of log-weight tables and the laws they
name.

* On `S → ⟨S⟩⟨S⟩ | ε` (`CriticalPair.branchOrHalt`): the boundary inside the domain along a size
  line from the safe rows `(1/4, 3/4)`, a whole line of critical tables on the boundary along the
  gauge direction at `(1/2, 1/2)`, and a supercritical table `log P` at `(3/5, 2/5)` that is
  interior and names the conditioned rows.
* On `s → ⟨s⟩ | e` (`RigidSelfLoopWitness.skeleton`): the tree total in closed form, so `D_s` is
  open and its boundary lies outside it; and the midpoint of a segment in log-weights, which is
  read through its named rows and is neither the row-wise mixture nor the row-wise renormalised
  table, while a mixture of the derivation laws of two distinct safe laws is named by no table.
* On `A → ⟨B⟩⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩⟨A⟩⟨A⟩ | b` (`NaturalDomainWitness.tripleSwap`): two safe row
  assignments whose row midpoint has radius `3/2`, so the safe laws are not convex in probability
  coordinates.

## Main definitions

* `NaturalDomainWitness.tripleSwap` — the swap skeleton.

## Main results

* `NaturalDomainWitness.boundary_in_domain_witness` — on `S → ⟨S⟩⟨S⟩ | ε` from `(1/4, 3/4)`, the
  table `log P + (log x)·𝟙` with `x > 0` is in `D_s` exactly for `x ≤ 2/√3` and interior exactly for
  `x < 2/√3`; at `x = 2/√3` the tree total is `√3`, the named branching output `1/2`, the named rows
  of radius one.
* `NaturalDomainWitness.boundary_line_witness` — at `(1/2, 1/2)` every table
  `log P + t·(−1, +1)` differs from `log P` by a rule potential, lies in `D_s` outside its
  interior, has tree total `e^t` and names `(1/2, 1/2)`.
* `NaturalDomainWitness.supercritical_interior_witness` — at `(3/5, 2/5)` (radius `6/5`) the table
  `log P` is interior, with tree total `2/3`, naming `(2/5, 3/5)`.
* `NaturalDomainWitness.boundary_outside_domain_witness` — on `s → ⟨s⟩ | e`,
  `Z(θ) = e^{θ_e}/(1 − e^{θ_stay})` for `θ_stay < 0` and `∞` otherwise; `D_s = {θ_stay < 0}` meets
  its frontier nowhere.
* `NaturalDomainWitness.segment_namedRows_witness` — on `s → ⟨s⟩ | e` with stay values `1/5` and
  `4/5`: the midpoint table is interior and names the stay output `2/5`, the row-wise mixture and
  the row-wise renormalised table give `1/2`, and no table of `D_s` names a mixture of two
  distinct safe derivation laws with weights in `(0, 1)`.
* `NaturalDomainWitness.not_convex_rows_witness` — on the swap skeleton, the rows
  `(0.9, 0.1)/(0.1, 0.9)` and `(0.1, 0.9)/(0.9, 0.1)` are safe with radius `0.9` and their row
  midpoint has radius `1.5`.

## Modeling decisions

* **Witness data is literal.** The rows are written as functions in the statements (`a` on the
  branching or reference production, `1 − a` on the other), matching their use.
* **Radii** are `Matrix.realRadius` of the mean matrix; on a one-rule skeleton this is the single
  entry (`Matrix.realRadius_unit`), on the swap skeleton it is read from a positive eigenvector
  (`Matrix.realRadius_eq_of_mulVec_eq`).
* **The derivations of `s → ⟨s⟩ | e`** are indexed by their number of stays
  (`BlockLift.chainDeriv`); the mixture statement compares the derivations with zero, one and two
  stays, where every named law is geometric and a mixture of two distinct geometric laws is not.

## Scope

These are statements about the named witness grammars only; each shows that a hypothesis or a
reading in the general statements cannot be dropped or changed. They prove nothing about other
grammars.

## Tags

witness, natural domain, boundary, gauge, convexity
-/

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace NaturalDomainWitness

open Skeleton NaturalDomain CriticalPair

/-! ### Rows on "branch or halt" -/

/-- The mean of the rows `(a, 1 − a)` on `S → ⟨S⟩⟨S⟩ | ε` is `2a`. -/
theorem meanMatrix_branchOrHalt_rows (a : ℝ) :
    branchOrHalt.meanMatrix (fun _ p => if (p : ℕ) = 0 then a else 1 - a) () () = 2 * a := by
  rw [meanMatrix_apply, Fin.sum_univ_two]
  norm_num
  ring

/-- The radius of the rows `(a, 1 − a)` on `S → ⟨S⟩⟨S⟩ | ε` is `2a` (`a ≥ 0`). -/
theorem realRadius_branchOrHalt_rows {a : ℝ} (ha : 0 ≤ a) :
    Matrix.realRadius
      (branchOrHalt.meanMatrix (fun _ p => if (p : ℕ) = 0 then a else 1 - a)) = 2 * a := by
  rw [Matrix.realRadius_unit (by rw [meanMatrix_branchOrHalt_rows]; linarith),
    meanMatrix_branchOrHalt_rows]

/-- The rows `(a, 1 − a)` on `S → ⟨S⟩⟨S⟩ | ε` are proper for `0 ≤ a ≤ 1`. -/
theorem isProperLaw_branchOrHalt_rows {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    branchOrHalt.IsProperLaw (fun _ p => if (p : ℕ) = 0 then a else 1 - a) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · dsimp only
    split_ifs <;> linarith
  · rw [Fin.sum_univ_two]
    norm_num

/-- The rows `(a, 1 − a)` on `S → ⟨S⟩⟨S⟩ | ε` are strictly positive for `0 < a < 1`. -/
theorem isPositiveLaw_branchOrHalt_rows {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    branchOrHalt.IsPositiveLaw (fun _ p => if (p : ℕ) = 0 then a else 1 - a) := fun R p => by
  dsimp only
  split_ifs <;> linarith

/-! ### A supercritical table inside the domain -/

open ConditionedWitness in
/-- **A supercritical table inside the domain.** On `S → ⟨S⟩⟨S⟩ | ε` at the rows `(3/5, 2/5)`
(radius `6/5`), `log P` is interior, its tree total is the finishing probability `2/3`, and it
names the conditioned rows `(2/5, 3/5)`. -/
theorem supercritical_interior_witness :
    branchOrHalt.IsProperLaw importLaw ∧ branchOrHalt.IsPositiveLaw importLaw ∧
    Matrix.realRadius (branchOrHalt.meanMatrix importLaw) = 6 / 5 ∧
    branchOrHalt.shareLogits importLaw ∈ interior (natDomain ()) ∧
    treeTotal (branchOrHalt.shareLogits importLaw) () = ENNReal.ofReal (2 / 3) ∧
    branchOrHalt.namedRows (expTable (branchOrHalt.shareLogits importLaw)) () 0 = 2 / 5 ∧
    branchOrHalt.namedRows (expTable (branchOrHalt.shareLogits importLaw)) () 1 = 3 / 5 := by
  have hrad : Matrix.realRadius (branchOrHalt.meanMatrix importLaw) = 6 / 5 := by
    have h := realRadius_branchOrHalt_rows (a := 3 / 5) (by norm_num)
    have he : importLaw = fun (_ : Unit) (p : branchOrHalt.Production ()) =>
        if (p : ℕ) = 0 then (3 / 5 : ℝ) else 1 - 3 / 5 := by
      funext R p
      simp only [importLaw]
      norm_num
    rw [he, h]
    norm_num
  obtain ⟨hmem, htot, -, hrows, -, -⟩ := shareLogits_of_one_lt_realRadius branchOrHalt
    branchOrHalt_productive () SizeTargetWitness.branchOrHalt_isPreconditioned
    importLaw isProperLaw_importLaw isPositiveLaw_importLaw (by rw [hrad]; norm_num)
  refine ⟨isProperLaw_importLaw, isPositiveLaw_importLaw, hrad, ?_,
    by rw [htot, import_extinctionVector], by rw [hrows, import_extinctionDualRows_zero],
    by rw [hrows, import_extinctionDualRows_one]⟩
  rw [mem_interior_natDomain_iff_isSubcriticalLaw branchOrHalt_productive
    SizeTargetWitness.branchOrHalt_isPreconditioned hmem, hrows]
  exact import_isSubcriticalLaw

/-! ### A whole line on the boundary -/

/-- **A whole line on the boundary.** On `S → ⟨S⟩⟨S⟩ | ε` at the critical rows `(1/2, 1/2)`, the
line `log P + t·(−1, +1)` differs from `log P` by a rule potential at every `t`, lies in `D_s` but
not in its interior, has tree total `e^t`, and names the rows `(1/2, 1/2)`. -/
theorem boundary_line_witness :
    (branchOrHalt.IsProperLaw (fun _ p => if (p : ℕ) = 0 then 1 / 2 else 1 - 1 / 2) ∧
      branchOrHalt.IsPositiveLaw (fun _ p => if (p : ℕ) = 0 then 1 / 2 else 1 - 1 / 2) ∧
      Matrix.realRadius (branchOrHalt.meanMatrix
        (fun _ p => if (p : ℕ) = 0 then 1 / 2 else 1 - 1 / 2)) = 1) ∧
    ∀ t : ℝ,
      DifferByPotential
        (branchOrHalt.shareLogits (fun _ p => if (p : ℕ) = 0 then 1 / 2 else 1 - 1 / 2))
        (branchOrHalt.shareLogits (fun _ p => if (p : ℕ) = 0 then 1 / 2 else 1 - 1 / 2) +
          t • (fun _ p => if (p : ℕ) = 0 then -1 else 1 : branchOrHalt.ProdFun)) ∧
      branchOrHalt.shareLogits (fun _ p => if (p : ℕ) = 0 then 1 / 2 else 1 - 1 / 2) +
          t • (fun _ p => if (p : ℕ) = 0 then -1 else 1 : branchOrHalt.ProdFun) ∈
        natDomain () \ interior (natDomain ()) ∧
      treeTotal (branchOrHalt.shareLogits (fun _ p => if (p : ℕ) = 0 then 1 / 2 else 1 - 1 / 2) +
        t • (fun _ p => if (p : ℕ) = 0 then -1 else 1 : branchOrHalt.ProdFun)) () =
        ENNReal.ofReal (Real.exp t) ∧
      branchOrHalt.namedRows (expTable
        (branchOrHalt.shareLogits (fun _ p => if (p : ℕ) = 0 then 1 / 2 else 1 - 1 / 2) +
          t • (fun _ p => if (p : ℕ) = 0 then -1 else 1 : branchOrHalt.ProdFun))) =
        (fun _ p => if (p : ℕ) = 0 then 1 / 2 else 1 - 1 / 2 : branchOrHalt.ProdFun) := by
  set P : branchOrHalt.ProdFun :=
    fun _ (p : Fin 2) => if (p : ℕ) = 0 then (1 / 2 : ℝ) else 1 - 1 / 2 with hPdef
  have hP := isProperLaw_branchOrHalt_rows (a := 1 / 2) (by norm_num) (by norm_num)
  have hpos := isPositiveLaw_branchOrHalt_rows (a := 1 / 2) (by norm_num) (by norm_num)
  have hrad : Matrix.realRadius (branchOrHalt.meanMatrix P) = 1 := by
    rw [hPdef, realRadius_branchOrHalt_rows (by norm_num)]
    norm_num
  have hpre := SizeTargetWitness.branchOrHalt_isPreconditioned
  obtain ⟨⟨hmem, hnint⟩, hrows⟩ := shareLogits_mem_boundary_of_critical
    branchOrHalt_productive hpre hP hpos hrad
  have hle : spectralRadius ℂ ((branchOrHalt.meanMatrix P).map Complex.ofReal) ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← Matrix.realRadius_le_iff_spectralRadius_le _ zero_le_one, hrad]
  have hZ : treeTotal (branchOrHalt.shareLogits P) () = 1 := by
    rw [← treeTotal_eq_treeTotal_shareLogits hpos,
      treeTotal_eq_one_of_spectralRadius_le_one branchOrHalt_productive hP
        hpos hle]
  refine ⟨⟨hP, hpos, hrad⟩, fun t => ?_⟩
  have heq : branchOrHalt.shareLogits P +
      t • (fun _ p => if (p : ℕ) = 0 then -1 else 1 : branchOrHalt.ProdFun) =
      potentialShift (fun _ : Unit => t) (branchOrHalt.shareLogits P) := by
    funext R p
    simp only [potentialShift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_unique]
    split_ifs with hp <;> simp; ring
  rw [heq]
  refine ⟨⟨_, rfl⟩, ⟨potentialShift_mem_natDomain_iff.2 hmem, fun hint => hnint ?_⟩,
    by rw [treeTotal_potentialShift, hZ, mul_one], by
      rw [namedRows_expTable_potentialShift, hrows]⟩
  rw [mem_interior_natDomain_iff_isSubcriticalLaw branchOrHalt_productive
    hpre (potentialShift_mem_natDomain_iff.2 hmem),
    namedRows_expTable_potentialShift] at hint
  rw [mem_interior_natDomain_iff_isSubcriticalLaw branchOrHalt_productive
    hpre hmem]
  exact hint

/-! ### The boundary inside the domain -/

/-- `x ≤ 2/√3` exactly when `4·(1/4)·(3/4)·x² ≤ 1`, for `x > 0`. -/
theorem le_two_div_sqrt_three_iff {x : ℝ} (hx : 0 < x) :
    x ≤ 2 / Real.sqrt 3 ↔ 4 * (1 / 4) * (1 - 1 / 4) * x ^ 2 ≤ 1 := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [le_div_iff₀ h3]
  constructor
  · intro h
    nlinarith [mul_pos hx h3]
  · intro h
    nlinarith [mul_pos hx h3]

/-- **The boundary inside the domain.** On `S → ⟨S⟩⟨S⟩ | ε` from the safe rows `(1/4, 3/4)` along
the size line `log P + (log x)·𝟙`: the table is, for `x > 0`, in `D_s` exactly for `x ≤ 2/√3` and
interior exactly for `x < 2/√3`; at `x = 2/√3` the tree total is `√3`, the named branching output
`1/2`, and the named law critical. -/
theorem boundary_in_domain_witness :
    (branchOrHalt.IsProperLaw (fun _ p => if (p : ℕ) = 0 then 1 / 4 else 1 - 1 / 4) ∧
      branchOrHalt.IsPositiveLaw (fun _ p => if (p : ℕ) = 0 then 1 / 4 else 1 - 1 / 4) ∧
      branchOrHalt.IsSubcriticalLaw (fun _ p => if (p : ℕ) = 0 then 1 / 4 else 1 - 1 / 4)) ∧
    (∀ x : ℝ, 0 < x →
      (branchOrHalt.shareLogits (fun _ p => if (p : ℕ) = 0 then 1 / 4 else 1 - 1 / 4) +
          Real.log x • (1 : branchOrHalt.ProdFun) ∈ natDomain () ↔ x ≤ 2 / Real.sqrt 3) ∧
      (branchOrHalt.shareLogits (fun _ p => if (p : ℕ) = 0 then 1 / 4 else 1 - 1 / 4) +
          Real.log x • (1 : branchOrHalt.ProdFun) ∈ interior (natDomain ()) ↔
        x < 2 / Real.sqrt 3)) ∧
    treeTotal (branchOrHalt.shareLogits (fun _ p => if (p : ℕ) = 0 then 1 / 4 else 1 - 1 / 4) +
        Real.log (2 / Real.sqrt 3) • (1 : branchOrHalt.ProdFun)) () =
      ENNReal.ofReal (Real.sqrt 3) ∧
    branchOrHalt.namedRows (expTable
      (branchOrHalt.shareLogits (fun _ p => if (p : ℕ) = 0 then 1 / 4 else 1 - 1 / 4) +
        Real.log (2 / Real.sqrt 3) • (1 : branchOrHalt.ProdFun))) () 0 = 1 / 2 ∧
    Matrix.realRadius (branchOrHalt.meanMatrix (branchOrHalt.namedRows
      (expTable (branchOrHalt.shareLogits (fun _ p => if (p : ℕ) = 0 then 1 / 4 else 1 - 1 / 4) +
        Real.log (2 / Real.sqrt 3) • (1 : branchOrHalt.ProdFun))))) = 1 := by
  set P : branchOrHalt.ProdFun :=
    fun _ (p : Fin 2) => if (p : ℕ) = 0 then (1 / 4 : ℝ) else 1 - 1 / 4 with hPdef
  have hP := isProperLaw_branchOrHalt_rows (a := 1 / 4) (by norm_num) (by norm_num)
  have hpos := isPositiveLaw_branchOrHalt_rows (a := 1 / 4) (by norm_num) (by norm_num)
  have hsub : branchOrHalt.IsSubcriticalLaw P := by
    rw [IsSubcriticalLaw, ← Matrix.realRadius_lt_one_iff, hPdef,
      realRadius_branchOrHalt_rows (by norm_num)]
    norm_num
  have h0 : P () 0 = 1 / 4 := by simp [hPdef]
  have h1 : P () 1 = 1 - 1 / 4 := by simp [hPdef]
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx₀ : 0 < 2 / Real.sqrt 3 := div_pos two_pos h3
  have htot : ∀ x : ℝ, 0 < x → treeTotal (branchOrHalt.shareLogits P +
      Real.log x • (1 : branchOrHalt.ProdFun)) () =
        BranchingGap.sizeTransform branchOrHalt P x () :=
    fun x hx => ((natDomain_sizeTilt branchOrHalt () P hpos).1 x hx).symm
  have hmemD : ∀ x : ℝ, 0 < x → (branchOrHalt.shareLogits P +
      Real.log x • (1 : branchOrHalt.ProdFun) ∈ natDomain () ↔ x ≤ 2 / Real.sqrt 3) := by
    intro x hx
    rw [mem_natDomain, htot x hx, le_two_div_sqrt_three_iff hx]
    constructor
    · intro hne
      by_contra hlt
      exact hne (SizeTargetWitness.sizeTransform_branchOrHalt_eq_top h0 h1 (by norm_num)
        (by norm_num) hx (not_le.1 hlt))
    · intro hle
      rw [SizeTargetWitness.sizeTransform_branchOrHalt_eq h0 h1 (by norm_num) (by norm_num) hx hle]
      exact ENNReal.ofReal_ne_top
  have hval : BranchingGap.sizeTransform branchOrHalt P (2 / Real.sqrt 3) () =
      ENNReal.ofReal (Real.sqrt 3) := by
    have hq : 4 * (1 / 4) * (1 - 1 / 4) * (2 / Real.sqrt 3) ^ 2 = (1 : ℝ) := by
      rw [div_pow, hs]
      norm_num
    rw [SizeTargetWitness.sizeTransform_branchOrHalt_eq h0 h1 (by norm_num) (by norm_num) hx₀
      hq.le, hq]
    congr 1
    field_simp
    rw [sub_self, Real.sqrt_zero]
    nlinarith
  have hrow : ∀ p, expTable (branchOrHalt.shareLogits P +
      Real.log (2 / Real.sqrt 3) • (1 : branchOrHalt.ProdFun)) () p =
        2 / Real.sqrt 3 * P () p := fun p => by
    rw [expTable_add_smul_one, expTable_shareLogits hpos, Real.exp_log hx₀]
  have hZ : (BranchingGap.sizeTransform branchOrHalt (expTable (branchOrHalt.shareLogits P +
      Real.log (2 / Real.sqrt 3) • (1 : branchOrHalt.ProdFun))) 1 ()).toReal = Real.sqrt 3 := by
    rw [← NamedLaw.treeTotal_eq_sizeTransform _ fun T q => (expTable_pos _ T q).le,
      ← treeTotal_eq_treeTotal_expTable, htot _ hx₀, hval, ENNReal.toReal_ofReal (Real.sqrt_nonneg
          3)]
  have hrow0 : branchOrHalt.namedRows (expTable (branchOrHalt.shareLogits P +
      Real.log (2 / Real.sqrt 3) • (1 : branchOrHalt.ProdFun))) () 0 = 1 / 2 := by
    rw [namedRows_apply, Fintype.prod_unique, hZ, hrow, h0]
    have hm : branchOrHalt.mult () 0 default = 2 := rfl
    rw [hm]
    field_simp
    nlinarith
  refine ⟨⟨hP, hpos, hsub⟩, fun x hx => ⟨hmemD x hx, ?_⟩, by rw [htot _ hx₀, hval], hrow0, ?_⟩
  · rw [mem_interior_natDomain_iff]
    constructor
    · rintro ⟨c, hc, hmem⟩
      have hxc : 0 < x * Real.exp c := mul_pos hx (Real.exp_pos c)
      rw [add_assoc, ← add_smul, show Real.log x + c = Real.log (x * Real.exp c) by
        rw [Real.log_mul hx.ne' (Real.exp_pos c).ne', Real.log_exp], hmemD _ hxc] at hmem
      exact lt_of_lt_of_le (lt_mul_of_one_lt_right hx (Real.one_lt_exp_iff.2 hc)) hmem
    · intro hlt
      refine ⟨Real.log (2 / Real.sqrt 3) - Real.log x,
        sub_pos.2 (Real.log_lt_log hx hlt), ?_⟩
      rw [add_assoc, ← add_smul, add_sub_cancel, hmemD _ hx₀]
  rw [Matrix.realRadius_unit (meanMatrix_nonneg _ (fun R q => (NamedLaw.normalizable
    (fun T q => (expTable_pos _ T q).le) (fun R => by
      rw [← treeTotal_eq_treeTotal_expTable]
      exact treeTotal_ne_top_of_start branchOrHalt_productive
        SizeTargetWitness.branchOrHalt_isPreconditioned
        ((hmemD _ hx₀).2 le_rfl) R) (fun R => by
      rw [← treeTotal_eq_treeTotal_expTable]
      exact treeTotal_ne_zero branchOrHalt_productive _ R)).1.1 R q) () ()),
    meanMatrix_apply, Fin.sum_univ_two, hrow0]
  have hm0 : branchOrHalt.mult () 0 () = 2 := rfl
  have hm1 : branchOrHalt.mult () 1 () = 0 := rfl
  rw [hm0, hm1]
  norm_num

/-! ### The boundary outside the domain -/

/-- **The boundary outside the domain.** On `s → ⟨s⟩ | e`: the tree total is
`e^{θ_e}/(1 − e^{θ_stay})` when `θ_stay < 0` and infinite otherwise, so `D_s = {θ_stay < 0}`, an
open set containing no point of its frontier. -/
theorem boundary_outside_domain_witness :
    (∀ θ : RigidSelfLoopWitness.skeleton.ProdFun, treeTotal θ () =
      if θ () true < 0 then
        ENNReal.ofReal (Real.exp (θ () false) / (1 - Real.exp (θ () true)))
      else ⊤) ∧
    natDomain (G := RigidSelfLoopWitness.skeleton) () = {θ | θ () true < 0} ∧
    natDomain (G := RigidSelfLoopWitness.skeleton) () ∩
      frontier (natDomain (G := RigidSelfLoopWitness.skeleton) ()) = ∅ := by
  have htot : ∀ θ : RigidSelfLoopWitness.skeleton.ProdFun, treeTotal θ () =
      if θ () true < 0 then
        ENNReal.ofReal (Real.exp (θ () false) / (1 - Real.exp (θ () true)))
      else ⊤ := by
    intro θ
    rw [treeTotal_eq_treeTotal_expTable, NamedLaw.treeTotal,
      ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ fun T p => (expTable_pos θ T p).le]
    split_ifs with h
    · exact RigidSelfLoopWitness.tsum_ofReal_prob_eq_geometric (expTable θ)
        (fun p => (expTable_pos θ () p).le) (Real.exp_lt_one_iff.2 h)
    · change ∑' τ : BlockLift.stayWitness.Derivation (),
        ENNReal.ofReal (τ.prob (expTable θ)) = ⊤
      rw [← Equiv.tsum_eq (Equiv.ofBijective BlockLift.chainDeriv BlockLift.chainDeriv_bijective)]
      refine eq_top_mono (ENNReal.tsum_le_tsum fun n => ?_)
        (ENNReal.tsum_const_eq_top_of_ne_zero
          (ENNReal.ofReal_pos.2 (Real.exp_pos (θ () false))).ne')
      simp only [Equiv.ofBijective_apply]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ expTable θ () true := Real.one_le_exp (not_lt.1 h)
      calc Real.exp (θ () false) = 1 * expTable θ () false := (one_mul _).symm
        _ ≤ expTable θ () true ^ n * expTable θ () false := by
          gcongr
          · exact (expTable_pos θ () false).le
          · exact one_le_pow₀ h1
        _ = _ := (BlockLift.prob_chainDeriv _ n).symm
  have hD : natDomain (G := RigidSelfLoopWitness.skeleton) () = {θ | θ () true < 0} := by
    ext θ
    rw [mem_natDomain, htot θ, Set.mem_ofPred_eq]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => ENNReal.ofReal_ne_top⟩
    · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
  refine ⟨htot, hD, ?_⟩
  have hopen : IsOpen (natDomain (G := RigidSelfLoopWitness.skeleton) ()) := by
    rw [hD]
    exact isOpen_lt (by fun_prop) continuous_const
  exact hopen.inter_frontier_eq

/-! ### A point of a segment is read through its named rows -/

/-- `exp(½ log a + ½ log b) = c` when `ab = c²`, `a, b > 0`, `c ≥ 0`. -/
theorem _root_.Real.exp_half_log_add_half_log {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : a * b = c ^ 2) : Real.exp (1 / 2 * Real.log a + 1 / 2 * Real.log b) = c := by
  have h2 : Real.exp (1 / 2 * Real.log a + 1 / 2 * Real.log b) ^ 2 = c ^ 2 := by
    rw [← Real.exp_nat_mul, ← h, ← Real.exp_log (mul_pos ha hb), Real.log_mul ha.ne' hb.ne']
    congr 1
    push_cast
    ring
  exact (pow_left_inj₀ (Real.exp_pos _).le hc two_ne_zero).1 h2

open RigidSelfLoopWitness StayExitInference in
/-- **A point of a segment is read through its named rows.** On `s → ⟨s⟩ | e` with `P(stay) = 1/5`
and `Q(stay) = 4/5`, the midpoint `½ log P + ½ log Q` is interior and names the stay output `2/5`,
while the row-wise mixture and the row-wise renormalised table both give `1/2`; and the mixture of
the derivation laws of two distinct safe laws, with weights in `(0, 1)`, is the law named by no
table of `D_s`.

Kept, though the proof does not read it: that the table `θ` lies in the natural domain `D_s`. A
log-linear law is a law on the natural domain only. -/
theorem segment_namedRows_witness :
    (1 / 2 : ℝ) • skeleton.shareLogits (law (1 / 5)) +
        (1 / 2 : ℝ) • skeleton.shareLogits (law (4 / 5)) ∈
      interior (natDomain (G := skeleton) ()) ∧
    skeleton.namedRows (expTable
        ((1 / 2 : ℝ) • skeleton.shareLogits (law (1 / 5)) +
          (1 / 2 : ℝ) • skeleton.shareLogits (law (4 / 5)))) () true = 2 / 5 ∧
    ((1 / 2 : ℝ) • law (1 / 5) + (1 / 2 : ℝ) • law (4 / 5)) () true = 1 / 2 ∧
    expTable ((1 / 2 : ℝ) • skeleton.shareLogits (law (1 / 5)) +
          (1 / 2 : ℝ) • skeleton.shareLogits (law (4 / 5))) () true /
        ∑ b : Bool, expTable ((1 / 2 : ℝ) • skeleton.shareLogits (law (1 / 5)) +
          (1 / 2 : ℝ) • skeleton.shareLogits (law (4 / 5))) () b = 1 / 2 ∧
    ∀ P Q : skeleton.ProdFun,
      (skeleton.IsProperLaw P ∧ skeleton.IsPositiveLaw P ∧ skeleton.IsSubcriticalLaw P) →
      (skeleton.IsProperLaw Q ∧ skeleton.IsPositiveLaw Q ∧ skeleton.IsSubcriticalLaw Q) →
      P ≠ Q → ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ natDomain (G := skeleton) (),
        ∃ τ : skeleton.Derivation (),
          lam * τ.prob P + (1 - lam) * τ.prob Q ≠ logLinearLaw θ () τ := by
  have hsafe : ∀ q : ℝ, 0 < q → q < 1 → skeleton.IsProperLaw (law q) ∧
      skeleton.IsPositiveLaw (law q) ∧ skeleton.IsSubcriticalLaw (law q) := fun q h0 h1 =>
    ⟨law_isProperLaw h0 h1, law_isPositiveLaw h0 h1, law_isSubcriticalLaw h0 h1⟩
  have hpre : skeleton.IsPreconditioned () := fun _ => CountFlow.UsedReaches.refl
  have hint : (1 / 2 : ℝ) • skeleton.shareLogits (law (1 / 5)) +
      (1 / 2 : ℝ) • skeleton.shareLogits (law (4 / 5)) ∈
        interior (natDomain (G := skeleton) ()) := by
    have h := (natDomain_geometricMixture skeleton skeleton_productive () hpre
      (law (1 / 5)) (law (4 / 5)) (hsafe _ (by norm_num) (by norm_num))
      (hsafe _ (by norm_num) (by norm_num))).2.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have hexp : ∀ b : Bool, expTable ((1 / 2 : ℝ) • skeleton.shareLogits (law (1 / 5)) +
      (1 / 2 : ℝ) • skeleton.shareLogits (law (4 / 5))) () b = 2 / 5 := by
    intro b
    simp only [expTable_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shareLogits, law]
    cases b
    · exact Real.exp_half_log_add_half_log (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact Real.exp_half_log_add_half_log (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hint, ?_, ?_, ?_, ?_⟩
  · have hZ : (BranchingGap.sizeTransform skeleton (expTable
        ((1 / 2 : ℝ) • skeleton.shareLogits (law (1 / 5)) +
          (1 / 2 : ℝ) • skeleton.shareLogits (law (4 / 5)))) 1 ()).toReal ≠ 0 := by
      rw [← NamedLaw.treeTotal_eq_sizeTransform _ fun T q => (expTable_pos _ T q).le,
        ← treeTotal_eq_treeTotal_expTable]
      exact (ENNReal.toReal_pos (treeTotal_ne_zero skeleton_productive _ ())
        (interior_subset hint)).ne'
    rw [namedRows_apply, Fintype.prod_unique]
    have hm : skeleton.mult () true default = 1 := rfl
    rw [hm, pow_one, mul_div_assoc, div_self hZ, mul_one, hexp]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, law, if_true]
    norm_num
  · rw [Fintype.sum_bool, hexp, hexp]
    norm_num
  · intro P Q hP hQ hne lam hlam θ _
    by_contra hall
    push Not at hall
    have hsum : ∀ R : skeleton.ProdFun, skeleton.IsProperLaw R → R () false = 1 - R () true :=
      fun R hR => by
        have := hR.2 ()
        rw [Fintype.sum_bool] at this
        linarith
    have hprob : ∀ (R : skeleton.ProdFun) (n : ℕ), skeleton.IsProperLaw R →
        (BlockLift.chainDeriv n : skeleton.Derivation ()).prob R =
          R () true ^ n * (1 - R () true) := fun R n hR => by
      rw [← hsum R hR]
      exact BlockLift.prob_chainDeriv R n
    have hL : ∀ n : ℕ, logLinearLaw θ () (BlockLift.chainDeriv n : skeleton.Derivation ()) =
        expTable θ () true ^ n * expTable θ () false / (treeTotal θ ()).toReal := fun n => by
      unfold logLinearLaw
      exact congrArg (· / (treeTotal θ ()).toReal)
        ((prob_expTable θ (BlockLift.chainDeriv n : skeleton.Derivation ())).symm.trans
          (BlockLift.prob_chainDeriv (expTable θ) n))
    set p := P () true
    set q := Q () true
    have hp1 : p < 1 := by
      have := hP.2.1 () false
      rw [hsum P hP.1] at this
      linarith
    have hq1 : q < 1 := by
      have := hQ.2.1 () false
      rw [hsum Q hQ.1] at this
      linarith
    have hpq : p ≠ q := by
      intro h
      refine hne (funext fun R => funext fun b => ?_)
      cases b
      · rw [hsum P hP.1, hsum Q hQ.1]
        exact congrArg (fun z => 1 - z) h
      · exact h
    have e : ∀ n : ℕ, lam * (p ^ n * (1 - p)) + (1 - lam) * (q ^ n * (1 - q)) =
        expTable θ () true ^ n * expTable θ () false / (treeTotal θ ()).toReal := fun n => by
      have := hall (BlockLift.chainDeriv n)
      rw [hprob P n hP.1, hprob Q n hQ.1, hL n] at this
      exact this
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have key : (lam * (p ^ 1 * (1 - p)) + (1 - lam) * (q ^ 1 * (1 - q))) ^ 2 =
        (lam * (p ^ 0 * (1 - p)) + (1 - lam) * (q ^ 0 * (1 - q))) *
          (lam * (p ^ 2 * (1 - p)) + (1 - lam) * (q ^ 2 * (1 - q))) := by
      rw [e0, e1, e2]
      ring
    have hpos : 0 < lam * (1 - lam) * (1 - p) * (1 - q) * (p - q) ^ 2 :=
      mul_pos (mul_pos (mul_pos (mul_pos hlam.1 (sub_pos.2 hlam.2)) (sub_pos.2 hp1))
        (sub_pos.2 hq1)) (pow_pos (abs_pos.2 (sub_ne_zero.2 hpq)) 2 |>.trans_eq (sq_abs _))
    nlinarith [key, hpos]

/-! ### Not convex in probability coordinates -/

/-- **The swap skeleton** `A → ⟨B⟩⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩⟨A⟩⟨A⟩ | b` (rules `true = A`, `false = B`;
production `true` the three references to the other rule, `false` the terminal one), a witness
grammar. -/
abbrev tripleSwap : Skeleton Bool where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p = true ∧ S = !R then 3 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The mean matrix of the rows `(a, 1 − a)/(b, 1 − b)` on the swap skeleton is
`[[0, 3a], [3b, 0]]`. -/
theorem meanMatrix_tripleSwap (a b : ℝ) (R S : Bool) :
    tripleSwap.meanMatrix (fun (R : Bool) (p : Bool) =>
      if R = true then (if p = true then a else 1 - a) else (if p = true then b else 1 - b)) R S =
      if S = !R then 3 * (if R = true then a else b) else 0 := by
  rw [meanMatrix_apply]
  change ∑ p : Bool, _ * ((if p = true ∧ S = !R then 3 else 0 : ℕ) : ℝ) = _
  rw [Fintype.sum_bool]
  cases R <;> cases S <;> simp <;> ring

/-- The radius of the rows `(a, 1 − a)/(b, 1 − b)` on the swap skeleton, with `(u, w)` a positive
eigenvector of eigenvalue `c ≥ 0`, that is `3a·w = c·u` and `3b·u = c·w`, is `c`. Here `a` and `b`
are nonnegative. -/
theorem realRadius_tripleSwap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {c u w : ℝ} (hc : 0 ≤ c)
    (hu : 0 < u) (hw : 0 < w) (h1 : 3 * a * w = c * u) (h2 : 3 * b * u = c * w) :
    Matrix.realRadius (tripleSwap.meanMatrix (fun (R : Bool) (p : Bool) =>
      if R = true then (if p = true then a else 1 - a) else (if p = true then b else 1 - b))) =
      c := by
  refine Matrix.realRadius_eq_of_mulVec_eq (v := fun R => if R = true then u else w) (fun R S => ?_)
    (fun R => ?_) hc (fun R => ?_)
  · rw [meanMatrix_tripleSwap]
    split_ifs <;> positivity
  · split_ifs <;> assumption
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, meanMatrix_tripleSwap]
    cases R <;> simp <;> linarith

/-- Rows `(a, 1 − a)/(b, 1 − b)` on the swap skeleton with `a, b ∈ (0, 1)` and radius below one are
safe. -/
theorem safe_tripleSwap {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hρ : Matrix.realRadius (tripleSwap.meanMatrix (fun (R : Bool) (p : Bool) =>
      if R = true then (if p = true then a else 1 - a) else (if p = true then b else 1 - b))) < 1) :
    tripleSwap.IsProperLaw (fun (R : Bool) (p : Bool) =>
        if R = true then (if p = true then a else 1 - a) else (if p = true then b else 1 - b)) ∧
      tripleSwap.IsPositiveLaw (fun (R : Bool) (p : Bool) =>
        if R = true then (if p = true then a else 1 - a) else (if p = true then b else 1 - b)) ∧
      tripleSwap.IsSubcriticalLaw (fun (R : Bool) (p : Bool) =>
        if R = true then (if p = true then a else 1 - a) else (if p = true then b else 1 - b)) := by
  refine ⟨⟨fun R p => ?_, fun R => ?_⟩, fun R p => ?_, ?_⟩
  · change 0 ≤ (if R = true then (if p = true then a else 1 - a)
      else (if p = true then b else 1 - b))
    split_ifs <;> linarith
  · change ∑ p : Bool, (if R = true then (if p = true then a else 1 - a)
      else (if p = true then b else 1 - b)) = 1
    rw [Fintype.sum_bool]
    cases R <;> simp
  · change 0 < (if R = true then (if p = true then a else 1 - a)
      else (if p = true then b else 1 - b))
    split_ifs <;> linarith
  · rw [IsSubcriticalLaw, ← Matrix.realRadius_lt_one_iff]
    exact hρ

/-- **The safe laws are not convex in probability coordinates.** On the swap skeleton, the rows
`(0.9, 0.1)/(0.1, 0.9)` and `(0.1, 0.9)/(0.9, 0.1)` are safe with radius `0.9`, while their row
midpoint `(0.5, 0.5)/(0.5, 0.5)` has radius `1.5`. -/
theorem not_convex_rows_witness :
    (tripleSwap.IsProperLaw (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 9 / 10 else 1 - 9 / 10) else (if p = true then 1 / 10 else 1 - 1 / 10)) ∧
      tripleSwap.IsPositiveLaw (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 9 / 10 else 1 - 9 / 10) else (if p = true then 1 / 10 else 1 - 1 / 10)) ∧
      tripleSwap.IsSubcriticalLaw (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 9 / 10 else 1 - 9 / 10) else (if p = true then 1 / 10 else 1 - 1 / 10)))
      ∧
    Matrix.realRadius (tripleSwap.meanMatrix (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 9 / 10 else 1 - 9 / 10) else (if p = true then 1 / 10 else 1 - 1 / 10)))
      = 9 / 10 ∧
    (tripleSwap.IsProperLaw (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 1 / 10 else 1 - 1 / 10) else (if p = true then 9 / 10 else 1 - 9 / 10)) ∧
      tripleSwap.IsPositiveLaw (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 1 / 10 else 1 - 1 / 10) else (if p = true then 9 / 10 else 1 - 9 / 10)) ∧
      tripleSwap.IsSubcriticalLaw (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 1 / 10 else 1 - 1 / 10) else (if p = true then 9 / 10 else 1 - 9 / 10)))
      ∧
    Matrix.realRadius (tripleSwap.meanMatrix (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 1 / 10 else 1 - 1 / 10) else (if p = true then 9 / 10 else 1 - 9 / 10)))
      = 9 / 10 ∧
    (1 / 2 : ℝ) • (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 9 / 10 else 1 - 9 / 10) else (if p = true then 1 / 10 else 1 - 1 / 10)
        : tripleSwap.ProdFun) +
      (1 / 2 : ℝ) • (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 1 / 10 else 1 - 1 / 10) else (if p = true then 9 / 10 else 1 - 9 / 10)
        : tripleSwap.ProdFun) =
      (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 1 / 2 else 1 - 1 / 2) else (if p = true then 1 / 2 else 1 - 1 / 2)
        : tripleSwap.ProdFun) ∧
    Matrix.realRadius (tripleSwap.meanMatrix (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 1 / 2 else 1 - 1 / 2) else (if p = true then 1 / 2 else 1 - 1 / 2)))
      = 3 / 2 ∧
    ¬ Convex ℝ {Q : tripleSwap.ProdFun |
      tripleSwap.IsProperLaw Q ∧ tripleSwap.IsPositiveLaw Q ∧ tripleSwap.IsSubcriticalLaw Q} := by
  have r1 := realRadius_tripleSwap (a := 9 / 10) (b := 1 / 10) (c := 9 / 10) (u := 3) (w := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have r2 := realRadius_tripleSwap (a := 1 / 10) (b := 9 / 10) (c := 9 / 10) (u := 1) (w := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have r3 := realRadius_tripleSwap (a := 1 / 2) (b := 1 / 2) (c := 3 / 2) (u := 1) (w := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have s1 := safe_tripleSwap (a := 9 / 10) (b := 1 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [r1]; norm_num)
  have s2 := safe_tripleSwap (a := 1 / 10) (b := 9 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [r2]; norm_num)
  have hmid : (1 / 2 : ℝ) • (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 9 / 10 else 1 - 9 / 10) else (if p = true then 1 / 10 else 1 - 1 / 10)
        : tripleSwap.ProdFun) +
      (1 / 2 : ℝ) • (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 1 / 10 else 1 - 1 / 10) else (if p = true then 9 / 10 else 1 - 9 / 10)
        : tripleSwap.ProdFun) =
      (fun (R : Bool) (p : Bool) => if R = true then
        (if p = true then 1 / 2 else 1 - 1 / 2) else (if p = true then 1 / 2 else 1 - 1 / 2)
        : tripleSwap.ProdFun) := by
    funext R p
    cases R <;> cases p <;> simp <;> norm_num
  refine ⟨s1, r1, s2, r2, hmid, r3, fun hconv => ?_⟩
  have h := hconv s1 s2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [hmid] at h
  have h3 := h.2.2
  rw [IsSubcriticalLaw, ← Matrix.realRadius_lt_one_iff, r3] at h3
  norm_num at h3

end NaturalDomainWitness

end PricedGrammars
