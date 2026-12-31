/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.ChartCoordinates
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ShareCeilingFence
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Estimation.ShrinkEstimator
import PricedGrammars.Estimation.ShrinkMargins
import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ShareShrinkFloor

/-!
# Margins of the shrink toward equal shares

The shrink `m^sh = (1 − λ_sh)·m + λ_sh·𝟙` of a closed share vector toward the equal shares,
`λ_sh ∈ (0, 1]`, has every share at least `λ_sh`. This file turns the general margins of
`PricedGrammars.Estimation.ShrinkMargins` into explicit statements at this base, on either
priced
skeleton and at every admissible charge, and adds the structural-bound arithmetic that makes the
charge-aware margin explicit.

## Main definitions

* `ShrinkMargins.referenceChain` — the chain skeleton on `Fin d`: one production per rule, rule
  `k + 1` references rule `k` exactly `b` times, rule `0` is terminal.
* `ShrinkMargins.twoReferences` — the skeleton `R → ⟨A⟩⟨B⟩`, `A → a`, `B → b`.
* `ShrinkMargins.equalSharesBound` — the structural bound of the priced skeleton at the scaled
  equal shares.
* `ShrinkMargins.componentMax` — the largest value of a function on the component of a rule.

## Main results

* `ShrinkMargins.shrinkToward_equalShares_pricesSafely` — `m^sh ≥ λ_sh`, `m^sh` is a share vector,
  and it prices safely at every admissible charge on either arm.
* `ShrinkMargins.spectralRadius_drawnChart_shrinkToward_le_retirement` — the charge-free margin
  `ρ ≤ 1 − δ_ret(λ_sh/n_max)`.
* `ShrinkMargins.shrinkStructuralBound_unitCharge_le_geomSum` — on a productive skeleton, at the
  unit charge and the scaled equal shares,
  `bnd(R) ≤ (n_max/λ_sh)·Σ_{j<depth R} (b_max·n_max/λ_sh)^j`, with `n_max` at least every out-degree
  and `b_max` at least the number of references of every production.
* `ShrinkMargins.retirementMargin_le_adaptMargin_equalShares` — on a productive skeleton, the leak
  margin at the equal shares dominates the charge-free margin: `δ_ret(λ/n_max) ≤ δ_ret(λ·m^wit_𝟙)`
  for `λ ∈ [0, 1]`.
* `ShrinkMargins.shrinkToward_equalShares_chargeAwareMargins` — the charge-aware margin: the
  solved charges under `bnd_{γ,λ_sh·𝟙}`, the radius bound it yields, its comparison with the unit
  charge, its explicit geometric bound, and the per-class version on the cut arm.
* `ShrinkMargins.componentRadius_meanMatrix_drawnChart_le_one_sub_div` — on the cut arm, for a
  share vector: the component radius is at most `1 − c/X`, `c` a lower bound of the charge and `X`
  an upper bound of the from-zero solve on the component.
* `ShrinkMargins.referenceChain_depthMax_iSup_structuralBound` — the geometric bound is attained
  by the chain skeleton.
* `ShrinkMargins.geomSum_lt_shrinkStructuralBound_twoReferences` — the geometric bound needs the
  number of references of a production: on `ShrinkMargins.twoReferences`, where no production
  references a rule twice, the structural bound at the unit charge and the scaled equal shares
  exceeds the geometric sum at one reference.
* `ShrinkMargins.spectralRadius_drawnChart_shrinkToward_le_one_sub_div` — the per-instance
  Collatz–Wielandt margin at the shrink.
* `ShrinkMargins.shrinkToward_equalShares_consistent` — the shrunk estimators stay consistent when
  `λ_{sh,n} → 0`, pathwise and in measure, and converge to `(1 − λ_sh)·m_true + λ_sh` at fixed
  `λ_sh`.

## Modeling decisions

* **Extrema without instances.** Least charges, largest out-degrees, largest numbers of references
  and largest bounds enter as arbitrary lower or upper bounds; maxima over the rules are real
  suprema.
* **The priced skeleton carries the bound.** Every structural bound is that of the priced skeleton
  (the skeleton itself, or its cut skeleton), with its own depths.
* **Per component on the cut arm.** On the cut skeleton every reference stays in the component of
  its rule, so the Collatz–Wielandt argument and the charge comparison run component by component.
  The charge comparison `bnd_{γ,μ} ≤ g·bnd_{γ_u,μ}` on a reference-closed set where the charge is at
  most `g` is another module's lemma (`ShrinkMargins.structuralBound_le_mul_unitCharge_of_closed` of
  `PricingOutput`).

## Scope

`ShrinkMargins.referenceChain` is a witness: a hand-built family of chain grammars on which the
geometric bound is attained; the attainment is not a result about every admissible grammar.
The charge-free and the charge-aware margins are not compared, and the charge-aware one is not
claimed larger. The geometric bound is attained by the chain skeleton only; no other attainment is
claimed. The consistency statements are about the deterministic shrink map applied to given
estimates; no probability row is formed or modified.

## Tags

witness, share shrink, retirement margin, structural bound, Collatz–Wielandt, consistency
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

open Matrix Filter MeasureTheory

namespace PricedGrammars

namespace ShrinkMargins

open Skeleton ShareCeilingFence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Safe pricing at the shrink toward equal shares -/

/-- **The shrink toward equal shares is safe.** Every share of `m^sh = (1 − λ_sh)·m + λ_sh·𝟙` is at
least `λ_sh`, `m^sh` is a share vector, and at every admissible charge, on either priced skeleton,
the from-zero solves at `m^sh` are a fixed point and the drawn rows are proper, strictly positive
and subcritical. Here `m` is a closed share vector, `𝟙` are the equal shares and `0 < λ_sh ≤ 1`. -/
theorem shrinkToward_equalShares_pricesSafely (G : Skeleton V) (s : V) (m : G.ProdFun)
    (hm : G.IsClosedShare m) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (∀ R (p : G.Production R), lam ≤ G.shrinkToward G.equalShares lam m R p) ∧
    G.IsShareVector (G.shrinkToward G.equalShares lam m) ∧
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      (G.cutIf cut).IsNonnegFixedPoint γ (G.shrinkToward G.equalShares lam m)
          ((G.cutIf cut).chargedLfp γ (G.shrinkToward G.equalShares lam m)) ∧
        G.IsProperLaw (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m)) ∧
        G.IsPositiveLaw (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m)) ∧
        G.IsSubcriticalLaw (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m)) :=
  ⟨ShareShrinkFloor.le_shareShrink hm.1 hlam1,
    isShareVector_shrinkToward G hm isShareVector_equalShares hlam0 hlam1,
    fun cut _ hadm =>
      ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp hadm.charge_pos
          (isShareVector_shrinkToward G hm isShareVector_equalShares hlam0 hlam1).1
          (G.cutIf_productive cut hadm.productive),
        G.drawnChart_safe hadm cut
          (isShareVector_shrinkToward G hm isShareVector_equalShares hlam0 hlam1)⟩⟩

/-! ### The charge-free margin -/

/-- **The charge-free margin of the shrink.** At every admissible charge, on either arm, the mean
matrix of the drawn rows at `m^sh = (1 − λ_sh)·m + λ_sh·𝟙` has `ρ ≤ 1 − δ_ret(λ_sh/n_max)`, a margin
depending on `λ_sh`, the largest out-degree and the number of rules only. Here `m` is a closed share
vector, `𝟙` are the equal shares, `0 < λ_sh ≤ 1`, `ρ` is the spectral radius, `δ_ret` the retirement
margin and `n_max` the largest out-degree. -/
theorem spectralRadius_drawnChart_shrinkToward_le_retirement (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsClosedShare m) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      spectralRadius ℂ ((G.meanMatrix
          (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
        ENNReal.ofReal (1 - retirementMargin V (lam / G.maxDeg)) := by
  intro cut γ hadm
  have hv := isShareVector_shrinkToward G hm isShareVector_equalShares hlam0 hlam1
  have hG : G.Productive := hadm.productive
  have hθ1 := witnessShare_le_one G hv
  have hlow : lam / G.maxDeg ≤ G.witnessShare (G.shrinkToward G.equalShares lam m) := by
    calc lam / G.maxDeg = lam * (1 / (G.maxDeg : ℝ)) := by ring
      _ ≤ lam * G.witnessShare G.equalShares :=
          mul_le_mul_of_nonneg_left (inv_maxDeg_le_witnessShare G hG) hlam0.le
      _ ≤ _ := mul_witnessShare_le_witnessShare_shrinkToward hG hm.1 hlam0.le hlam1
  have h0 : 0 ≤ lam / (G.maxDeg : ℝ) := div_nonneg hlam0.le (Nat.cast_nonneg _)
  refine le_trans (spectralRadius_drawnChart_le_leakBound hadm cut hv) ?_
  rw [retirementMargin, sub_sub_cancel]
  exact ENNReal.ofReal_le_ofReal (leakBound_anti h0 hlow hθ1 _)

/-! ### The structural bound at the scaled equal shares -/

omit [DecidableEq V] in
/-- The geometric sums `Σ_{j<k} x^j` at `x ≥ 0` are monotone in `k`. -/
theorem geomSum_mono {x : ℝ} (hx : 0 ≤ x) {k l : ℕ} (hkl : k ≤ l) :
    ∑ j ∈ Finset.range k, x ^ j ≤ ∑ j ∈ Finset.range l, x ^ j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hkl)
    fun j _ _ => pow_nonneg hx j

omit [DecidableEq V] in
/-- **The geometric bound on the structural bound.** On a productive skeleton, at the unit charge
and the equal shares scaled by `λ_sh > 0`, if every out-degree is at most `n_max` and every
production references at most `b_max` rules (with multiplicity), then
`bnd(R) ≤ (n_max/λ_sh)·Σ_{j<depth R} (b_max·n_max/λ_sh)^j` at every rule. -/
theorem shrinkStructuralBound_unitCharge_le_geomSum (G : Skeleton V) (hG : G.Productive)
    {lam : ℝ} (hlam0 : 0 < lam) {nmax bmax : ℕ} (hn : ∀ R, G.n R ≤ nmax)
    (hb : ∀ R (p : G.Production R), ∑ S, G.mult R p S ≤ bmax) (R : V) :
    G.shrinkStructuralBound G.unitCharge G.equalShares lam R ≤
      (nmax / lam) * ∑ j ∈ Finset.range (G.depth R), ((bmax : ℝ) * nmax / lam) ^ j := by
  have hA : 0 ≤ (nmax : ℝ) / lam := div_nonneg (Nat.cast_nonneg _) hlam0.le
  have hx : 0 ≤ (bmax : ℝ) * nmax / lam :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlam0.le
  induction R using (measure G.depth).wf.induction with
  | _ R ih =>
    rw [shrinkStructuralBound_eq]
    obtain ⟨k, hk⟩ : ∃ k, G.depth R = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => by
        have hmem := G.mem_prodStage_depth (hG R)
        rw [h0] at hmem
        simp [prodStage] at hmem
    rw [G.structuralBound_recursion _ _ hG, hk, Finset.sum_range_succ', pow_zero]
    set p := G.witnessProduction hG R
    have hstep : ∀ S, (G.mult R p S : ℝ) *
        G.structuralBound G.unitCharge (fun R p => lam * G.equalShares R p) S ≤
        (G.mult R p S : ℝ) * ((nmax / lam) *
          ∑ j ∈ Finset.range k, ((bmax : ℝ) * nmax / lam) ^ j) := by
      intro S
      by_cases hS : G.mult R p S = 0
      · simp [hS]
      · have hlt := G.witnessProduction_spec hG S hS
        have h1 := ih S hlt
        rw [shrinkStructuralBound_eq] at h1
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (geomSum_mono hx (by omega)) hA
    have hsum : ∑ S, (G.mult R p S : ℝ) *
        G.structuralBound G.unitCharge (fun R p => lam * G.equalShares R p) S ≤
        (bmax : ℝ) * ((nmax / lam) * ∑ j ∈ Finset.range k, ((bmax : ℝ) * nmax / lam) ^ j) := by
      refine (Finset.sum_le_sum fun S _ => hstep S).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg hA (Finset.sum_nonneg fun j _ => pow_nonneg hx j))
      exact_mod_cast hb R p
    have hnR : (G.n R : ℝ) ≤ nmax := by exact_mod_cast hn R
    have hsum0 : 0 ≤ ∑ S, (G.mult R p S : ℝ) *
        G.structuralBound G.unitCharge (fun R p => lam * G.equalShares R p) S := by
      refine Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) ?_
      exact (ChargedSolveBracket.isSupersolution_structuralBound hG (fun _ _ => one_pos)
        fun R p => mul_pos hlam0 one_pos).1 S
    have hfac : (G.n R : ℝ) / (lam * G.equalShares R p) ≤ nmax / lam := by
      simp only [equalShares, unitCharge, mul_one]
      exact div_le_div_of_nonneg_right hnR hlam0.le
    calc (G.n R : ℝ) / (lam * G.equalShares R p) *
          (G.unitCharge R p + ∑ S, (G.mult R p S : ℝ) *
            G.structuralBound G.unitCharge (fun R p => lam * G.equalShares R p) S)
        ≤ (nmax / lam) * (1 + (bmax : ℝ) * ((nmax / lam) *
            ∑ j ∈ Finset.range k, ((bmax : ℝ) * nmax / lam) ^ j)) := by
          refine mul_le_mul hfac ?_ (by simp only [unitCharge]; linarith) hA
          simp only [unitCharge]
          linarith
      _ = (nmax / lam) * (∑ j ∈ Finset.range k, ((bmax : ℝ) * nmax / lam) ^ (j + 1) + 1) := by
          rw [Finset.mul_sum]
          congr 1
          rw [add_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ]
          ring

omit [DecidableEq V] in
/-- **The charge per node is at least a lower bound of the charge** at a rule, for a proper law:
`Σ_p P(p∣R)·γ(p) ≥ c` when `γ ≥ c` on the productions of `R`. -/
theorem le_sum_mul_charge_of_isProperLaw (G : Skeleton V) {P γ : G.ProdFun}
    (hP : G.IsProperLaw P) {R : V} {c : ℝ} (hc : ∀ p : G.Production R, c ≤ γ R
        p) :
    c ≤ ∑ p : G.Production R, P R p * γ R p := by
  calc c = ∑ p : G.Production R, P R p * c := by rw [← Finset.sum_mul, hP.2 R, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hc p) (hP.1 R p)

/-! ### The charge-aware margin -/

/-- **The structural bound at the scaled equal shares**, `bnd_{γ,λ·𝟙}`: the structural bound of the
priced skeleton (`G`, or its cut skeleton at `cut = true`) at the charge `γ` and the unnormalised
shares `λ·𝟙`, `𝟙` the equal shares. JUNK VALUE: `0` at a rule that is not productive. -/
noncomputable def equalSharesBound (G : Skeleton V) (cut : Bool) (γ : G.ProdFun) (lam : ℝ) :
    V → ℝ :=
  (G.cutIf cut).shrinkStructuralBound γ G.equalShares lam

/-- **The largest value on a component**: `max_{T ∈ C(R)} f(T)`, `C(R)` the component of `R`. -/
noncomputable def componentMax (G : Skeleton V) (f : V → ℝ) (R : V) : ℝ :=
  (Condensation.component G R).sup' ⟨R, Condensation.mem_component_self G R⟩ f

/-- On the cut skeleton, a rule referenced by a production of a rule of a component lies in that
component. -/
private theorem mem_component_of_cutIf_mult_ne_zero (G : Skeleton V) {R T S : V}
    (hT : T ∈ Condensation.component G R) (p : G.Production T)
    (hS : (G.cutIf true).mult T p S ≠ 0) : S ∈ Condensation.component G R := by
  by_cases hS' : S ∈ Condensation.component G T
  · rwa [Condensation.component_eq_of_mem G hT] at hS'
  · exact absurd (Condensation.cutGraph_mult_of_not_mem G p hS') hS

/-- **The component margin on the cut arm.** Let `G` be admissible at `γ`, `m` a share vector, `c` a
lower bound of the charge on the productions of the component of `R`, and `X` an upper bound on that
component of the from-zero solve of the cut skeleton. Then the component radius of the mean matrix
of the drawn rows of the cut arm at `m` is at most `1 − c/X`. -/
theorem componentRadius_meanMatrix_drawnChart_le_one_sub_div (G : Skeleton V) {s : V}
    {γ m : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (hv : G.IsShareVector m) (R : V)
    {cmin X : ℝ} (hγC : ∀ T ∈ Condensation.component G R, ∀ p : G.Production T, cmin ≤ γ T p)
    (hWX : ∀ T ∈ Condensation.component G R, (G.cutIf true).chargedLfp γ m T ≤ X) :
    componentRadius (G.meanMatrix (G.drawnChart true γ m)) (Condensation.component G R) ≤
      1 - cmin / X := by
  have hγ : (G.cutIf true).IsPositiveCharge γ := hadm.charge_pos
  have hH : (G.cutIf true).Productive := G.cutIf_productive true hadm.productive
  have hproper : G.IsProperLaw (G.drawnChart true γ m) := (G.drawnChart_safe hadm true hv).1
  have hne : (Condensation.component G R).Nonempty := ⟨R, Condensation.mem_component_self G R⟩
  let P : (G.cutIf true).PricedGrammar :=
    ⟨γ, m, (G.cutIf true).chargedLfp γ m, hγ, hv,
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hv.1 hH⟩
  have hWpos : ∀ T, 0 < P.solvedCharge T := P.solvedCharge_pos
  have hPnn := hproper.1
  have hMnn : ∀ i j, 0 ≤ P.meanMat i j := (G.cutIf true).meanMatrix_nonneg hPnn
  have hMW : ∀ T,
      (P.meanMat *ᵥ P.solvedCharge) T = P.solvedCharge T - P.chargePerNode T := fun T => by
    have h := congrFun P.solvedCharge_eq_chargePerNode_add_meanMat_mulVec T
    rw [Pi.add_apply] at h
    linarith
  have hMW0 : ∀ T, 0 ≤ (P.meanMat *ᵥ P.solvedCharge) T := fun T =>
    Finset.sum_nonneg fun S _ => mul_nonneg (hMnn T S) (P.solvedCharge_nonneg S)
  have hd0 : ∀ T, 0 ≤ P.chargePerNode T := fun T =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hPnn T p) (hγ T p).le
  have hX : 0 < X :=
    (hWpos R).trans_le (hWX R (Condensation.mem_component_self G R))
  have hc'd : ∀ T ∈ Condensation.component G R, max cmin 0 ≤ P.chargePerNode T :=
    fun T hT => max_le (le_sum_mul_charge_of_isProperLaw G hproper (hγC T hT)) (hd0 T)
  have hc'X : max cmin 0 ≤ X :=
    (hc'd R (Condensation.mem_component_self G R)).trans
      (by linarith [hMW R, hMW0 R, show P.solvedCharge R ≤ X from
        hWX R (Condensation.mem_component_self G R)])
  have hθ0 : 0 ≤ 1 - max cmin 0 / X := sub_nonneg.mpr ((div_le_one hX).mpr hc'X)
  have hfc : (P.meanMat).ForwardClosed ((Condensation.component G R : Finset V) : Set V) := by
    intro i hi j hij
    by_contra hj
    have hzero : P.meanMat i j = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have : (G.cutIf true).mult i p j = 0 := by
        by_contra hm0
        exact hj (mem_component_of_cutIf_mult_ne_zero G hi p hm0)
      simp [this]
    exact absurd hij (by rw [hzero]; exact lt_irrefl 0)
  have hkey : componentRadius P.meanMat (Condensation.component G R) ≤ 1 - max cmin 0 / X := by
    refine BranchingGap.componentRadius_le_of_supersolution hMnn hfc
      (fun T _ => hWpos T) hθ0 (fun T hT => ?_) hne
    rw [hMW T]
    have h1 : max cmin 0 / X * P.solvedCharge T ≤ max cmin 0 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hX]
      exact mul_le_mul_of_nonneg_left (hWX T hT) (le_max_right _ _)
    have h2 := hc'd T hT
    linarith
  have hblock : componentRadius (G.meanMatrix (G.drawnChart true γ m))
      (Condensation.component G R) =
      componentRadius P.meanMat (Condensation.component G R) := by
    rw [componentRadius_eq, componentRadius_eq,
      Condensation.blockOn_meanMatrix_component_eq G _ R]
    rfl
  rw [hblock]
  exact hkey.trans (sub_le_sub_left (div_le_div_of_nonneg_right (le_max_left _ _) hX.le) 1)

/-- **The charge-aware margin of the shrink.** At every admissible charge, on either priced
skeleton, with `m^sh = (1 − λ_sh)·m + λ_sh·𝟙`:
* the solved charges lie under the structural bound at the scaled equal shares,
  `Γ̄_{γ,m^sh} ≤ bnd_{γ,λ_sh·𝟙}`;
* hence `ρ ≤ 1 − c/bnd_max` for every lower bound `c` of the charge and every upper bound `bnd_max`
  of `bnd_{γ,λ_sh·𝟙}`;
* `(c/γ_max)/max bnd_{γ_u,λ_sh·𝟙} ≤ c/max bnd_{γ,λ_sh·𝟙}` at `c ≥ 0`;
* `max bnd_{γ_u,λ_sh·𝟙} ≤ (n_max/λ_sh)·Σ_{j<depth_max} (b_max·n_max/λ_sh)^j`, and `≤ n_max/λ_sh`
  when every rule has a production referencing nothing, with `n_max` at least every out-degree and
  `b_max` at least the number of references of every production of the priced skeleton;
* on the cut arm, component by component: the component radius of the drawn mean matrix is at most
  `1 − c_C/max_C bnd_{γ,λ_sh·𝟙}` for a lower bound `c_C` of the charge on the component, and
  `(c_C/g_C)/max_C bnd_{γ_u,λ_sh·𝟙} ≤ c_C/max_C bnd_{γ,λ_sh·𝟙}` for `c_C ≥ 0` and an upper bound
  `g_C` of the charge on the component.

Here `m` is a closed share vector, `𝟙` are the equal shares, `0 < λ_sh ≤ 1`, `γ_u` is the unit
charge, `γ_max` the largest charge and `ρ` the spectral radius of the mean matrix
of the drawn rows. -/
theorem shrinkToward_equalShares_chargeAwareMargins (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsClosedShare m) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      -- the solved charges lie under the bound
      (∀ R, (G.cutIf cut).chargedLfp γ (G.shrinkToward G.equalShares lam m) R ≤
        equalSharesBound G cut γ lam R) ∧
      -- the margin of the spectral radius
      (∀ cmin Bmax : ℝ, (∀ R (p : G.Production R), cmin ≤ γ R p) →
        (∀ R, equalSharesBound G cut γ lam R ≤ Bmax) →
        spectralRadius ℂ ((G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
          ENNReal.ofReal (1 - cmin / Bmax)) ∧
      -- the comparison with the unit charge
      (∀ cmin : ℝ, 0 ≤ cmin →
        cmin / G.maxCharge γ / (⨆ R, equalSharesBound G cut G.unitCharge lam R) ≤
          cmin / ⨆ R, equalSharesBound G cut γ lam R) ∧
      -- the geometric bound at the unit charge
      (∀ nmax bmax : ℕ, (∀ R, G.n R ≤ nmax) →
        (∀ R (p : G.Production R), ∑ S, (G.cutIf cut).mult R p S ≤ bmax) →
        (⨆ R, equalSharesBound G cut G.unitCharge lam R) ≤
          (nmax / lam) * ∑ j ∈ Finset.range (G.cutIf cut).depthMax,
            ((bmax : ℝ) * nmax / lam) ^ j) ∧
      -- the same when every rule has a production with no reference on the priced skeleton
      (∀ nmax : ℕ, (∀ R, G.n R ≤ nmax) →
        (∀ R, ∃ p : G.Production R, ∀ S, (G.cutIf cut).mult R p S = 0) →
        (⨆ R, equalSharesBound G cut G.unitCharge lam R) ≤ nmax / lam) ∧
      -- on the cut arm, component by component: the margin, and the comparison with the unit charge
      (cut = true → ∀ R : V, ∀ cmin : ℝ,
        (∀ T ∈ Condensation.component G R, ∀ p : G.Production T, cmin ≤ γ T p) →
        componentRadius (G.meanMatrix
            (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m)))
            (Condensation.component G R) ≤
          1 - cmin / componentMax G (equalSharesBound G cut γ lam) R ∧
        (0 ≤ cmin → ∀ gmax : ℝ,
          (∀ T ∈ Condensation.component G R, ∀ p : G.Production T, γ T p ≤ gmax) →
          cmin / gmax / componentMax G (equalSharesBound G cut G.unitCharge lam) R ≤
            cmin / componentMax G (equalSharesBound G cut γ lam) R)) := by
  intro cut γ hadm
  have hv := isShareVector_shrinkToward G hm isShareVector_equalShares hlam0 hlam1
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have hH : (G.cutIf cut).Productive := G.cutIf_productive cut hadm.productive
  have hμ : ∀ R (p : G.Production R), 0 < lam * G.equalShares R p := fun _ _ => mul_pos hlam0
      one_pos
  have hWB : ∀ R,
      (G.cutIf cut).chargedLfp γ (G.shrinkToward G.equalShares lam m) R ≤
      (G.cutIf cut).shrinkStructuralBound γ G.equalShares lam R :=
    chargedLfp_shrinkToward_le hadm cut hm.1 (fun _ _ => one_pos) hlam0 hlam1
  have hBpos : ∀ R, 0 < (G.cutIf cut).shrinkStructuralBound γ G.equalShares lam R :=
    fun R => (G.cutIf cut).structuralBound_pos hγ hμ (hH R)
  have hproper : G.IsProperLaw (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m)) :=
    (G.drawnChart_safe hadm cut hv).1
  have hdc : ∀ R (c : ℝ), (∀ p : G.Production R, c ≤ γ R p) →
      c ≤ (G.cutIf cut).chargePerNodeOfOutput γ (G.shrinkToward G.equalShares lam m)
        ((G.cutIf cut).chargedLfp γ (G.shrinkToward G.equalShares lam m)) R :=
    fun R c hc => le_sum_mul_charge_of_isProperLaw G hproper hc
  have hA : ∀ nmax : ℕ, 0 ≤ (nmax : ℝ) / lam := fun _ => div_nonneg (Nat.cast_nonneg _) hlam0.le
  refine ⟨hWB, fun cmin Bmax hcmin hB => ?_, fun cmin hc0 => ?_,
    fun nmax bmax hn hb => ?_, fun nmax hn hgr => ?_, fun hcut R cmin hγC => ?_⟩
  · exact spectralRadius_drawnChart_le_one_sub_div hadm cut hv (fun R => hdc R cmin (hcmin R))
      fun R => (hWB R).trans (hB R)
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [Real.iSup_of_isEmpty, Real.iSup_of_isEmpty, div_zero, div_zero]
    obtain ⟨R₀⟩ := id hV
    obtain ⟨p₀⟩ : Nonempty (G.Production R₀) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R₀))
    have hgmax : 0 < G.maxCharge γ :=
      (hadm.charge_pos R₀ p₀).trans_le (G.le_maxCharge γ R₀ p₀)
    have hcomp : ∀ R, (G.cutIf cut).shrinkStructuralBound γ G.equalShares lam R ≤
        G.maxCharge γ *
          (G.cutIf cut).shrinkStructuralBound G.unitCharge G.equalShares lam R :=
      fun R => (G.cutIf cut).structuralBound_le_maxCharge_mul
        (fun R p => (hμ R p).le) R
    have hSpos : 0 < ⨆ R, (G.cutIf cut).shrinkStructuralBound γ G.equalShares lam R :=
      (hBpos R₀).trans_le (le_ciSup (Finite.bddAbove_range _) R₀)
    have hSle : (⨆ R, (G.cutIf cut).shrinkStructuralBound γ G.equalShares lam R) ≤
        G.maxCharge γ *
          ⨆ R, (G.cutIf cut).shrinkStructuralBound G.unitCharge G.equalShares lam R :=
      ciSup_le fun R => (hcomp R).trans
        (mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range _) R) hgmax.le)
    rw [div_div]
    exact div_le_div_of_nonneg_left hc0 hSpos hSle
  · have hx : 0 ≤ (bmax : ℝ) * nmax / lam :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlam0.le
    refine Real.iSup_le (fun R => ?_)
      (mul_nonneg (hA nmax) (Finset.sum_nonneg fun j _ => pow_nonneg hx j))
    exact (shrinkStructuralBound_unitCharge_le_geomSum (G.cutIf cut) hH hlam0 hn hb R).trans
      (mul_le_mul_of_nonneg_left (geomSum_mono hx ((G.cutIf cut).depth_le_depthMax R))
        (hA nmax))
  · have hx : 0 ≤ ((G.cutIf cut).maxMult : ℝ) * nmax / lam :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hlam0.le
    refine Real.iSup_le (fun R => ?_) (hA nmax)
    obtain ⟨p, hp⟩ := hgr R
    have h1 := shrinkStructuralBound_unitCharge_le_geomSum (G.cutIf cut) hH hlam0 hn
      (fun R p => (G.cutIf cut).sum_mult_le_maxMult p) R
    refine h1.trans ?_
    have h2 := geomSum_mono hx (depth_le_one_of_terminal (G.cutIf cut) p hp)
    rw [Finset.sum_range_one, pow_zero] at h2
    simpa using mul_le_mul_of_nonneg_left h2 (hA nmax)
  · subst hcut
    have hclosed : ∀ T ∈ Condensation.component G R, ∀ (p : G.Production T) S,
        (G.cutIf true).mult T p S ≠ 0 → S ∈ Condensation.component G R :=
      fun T hT p S hS => mem_component_of_cutIf_mult_ne_zero G hT p hS
    have hne : (Condensation.component G R).Nonempty := ⟨R, Condensation.mem_component_self G R⟩
    have hX : 0 < (Condensation.component G R).sup' hne
        ((G.cutIf true).shrinkStructuralBound γ G.equalShares lam) :=
      (hBpos R).trans_le (Finset.le_sup' _ (Condensation.mem_component_self G R))
    obtain ⟨p₀⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))
    refine ⟨?_, fun hc0 gmax hgC => ?_⟩
    · exact componentRadius_meanMatrix_drawnChart_le_one_sub_div G hadm hv R hγC
        fun T hT => (hWB T).trans (Finset.le_sup' _ hT)
    · have hg : 0 < gmax :=
        (hadm.charge_pos R p₀).trans_le (hgC R (Condensation.mem_component_self G R) p₀)
      have hcomp : ∀ T ∈ Condensation.component G R,
          (G.cutIf true).shrinkStructuralBound γ G.equalShares lam T ≤
            gmax * (G.cutIf true).shrinkStructuralBound G.unitCharge G.equalShares lam T :=
        fun T hT => structuralBound_le_mul_unitCharge_of_closed (G.cutIf true) hclosed
          (fun R p => (hμ R p).le) hgC T hT
      have hle : (Condensation.component G R).sup' hne
          ((G.cutIf true).shrinkStructuralBound γ G.equalShares lam) ≤
          gmax * (Condensation.component G R).sup' hne
            ((G.cutIf true).shrinkStructuralBound G.unitCharge G.equalShares lam) :=
        Finset.sup'_le _ _ fun T hT => (hcomp T hT).trans
          (mul_le_mul_of_nonneg_left (Finset.le_sup' _ hT) hg.le)
      rw [div_div]
      exact div_le_div_of_nonneg_left hc0 hX hle

/-! ### The per-instance margin at the shrink -/

/-- **The per-instance certificate at the shrink.** At every admissible charge, on either arm, the
mean matrix of the drawn rows at `m^sh = (1 − λ_sh)·m + λ_sh·𝟙` has `ρ ≤ 1 − d_min/Γ̄_max` for every
lower bound `d_min` of the charge per node and every upper bound `Γ̄_max` of the from-zero solves of
the priced skeleton at the charge `γ` and the shares `m^sh`. Here `m` is a closed share vector, `𝟙`
are the equal shares, `0 < λ_sh ≤ 1` and `ρ` is the spectral radius. -/
theorem spectralRadius_drawnChart_shrinkToward_le_one_sub_div (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsClosedShare m) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ → ∀ dmin Γmax : ℝ,
      (∀ R, dmin ≤ (G.cutIf cut).chargePerNodeOfOutput γ (G.shrinkToward G.equalShares lam m)
        ((G.cutIf cut).chargedLfp γ (G.shrinkToward G.equalShares lam m)) R) →
      (∀ R, (G.cutIf cut).chargedLfp γ (G.shrinkToward G.equalShares lam
          m) R ≤ Γmax) →
      spectralRadius ℂ ((G.meanMatrix
          (G.drawnChart cut γ (G.shrinkToward G.equalShares lam m))).map Complex.ofReal) ≤
        ENNReal.ofReal (1 - dmin / Γmax) :=
  fun cut _ hadm _ _ hd hW => spectralRadius_drawnChart_le_one_sub_div hadm cut
    (isShareVector_shrinkToward G hm isShareVector_equalShares hlam0 hlam1) hd hW

/-! ### The chain skeleton attains the geometric bound -/

/-- **The reference chain** on `Fin d`: every rule has one production; the production of rule
`k + 1` references rule `k` exactly `b` times, and the production of rule `0` references nothing.
There is no traversal cost. -/
def referenceChain (d b : ℕ) : Skeleton (Fin d) where
  Production _ := Unit
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R _ S := if S.val + 1 = R.val then b else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The stages of the reference chain**: with `b ≥ 1` references per step, the rules admitted
within `j` rounds are those of index below `j`. -/
theorem mem_prodStage_referenceChain_iff {d b : ℕ} (hb : 0 < b) (j : ℕ) (i : Fin d) :
    i ∈ (referenceChain d b).prodStage j ↔ i.val < j := by
  induction j generalizing i with
  | zero =>
    simp [Skeleton.prodStage]
  | succ j ih =>
    simp only [Skeleton.prodStage, Set.mem_union, Set.mem_ofPred_eq, ih]
    have hmult : ∀ (p : (referenceChain d b).Production i) (S : Fin d),
        (referenceChain d b).mult i p S ≠ 0 ↔ S.val + 1 = i.val := by
      intro p S
      change (if S.val + 1 = i.val then b else 0) ≠ 0 ↔ _
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => hb.ne'⟩
      · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
    constructor
    · rintro (h | ⟨p, hp⟩)
      · omega
      · by_cases h0 : i.val = 0
        · omega
        · have := hp ⟨i.val - 1, by omega⟩ ((hmult p _).mpr (by simp only; omega))
          simp only at this
          omega
    · intro h
      by_cases hij : i.val < j
      · exact Or.inl hij
      · refine Or.inr ⟨(), fun S hS => ?_⟩
        have := (hmult () S).mp hS
        omega

/-- The rules of the reference chain with `b ≥ 1` references per step have depth one more than their
index. -/
theorem depth_referenceChain {d b : ℕ} (hb : 0 < b) (i : Fin d) :
    (referenceChain d b).depth i = i.val + 1 := by
  have hmem : i ∈ (referenceChain d b).prodStage (i.val + 1) :=
    (mem_prodStage_referenceChain_iff hb _ i).mpr (Nat.lt_succ_self _)
  refine le_antisymm ((referenceChain d b).depth_le hmem) ?_
  by_contra hlt
  have h := (referenceChain d b).mem_prodStage_depth
    ((referenceChain d b).isProductive_of_mem_prodStage hmem)
  rw [mem_prodStage_referenceChain_iff hb] at h
  omega

/-- The reference chain is productive. -/
theorem referenceChain_productive {d b : ℕ} : (referenceChain d b).Productive := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine fun i => (referenceChain d 0).isProductive_of_mem_prodStage (k := 1)
      (Or.inr ⟨(), fun S hS => absurd ?_ hS⟩)
    change (if S.val + 1 = i.val then 0 else 0) = 0
    exact ite_self 0
  · exact fun i => (referenceChain d b).isProductive_of_mem_prodStage
      ((mem_prodStage_referenceChain_iff hb (i.val + 1) i).mpr (Nat.lt_succ_self _))

/-- **The structural bound along the reference chain** with `b` references per step: at the unit
charge and the equal shares scaled by `λ_sh`, rule `k` has `bnd(k) = (1/λ_sh)·Σ_{j≤k} (b/λ_sh)^j`.
-/
theorem shrinkStructuralBound_referenceChain {d b : ℕ} (lam : ℝ) (k : ℕ)
    (hk : k < d) :
    (referenceChain d b).shrinkStructuralBound (referenceChain d b).unitCharge
        (referenceChain d b).equalShares lam ⟨k, hk⟩ =
      (1 / lam) * ∑ j ∈ Finset.range (k + 1), ((b : ℝ) * 1 / lam) ^ j := by
  have hG := referenceChain_productive (d := d) (b := b)
  have hn : ∀ R : Fin d, (referenceChain d b).n R = 1 := fun _ => rfl
  induction k with
  | zero =>
    rw [shrinkStructuralBound_eq, structuralBound_recursion _ _ _ hG]
    have hz : ∀ S : Fin d, ((referenceChain d b).mult ⟨0, hk⟩
        ((referenceChain d b).witnessProduction hG ⟨0, hk⟩) S : ℝ) = 0 := fun S => by
      change (((if S.val + 1 = 0 then b else 0 : ℕ)) : ℝ) = 0
      simp
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero, hn]
    simp [unitCharge, equalShares]
  | succ k ih =>
    have ih' := ih (by omega)
    rw [shrinkStructuralBound_eq] at ih'
    rw [shrinkStructuralBound_eq, structuralBound_recursion _ _ _ hG]
    have hsum : ∑ S : Fin d, ((referenceChain d b).mult ⟨k + 1, hk⟩
        ((referenceChain d b).witnessProduction hG ⟨k + 1, hk⟩) S : ℝ) *
          (referenceChain d b).structuralBound (referenceChain d b).unitCharge
            (fun R p => lam * (referenceChain d b).equalShares R p) S =
        (b : ℝ) * ((1 / lam) * ∑ j ∈ Finset.range (k + 1), ((b : ℝ) * 1 / lam) ^ j) := by
      rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin d)]
      · rw [← ih']
        change (((if k + 1 = k + 1 then b else 0 : ℕ)) : ℝ) * _ = _
        simp
      · intro S _ hS
        have hne : S.val + 1 ≠ k + 1 := fun h => hS (Fin.ext (by simp only; omega))
        have h0 : (referenceChain d b).mult ⟨k + 1, hk⟩
            ((referenceChain d b).witnessProduction hG ⟨k + 1, hk⟩) S = 0 := if_neg hne
        rw [h0, Nat.cast_zero, zero_mul]
      · simp
    rw [hsum, hn, geom_sum_succ (x := (b : ℝ) * 1 / lam) (n := k + 1)]
    simp only [unitCharge, equalShares, Nat.cast_one]
    ring

/-- **The geometric bound is attained by the reference chain.** On the chain of size `d ≥ 1` with
`b ≥ 1` references per step (one production per rule, `b` references per production), the largest
depth is `d` and, at the unit charge `γ_u`, the equal shares `𝟙` and every `λ_sh > 0`, the
structural bound has `max_R bnd_{γ_u,λ_sh·𝟙}(R) = (1/λ_sh)·Σ_{j<d} (b·1/λ_sh)^j`. A shrink has its
weight in `(0, 1]`; the equality needs only `λ_sh > 0`. -/
theorem referenceChain_depthMax_iSup_structuralBound (d b : ℕ) (hd : 0 < d) (hb : 0 < b)
    (lam : ℝ) (hlam0 : 0 < lam) :
    (referenceChain d b).depthMax = d ∧
    (⨆ R, (referenceChain d b).shrinkStructuralBound (referenceChain d b).unitCharge
        (referenceChain d b).equalShares lam R) =
      (1 / lam) * ∑ j ∈ Finset.range d, ((b : ℝ) * 1 / lam) ^ j := by
  have hx : 0 ≤ (b : ℝ) * 1 / lam := div_nonneg (by positivity) hlam0.le
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine Finset.sup_le fun i _ => ?_
    rw [depth_referenceChain hb]
    exact i.isLt
  · have h := (referenceChain d b).depth_le_depthMax (⟨d - 1, by omega⟩ : Fin d)
    rw [depth_referenceChain hb] at h
    simp only at h
    omega
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    refine ciSup_le fun i => ?_
    have h := shrinkStructuralBound_referenceChain (b := b) lam i.val i.isLt
    simp only [Fin.eta] at h
    rw [h]
    exact mul_le_mul_of_nonneg_left (geomSum_mono hx (k := i.val + 1) (l := d) i.isLt)
      (div_nonneg zero_le_one hlam0.le)
  · have h := shrinkStructuralBound_referenceChain (d := d) (b := b) lam (d - 1) (by omega)
    rw [Nat.sub_add_cancel hd] at h
    rw [← h]
    exact le_ciSup (Finite.bddAbove_range _) _

/-! ### Two references to two rules count twice -/

/-- **The two-reference skeleton** `R → ⟨A⟩⟨B⟩`, `A → a`, `B → b` on `Fin 3` (`R = 0`): the one
production of `R` references two rules, once each. -/
def twoReferences : Skeleton (Fin 3) where
  Production _ := Unit
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R _ S := if R = 0 ∧ S ≠ 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The two-reference skeleton is productive. -/
theorem twoReferences_productive : twoReferences.Productive := by
  have h : ∀ R : Fin 3, R ≠ 0 → twoReferences.IsProductive R := fun R hR =>
    IsProductive.step (R := R) () fun S hS => absurd (if_neg fun h => hR h.1) hS
  intro R
  by_cases hR : R = 0
  · subst hR
    exact IsProductive.step (R := 0) () fun S hS => h S fun h0 => hS (if_neg fun h => h.2 h0)
  · exact h R hR

/-- **The structural bound counts the references of a production, not the largest number to one
rule.** On the two-reference skeleton, at the unit charge and the equal shares scaled by `λ_sh`, the
bound at `R` is `(1/λ_sh)(1 + 2/λ_sh)`. -/
theorem shrinkStructuralBound_twoReferences (lam : ℝ) :
    twoReferences.shrinkStructuralBound twoReferences.unitCharge twoReferences.equalShares lam 0 =
      1 / lam * (1 + 2 * (1 / lam)) := by
  have hG := twoReferences_productive
  have hn : ∀ R : Fin 3, twoReferences.n R = 1 := fun _ => rfl
  have hleaf : ∀ R : Fin 3, R ≠ 0 → twoReferences.structuralBound twoReferences.unitCharge
      (fun R p => lam * twoReferences.equalShares R p) R = 1 / lam := fun R hR => by
    rw [structuralBound_recursion _ _ _ hG, hn]
    simp [twoReferences, hR, unitCharge, equalShares]
  rw [shrinkStructuralBound_eq, structuralBound_recursion _ _ _ hG, Fin.sum_univ_three,
    hleaf 1 (by decide), hleaf 2 (by decide), hn]
  have h0 : ∀ S : Fin 3, twoReferences.mult 0 (twoReferences.witnessProduction hG 0) S =
      if S = 0 then 0 else 1 := by
    intro S
    change (if (0 : Fin 3) = 0 ∧ S ≠ 0 then 1 else 0) = _
    fin_cases S <;> rfl
  rw [h0, h0, h0, if_pos rfl, if_neg (by decide), if_neg (by decide)]
  simp only [unitCharge, equalShares, Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul]
  ring

/-- On the two-reference skeleton every rule has one production, no production references a rule
more than once, the largest depth is two, and, at the unit charge and the equal shares scaled by
`λ_sh`, the structural bound at `R` exceeds the geometric sum `(1/λ_sh)·Σ_{j<2} (1/λ_sh)^j` that one
reference per production would give, at every `λ_sh > 0`. -/
theorem geomSum_lt_shrinkStructuralBound_twoReferences {lam : ℝ} (hlam : 0 < lam) :
    (∀ R S (p : twoReferences.Production R), twoReferences.mult R p S ≤ 1) ∧
      twoReferences.depthMax = 2 ∧
      (1 / lam) * ∑ j ∈ Finset.range twoReferences.depthMax, ((1 : ℝ) * 1 / lam) ^ j <
        twoReferences.shrinkStructuralBound twoReferences.unitCharge twoReferences.equalShares
          lam 0 := by
  have h1 : ∀ R : Fin 3, R ≠ 0 → R ∈ twoReferences.prodStage 1 := fun R hR =>
    Or.inr ⟨(), fun S hS => absurd (if_neg fun h => hR h.1) hS⟩
  have h2 : ∀ R : Fin 3, R ∈ twoReferences.prodStage 2 := fun R => by
    by_cases hR : R = 0
    · subst hR
      exact Or.inr ⟨(), fun S hS => h1 S fun h0 => hS (if_neg fun h => h.2 h0)⟩
    · exact Or.inl (h1 R hR)
  have h0 : (0 : Fin 3) ∉ twoReferences.prodStage 1 := by
    rintro (h | ⟨p, hp⟩)
    · exact h
    · exact hp 1 (by change (if (0 : Fin 3) = 0 ∧ (1 : Fin 3) ≠ 0 then 1 else 0) ≠ 0; decide)
  have hd : twoReferences.depthMax = 2 := by
    refine le_antisymm (Finset.sup_le fun R _ => twoReferences.depth_le (h2 R)) ?_
    refine le_trans ?_ (twoReferences.depth_le_depthMax 0)
    by_contra hlt
    have h := twoReferences.mem_prodStage_depth (twoReferences_productive 0)
    have hle : twoReferences.depth 0 = 0 ∨ twoReferences.depth 0 = 1 := by omega
    rcases hle with h' | h' <;> rw [h'] at h
    exacts [h, h0 h]
  refine ⟨fun R S p => ?_, hd, ?_⟩
  · change (if R = 0 ∧ S ≠ 0 then 1 else 0) ≤ 1
    split_ifs <;> omega
  · rw [hd, shrinkStructuralBound_twoReferences, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one]
    refine mul_lt_mul_of_pos_left ?_ (div_pos one_pos hlam)
    have : 0 < 1 / lam := div_pos one_pos hlam
    rw [one_mul]
    linarith

/-! ### Consistency of the shrunk estimators -/

omit [DecidableEq V] in
/-- **The shrink toward the equal shares with a vanishing shrink coefficient is consistent in
measure.** If `m̂_n → m_true` in measure at a production and `λ_{sh,n} → 0`, then
`(1 − λ_{sh,n})·m̂_n + λ_{sh,n} → m_true` in measure there. -/
theorem tendstoInMeasure_shrinkToward_equalShares (G : Skeleton V) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {mhat : ℕ → Ω → G.ProdFun} {lamSeq : ℕ → ℝ}
    {a : ℝ} {R : V} {p : G.Production R}
    (hm : TendstoInMeasure P (fun n ω => mhat n ω R p) atTop (fun _ => a))
    (hlam : Tendsto lamSeq atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω => G.shrinkToward G.equalShares (lamSeq n) (mhat n ω) R p) atTop (fun _ => a) := by
  rw [tendstoInMeasure_iff_dist] at hm ⊢
  intro ε hε
  have hsmall : ∀ᶠ n in atTop, |lamSeq n| ≤ 1 ∧ |lamSeq n * (1 - a)| < ε / 2 := by
    have h1 : ∀ᶠ n in atTop, |lamSeq n| < 1 := by
      have := hlam.abs
      simpa using this.eventually (gt_mem_nhds (by norm_num : (|(0 : ℝ)|) < 1))
    have h2 : Tendsto (fun n => |lamSeq n * (1 - a)|) atTop (𝓝 0) := by
      simpa using (hlam.mul_const (1 - a)).abs
    filter_upwards [h1, h2.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))]
      with n hn1 hn2
    exact ⟨hn1.le, hn2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hm (ε / 4) (by linarith))
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hsmall] with n hn
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, shrinkToward_apply, equalShares, unitCharge,
    mul_one] at hω ⊢
  have hdecomp : (1 - lamSeq n) * mhat n ω R p + lamSeq n - a =
      (1 - lamSeq n) * (mhat n ω R p - a) + lamSeq n * (1 - a) := by ring
  rw [hdecomp] at hω
  have hle : |(1 - lamSeq n) * (mhat n ω R p - a)| ≤ 2 * |mhat n ω R p - a| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |1 - lamSeq n| ≤ |(1 : ℝ)| + |lamSeq n| := abs_sub _ _
      _ ≤ 2 := by rw [abs_one]; linarith [hn.1]
  have htri := abs_add_le ((1 - lamSeq n) * (mhat n ω R p - a)) (lamSeq n * (1 - a))
  linarith [hn.2]

omit [DecidableEq V] in
/-- **Consistency of the shrunk estimators.** With `λ_{sh,n} → 0` the shrink toward equal shares of
a convergent estimator sequence converges to the same limit, pathwise and in measure; at a fixed
`λ_sh` it converges to `(1 − λ_sh)·m_true + λ_sh`. -/
theorem shrinkToward_equalShares_consistent (G : Skeleton V) (mstar : G.ProdFun) :
    (∀ (mhat : ℕ → G.ProdFun) (lamSeq : ℕ → ℝ),
      (∀ R (p : G.Production R), Tendsto (fun n => mhat n R p) atTop (𝓝 (mstar R p))) →
      Tendsto lamSeq atTop (𝓝 0) →
      ∀ R (p : G.Production R), Tendsto (fun n => G.shrinkToward G.equalShares (lamSeq n) (mhat n) R
          p)
        atTop (𝓝 (mstar R p))) ∧
    (∀ (mhat : ℕ → G.ProdFun) (lam : ℝ),
      (∀ R (p : G.Production R), Tendsto (fun n => mhat n R p) atTop (𝓝 (mstar R p))) →
      ∀ R (p : G.Production R), Tendsto (fun n => G.shrinkToward G.equalShares lam (mhat n) R p)
        atTop (𝓝 ((1 - lam) * mstar R p + lam))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (mhat : ℕ → Ω → G.ProdFun)
      (lamSeq : ℕ → ℝ),
      (∀ R (p : G.Production R), TendstoInMeasure P (fun n ω => mhat n ω R p) atTop
        (fun _ => mstar R p)) →
      Tendsto lamSeq atTop (𝓝 0) →
      ∀ R (p : G.Production R), TendstoInMeasure P
        (fun n ω => G.shrinkToward G.equalShares (lamSeq n) (mhat n ω) R p) atTop
        (fun _ => mstar R p)) := by
  refine ⟨fun mhat lamSeq hm hlam R p => ShrinkEstimator.tendsto_shrink (hm R p) hlam,
    fun mhat lam hm R p => ?_, fun P mhat lamSeq hm hlam R p =>
      tendstoInMeasure_shrinkToward_equalShares G P (hm R p) hlam⟩
  have h := ((hm R p).const_mul (1 - lam)).add_const lam
  simpa only [shrinkToward_apply, equalShares, unitCharge, mul_one] using h

/-- **The leak margin at the equal shares dominates the charge-free margin** on a productive
skeleton: `δ_ret(λ_sh/n_max) ≤ δ_ret(λ_sh·m^wit_𝟙)` for `λ_sh ∈ [0, 1]`. Here `δ_ret` is the
retirement margin, `n_max` the largest out-degree and `m^wit_𝟙` the witness share of the equal
shares `𝟙`. -/
theorem retirementMargin_le_adaptMargin_equalShares {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (hG : G.Productive) {lam : ℝ}
    (hlam0 : (0 : ℝ) ≤ lam) (hlam1 : lam ≤ (1 : ℝ)) : PricedGrammars.retirementMargin V
    (lam / (↑G.maxDeg : ℝ)) ≤ G.adaptMargin G.equalShares lam := by
  have hθ := inv_maxDeg_le_witnessShare G hG
  have hθ1 := witnessShare_le_one G isShareVector_equalShares
  have h0 : 0 ≤ lam / (G.maxDeg : ℝ) := div_nonneg hlam0 (Nat.cast_nonneg _)
  have hlow : lam / G.maxDeg ≤ lam * G.witnessShare G.equalShares := by
    calc lam / G.maxDeg = lam * (1 / (G.maxDeg : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hθ hlam0
  have hup : lam * G.witnessShare G.equalShares ≤ 1 := by
    have hθ0 : 0 ≤ G.witnessShare G.equalShares := le_trans (by positivity) hθ
    nlinarith
  rw [adaptMargin, retirementMargin, retirementMargin]
  exact sub_le_sub_left (leakBound_anti h0 hlow hup _) 1

end ShrinkMargins

end PricedGrammars
