/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DialLimit
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Pricing.CriticalClassWallDecidable
import PricedGrammars.Classical.NonnegKernel.HalfLineKernelRates
import PricedGrammars.Countable.FiniteSkeletonChart
import PricedGrammars.Countable.FiniteSkeletonReach
import PricedGrammars.Pricing.PoleLimit

/-!
# The dial limit on a cyclic component of largest block radius of a finite skeleton

A finite skeleton is read as a countable skeleton (`Skeleton.toCountableSkeleton`), a positive
charge as a charge of it (`Skeleton.toCountableCharge`), and a proper law as a law of it
(`Skeleton.toProperLaw`). This module shows that, where the law is strictly positive, at every rule
of a cyclic component `C` whose block radius is the real spectral radius `ρ(M_Q)` of the mean
matrix, the dial limit at the rule (`CountableSkeleton.IsDialLimitAt`: the dial limit set at the
rule is one point) exists and is the share vector `m^sb_C(Q)` of the size-biased production law,
read as `m ↦ m / n_R` (`Skeleton.toCountableShares`). Where a proper strictly positive law of
spectral radius at most one sits on the wall at `C` (`Skeleton.SitsOnWallAt`, block radius one), the
global rate at each rule of `C` is one. On codes of finite grammars with rational laws, where the
law sits on the wall at the listed rules (a decidable predicate), the dial limit at each listed rule
is a rational vector read from the code.

## Main results

* `Skeleton.globalRate_toProperLaw_of_mem` — at a proper strictly positive law, at
  a rule of a cyclic component whose block radius is `ρ(M_Q)`, the global rate is `ρ(M_Q)`.
* `Skeleton.isDialLimitAt_toCountableSkeleton_of_mem` — at a positive charge and a
  proper strictly positive law, at every rule `R` of a cyclic component `C` whose block radius is
  `ρ(M_Q)`, the dial limit at `R` is `m^sb_C(Q)` at `R` read as `m ↦ m / n_R`.
* `Skeleton.isDialLimitAt_toCountableSkeleton_of_sitsOnWallAt` — at a positive charge, where a
  proper strictly positive law of real spectral radius at most one sits on the wall at `C`, at every
  rule of `C` the global rate is one and the dial limit is `m^sb_C(Q)` read as above.
* `LawCode.exists_rat_isDialLimitAt_of_sitsOnWall` — on a code passing the row check, where its
  law sits on the wall at the listed rules `L`, a rational vector `u` positive on `L` and fixed by
  the block gives the dial limit at each `i ∈ L`, at every positive charge, as the rational
  `q_p·(Σ_{j∈L} c_p(j)·u(j))/u(i)`.

## Modeling decisions

* The countable skeleton, charge, law and shares are the library's readings of the finite ones
  (`Skeleton.toCountableSkeleton`, `Skeleton.toCountableCharge`, `Skeleton.toProperLaw`,
  `Skeleton.toCountableShares`); the countable read-off is normalised per production, so the
  finite share vector `m` is read as `m / n_R`, the same reading as for the exact read-off
  (`Skeleton.chartInv_toCountableSkeleton`).
* Above the spectral radius the countable read-off at share scale `t` is the countable reading of
  the finite read-off at `t` (`Skeleton.shareScaleReadOff_toCountableSkeleton`); the dial limit is
  read through it.
* No productivity and no criticality is assumed by the first two results: the wall of a cyclic
  component of maximal block radius sits at share scale `ρ(M_Q)`, whatever that radius; the
  critical case is the case `ρ(M_Q) = 1`. The finite limit used is
  `Skeleton.tendsto_shareScaleReadOff_sizeBiasedShares`.
* On codes, the skeleton is formed under the row check (`LawCode.NoEmptyRow`); the law is finishing
  (`LawCode.IsFinishingLaw`), which supplies properness, strict positivity and radius at most one;
  the rational vector `u` is the one of `LawCode.exists_rat_sizeBiasedShares_eq`.

## Scope

* The dial limit is identified here only at the rules of a cyclic component whose block radius is
  `ρ(M_Q)`; at the other rules (those of components of smaller block radius, whether or not they
  reach such a component) the global rate and the dial limit set are not computed here.
* The rational vector `u` of `LawCode.exists_rat_isDialLimitAt_of_sitsOnWall` is shown to exist;
  a computable function from codes to `u` is not given here.

## Tags

wall, dial limit, size-biased shares, global rate, countable skeleton, finite skeleton, law code
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The global rate at a dominant component is the spectral radius.** On a skeleton,
at a proper strictly positive law, at a rule of a cyclic component `C` whose block radius
is the real spectral radius `ρ(M_Q)`, the global rate of the law read on the countable skeleton
is `ρ(M_Q)`: the row sums of `M_Q^n` grow at most like `ρ(M_Q)^n`, and a right Perron vector of
the block keeps them at least a positive multiple of `ρ(M_Q)^n`. -/
theorem globalRate_toProperLaw_of_mem {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hCρ : (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q).realRadius) {R : V}
    (hR : R ∈ C) :
    (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQp).rows R =
      ENNReal.ofReal (G.meanMatrix Q).realRadius := by
  set M := G.meanMatrix Q with hMdef
  set ρ := M.realRadius with hρdef
  have hM : ∀ i j, 0 ≤ M i j := G.meanMatrix_nonneg hQp.1
  have hK : (G.toCountableSkeleton).meanMatrix (G.toProperLaw Q hQp).rows =
      NonnegKernel.ofMatrix M := by
    rw [rows_toProperLaw]; exact meanMatrix_toCountableSkeleton hQp.1
  refine le_antisymm ?_ ?_
  · calc (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQp).rows R
        ≤ (G.toCountableSkeleton).boundedSpectralRadius (G.toProperLaw Q hQp).rows :=
          NonnegKernel.rowGrowthRate_le_boundedSpectralRadius _ R
      _ = ENNReal.ofReal ρ := by
          rw [rows_toProperLaw]; exact boundedSpectralRadius_toCountableSkeleton hQp.1
  · obtain ⟨v, hv⟩ := exists_isRightPerronVectorOn hQ hC
    have hmono : ∀ (A : Matrix V V ℝ), (∀ i j, 0 ≤ A i j) → ∀ x y : V → ℝ, (∀ S, x S ≤ y S) →
        ∀ S, (A *ᵥ x) S ≤ (A *ᵥ y) S := fun A hA x y hxy S =>
      Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hxy T) (hA S T)
    set w : V → ℝ := fun S => if S ∈ C then v S else 0 with hwdef
    have hw0 : ∀ S, 0 ≤ w S := fun S => by
      simp only [hwdef]; split_ifs with h
      · exact (hv.1 S h).le
      · exact le_rfl
    have hMw : ∀ S, ρ * w S ≤ (M *ᵥ w) S := fun S => by
      by_cases hS : S ∈ C
      · have h1 : (M *ᵥ w) S = ∑ T ∈ C, M S T * v T := by
          simp only [Matrix.mulVec, dotProduct, hwdef, mul_ite, mul_zero]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1, hv.2 S hS, hCρ]
        simp [hwdef, hS]
      · have h1 : w S = 0 := by simp [hwdef, hS]
        rw [h1, mul_zero]
        exact Finset.sum_nonneg fun T _ => mul_nonneg (hM S T) (hw0 T)
    have hpow : ∀ n : ℕ, ∀ S, ρ ^ n * w S ≤ (M ^ n *ᵥ w) S := by
      intro n
      induction n with
      | zero => intro S; simp
      | succ n ih =>
        intro S
        have h1 := hmono M hM (fun T => ρ ^ n * w T) (M ^ n *ᵥ w) ih S
        have h2 : (M *ᵥ fun T => ρ ^ n * w T) S = ρ ^ n * (M *ᵥ w) S := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ => by ring
        rw [pow_succ' M n, ← Matrix.mulVec_mulVec]
        have hρ0 : 0 ≤ ρ := Matrix.realRadius_nonneg _
        calc ρ ^ (n + 1) * w S = ρ ^ n * (ρ * w S) := by ring
          _ ≤ ρ ^ n * (M *ᵥ w) S := mul_le_mul_of_nonneg_left (hMw S) (pow_nonneg hρ0 n)
          _ ≤ _ := h2 ▸ h1
    set B : ℝ := ∑ T ∈ C, v T with hBdef
    have hvR := hv.1 R hR
    have hB : 0 < B := Finset.sum_pos (fun T hT => hv.1 T hT) ⟨R, hR⟩
    have hwB : ∀ S, w S ≤ B := fun S => by
      by_cases hS : S ∈ C
      · simp only [hwdef, if_pos hS]
        exact Finset.single_le_sum (fun T hT => (hv.1 T hT).le) hS
      · simp only [hwdef, if_neg hS]; exact hB.le
    have hreal : ∀ n : ℕ, v R / B * ρ ^ n ≤ (M ^ n *ᵥ fun _ => (1 : ℝ)) R := by
      intro n
      have hMn : ∀ i j, 0 ≤ (M ^ n) i j := Matrix.pow_apply_nonneg hM n
      have h1 := hpow n R
      have h2 := hmono (M ^ n) hMn w (fun _ => B) hwB R
      have h3 : (M ^ n *ᵥ fun _ => B) R = B * (M ^ n *ᵥ fun _ => (1 : ℝ)) R := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_one]
        exact Finset.sum_congr rfl fun T _ => mul_comm _ _
      have hwR : w R = v R := by simp [hwdef, hR]
      rw [hwR] at h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm _ B, ← h3, mul_comm]
      exact h1.trans h2
    refine NonnegKernel.le_rowGrowthRate_of_forall_le
      (c := ENNReal.ofReal (v R / B)) (ENNReal.ofReal_pos.2 (div_pos hvR hB)).ne'
      ENNReal.ofReal_ne_top fun n => ?_
    rw [hK, NonnegKernel.ofMatrix_pow hM n,
      show (fun _ => (1 : ℝ≥0∞)) = fun j : V => ENNReal.ofReal ((fun _ => (1 : ℝ)) j) by simp,
      NonnegKernel.ofMatrix_smul (Matrix.pow_apply_nonneg hM n) (fun _ => zero_le_one),
      ← ENNReal.ofReal_pow (Matrix.realRadius_nonneg _),
      ← ENNReal.ofReal_mul (div_pos hvR hB).le]
    exact ENNReal.ofReal_le_ofReal (hreal n)

/-- **On a finite skeleton the dial limit is the size-biased share vector.** On a skeleton,
at a positive charge and a proper strictly positive law, at every rule `R` of a cyclic
component `C` whose block radius is the real spectral radius `ρ(M_Q)`: on the skeleton read as a
countable skeleton, the dial limit at `R` exists and is the share vector `m^sb_C(Q)` of the
size-biased production law at `R`, read as `m ↦ m / n_R` (`Skeleton.toCountableShares`). The global
rate at `R` is `ρ(M_Q)` (`Skeleton.globalRate_toProperLaw_of_mem`), the countable read-off above it
is the finite one (`Skeleton.shareScaleReadOff_toCountableSkeleton`), and the finite read-off tends
to `m^sb_C(Q)` as `𝔰 ↓ ρ(M_Q)` (`Skeleton.tendsto_shareScaleReadOff_sizeBiasedShares`). -/
theorem isDialLimitAt_toCountableSkeleton_of_mem {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hCρ : (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q).realRadius) {R : V}
    (hR : R ∈ C) :
    (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ) (G.toProperLaw Q hQp)
      R (G.toCountableShares (G.sizeBiasedShares Q C) R) := by
  set ρ := (G.meanMatrix Q).realRadius with hρdef
  have hrate := globalRate_toProperLaw_of_mem hQp hQ hC hCρ hR
  have hρ0 : 0 < ρ := hCρ ▸ componentRadius_meanMatrix_pos hQ hC
  rw [CountableSkeleton.isDialLimitAt_iff_tendsto _ (hrate ▸ ENNReal.ofReal_ne_top), hrate,
    tendsto_pi_nhds]
  intro p
  have hIoo : Set.Ioo (ENNReal.ofReal ρ) ⊤ ∈ 𝓝[>] ENNReal.ofReal ρ :=
    Ioo_mem_nhdsGT ENNReal.ofReal_lt_top
  have hlt : ∀ s ∈ Set.Ioo (ENNReal.ofReal ρ) ⊤, ρ < s.toReal := fun s hs =>
    (ENNReal.ofReal_lt_iff_lt_toReal hρ0.le hs.2.ne).1 hs.1
  have htoReal : Tendsto ENNReal.toReal (𝓝[>] ENNReal.ofReal ρ) (𝓝[>] ρ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset hIoo fun s hs => hlt s hs⟩
    have h := (ENNReal.tendsto_toReal (ENNReal.ofReal_ne_top (r := ρ))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (ENNReal.ofReal ρ)))
    rwa [ENNReal.toReal_ofReal hρ0.le] at h
  have hfin := tendsto_shareScaleReadOff_sizeBiasedShares G γ hγ Q hQp hQ C hC hCρ R hR p
  have hlim := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal (hfin.comp htoReal))
    (b := (G.n R : ℝ≥0∞)) (Or.inr (Nat.cast_ne_zero.2 (G.n_ne_zero R)))
  refine hlim.congr' (mem_of_superset hIoo fun s hs => ?_)
  have h := shareScaleReadOff_toCountableSkeleton (fun T q => (hγ T q).le) hQp (hlt s hs)
  rw [ENNReal.ofReal_toReal hs.2.ne] at h
  change _ = (G.toCountableSkeleton).shareScaleReadOff (G.toCountableCharge γ) s
    (G.toProperLaw Q hQp) R p
  rw [h]
  rfl

/-- **Where a law sits on the wall, the dial limit is the size-biased share vector.**
On a skeleton, at a positive charge and a proper strictly positive law of real
spectral radius at most one that sits on the wall at `C` (`Skeleton.SitsOnWallAt`): at every rule
`R ∈ C`, the global rate of the law read on the countable skeleton is one, and the dial limit at
`R` is `m^sb_C(Q)` at `R` read as `m ↦ m / n_R`. -/
theorem isDialLimitAt_toCountableSkeleton_of_sitsOnWallAt {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1) {C : Finset V} (hW : G.SitsOnWallAt Q C) {R : V}
    (hR : R ∈ C) :
    (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQp).rows R = 1 ∧
      (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ)
        (G.toProperLaw Q hQp) R (G.toCountableShares (G.sizeBiasedShares Q C) R) := by
  obtain ⟨⟨hC, hrad⟩, -⟩ := hW
  have hρ1 : (G.meanMatrix Q).realRadius = 1 :=
    le_antisymm hρ (hrad ▸ Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg hQp.1) C)
  have hCρ : (G.meanMatrix Q).componentRadius C = (G.meanMatrix Q).realRadius := hrad.trans hρ1.symm
  refine ⟨?_, isDialLimitAt_toCountableSkeleton_of_mem hγ hQp hQ hC hCρ hR⟩
  rw [globalRate_toProperLaw_of_mem hQp hQ hC hCρ hR, hρ1, ENNReal.ofReal_one]

end Skeleton

namespace LawCode

open RatMatrixCode

/-- **Where a code's law sits on the wall, its dial limit is a rational vector read from the
code.** On a code passing the row check (`LawCode.NoEmptyRow`, under which its skeleton is
formed), if the law of the code is finishing and sits on the wall at the listed rules `L`
(`LawCode.SitsOnWall`, a computable predicate by `LawCode.computablePred_sitsOnWall`), some
rational vector `u`, positive on `L` and fixed by the block of the mean matrix on `L`, gives at
every positive charge and every rule `i ∈ L` the dial limit at `i` of the law read on the countable
skeleton: at the production `p` it is the rational `q_p·(Σ_{j∈L} c_p(j)·u(j))/u(i)`, where `q_p`
is the rational the code names at `p` and `c_p(j)` the number of references of `p` to `j`. -/
theorem exists_rat_isDialLimitAt_of_sitsOnWall {x : LawCode × List ℕ} (hr : NoEmptyRow x.1)
    (h : SitsOnWall x) :
    ∃ u : Fin x.1.length → ℚ, (∀ i ∈ listedSet x.2 x.1.length, 0 < u i) ∧
      (∀ i ∈ listedSet x.2 x.1.length, ∑ j ∈ listedSet x.2 x.1.length,
        (skeleton x.1 hr).meanMatrix (law x.1 hr) i j * (u j : ℝ) = u i) ∧
      ∀ γ : (skeleton x.1 hr).ProdFun, (skeleton x.1 hr).IsPositiveCharge γ →
        ∀ i ∈ listedSet x.2 x.1.length,
          ((skeleton x.1 hr).toCountableSkeleton).IsDialLimitAt
            ((skeleton x.1 hr).toCountableCharge γ)
            ((skeleton x.1 hr).toProperLaw (law x.1 hr)
              h.1.2.1) i
            fun p => ENNReal.ofReal ((prob ((x.1.row i).get p).2 *
              (∑ j ∈ listedSet x.2 x.1.length, ((skeleton x.1 hr).mult i p j : ℚ) * u j) /
                u i : ℚ) : ℝ) := by
  obtain ⟨_, hQp, hQ, hfin⟩ := h.1
  obtain ⟨_, hW⟩ := h.2
  obtain ⟨u, hu0, hufix, hu⟩ := exists_rat_sizeBiasedShares_eq hr h
  refine ⟨u, hu0, hufix, fun γ hγ i hi => ?_⟩
  obtain ⟨-, hρ⟩ :=
    (Skeleton.forall_extinctionVector_eq_one_iff_productive hQp hQ).1 hfin
  have hW := (Skeleton.isDialLimitAt_toCountableSkeleton_of_sitsOnWallAt hγ hQp
    hQ hρ hW hi).2
  convert hW using 1
  funext p
  rw [Skeleton.toCountableShares_apply, hu i hi p]
  have hn : ((skeleton x.1 hr).n i : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 ((skeleton x.1 hr).n_ne_zero i)
  have hcast : (((skeleton x.1 hr).n i * prob ((x.1.row i).get p).2 *
      (∑ j ∈ listedSet x.2 x.1.length, ((skeleton x.1 hr).mult i p j : ℚ) * u j) / u i : ℚ) :
        ℝ) =
      ((skeleton x.1 hr).n i : ℝ) * ((prob ((x.1.row i).get p).2 *
        (∑ j ∈ listedSet x.2 x.1.length, ((skeleton x.1 hr).mult i p j : ℚ) * u j) / u i : ℚ) :
          ℝ) := by
    push_cast; ring
  rw [hcast, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    mul_comm ((skeleton x.1 hr).n i : ℝ≥0∞)]
  exact (ENNReal.mul_div_cancel_right hn (ENNReal.natCast_ne_top _)).symm

end LawCode

end PricedGrammars
