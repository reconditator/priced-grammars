/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.Variance
public import PricedGrammars.DerivationLaw.Moments.VarianceReal
import PricedGrammars.Classical.Combinatorics.FinCardSum

/-!
# The covariance of two accumulated charges

The bilinear companion of `PricedGrammars.DerivationLaw.Moments.Variance` and
`PricedGrammars.DerivationLaw.Moments.VarianceReal`.
Two charge functions `r` and `r'` accumulate along the *same* random complete
derivation, giving two correlated real random variables `X_R` and `X'_R`; this file
derives the affine system their covariance satisfies, `C = d_C + M·C` with source
`Skeleton.covSource`.

## Main definitions

* `crossMoment` — `𝔼[X_R·X'_R]` in `ℝ≥0∞`.
* `derivCov` — the covariance of the two accumulated charges over `ℝ`.

## Main results

* `crossMoment_recursion` — under `IsSubcritical L`, at a rule, the affine system
  the cross moment satisfies, stated additively in `ℝ≥0∞`.
* `crossMoment_le_add` — for every law, `𝔼[X·X'] ≤ 𝔼[X²] + 𝔼[X'²]`;
  `crossMoment_ne_top_of_secondMoment` — the cross moment is finite when both second
  moments are.
* The generic off-diagonal-sum rewrite over a finite index type — the off-diagonal double sum
  plus the diagonal is the product of the two sums, `Finset.sum_offDiag_add_diag_mul` — is proved in
  `PricedGrammars.Classical.Combinatorics.FinCardSum`.
* `toReal_crossMoment_add_sum_eq`, `derivCov_eq_covSource_add_sum` — the systems over `ℝ`,
  under `IsSubcritical L`, finite charges (`r T p ≠ ⊤`, `r' T p ≠ ⊤`), finite first moments
  of both charges and a finite cross moment at every rule; the second is the covariance
  system `C = d_C + M·C` with source `Skeleton.covSource` and mean matrix
  `G.meanMatrix (prodProb L)`.

## Modeling decisions

* Two nonnegative per-production charges `r`, `r'` (valued in `ℝ≥0∞`) accumulate along the same
  complete derivation; `crossMoment` is the `derivMass L`-sum of the product of the two accumulated
  charges, in `ℝ≥0∞`, and `derivCov` is its `toReal` minus the product of the real first
  moments.
* `crossMoment_recursion` is stated additively, since `ℝ≥0∞` truncates
  subtraction: the `∑ T, M R T · m(T)·m'(T)` on the left is the diagonal that the
  off-diagonal cross terms are missing. It is the polarization of
  `secondMoment_recursion`.
* The offspring law `L` is an arbitrary input; the real-valued systems are phrased through
  `prodProb L`, the real production probabilities of `L`, and `statReal`.
* `derivCov` takes `toReal` of `ℝ≥0∞` quantities, so it is meaningful only under the
  finiteness hypotheses the transfer theorems carry (a `⊤` would be read as `0`).

## Scope

* Every identity over `ℝ` is conditional on subcriticality and on the finiteness of the
  charges, first moments and cross moment, all taken as hypotheses. This file reduces
  cross-moment finiteness to finiteness of the two second moments
  (`crossMoment_ne_top_of_secondMoment`); it proves no finiteness of the first or second
  moments themselves.
* The covariance system is an identity the covariance satisfies; this file does not solve
  it, nor identify the covariance with a Neumann-series solution.
* Only covariances of two accumulated charges along one derivation are treated; no limit theorem
  or concentration bound is stated.

## Tags

branching process, covariance, cross moment, accumulated charge, mean matrix
-/

@[expose] public section

open scoped ENNReal Matrix
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The expected product of two accumulated charges, `𝔼[X_R·X'_R]`. -/
noncomputable def crossMoment (L : ProperLaw G)
    (r r' : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, derivMass L w * (derivAccum r w * derivAccum r' w)

/-! ### The four pieces of the cross moment

`X = a + A` and `X' = a' + A'`, with `a` the root's own charge and `A` the
offspring's contribution. The product expands into four terms; the last is where
independence of distinct subtrees enters, through `tsum_weight_pair`. -/

/-- The two roots' own contribution: `𝔼[derivMass · r_p · r'_p]`. Here `L` is subcritical. -/
lemma tsum_weight_nodeStat_mul (L : ProperLaw G) (hsub : IsSubcritical L)
    (r r' : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} :
    (∑' w : G.Derivation R,
        derivMass L w * (nodeStat r w 0 * nodeStat r' w 0))
      = ∑ p : G.Production R, L.productionLaw R p * (r R p * r' R p) := by
  rw [tsum_weight_node L (fun w => nodeStat r w 0 * nodeStat r' w 0)
    (fun p _ => r R p * r' R p) (fun _ _ => rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.tsum_mul_right, tsum_weight_offspring L hsub p, one_mul]

/-- The mixed term `𝔼[derivMass · r_p · A′]`: one distinguished child. Here `L` is subcritical. -/
lemma tsum_weight_nodeStat_offspringAccum_mul (L : ProperLaw G)
    (hsub : IsSubcritical L) (r r' : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    :
    (∑' w : G.Derivation R,
        derivMass L w * (nodeStat r w 0 * offspringAccum r' w))
      = ∑ p : G.Production R, L.productionLaw R p *
          (r R p * ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r' T) := by
  rw [tsum_weight_node L (fun w => nodeStat r w 0 * offspringAccum r' w)
    (fun p c => r R p * ∑ y, derivAccum r' (c y)) (fun _ _ => rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have e1 : ∀ c : (x : (Σ U : V, Fin (G.mult R p U))) → G.Derivation x.fst,
      (∏ z, derivMass L (c z)) * (r R p * ∑ y, derivAccum r' (c y))
        = r R p * ∑ y, (∏ z, derivMass L (c z)) * derivAccum r' (c y) := by
    intro c
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [tsum_congr e1, ENNReal.tsum_mul_left, tsum_finsetSum]
  congr 1
  rw [Finset.sum_congr rfl fun y _ =>
    tsum_weight_single L hsub p (fun _ w => derivAccum r' w) y]
  exact sum_sigma_mult p (fun T => firstMoment L r' T)

/-- The product of the offspring's contributions `𝔼[derivMass · A·A′]`, split into its diagonal (the
mean matrix against the cross moment) and its off-diagonal (which factors, by independence of
distinct subtrees). Here `L` is subcritical. -/
lemma tsum_weight_offspringAccum_mul (L : ProperLaw G) (hsub : IsSubcritical L)
    (r r' : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} :
    (∑' w : G.Derivation R,
        derivMass L w * (offspringAccum r w * offspringAccum r' w))
      = ∑ p : G.Production R, L.productionLaw R p *
          (∑ T : V, (G.mult R p T : ℝ≥0∞) * crossMoment L r r' T
            + ∑ y : (Σ U : V, Fin (G.mult R p U)),
                ∑ y' ∈ Finset.univ.erase y,
                  firstMoment L r y.1 * firstMoment L r' y'.1) := by
  classical
  rw [tsum_weight_node L (fun w => offspringAccum r w * offspringAccum r' w)
    (fun p c => (∑ y, derivAccum r (c y)) * ∑ y', derivAccum r' (c y'))
    (fun _ _ => rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  -- expand the product into a diagonal term and an off-diagonal sum
  have e1 : ∀ c : (x : (Σ U : V, Fin (G.mult R p U))) → G.Derivation x.fst,
      (∏ z, derivMass L (c z))
          * ((∑ y, derivAccum r (c y)) * ∑ y', derivAccum r' (c y'))
        = ∑ y, ((∏ z, derivMass L (c z)) * (derivAccum r (c y) * derivAccum r' (c y))
            + ∑ y' ∈ Finset.univ.erase y,
                (∏ z, derivMass L (c z))
                  * (derivAccum r (c y) * derivAccum r' (c y'))) := by
    intro c
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
  rw [tsum_congr e1, tsum_finsetSum]
  have e2 : ∀ y : (Σ U : V, Fin (G.mult R p U)),
      (∑' c : (x : (Σ U : V, Fin (G.mult R p U))) → G.Derivation x.fst,
        ((∏ z, derivMass L (c z)) * (derivAccum r (c y) * derivAccum r' (c y))
          + ∑ y' ∈ Finset.univ.erase y,
              (∏ z, derivMass L (c z))
                * (derivAccum r (c y) * derivAccum r' (c y'))))
        = crossMoment L r r' y.1
          + ∑ y' ∈ Finset.univ.erase y,
              firstMoment L r y.1 * firstMoment L r' y'.1 := by
    intro y
    rw [ENNReal.tsum_add, tsum_finsetSum]
    congr 1
    · exact tsum_weight_single L hsub p
        (fun _ w => derivAccum r w * derivAccum r' w) y
    · refine Finset.sum_congr rfl fun y' hy' => ?_
      have hne : y ≠ y' := fun e => (Finset.mem_erase.mp hy').1 e.symm
      exact tsum_weight_pair L hsub p (fun _ w => derivAccum r w)
        (fun _ w => derivAccum r' w) y y' hne
  rw [Finset.sum_congr rfl fun y _ => e2 y, Finset.sum_add_distrib]
  congr 1
  exact sum_sigma_mult p (fun T => crossMoment L r r' T)

/-! ### Reassembly -/

/-- In `[0, ∞]`, where `OD + DP = Y·Y'`, the terms `e·aa'`, `e·aY'`, `e·a'Y`, `e·(SM + OD)` and
`e·DP` add up to `e·(a + Y)(a' + Y') + e·SM`. -/
lemma add_eq_add_of_add_eq_mul (e a a' Y Y' SM OD DP : ℝ≥0∞) (hOD : OD + DP = Y * Y') :
    e * (a * a') + e * (a * Y') + e * (a' * Y) + e * (SM + OD) + e * DP
      = e * ((a + Y) * (a' + Y')) + e * SM := by
  have h2 : (a + Y) * (a' + Y') = a * a' + a * Y' + a' * Y + (OD + DP) := by
    rw [hOD]; ring
  rw [h2]; ring

/-- **The cross-moment system.** Stated additively, since `ℝ≥0∞` truncates subtraction: the `∑ T, M
R T · m(T)·m'(T)` on the left is the diagonal that the off-diagonal cross terms are missing.
Specializing `r' = r` recovers `secondMoment_recursion`. Here `L` is subcritical. -/
theorem crossMoment_recursion (L : ProperLaw G) (hsub : IsSubcritical L)
    (r r' : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} :
    crossMoment L r r' R
        + ∑ T : V, lawMeanMatrix L R T
            * (firstMoment L r T * firstMoment L r' T)
      = ∑ p : G.Production R, L.productionLaw R p
          * ((r R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T)
            * (r' R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r' T))
        + ∑ T : V, lawMeanMatrix L R T * crossMoment L r r' T := by
  classical
  have hsplit : ∀ w : G.Derivation R,
      derivMass L w * (derivAccum r w * derivAccum r' w)
        = derivMass L w * (nodeStat r w 0 * nodeStat r' w 0)
          + derivMass L w * (nodeStat r w 0 * offspringAccum r' w)
          + derivMass L w * (nodeStat r' w 0 * offspringAccum r w)
          + derivMass L w * (offspringAccum r w * offspringAccum r' w) := by
    intro w
    rw [derivAccum_eq r w, derivAccum_eq r' w]
    ring
  rw [crossMoment, tsum_congr hsplit, ENNReal.tsum_add, ENNReal.tsum_add,
    ENNReal.tsum_add,
    tsum_weight_nodeStat_mul L hsub r r',
    tsum_weight_nodeStat_offspringAccum_mul L hsub r r',
    tsum_weight_nodeStat_offspringAccum_mul L hsub r' r,
    tsum_weight_offspringAccum_mul L hsub r r',
    ← sum_productionLaw_mul_sum L
      (fun T => firstMoment L r T * firstMoment L r' T),
    ← sum_productionLaw_mul_sum L (fun T => crossMoment L r r' T),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hS : (∑ y : (Σ U : V, Fin (G.mult R p U)), firstMoment L r y.1)
      = ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T := sum_sigma_mult p _
  have hS' : (∑ y : (Σ U : V, Fin (G.mult R p U)), firstMoment L r' y.1)
      = ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r' T := sum_sigma_mult p _
  have hd : (∑ T : V, (G.mult R p T : ℝ≥0∞)
        * (firstMoment L r T * firstMoment L r' T))
      = ∑ y : (Σ U : V, Fin (G.mult R p U)),
          firstMoment L r y.1 * firstMoment L r' y.1 :=
    (sum_sigma_mult p (fun T => firstMoment L r T * firstMoment L r' T)).symm
  rw [hd, ← hS, ← hS']
  exact add_eq_add_of_add_eq_mul _ _ _ _ _ _ _ _
    (Finset.sum_offDiag_add_diag_mul
      (fun y : (Σ U : V, Fin (G.mult R p U)) => firstMoment L r y.1)
      (fun y => firstMoment L r' y.1))

/-! ### Finiteness

The cross moment needs BOTH charges' second moments finite; `a·b ≤ a² + b²`
does the rest. -/

/-- `a·b ≤ a² + b²` in `ℝ≥0∞`, where the usual `(a − b)² ≥ 0` argument is
unavailable: compare `a·b` against the square of the larger. -/
lemma mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with hab | hab
  · calc a * b ≤ b * b := mul_le_mul' hab le_rfl
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := mul_le_mul' le_rfl hab
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

omit [DecidableEq V] in
/-- The cross moment is dominated by the sum of the two second moments. -/
theorem crossMoment_le_add (L : ProperLaw G)
    (r r' : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) :
    crossMoment L r r' R ≤ secondMoment L r R + secondMoment L r' R := by
  rw [crossMoment, secondMoment, secondMoment, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun w => ?_
  rw [← mul_add]
  exact mul_le_mul' le_rfl (mul_le_sq_add_sq _ _)

omit [DecidableEq V] in
/-- **The cross moment is finite** as soon as both second moments are. -/
theorem crossMoment_ne_top_of_secondMoment (L : ProperLaw G)
    (r r' : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    (hq : secondMoment L r R ≠ ⊤) (hq' : secondMoment L r' R ≠ ⊤) :
    crossMoment L r r' R ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hq, hq'⟩)
    (crossMoment_le_add L r r' R)

/-! ### The covariance over `ℝ` -/

section Transfer
variable (L : ProperLaw G) (r r' : ∀ T : V, G.Production T → ℝ≥0∞)

/-- The covariance of the two accumulated charges. JUNK VALUE: an infinite moment enters as `0`. -/
noncomputable def derivCov : V → ℝ :=
  fun R => (crossMoment L r r' R).toReal - firstMomentReal L r R * firstMomentReal L r' R

variable (hr : ∀ T p, r T p ≠ ⊤) (hr' : ∀ T p, r' T p ≠ ⊤)
variable (hm : ∀ T, firstMoment L r T ≠ ⊤) (hm' : ∀ T, firstMoment L r' T ≠ ⊤)
variable (hc : ∀ T, crossMoment L r r' T ≠ ⊤)

include hr hr' hm hm' hc in
/-- **The cross-moment system over `ℝ`.** Here `L` is subcritical, the statistics `r` and `r'` take
finite values, and their first moments and cross moment are finite at every rule. -/
lemma toReal_crossMoment_add_sum_eq (hsub : IsSubcritical L) {R : V} :
    (crossMoment L r r' R).toReal
        + ∑ T : V, G.meanMatrix (prodProb L) R T
            * (firstMomentReal L r T * firstMomentReal L r' T)
      = (∑ p : G.Production R, prodProb L R p
            * (G.prodCharge (statReal r) (firstMomentReal L r) p
              * G.prodCharge (statReal r') (firstMomentReal L r') p))
        + ∑ T : V, G.meanMatrix (prodProb L) R T
            * (crossMoment L r r' T).toReal := by
  have h1 : ∀ T : V, lawMeanMatrix L R T
      * (firstMoment L r T * firstMoment L r' T) ≠ ⊤ := fun T =>
    ENNReal.mul_ne_top (lawMeanMatrix_ne_top L R T)
      (ENNReal.mul_ne_top (hm T) (hm' T))
  have h2 : (∑ T : V, lawMeanMatrix L R T
      * (firstMoment L r T * firstMoment L r' T)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun T _ => (h1 T).lt_top).ne
  have h3 : ∀ p : G.Production R, L.productionLaw R p
      * ((r R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T)
        * (r' R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r' T))
        ≠ ⊤ :=
    fun p => ENNReal.mul_ne_top (PMF.apply_ne_top (L.productionLaw R) p)
      (ENNReal.mul_ne_top (prodChargeE_ne_top L r hr hm R p)
        (prodChargeE_ne_top L r' hr' hm' R p))
  have h4 : (∑ p : G.Production R, L.productionLaw R p
      * ((r R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T)
        * (r' R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r' T)))
        ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun p _ => (h3 p).lt_top).ne
  have h5 : ∀ T : V, lawMeanMatrix L R T * crossMoment L r r' T ≠ ⊤ := fun T =>
    ENNReal.mul_ne_top (lawMeanMatrix_ne_top L R T) (hc T)
  have h6 : (∑ T : V, lawMeanMatrix L R T * crossMoment L r r' T) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun T _ => (h5 T).lt_top).ne
  have key := congrArg ENNReal.toReal (crossMoment_recursion L hsub r r' (R := R))
  rw [ENNReal.toReal_add (hc R) h2, ENNReal.toReal_add h4 h6,
    ENNReal.toReal_sum (fun T _ => h1 T), ENNReal.toReal_sum (fun p _ => h3 p),
    ENNReal.toReal_sum (fun T _ => h5 T)] at key
  simp only [ENNReal.toReal_mul, toReal_lawMeanMatrix, ← prodProb_eq_toReal,
    toReal_prodChargeE L r hr hm, toReal_prodChargeE L r' hr' hm'] at key
  exact key

include hr hr' hm hm' hc in
/-- **The covariance system.** `C = d_C + M·C`, with `C = 𝔼[X·X'] − 𝔼[X]·𝔼[X']`. Here `L` is
subcritical, the statistics `r` and `r'` take finite values, and their first moments and cross
moment are finite at every rule. -/
theorem derivCov_eq_covSource_add_sum (hsub : IsSubcritical L) (R : V) :
    derivCov L r r' R
      = G.covSource (prodProb L) (statReal r) (statReal r')
          (firstMomentReal L r) (firstMomentReal L r') R
        + ∑ T : V, G.meanMatrix (prodProb L) R T * derivCov L r r' T := by
  have hcs := toReal_crossMoment_add_sum_eq L r r' hr hr' hm hm' hc hsub (R := R)
  have hms := firstMomentReal_eq_sum_prodCharge L r hr hm hsub (R := R)
  have hms' := firstMomentReal_eq_sum_prodCharge L r' hr' hm' hsub (R := R)
  have hvs : G.covSource (prodProb L) (statReal r) (statReal r')
        (firstMomentReal L r) (firstMomentReal L r') R
      = (∑ p : G.Production R, prodProb L R p
          * (G.prodCharge (statReal r) (firstMomentReal L r) p
            * G.prodCharge (statReal r') (firstMomentReal L r') p))
        - firstMomentReal L r R * firstMomentReal L r' R := by
    rw [Skeleton.covSource, ← hms, ← hms']
  have hsplit : ∑ T : V, G.meanMatrix (prodProb L) R T * derivCov L r r' T
      = (∑ T : V, G.meanMatrix (prodProb L) R T
            * (crossMoment L r r' T).toReal)
        - ∑ T : V, G.meanMatrix (prodProb L) R T
            * (firstMomentReal L r T * firstMomentReal L r' T) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun T _ => by rw [derivCov, mul_sub]
  rw [derivCov, hvs, hsplit]
  linarith [hcs]

end Transfer

end PricedGrammars.DerivationLaw
