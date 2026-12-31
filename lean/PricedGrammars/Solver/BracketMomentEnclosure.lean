/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Order.BracketRowSpread
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Solver.BracketVisitation
import PricedGrammars.DerivationLaw.Moments.StatisticVarianceSystem
import PricedGrammars.DerivationLaw.Visitation.LawVisitsBridges
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Solver.BracketFunctionalInstances

/-!
# The variance and covariance of a statistic under a bracket of the pricing equation

A subsolution `Γ̄^lo` and a supersolution `Γ̄^hi` of the charge system give row bounds
`P̲ ≤ P ≤ P̄`, and the tree-law visitations `v̲_s`, `v̄_s` of the two bounds enclose the true
visitation `v_s` under a checked vector (`BracketVisitationEnclosure`). This module encloses the
second moments of a statistic `f` of either sign the same way. The variance of the total from `s` is
`Σ_R v_s(R)·d_V(R)` with the variance source `d_V(R) = Var_R(y^f)` of the conditional means
`y^f_p = f_p + Σ_S c_p(S)·φ^f(S)` (`statistic_moment_system`), and the covariance of two totals is
`Σ_R v_s(R)·d_C(R)` with the covariance source `d_C(R) = Cov_R(y^f, y^{f′})`. Given bounds
`μ̲ ≤ φ^f ≤ μ̄` on the means at every start, the conditional means lie between those at `μ̲` and
`μ̄`, the spread ends of `BracketRowSpread` enclose each source, the visit-weighted ends enclose
each total, and the row ends tend to the sources as the rows and the mean bounds converge.

## Main results

* `Real.rowCoSpreadLo_le_coSpread_le_rowCoSpreadHi`: for a row `0 ≤ P̲ ≤ P ≤ P̄` summing to one (or
  over an empty index type), values within bounds and a mean interval containing the row mean of
  the first values, the row ends enclose the co-spread. The interval facts and the spread
  enclosure (`Real.rowSpreadLo_le_spread_le_rowSpreadHi`) are in
  `PricedGrammars.Classical.Order.BracketRowSpread`.
* `Skeleton.sum_mul_prodCharge_statMean`: at a proper law of spectral radius below one, the
  row mean of the conditional means at a rule is the mean at that rule.
* `Skeleton.variance_rows_total_of_row_bounds`,
  `Skeleton.covariance_rows_total_of_row_bounds`: at a proper law `Q` of spectral radius
  below one with `0 ≤ lo ≤ Q ≤ hi` and mean bounds at every start, the conditional-mean bounds and
  the row enclosure of the source; under every checked vector `M_hi z ≤ ϑ z` (`z > 0`, `ϑ < 1`),
  the visit-weighted enclosure of the variance (covariance) of the totals from a start; and the
  closing of the row ends along row bounds tending to `Q` and mean bounds tending to the means.
* `Skeleton.tendsto_rowSpread_varSource`, `Skeleton.tendsto_rowCoSpread_covSource`:
  at such a `Q`, the row ends tend to the sources along any filter of row bounds tending to `Q`
  and mean bounds tending to the means.

## Modeling decisions

* The rows are real assignments; `lo`, `hi` are any row assignments with `0 ≤ lo ≤ Q ≤ hi`, so
  one statement serves the pricing output and the drawn rows of a cut pricing, each read at the row
  bounds its bracket gives (`PricedGrammar.rowLo`, `PricedGrammar.rowHi`) in
  `BracketRowsUnconditional`.
* The mean bounds are hypotheses tied to the true means at every start; any valid bounds serve
  (for instance the visit-weighted ends of the mean). The value bounds of the conditional means
  are built from them, using that every number of references is nonnegative.
* The co-spread ends use the midpoint `c′` of the second mean interval in place of the second
  row mean, which is exact because `Σ_p P(p)·(y_p − μ) = 0` on a row summing to one; no bound on
  the second mean is needed for the row enclosure of the co-spread, only for the value bounds of
  the second conditional means.
* The variance and covariance are those of the derivation measure from the start, read through
  the moment system; the tree-law visitation is the Neumann solve `treeLawVisitation`, identified
  with the expected visits at a subcritical law.

## Scope

* The visit-weighted enclosure of the totals needs a checked vector for the upper rows (without
  one the upper tree-law visitation may be the junk `0`); it is quantified on that part of the
  conclusion only, and the row enclosures and the limits are stated without one.
* The limits are stated per rule for the row ends; that the visit-weighted ends then tend to the
  totals is `PricedGrammar.bracket_enclosures_close` (and its cut-pricing form) with the source
  as the row value, and is not restated here.
* The enclosures are not claimed to be the tightest possible: the extreme spread over the box of
  rows, values and means is not computed.
* The statements about a law `Q` (the means, the variance, the covariance and their sources) assume
  it proper and of spectral radius below one.
-/

@[expose] public section

noncomputable section

open Filter Topology ProbabilityTheory Matrix

namespace PricedGrammars

/-! ### The row ends enclose the spread and the co-spread -/

variable {ι : Type*} [Fintype ι]

/-- At a row summing to one, `Σ_p P(p)·(y_p − μ)·(y′_p − c′) = Σ_p P(p)·y_p·y′_p − μ·μ′`. Here `μ`
and `μ′` are the row means of `y` and `y′`, and `c′` is any real number. -/
theorem sum_mul_sub_mul_sub_eq {P y y' : ι → ℝ} (h1 : ∑ p, P p = 1) (c' : ℝ) :
    ∑ p, P p * ((y p - ∑ q, P q * y q) * (y' p - c')) =
      ∑ p, P p * (y p * y' p) - (∑ p, P p * y p) * ∑ p, P p * y' p := by
  set μ := ∑ q, P q * y q
  have h : ∀ p, P p * ((y p - μ) * (y' p - c')) =
      P p * (y p * y' p) - c' * (P p * y p) - μ * (P p * y' p) + μ * c' * P p :=
    fun p => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
  ring

/-- **The co-spread ends enclose the co-spread.** For a row `0 ≤ P̲ ≤ P ≤ P̄` with `P` summing to
one (or over an empty index type), values `y̲ ≤ y ≤ ȳ`, `y̲′ ≤ y′ ≤ ȳ′` and a mean interval
`[μ̲, μ̄]` containing `μ = Σ_p P(p)·y_p`, the co-spread `Σ_p P(p)·y_p·y′_p − μ·μ′`, with
`μ′ = Σ_p P(p)·y′_p`, lies between `Real.rowCoSpreadLo` and `Real.rowCoSpreadHi`, for every
`[μ̲′, μ̄′]` (no order on it is needed). -/
theorem _root_.Real.rowCoSpreadLo_le_coSpread_le_rowCoSpreadHi {P Plo Phi y ylo yhi y' ylo' yhi' : ι
    → ℝ}
    {μlo μhi μlo' μhi' : ℝ}
    (hP : ∀ p, 0 ≤ Plo p ∧ Plo p ≤ P p ∧ P p ≤ Phi p) (h1 : ∑ p, P p = 1 ∨ IsEmpty ι)
    (hy : ∀ p, ylo p ≤ y p ∧ y p ≤ yhi p) (hy' : ∀ p, ylo' p ≤ y' p ∧ y' p ≤ yhi' p)
    (hμ : μlo ≤ ∑ p, P p * y p ∧ ∑ p, P p * y p ≤ μhi) :
    Real.rowCoSpreadLo Plo Phi ylo yhi ylo' yhi' μlo μhi μlo' μhi' ≤
        ∑ p, P p * (y p * y' p) - (∑ p, P p * y p) * ∑ p, P p * y' p ∧
      ∑ p, P p * (y p * y' p) - (∑ p, P p * y p) * ∑ p, P p * y' p ≤
        Real.rowCoSpreadHi Plo Phi ylo yhi ylo' yhi' μlo μhi μlo' μhi' := by
  rcases h1 with h1 | he
  · rw [← sum_mul_sub_mul_sub_eq h1 ((μlo' + μhi') / 2)]
    have hP0 : ∀ p, 0 ≤ P p := fun p => (hP p).1.trans (hP p).2.1
    have ht : ∀ p, Real.intervalMulLo (ylo p - μhi) (yhi p - μlo)
          (ylo' p - (μlo' + μhi') / 2) (yhi' p - (μlo' + μhi') / 2) ≤
          (y p - ∑ q, P q * y q) * (y' p - (μlo' + μhi') / 2) ∧
        (y p - ∑ q, P q * y q) * (y' p - (μlo' + μhi') / 2) ≤
          Real.intervalMulHi (ylo p - μhi) (yhi p - μlo)
            (ylo' p - (μlo' + μhi') / 2) (yhi' p - (μlo' + μhi') / 2) := fun p =>
      Real.intervalMulLo_le_mul_le_intervalMulHi ⟨by linarith [(hy p).1], by linarith [(hy p).2]⟩
        ⟨by linarith [(hy' p).1], by linarith [(hy' p).2]⟩
    have hPr : ∀ p, Plo p ≤ P p ∧ P p ≤ Phi p := fun p => (hP p).2
    constructor
    · refine Finset.sum_le_sum fun p _ => ?_
      exact (Real.min_mul_le_mul_le_max_mul _ (hPr p)).1.trans
        (mul_le_mul_of_nonneg_left (ht p).1 (hP0 p))
    · refine Finset.sum_le_sum fun p _ => ?_
      exact (mul_le_mul_of_nonneg_left (ht p).2 (hP0 p)).trans
        (Real.min_mul_le_mul_le_max_mul _ (hPr p)).2
  · simp [Real.rowCoSpreadLo, Real.rowCoSpreadHi, Finset.univ_eq_empty]

/-! ### The row ends tend to the spread and the co-spread -/

variable {κ : Type*} {l : Filter κ}

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {κ : Type*}
  {l : Filter κ}

/-- **The row mean of the conditional means is the mean.** At a proper row assignment `Q` with a
subcritical mean matrix, `Σ_p Q(p|R)·y^f_p = φ^f(R)`, `y^f_p = f_p + Σ_S c_p(S)·φ^f(S)`, with
`φ^f(R)` the mean of the statistic `f` from `R` and `c_p(S)` the number of references of `p` to `S`.
-/
theorem sum_mul_prodCharge_statMean {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) (R : V) :
    ∑ p, Q R p * G.prodCharge f (G.statMean Q hQ f) p = G.statMean Q hQ f R := by
  have h := congrFun (statistic_moment_system hQ hsub f f).2.1.1 R
  conv_rhs => rw [h]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, meanMatrix_apply, pricedAvg, prodCharge,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

omit [DecidableEq V] in
/-- The conditional means are continuous in the mean vector, along any filter. -/
theorem tendsto_prodCharge (f : G.ProdFun) {m : κ → V → ℝ} {φ : V → ℝ}
    (hm : ∀ S, Tendsto (fun i => m i S) l (𝓝 (φ S))) {R : V} (p : G.Production R) :
    Tendsto (fun i => G.prodCharge f (m i) p) l (𝓝 (G.prodCharge f φ p)) :=
  tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ => tendsto_const_nhds.mul (hm S))

/-- **The spread ends close.** At a proper law `Q` of spectral radius below one, along any filter of
row bounds tending to `Q` at every production and of mean bounds tending to the mean `φ^f` of a
statistic `f` at every start, both spread ends of every rule tend to the variance source `d_V`. No
order between the bounds and `Q` or `φ^f` is assumed. -/
theorem tendsto_rowSpread_varSource {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) {Plo Phi : κ → G.ProdFun}
    (hPlo : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (Q R p)))
    (hPhi : ∀ R (p : G.Production R), Tendsto (fun i => Phi i R p) l (𝓝 (Q R p)))
    {ml mh : κ → V → ℝ} (hml : ∀ S, Tendsto (fun i => ml i S) l (𝓝 (G.statMean Q hQ f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l (𝓝 (G.statMean Q hQ f S))) (R : V) :
    Tendsto (fun i => Real.rowSpreadLo (Plo i R) (fun p => G.prodCharge f (ml i) p)
        (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
      (𝓝 (G.varSource Q f (G.statMean Q hQ f) R)) ∧
    Tendsto (fun i => Real.rowSpreadHi (Phi i R) (fun p => G.prodCharge f (ml i) p)
        (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
      (𝓝 (G.varSource Q f (G.statMean Q hQ f) R)) := by
  have h := Real.tendsto_rowSpread (P := Q R) (y := fun p => G.prodCharge f (G.statMean Q hQ f) p)
    (hPlo R) (hPhi R) (fun p => tendsto_prodCharge f hml p) (fun p => tendsto_prodCharge f hmh p)
    (hml R) (hmh R)
  have e : ∑ p, Q R p * (G.prodCharge f (G.statMean Q hQ f) p - G.statMean Q hQ f R) ^ 2 =
      G.varSource Q f (G.statMean Q hQ f) R := by
    have h1 := hQ.2 R
    have hc := Real.sum_mul_sub_sq_eq (y := fun p => G.prodCharge f (G.statMean Q hQ f) p) h1
      (G.statMean Q hQ f R)
    rw [hc]
    simp only [varSource, sum_mul_prodCharge_statMean hQ hsub f R, sub_self]
    ring
  rw [e] at h
  exact h

/-- **The co-spread ends close.** As `tendsto_rowSpread_varSource`, for two statistics with mean
bounds tending to `φ^f` and `φ^{f′}`: both co-spread ends of every rule tend to the covariance
source `d_C`. Here `Q` is proper and subcritical, and the row bounds `Plo` and `Phi` both tend to
`Q`. -/
theorem tendsto_rowCoSpread_covSource {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f f' : G.ProdFun) {Plo Phi : κ → G.ProdFun}
    (hPlo : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (Q R p)))
    (hPhi : ∀ R (p : G.Production R), Tendsto (fun i => Phi i R p) l (𝓝 (Q R p)))
    {ml mh ml' mh' : κ → V → ℝ}
    (hml : ∀ S, Tendsto (fun i => ml i S) l (𝓝 (G.statMean Q hQ f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l (𝓝 (G.statMean Q hQ f S)))
    (hml' : ∀ S, Tendsto (fun i => ml' i S) l (𝓝 (G.statMean Q hQ f' S)))
    (hmh' : ∀ S, Tendsto (fun i => mh' i S) l (𝓝 (G.statMean Q hQ f' S))) (R : V) :
    Tendsto (fun i => Real.rowCoSpreadLo (Plo i R) (Phi i R)
        (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
        (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
        (ml i R) (mh i R) (ml' i R) (mh' i R)) l
      (𝓝 (G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f') R)) ∧
    Tendsto (fun i => Real.rowCoSpreadHi (Plo i R) (Phi i R)
        (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
        (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
        (ml i R) (mh i R) (ml' i R) (mh' i R)) l
      (𝓝 (G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f') R)) := by
  have h := Real.tendsto_rowCoSpread (P := Q R) (y := fun p => G.prodCharge f (G.statMean Q hQ f) p)
    (y' := fun p => G.prodCharge f' (G.statMean Q hQ f') p)
    (hPlo R) (hPhi R) (fun p => tendsto_prodCharge f hml p) (fun p => tendsto_prodCharge f hmh p)
    (fun p => tendsto_prodCharge f' hml' p) (fun p => tendsto_prodCharge f' hmh' p)
    (hml R) (hmh R) (hml' R) (hmh' R)
  have e : ∑ p, Q R p * ((G.prodCharge f (G.statMean Q hQ f) p - G.statMean Q hQ f R) *
      (G.prodCharge f' (G.statMean Q hQ f') p - G.statMean Q hQ f' R)) =
      G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f') R := by
    have h1 := hQ.2 R
    have hc := sum_mul_sub_mul_sub_eq (y := fun p => G.prodCharge f (G.statMean Q hQ f) p)
      (y' := fun p => G.prodCharge f' (G.statMean Q hQ f') p) h1 (G.statMean Q hQ f' R)
    rw [sum_mul_prodCharge_statMean hQ hsub f R] at hc
    rw [hc]
    simp only [covSource, sum_mul_prodCharge_statMean hQ hsub f R]
  rw [e] at h
  exact h

/-- **The variance under row bounds.** Let `Q` be a proper law of spectral radius below one with
`0 ≤ lo ≤ Q ≤ hi` entrywise, and `f` a statistic of either sign with means `φ^f` bounded by
`μ̲ ≤ φ^f ≤ μ̄` at every start. The conditional means at `μ̲` and `μ̄` bound those at `φ^f`; the
spread ends of every rule (rows `lo`, `hi`, these value bounds and the mean interval of the rule)
enclose the variance source `d_V`; under every checked vector `z > 0`, `ϑ < 1`, `M_hi z ≤ ϑ z`
(`M_hi` the mean matrix of `hi`), the variance of the total from `s` lies between the visit-weighted
ends built from the tree-law visitations of `lo` and `hi`; and along row assignments tending to `Q`
and mean bounds tending to `φ^f`, both spread ends of every rule tend to `d_V`. -/
theorem variance_rows_total_of_row_bounds {Q lo hi : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (h0 : ∀ R (p : G.Production R), 0 ≤ lo R p)
    (hb : ∀ R (p : G.Production R), lo R p ≤ Q R p ∧ Q R p ≤ hi R p)
    (s : V) (f : G.ProdFun) {μlo μhi : V → ℝ}
    (hμ : ∀ S, μlo S ≤ G.statMean Q hQ f S ∧ G.statMean Q hQ f S ≤ μhi S)
    {ι : Type*} {l : Filter ι} {Plo Phi : ι → G.ProdFun}
    (ht : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (Q R p)) ∧
      Tendsto (fun i => Phi i R p) l (𝓝 (Q R p)))
    {ml mh : ι → V → ℝ} (hml : ∀ S, Tendsto (fun i => ml i S) l (𝓝 (G.statMean Q hQ f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l (𝓝 (G.statMean Q hQ f S))) :
    (∀ (R : V) (p : G.Production R),
      G.prodCharge f μlo p ≤ G.prodCharge f (G.statMean Q hQ f) p ∧
      G.prodCharge f (G.statMean Q hQ f) p ≤ G.prodCharge f μhi p) ∧
    (∀ R : V,
      Real.rowSpreadLo (lo R) (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
          (μlo R) (μhi R) ≤ G.varSource Q f (G.statMean Q hQ f) R ∧
      G.varSource Q f (G.statMean Q hQ f) R ≤
        Real.rowSpreadHi (hi R) (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
          (μlo R) (μhi R)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix hi *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
          (fun R => Real.rowSpreadLo (lo R) (fun p => G.prodCharge f μlo p)
            (fun p => G.prodCharge f μhi p) (μlo R) (μhi R)) ≤
        variance (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQ s) ∧
      variance (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQ s) ≤
        encloseHi (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
          (fun R => Real.rowSpreadHi (hi R) (fun p => G.prodCharge f μlo p)
            (fun p => G.prodCharge f μhi p) (μlo R) (μhi R))) ∧
    ∀ R : V,
      Tendsto (fun i => Real.rowSpreadLo (Plo i R) (fun p => G.prodCharge f (ml i) p)
          (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
        (𝓝 (G.varSource Q f (G.statMean Q hQ f) R)) ∧
      Tendsto (fun i => Real.rowSpreadHi (Phi i R) (fun p => G.prodCharge f (ml i) p)
          (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
        (𝓝 (G.varSource Q f (G.statMean Q hQ f) R)) := by
  have hy := fun (R : V) (p : G.Production R) => And.intro
    (prodCharge_mono (γ := f) (fun S => (hμ S).1) p)
    (prodCharge_mono (γ := f) (fun S => (hμ S).2) p)
  have hrow := fun R : V => Real.rowSpreadLo_le_spread_le_rowSpreadHi (P := Q R)
    (fun p => ⟨h0 R p, hb R p⟩) (Or.inl (hQ.2 R)) (hy R)
    (by rw [sum_mul_prodCharge_statMean hQ hsub f R]; exact hμ R)
  refine ⟨hy, hrow, fun z ϑ hz hϑ hcert => ?_, tendsto_rowSpread_varSource hQ hsub f
    (fun R p => (ht R p).1) (fun R p => (ht R p).2) hml hmh⟩
  rw [variance_pathStat_eq_sum_treeLawVisitation hQ hsub f s]
  have htot := sum_visits_mul_enclosure_of_row_bounds hQ hsub h0 (fun R p => (hb R p).1)
    (fun R p => (hb R p).2) s hz hϑ hcert hrow
  simp only [LawVisitation.toReal_visits_eq_treeLawVisitation hQ hsub s] at htot
  exact htot

/-- **The covariance under row bounds.** As `variance_rows_total_of_row_bounds`, for two statistics
`f`, `f′` with mean bounds `μ̲ ≤ φ^f ≤ μ̄`, `μ̲′ ≤ φ^{f′} ≤ μ̄′`, with the co-spread ends, the
covariance source `d_C` and the covariance of the two totals from `s`. Here `Q` is proper and
subcritical and lies entrywise between `lo ≥ 0` and `hi`. In the limit clause `Plo` and `Phi` tend
to `Q`, and `ml`, `mh` and `ml'`, `mh'` tend to the means of `f` and of `f'`. -/
theorem covariance_rows_total_of_row_bounds {Q lo hi : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (h0 : ∀ R (p : G.Production R), 0 ≤ lo R p)
    (hb : ∀ R (p : G.Production R), lo R p ≤ Q R p ∧ Q R p ≤ hi R p)
    (s : V) (f f' : G.ProdFun) {μlo μhi μlo' μhi' : V → ℝ}
    (hμ : ∀ S, μlo S ≤ G.statMean Q hQ f S ∧ G.statMean Q hQ f S ≤ μhi S)
    (hμ' : ∀ S, μlo' S ≤ G.statMean Q hQ f' S ∧ G.statMean Q hQ f' S ≤ μhi' S)
    {ι : Type*} {l : Filter ι} {Plo Phi : ι → G.ProdFun}
    (ht : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (Q R p)) ∧
      Tendsto (fun i => Phi i R p) l (𝓝 (Q R p)))
    {ml mh ml' mh' : ι → V → ℝ}
    (hml : ∀ S, Tendsto (fun i => ml i S) l (𝓝 (G.statMean Q hQ f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l (𝓝 (G.statMean Q hQ f S)))
    (hml' : ∀ S, Tendsto (fun i => ml' i S) l (𝓝 (G.statMean Q hQ f' S)))
    (hmh' : ∀ S, Tendsto (fun i => mh' i S) l (𝓝 (G.statMean Q hQ f' S))) :
    (∀ (R : V) (p : G.Production R),
      G.prodCharge f μlo p ≤ G.prodCharge f (G.statMean Q hQ f) p ∧
      G.prodCharge f (G.statMean Q hQ f) p ≤ G.prodCharge f μhi p ∧
      G.prodCharge f' μlo' p ≤ G.prodCharge f' (G.statMean Q hQ f') p ∧
      G.prodCharge f' (G.statMean Q hQ f') p ≤ G.prodCharge f' μhi' p) ∧
    (∀ R : V,
      Real.rowCoSpreadLo (lo R) (hi R)
          (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
          (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
          (μlo R) (μhi R) (μlo' R) (μhi' R) ≤
        G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f') R ∧
      G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f') R ≤
        Real.rowCoSpreadHi (lo R) (hi R)
          (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
          (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
          (μlo R) (μhi R) (μlo' R) (μhi' R)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix hi *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
          (fun R => Real.rowCoSpreadLo (lo R) (hi R)
            (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
            (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
            (μlo R) (μhi R) (μlo' R) (μhi' R)) ≤
        covariance (fun τ : G.Derivation s => τ.pathStat f)
          (fun τ : G.Derivation s => τ.pathStat f') (G.derivationMeasure Q hQ s) ∧
      covariance (fun τ : G.Derivation s => τ.pathStat f)
          (fun τ : G.Derivation s => τ.pathStat f') (G.derivationMeasure Q hQ s) ≤
        encloseHi (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
          (fun R => Real.rowCoSpreadHi (lo R) (hi R)
            (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
            (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
            (μlo R) (μhi R) (μlo' R) (μhi' R))) ∧
    ∀ R : V,
      Tendsto (fun i => Real.rowCoSpreadLo (Plo i R) (Phi i R)
          (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
          (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
          (ml i R) (mh i R) (ml' i R) (mh' i R)) l
        (𝓝 (G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f') R)) ∧
      Tendsto (fun i => Real.rowCoSpreadHi (Plo i R) (Phi i R)
          (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
          (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
          (ml i R) (mh i R) (ml' i R) (mh' i R)) l
        (𝓝 (G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f') R)) := by
  have hy := fun (R : V) (p : G.Production R) => And.intro
    (prodCharge_mono (γ := f) (fun S => (hμ S).1) p)
    (prodCharge_mono (γ := f) (fun S => (hμ S).2) p)
  have hy' := fun (R : V) (p : G.Production R) => And.intro
    (prodCharge_mono (γ := f') (fun S => (hμ' S).1) p)
    (prodCharge_mono (γ := f') (fun S => (hμ' S).2) p)
  have hrow := fun R : V => Real.rowCoSpreadLo_le_coSpread_le_rowCoSpreadHi (P := Q R)
    (μlo' := μlo' R) (μhi' := μhi' R) (fun p => ⟨h0 R p, hb R p⟩) (Or.inl (hQ.2 R)) (hy R) (hy' R)
    (by rw [sum_mul_prodCharge_statMean hQ hsub f R]; exact hμ R)
  refine ⟨fun R p => ⟨(hy R p).1, (hy R p).2, hy' R p⟩, hrow, fun z ϑ hz hϑ hcert => ?_,
    tendsto_rowCoSpread_covSource hQ hsub f f' (fun R p => (ht R p).1) (fun R p => (ht R p).2)
      hml hmh hml' hmh'⟩
  rw [covariance_pathStat_eq_sum_treeLawVisitation hQ hsub f f' s]
  have htot := sum_visits_mul_enclosure_of_row_bounds hQ hsub h0 (fun R p => (hb R p).1)
    (fun R p => (hb R p).2) s hz hϑ hcert hrow
  simp only [LawVisitation.toReal_visits_eq_treeLawVisitation hQ hsub s] at htot
  exact htot

end Skeleton

end PricedGrammars
