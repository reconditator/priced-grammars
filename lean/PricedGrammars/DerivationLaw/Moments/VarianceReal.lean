/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
public import PricedGrammars.DerivationLaw.Moments.SecondMomentSources
public import PricedGrammars.DerivationLaw.Moments.Variance

/-!
# The moment systems over `ℝ`

The first- and second-moment systems of `PricedGrammars.DerivationLaw.Moments.Variance`
live in
`ℝ≥0∞`. The variance source `Skeleton.varSource` and the mean vector
`Skeleton.meanVector` of `PricedGrammars.ChargedOperator.Moments` live in `ℝ`. This
file
carries the moments across, for a subcritical offspring law, under explicit finiteness
hypotheses on the charge and on the two moments.

## Main definitions

* `statReal`, `firstMomentReal` — the production charge and the first moment, read over `ℝ`.
* `derivVar` — the variance of the accumulated charge over `ℝ`,
  `𝔼[X²] − (𝔼[X])²`.

## Main results

Standing hypotheses of the transfer section: `r` finite on every production (`hr`), the first
moment finite at every rule (`hm`), and — for the second-moment and variance statements —
the second moment finite at every rule (`hq`); every system also assumes
`IsSubcritical L`.

* `toReal_lawMeanMatrix` — the mean matrix crosses to the real mean matrix
  `Skeleton.meanMatrix` of `Moments` (no hypothesis).
* `firstMomentReal_eq_statRowMean_add_sum` — the first-moment system over `ℝ` at a
  rule: `m = r̄ + M·m`.
* `firstMomentReal_eq_sum_prodCharge` — at a rule, `m` is the `P`-average of the
  conditional means, the form `Skeleton.varSource` is stated against.
* `toReal_secondMoment_add_sum_eq` — the second-moment system over `ℝ` at a rule.
* `derivVar_eq_varSource_add_sum` — the variance system `V = d_V + M·V`, at every rule.
* `toReal_statRowMean` — the per-rule mean charge read over `ℝ` (needs only `hr`).
* `firstMomentReal_eq_statRowMean_add_mulVec` — the first-moment system over `ℝ`
  at every rule, in matrix form.
* `firstMomentReal_eq_meanVector` — given also entrywise summability of the Neumann series,
  the expected charge is the mean vector `Skeleton.meanVector`.

## Modeling decisions

* The real moments are `ENNReal.toReal` of the `ℝ≥0∞` moments; at `⊤` this is the junk
  value `0`, which is why finiteness of the moments is a hypothesis of every system.
* `derivVar` is defined as `(secondMoment).toReal − (firstMomentReal)²`, the variance of the
  accumulated charge when both moments are finite.
* The charge `r` is an arbitrary per-production `ℝ≥0∞` function; no particular charge is assumed.

## Scope

* The finiteness hypotheses `hr`, `hm`, `hq` are not derived in this module; they must be
  supplied.
* The identification with `meanVector` additionally needs the entrywise Neumann series of
  the real mean matrix to be summable; that hypothesis is kept.
* The variance is characterised only through its linear system
  (`derivVar_eq_varSource_add_sum`); no closed Neumann form of `derivVar` is stated here.
* Every system assumes `IsSubcritical L`.

## Implementation notes

Multiplication and powers transfer for free (`ENNReal.toReal_mul`,
`ENNReal.toReal_pow` need no hypothesis); only additions and `Finset` sums carry
finiteness side conditions, which is why this file is a chain of `≠ ⊤` lemmas
before the systems themselves.

## Tags

branching process, variance, moment system, second moment, transfer
-/

@[expose] public section

open scoped ENNReal Matrix
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- `prodProb` is the real part of `productionLaw`. -/
lemma prodProb_eq_toReal (L : ProperLaw G) (R : V) (p : G.Production R) :
    prodProb L R p = (L.productionLaw R p).toReal := by
  rw [prodProb]

omit [DecidableEq V] in
/-- Every entry of the mean matrix is finite, being a finite sum of products of
production probabilities with multiplicities. -/
lemma lawMeanMatrix_ne_top (L : ProperLaw G) (R S : V) :
    lawMeanMatrix L R S ≠ ⊤ := by
  rw [lawMeanMatrix]
  simp only [Matrix.of_apply]
  refine (ENNReal.sum_lt_top.mpr fun p _ => ?_).ne
  exact ENNReal.mul_lt_top (PMF.apply_lt_top _ _) (ENNReal.natCast_lt_top _)

omit [DecidableEq V] in
/-- The real mean matrix is the real part of the `ℝ≥0∞` one. -/
lemma toReal_lawMeanMatrix (L : ProperLaw G) (R S : V) :
    (lawMeanMatrix L R S).toReal = G.meanMatrix (prodProb L) R S := by
  rw [Skeleton.meanMatrix_apply, lawMeanMatrix]
  simp only [Matrix.of_apply]
  rw [ENNReal.toReal_sum (fun p _ =>
    (ENNReal.mul_lt_top (PMF.apply_lt_top _ _) (ENNReal.natCast_lt_top _)).ne)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul, prodProb_eq_toReal]
  simp

section Transfer
variable (L : ProperLaw G) (r : ∀ T : V, G.Production T → ℝ≥0∞)

/-- The real-valued charge. JUNK VALUE: an infinite charge enters as `0`. -/
noncomputable def statReal : ∀ T : V, G.Production T → ℝ := fun T p => (r T p).toReal
/-- The real-valued first moment. JUNK VALUE: `0` where the first moment is infinite. -/
noncomputable def firstMomentReal : V → ℝ := fun R => (firstMoment L r R).toReal
/-- The variance of the accumulated charge. JUNK VALUE: an infinite moment enters as `0`. -/
noncomputable def derivVar : V → ℝ :=
  fun R => (secondMoment L r R).toReal - (firstMomentReal L r R) ^ 2

variable (hr : ∀ T p, r T p ≠ ⊤) (hm : ∀ T, firstMoment L r T ≠ ⊤)
variable (hq : ∀ T, secondMoment L r T ≠ ⊤)

omit [DecidableEq V] in
include hr in
/-- The mean charge of one expansion is finite when every production charge is. -/
lemma statRowMean_ne_top (R : V) : statRowMean L r R ≠ ⊤ := by
  rw [statRowMean]
  refine (ENNReal.sum_lt_top.mpr fun p _ => ?_).ne
  exact ENNReal.mul_lt_top (PMF.apply_ne_top _ _).lt_top (hr R p).lt_top

omit [DecidableEq V] in
/-- One application of the mean matrix to a finite vector is finite. -/
lemma sum_lawMeanMatrix_mul_ne_top (x : V → ℝ≥0∞) (hx : ∀ T, x T ≠ ⊤) (R : V) :
    (∑ T : V, lawMeanMatrix L R T * x T) ≠ ⊤ :=
  (ENNReal.sum_lt_top.mpr fun T _ =>
    ENNReal.mul_lt_top (lawMeanMatrix_ne_top L R T).lt_top (hx T).lt_top).ne

include hr hm in
/-- **The first-moment system over `ℝ`.** Here `L` is subcritical, the statistic `r` takes finite
values and its first moment is finite at every rule. -/
lemma firstMomentReal_eq_statRowMean_add_sum (hsub : IsSubcritical L) {R : V} :
    firstMomentReal L r R
      = (statRowMean L r R).toReal
        + ∑ T : V, G.meanMatrix (prodProb L) R T * firstMomentReal L r T := by
  rw [firstMomentReal, firstMoment_recursion L hsub r,
    ENNReal.toReal_add (statRowMean_ne_top L r hr R)
      (sum_lawMeanMatrix_mul_ne_top L _ hm R),
    ENNReal.toReal_sum (fun T _ =>
      (ENNReal.mul_lt_top (lawMeanMatrix_ne_top L R T).lt_top (hm T).lt_top).ne)]
  exact congrArg _ (Finset.sum_congr rfl fun T _ => by
    rw [ENNReal.toReal_mul, toReal_lawMeanMatrix]; rfl)

include hr hm in
/-- The first moment is the `P`-average of the conditional means. Here `L` is subcritical, the
statistic `r` takes finite values and its first moment is finite at every rule. -/
lemma firstMomentReal_eq_sum_prodCharge (hsub : IsSubcritical L) {R : V} :
    firstMomentReal L r R
      = ∑ p : G.Production R, prodProb L R p
          * G.prodCharge (statReal r) (firstMomentReal L r) p := by
  rw [firstMomentReal_eq_statRowMean_add_sum L r hr hm hsub]
  have hrm : (statRowMean L r R).toReal
      = ∑ p : G.Production R, prodProb L R p * statReal r R p := by
    rw [statRowMean, ENNReal.toReal_sum (fun p _ =>
      (ENNReal.mul_lt_top (PMF.apply_ne_top _ _).lt_top (hr R p).lt_top).ne)]
    exact Finset.sum_congr rfl fun p _ => by
      rw [ENNReal.toReal_mul, prodProb_eq_toReal]; rfl
  have hmm : ∑ T : V, G.meanMatrix (prodProb L) R T * firstMomentReal L r T
      = ∑ p : G.Production R, prodProb L R p
          * ∑ T : V, (G.mult R p T : ℝ) * firstMomentReal L r T := by
    simp only [Skeleton.meanMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun T _ => by ring
  rw [hrm, hmm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [Skeleton.prodCharge, mul_add]

omit [DecidableEq V] in
include hr hm in
/-- The conditional mean of one expansion — the charge of the chosen production plus the first
moments of its offspring — is finite. Here every production charge is finite and the first moment is
finite at every rule. -/
lemma prodChargeE_ne_top (R : V) (p : G.Production R) :
    (r R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T) ≠ ⊤ := by
  refine ENNReal.add_ne_top.mpr ⟨hr R p, ?_⟩
  exact (ENNReal.sum_lt_top.mpr fun T _ =>
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hm T).lt_top).ne

omit [DecidableEq V] in
include hr hm in
/-- The conditional mean of one expansion crosses to `ℝ` as `Skeleton.prodCharge` of the real charge
and the real first moment. Here every production charge is finite and the first moment is finite at
every rule. -/
lemma toReal_prodChargeE (R : V) (p : G.Production R) :
    (r R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T).toReal
      = G.prodCharge (statReal r) (firstMomentReal L r) p := by
  rw [ENNReal.toReal_add (hr R p)
      ((ENNReal.sum_lt_top.mpr fun T _ =>
        ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hm T).lt_top).ne),
    ENNReal.toReal_sum (fun T _ =>
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hm T).lt_top).ne)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl

include hr hm hq in
/-- **The second-moment system over `ℝ`.** Here `L` is subcritical, the statistic `r` takes finite
values and its first and second moments are finite at every rule. -/
lemma toReal_secondMoment_add_sum_eq (hsub : IsSubcritical L) {R : V} :
    (secondMoment L r R).toReal
        + ∑ T : V, G.meanMatrix (prodProb L) R T * (firstMomentReal L r T) ^ 2
      = (∑ p : G.Production R, prodProb L R p
            * (G.prodCharge (statReal r) (firstMomentReal L r) p) ^ 2)
        + ∑ T : V, G.meanMatrix (prodProb L) R T * (secondMoment L r T).toReal := by
  have h1 : ∀ T : V, lawMeanMatrix L R T * (firstMoment L r T) ^ 2 ≠ ⊤ := fun T =>
    ENNReal.mul_ne_top (lawMeanMatrix_ne_top L R T) (ENNReal.pow_ne_top (hm T))
  have h2 : (∑ T : V, lawMeanMatrix L R T * (firstMoment L r T) ^ 2) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun T _ => (h1 T).lt_top).ne
  have h3 : ∀ p : G.Production R, L.productionLaw R p
      * (r R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T) ^ 2 ≠ ⊤ :=
    fun p => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.pow_ne_top (prodChargeE_ne_top L r hr hm R p))
  have h4 : (∑ p : G.Production R, L.productionLaw R p
      * (r R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T) ^ 2) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun p _ => (h3 p).lt_top).ne
  have h5 : ∀ T : V, lawMeanMatrix L R T * secondMoment L r T ≠ ⊤ := fun T =>
    ENNReal.mul_ne_top (lawMeanMatrix_ne_top L R T) (hq T)
  have h6 : (∑ T : V, lawMeanMatrix L R T * secondMoment L r T) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun T _ => (h5 T).lt_top).ne
  have key := congrArg ENNReal.toReal (secondMoment_recursion L hsub r (R := R))
  rw [ENNReal.toReal_add (hq R) h2, ENNReal.toReal_add h4 h6,
    ENNReal.toReal_sum (fun T _ => h1 T), ENNReal.toReal_sum (fun p _ => h3 p),
    ENNReal.toReal_sum (fun T _ => h5 T)] at key
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_lawMeanMatrix,
    ← prodProb_eq_toReal, toReal_prodChargeE L r hr hm] at key
  exact key

include hr hm hq in
/-- **The variance system.** `V = d_V + M·V`, with `V = 𝔼[X²] − (𝔼[X])²`. Here `L` is subcritical,
the statistic `r` takes finite values and its first and second moments are finite at every rule. -/
theorem derivVar_eq_varSource_add_sum (hsub : IsSubcritical L) (R : V) :
    derivVar L r R
      = G.varSource (prodProb L) (statReal r) (firstMomentReal L r) R
        + ∑ T : V, G.meanMatrix (prodProb L) R T * derivVar L r T := by
  have hqs := toReal_secondMoment_add_sum_eq L r hr hm hq hsub (R := R)
  have hms := firstMomentReal_eq_sum_prodCharge L r hr hm hsub (R := R)
  have hvs : G.varSource (prodProb L) (statReal r) (firstMomentReal L r) R
      = (∑ p : G.Production R, prodProb L R p
          * (G.prodCharge (statReal r) (firstMomentReal L r) p) ^ 2)
        - (firstMomentReal L r R) ^ 2 := by
    rw [Skeleton.varSource, ← hms]
  have hsplit : ∑ T : V, G.meanMatrix (prodProb L) R T * derivVar L r T
      = (∑ T : V, G.meanMatrix (prodProb L) R T * (secondMoment L r T).toReal)
        - ∑ T : V, G.meanMatrix (prodProb L) R T * (firstMomentReal L r T) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun T _ => by rw [derivVar, mul_sub]
  rw [derivVar, hvs, hsplit]
  linarith [hqs]

omit [DecidableEq V] in
include hr in
/-- The real per-rule mean charge is the mean charge read over `ℝ`. Here every production charge is
finite. -/
lemma toReal_statRowMean (R : V) :
    (statRowMean L r R).toReal = G.statRowMean (prodProb L) (statReal r) R := by
  rw [statRowMean, ENNReal.toReal_sum (fun p _ =>
    (ENNReal.mul_lt_top (PMF.apply_ne_top _ _).lt_top (hr R p).lt_top).ne)]
  exact Finset.sum_congr rfl fun p _ => by
    rw [ENNReal.toReal_mul, prodProb_eq_toReal]; rfl

include hr hm in
/-- **The first-moment system, at every rule.** The expected charge solves `m = r̄ + M·m` with the
mean-charge source. Here `L` is subcritical, the charge `r` takes finite values and its first moment
is finite at every rule. -/
theorem firstMomentReal_eq_statRowMean_add_mulVec (hsub : IsSubcritical L) :
    firstMomentReal L r
      = G.statRowMean (prodProb L) (statReal r)
        + G.meanMatrix (prodProb L) *ᵥ firstMomentReal L r := by
  funext R
  rw [Pi.add_apply]
  rw [firstMomentReal_eq_statRowMean_add_sum L r hr hm hsub,
    toReal_statRowMean L r hr R, Matrix.mulVec_apply_eq_sum]

include hr hm in
/-- **The expected charge is the mean vector.** The probabilistic reading of the mean system: the
first moment of the accumulated charge of the random complete derivation is the Neumann solution of
`φ = r̄ + M·φ`. Here `L` is subcritical, the charge `r` takes finite values with a finite first
moment at every rule, and the series of powers of the mean matrix is summable entry by entry. -/
theorem firstMomentReal_eq_meanVector (hsub : IsSubcritical L)
    (hsum : ∀ i j, Summable fun k => (G.meanMatrix (prodProb L) ^ k) i j) :
    firstMomentReal L r = G.meanVector (prodProb L) (statReal r) :=
  G.eq_meanVector hsum (firstMomentReal_eq_statRowMean_add_mulVec L r hr hm hsub)

end Transfer

end PricedGrammars.DerivationLaw
