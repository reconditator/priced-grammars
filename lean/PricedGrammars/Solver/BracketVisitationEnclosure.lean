/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Pricing.ComponentPassSolve
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.BracketVisitation
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann
import PricedGrammars.Classical.NonnegMatrix.NeumannBlockComparison
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Visitation.LawVisitsBridges
import PricedGrammars.Estimation.ChargeInferenceSelection
import PricedGrammars.Solver.BracketIntervalCertificate

/-!
# The visitation under a bracket of the pricing equation: the enclosure

A subsolution `Γ̄^lo` and a supersolution `Γ̄^hi` of a priced grammar's charge system give row
bounds `P̲ ≤ P ≤ P̄` at every production (`PricedGrammar.rowLo`, `PricedGrammar.rowHi`). This module
reads the visitation of the pricing output from them: the Neumann solve of the lower rows lies below
the true visitation, the spectral radius of the upper rows' mean matrix lies above the true one, and
a positive vector contracted by the upper mean matrix certifies that the upper Neumann solve exists
and lies above the true visitation. It also gives the two affine checks (a supersolution of the
upper system lies above the visitation, a subsolution of the lower system below it), the enclosure
of every visit-weighted sum by `encloseLo` and `encloseHi`, and the monotonicity in the bracket of
the row bounds and of their Neumann solves.

The visitation statements are first proved at an arbitrary row assignment `Q` bracketed
entrywise by rows `lo ≤ Q ≤ hi` (the `…_of_row_bounds` statements, each with its own sign and
subcriticality hypotheses); the priced-grammar statements are those general statements read at
`lo = P̲`, `Q = P.output`, `hi = P̄`.

## Main results

* `Skeleton.visits_enclosure_of_row_bounds`: at rows `0 ≤ lo ≤ Q ≤ hi` with `Q` proper and
  subcritical, the lower Neumann series converges, `0 ≤ v_lo ≤ v_Q` with `v_Q` finite,
  `ρ(M_Q) ≤ ρ(M_hi)`, and a checked vector `z > 0`, `ϑ < 1`, `M_hi z ≤ ϑ z` gives
  `ρ(M_hi) ≤ ϑ`, the convergence of the upper Neumann series and `v_Q ≤ v_hi`.
* `Skeleton.visits_affine_checks_of_row_bounds`: at rows `lo ≤ Q ≤ hi` with `Q` proper and
  subcritical, any `x ≥ 0` with `e_s + M_hiᵀ x ≤ x` lies above `v_Q` and any `y ≥ 0` with
  `y ≤ e_s + M_loᵀ y` lies below it.
* `Skeleton.treeLawVisitation_mono_of_row_bounds`: at rows `0 ≤ lo ≤ lo' ≤ Q ≤ hi' ≤ hi` with
  `M_Q` of spectral radius below one, `v_lo ≤ v_lo'`, and a checked vector of `hi` is one of
  `hi'`, with `v_hi' ≤ v_hi`.
* `Skeleton.PricedGrammar.rowBounds_mono`: at a priced grammar of any skeleton, a narrower
  bracket of sub- and supersolutions gives narrower row bounds.
* `Skeleton.PricedGrammar.visits_bracket_enclosure`,
  `Skeleton.PricedGrammar.visits_bracket_affine_checks`,
  `Skeleton.PricedGrammar.bracket_treeLawVisitation_mono`: the three `…_of_row_bounds` statements
  above at every priced grammar, at its row bounds.
* `encloseLo_le_sum_mul_le_encloseHi`: for any `0 ≤ v̲ ≤ v ≤ v̄` and `φ̲ ≤ φ ≤ φ̄` (either sign),
  `encloseLo v̲ v̄ φ̲ ≤ Σ_R v(R)·φ(R) ≤ encloseHi v̲ v̄ φ̄`.
* `Skeleton.visitWeighted_enclosure_of_isDrawnRows`: the same with `v` the visitation of any
  drawn row assignment, together with the finiteness of that visitation.

## Modeling decisions

* The tree-law visitation of an arbitrary row assignment is `Skeleton.treeLawVisitation`, the
  Neumann solve of the transposed mean matrix at the unit vector of the start. It takes the value
  `0` off summability, so every statement about the solves of the row bounds is paired with the
  convergence of their Neumann series, or reads them under a hypothesis that gives it.
* The true visitation is `LawVisitation.visits` of the pricing output, an extended nonnegative
  number, read in `ℝ` through `ENNReal.toReal` beside its finiteness.
* The spectral radius is that of the complexified mean matrix, as in `IsSubcriticalLaw`; the
  bound `ϑ` of a checked vector is read as `ENNReal.ofReal ϑ`. A checked vector with `ϑ < 0`
  exists only on the empty rule type, where every radius is `0`.
* The row bounds are read from the charge, the share vector and the bracket; they are bounds on
  the pricing output, never rows of a law the grammar is given, and no statement here requires
  them to sum to one.

## Scope

* The upper half of the visitation enclosure, and the upper solve's existence, are proved only
  under a checked vector; without one the upper solve may diverge and its junk value `0` carries
  no information.
* The row-assignment statements assume that the bracketed rows have a mean matrix of spectral
  radius below one (and, where the true visitation `LawVisitation.visits` is read, that they are
  a proper law).
* Nothing here says the enclosures close as the bracket narrows; that limit is a separate
  statement under its own hypotheses.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The mean matrix is entrywise monotone in the row assignment. -/
theorem meanMatrix_le_meanMatrix {P Q : G.ProdFun} (h : ∀ R (p : G.Production R), P R p ≤ Q R p)
    (R S : V) : G.meanMatrix P R S ≤ G.meanMatrix Q R S :=
  Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (h R p) (Nat.cast_nonneg _)

variable [DecidableEq V]

/-- **The Neumann series of the tree-law visitation converges** as soon as the powers of the mean
matrix are entrywise summable: `Σ_k (M_Qᵀ)^k·e_s = Gr_Q(s, ·)`, with no sign or normalisation on
`Q`. -/
theorem hasSum_treeLawVisitation_of_summable {Q : G.ProdFun}
    (h : ∀ i j, Summable fun k => (G.meanMatrix Q ^ k) i j) (s : V) :
    HasSum (fun k : ℕ => ((G.meanMatrix Q)ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
      (G.treeLawVisitation Q s) :=
  Pi.hasSum.mpr fun R => (Matrix.summable_pow_mulVec_of_summable_apply
    (Matrix.summable_transpose_pow_entry h) _ R).hasSum

/-- **The tree-law visitation is monotone in nonnegative rows**: if `0 ≤ P ≤ Q` entrywise and the
powers of `M_Q` are summable, then `v_P ≤ v_Q` at every rule. -/
theorem treeLawVisitation_le_treeLawVisitation {P Q : G.ProdFun} (hP : ∀ R (p : G.Production R), 0
    ≤ P R p)
    (hPQ : ∀ R (p : G.Production R), P R p ≤ Q R p)
    (hQ : ∀ i j, Summable fun k => (G.meanMatrix Q ^ k) i j) (s R : V) :
    G.treeLawVisitation P s R ≤ G.treeLawVisitation Q s R :=
  Matrix.neumannSolve_le_neumannSolve (fun i j => G.meanMatrix_nonneg hP j i)
    (fun i j => meanMatrix_le_meanMatrix hPQ j i) (Matrix.summable_transpose_pow_entry hQ)
    (fun i => (Pi.single_nonneg.mpr zero_le_one : (0 : V → ℝ) ≤ Pi.single s 1) i)
    (fun _ => le_rfl) R

/-- **The spectral radius of the mean matrix is monotone in nonnegative rows.** -/
theorem spectralRadius_meanMatrix_mono {P Q : G.ProdFun} (hP : ∀ R (p : G.Production R), 0 ≤ P R p)
    (hPQ : ∀ R (p : G.Production R), P R p ≤ Q R p) :
    spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) ≤
      spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [spectrum.SpectralRadius.of_subsingleton]
    positivity
  · exact Matrix.spectralRadius_le_of_entrywise_le (G.meanMatrix_nonneg hP)
      (meanMatrix_le_meanMatrix hPQ)

/-- **A checked vector bounds the spectral radius**: at nonnegative rows `Q`, a vector `z > 0`
with `M_Q z ≤ ϑ z` gives `ρ(M_Q) ≤ ϑ`. -/
theorem spectralRadius_meanMatrix_le_of_mulVec_le {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R)
    (h : ∀ R, (G.meanMatrix Q *ᵥ z) R ≤ ϑ * z R) :
    spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ ENNReal.ofReal ϑ := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [spectrum.SpectralRadius.of_subsingleton]
    positivity
  · obtain ⟨R⟩ := (inferInstance : Nonempty V)
    have h0 : 0 ≤ (G.meanMatrix Q *ᵥ z) R :=
      Matrix.mulVec_nonneg (G.meanMatrix_nonneg hQ) (fun j => (hz j).le) R
    have hϑ : 0 ≤ ϑ := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (hz R)
      linarith [h R]
    exact Matrix.spectralRadius_le_of_mulVec_le (G.meanMatrix_nonneg hQ) hz hϑ h

/-- **A checked vector with `ϑ < 1` makes the Neumann series of the mean matrix converge**: the
powers of `M_Q` are entrywise summable. -/
theorem summable_pow_meanMatrix_of_mulVec_le {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {z : V → ℝ} {ϑ : ℝ} (hz : ∀ R, 0 < z R) (hϑ : ϑ < 1)
    (h : ∀ R, (G.meanMatrix Q *ᵥ z) R ≤ ϑ * z R) (i j : V) :
    Summable fun k => (G.meanMatrix Q ^ k) i j :=
  Matrix.summable_pow_apply_of_spectralRadius_lt_one
    ((spectralRadius_meanMatrix_le_of_mulVec_le hQ hz h).trans_lt
      (ENNReal.ofReal_lt_one.mpr hϑ)) i j

/-- **The visitation under row bounds.** Let `Q` be a proper law of spectral radius below one
and `0 ≤ lo ≤ Q ≤ hi` entrywise. The Neumann series of `lo` converges, the visitation `v_Q` of
`Q` from `s` is finite and `0 ≤ v_lo ≤ v_Q`; `ρ(M_Q) ≤ ρ(M_hi)`; and if some `z > 0` and
`ϑ < 1` have `M_hi z ≤ ϑ z`, then `ρ(M_hi) ≤ ϑ`, the Neumann series of `hi` converges and
`v_Q ≤ v_hi`. -/
theorem visits_enclosure_of_row_bounds {Q lo hi : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (h0 : ∀ R (p : G.Production R), 0 ≤ lo R p)
    (hlo : ∀ R (p : G.Production R), lo R p ≤ Q R p) (hhi : ∀ R (p : G.Production R), Q R p ≤ hi R
        p)
    (s : V) :
    (HasSum (fun k : ℕ => ((G.meanMatrix lo)ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
        (G.treeLawVisitation lo s) ∧
      ∀ R : V, LawVisitation.visits Q s R ≠ ⊤ ∧
        0 ≤ G.treeLawVisitation lo s R ∧
        G.treeLawVisitation lo s R ≤ (LawVisitation.visits Q s R).toReal) ∧
    spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤
      spectralRadius ℂ ((G.meanMatrix hi).map Complex.ofReal) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix hi *ᵥ z) R ≤ ϑ * z R) →
      spectralRadius ℂ ((G.meanMatrix hi).map Complex.ofReal) ≤ ENNReal.ofReal ϑ ∧
        HasSum (fun k : ℕ => ((G.meanMatrix hi)ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
          (G.treeLawVisitation hi s) ∧
        ∀ R : V, (LawVisitation.visits Q s R).toReal ≤ G.treeLawVisitation hi s R := by
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := hQ.1
  have hMsum : ∀ i j, Summable fun k => (G.meanMatrix Q ^ k) i j :=
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub
  have hvis : ∀ R, (LawVisitation.visits Q s R).toReal = G.treeLawVisitation Q s R :=
    LawVisitation.toReal_visits_eq_treeLawVisitation hQ hsub s
  refine ⟨⟨hasSum_treeLawVisitation_of_summable (Matrix.summable_pow_of_le
      (G.meanMatrix_nonneg h0) (meanMatrix_le_meanMatrix hlo) hMsum) s, fun R => ⟨
      LawVisitation.visits_ne_top hQ hsub s R, treeLawVisitation_nonneg h0 s R, ?_⟩⟩,
    spectralRadius_meanMatrix_mono hQ0 hhi, fun z ϑ hz hϑ hcert => ?_⟩
  · rw [hvis R]
    exact treeLawVisitation_le_treeLawVisitation h0 hlo hMsum s R
  · have hhi0 : ∀ R (p : G.Production R), 0 ≤ hi R p := fun R p => (hQ0 R p).trans (hhi R p)
    have hHsum := summable_pow_meanMatrix_of_mulVec_le hhi0 hz hϑ hcert
    refine ⟨spectralRadius_meanMatrix_le_of_mulVec_le hhi0 hz hcert,
      hasSum_treeLawVisitation_of_summable hHsum s, fun R => ?_⟩
    rw [hvis R]
    exact treeLawVisitation_le_treeLawVisitation hQ0 hhi hHsum s R

/-- **The affine checks under row bounds.** Let `Q` be a proper law of spectral radius below
one with `lo ≤ Q ≤ hi` entrywise. The visitation `v_Q` from `s` is finite; any `x ≥ 0` with
`e_s + M_hiᵀ x ≤ x` lies above it, and any `y ≥ 0` with `y ≤ e_s + M_loᵀ y` lies below it. -/
theorem visits_affine_checks_of_row_bounds {Q lo hi : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (hlo : ∀ R (p : G.Production R), lo R p ≤ Q R p)
    (hhi : ∀ R (p : G.Production R), Q R p ≤ hi R p) (s : V) :
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    (∀ x : V → ℝ, (∀ R, 0 ≤ x R) →
      (∀ R, (Pi.single s 1 : V → ℝ) R + ((G.meanMatrix hi)ᵀ *ᵥ x) R ≤ x R) →
      ∀ R, (LawVisitation.visits Q s R).toReal ≤ x R) ∧
    ∀ y : V → ℝ, (∀ R, 0 ≤ y R) →
      (∀ R, y R ≤ (Pi.single s 1 : V → ℝ) R + ((G.meanMatrix lo)ᵀ *ᵥ y) R) →
      ∀ R, y R ≤ (LawVisitation.visits Q s R).toReal := by
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := hQ.1
  have hvis : ∀ R, (LawVisitation.visits Q s R).toReal = G.treeLawVisitation Q s R :=
    LawVisitation.toReal_visits_eq_treeLawVisitation hQ hsub s
  have hMT : ∀ i j, 0 ≤ (G.meanMatrix Q)ᵀ i j := fun i j => G.meanMatrix_nonneg hQ0 j i
  refine ⟨LawVisitation.visits_ne_top hQ hsub s, fun x hx hcert R => ?_, fun y hy hcert R => ?_⟩
  · rw [hvis R]
    refine Matrix.neumannSolve_le_of_affine_le hMT
      (fun i => (Pi.single_nonneg.mpr zero_le_one : (0 : V → ℝ) ≤ Pi.single s 1) i)
      hx (fun i => ?_) R
    refine le_trans ?_ (hcert i)
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact mul_le_mul_of_nonneg_right (meanMatrix_le_meanMatrix hhi j i) (hx j)
  · rw [hvis R]
    have hρ : spectralRadius ℂ ((G.meanMatrix Q)ᵀ.map Complex.ofReal) < 1 := by
      rw [Matrix.transpose_map, Matrix.spectralRadius_transpose]
      exact hsub
    refine le_neumannSolve_of_le_affine hMT hρ (fun i => ?_) R
    refine (hcert i).trans ?_
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact mul_le_mul_of_nonneg_right (meanMatrix_le_meanMatrix hlo j i) (hy j)

/-- **Narrower row bounds give narrower tree-law visitation bounds.** Let `Q` be rows whose mean
matrix has spectral radius below one, and `0 ≤ lo ≤ lo' ≤ Q ≤ hi' ≤ hi` entrywise. Then
`v_lo ≤ v_lo'` at every rule; and a checked vector `z > 0`, `ϑ < 1`, `M_hi z ≤ ϑ z` for the
wider upper rows is one for the narrower upper rows, with `v_hi' ≤ v_hi`. -/
theorem treeLawVisitation_mono_of_row_bounds {Q lo hi lo' hi' : G.ProdFun}
    (hsub : G.IsSubcriticalLaw Q) (h0 : ∀ R (p : G.Production R), 0 ≤ lo R p)
    (hl : ∀ R (p : G.Production R), lo R p ≤ lo' R p) (hlo' : ∀ R (p : G.Production R), lo' R p ≤ Q
        R p)
    (hhi' : ∀ R (p : G.Production R), Q R p ≤ hi' R p) (hh : ∀ R (p : G.Production R), hi' R p ≤ hi
        R p)
    (s : V) :
    (∀ R : V, G.treeLawVisitation lo s R ≤ G.treeLawVisitation lo' s R) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix hi *ᵥ z) R ≤ ϑ * z R) →
      (∀ R, (G.meanMatrix hi' *ᵥ z) R ≤ ϑ * z R) ∧
      ∀ R : V, G.treeLawVisitation hi' s R ≤ G.treeLawVisitation hi s R := by
  have hlo'0 : ∀ R (p : G.Production R), 0 ≤ lo' R p := fun R p => (h0 R p).trans (hl R p)
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hlo'0 R p).trans (hlo' R p)
  have hhi'0 : ∀ R (p : G.Production R), 0 ≤ hi' R p := fun R p => (hQ0 R p).trans (hhi' R p)
  have hhi0 : ∀ R (p : G.Production R), 0 ≤ hi R p := fun R p => (hhi'0 R p).trans (hh R p)
  have hL'sum : ∀ i j, Summable fun k => (G.meanMatrix lo' ^ k) i j :=
    Matrix.summable_pow_of_le (G.meanMatrix_nonneg hlo'0)
      (meanMatrix_le_meanMatrix hlo')
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub)
  refine ⟨fun R => treeLawVisitation_le_treeLawVisitation h0 hl hL'sum s R,
    fun z ϑ hz hϑ hcert => ⟨fun R => le_trans ?_ (hcert R),
      fun R => treeLawVisitation_le_treeLawVisitation hhi'0 hh
        (summable_pow_meanMatrix_of_mulVec_le hhi0 hz hϑ hcert) s R⟩⟩
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (meanMatrix_le_meanMatrix hh R j) (hz j).le

namespace PricedGrammar

omit [DecidableEq V] in
/-- **A narrower bracket gives narrower row bounds.** At a priced grammar of any skeleton, for
two brackets with `Γ̄^lo ≤ Γ̄^lo′` and `Γ̄^hi′ ≤ Γ̄^hi` (each end a subsolution, resp.
supersolution, of the charge system), `P̲ ≤ P̲′` and `P̄′ ≤ P̄` at every production. -/
theorem rowBounds_mono (P : G.PricedGrammar) {Γlo Γhi Γlo' Γhi' : V → ℝ}
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (hlo' : G.IsSubsolution P.charge P.shares Γlo')
    (hhi' : G.IsSupersolution P.charge P.shares Γhi')
    (hl : ∀ R, Γlo R ≤ Γlo' R) (hh : ∀ R, Γhi' R ≤ Γhi R) (R : V) (p : G.Production R) :
    P.rowLo Γlo Γhi R p ≤ P.rowLo Γlo' Γhi' R p ∧ P.rowHi Γlo' Γhi' R p ≤ P.rowHi Γlo Γhi R p := by
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have hm : 0 < P.shares R p := P.isShareVector.1 R p
  have hpos : ∀ x : V → ℝ, (∀ S, 0 ≤ x S) → 0 < G.prodChargeFun P.charge x R p :=
    fun x hx => G.prodChargeFun_pos_of_nonneg P.charge_pos (fun S => hx S) R p
  have hmono : ∀ x y : V → ℝ, (∀ S, x S ≤ y S) →
      G.prodChargeFun P.charge x R p ≤ G.prodChargeFun P.charge y R p :=
    fun x y hxy => prodCharge_mono hxy p
  constructor
  · unfold rowLo
    gcongr
    · exact mul_nonneg hm.le (hlo'.1 R)
    · exact mul_pos hn (hpos Γhi' hhi'.1)
    · exact hl R
    · exact hmono _ _ hh
  · unfold rowHi
    gcongr
    · exact mul_nonneg hm.le (hhi.1 R)
    · exact mul_pos hn (hpos Γlo hlo.1)
    · exact hh R
    · exact hmono _ _ hl

/-- **The visitation under a bracket**, at a priced grammar on a skeleton: with row bounds `P̲ ≤ P ≤
P̄` read from a subsolution `Γ̄^lo` and a supersolution `Γ̄^hi`, the lower Neumann series converges,
the true visitation `v_s` is finite and `0 ≤ v̲_s ≤ v_s`, `ρ(M) ≤ ρ(M̄)`, and a checked vector `z >
0`, `ϑ < 1`, `M̄ z ≤ ϑ z` gives `ρ(M̄) ≤ ϑ`, the convergence of the upper Neumann series and `v_s ≤
v̄_s`. -/
theorem visits_bracket_enclosure (P : G.PricedGrammar) (s : V)
    (Γlo Γhi : V → ℝ) (hlo : G.IsSubsolution P.charge P.shares Γlo)
    (hhi : G.IsSupersolution P.charge P.shares Γhi) :
    (HasSum (fun k : ℕ => ((G.meanMatrix (P.rowLo Γlo Γhi))ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
        (G.treeLawVisitation (P.rowLo Γlo Γhi) s) ∧
      ∀ R : V, LawVisitation.visits P.output s R ≠ ⊤ ∧
        0 ≤ G.treeLawVisitation (P.rowLo Γlo Γhi) s R ∧
        G.treeLawVisitation (P.rowLo Γlo Γhi) s R ≤ (LawVisitation.visits P.output s R).toReal) ∧
    spectralRadius ℂ ((G.meanMatrix P.output).map Complex.ofReal) ≤
      spectralRadius ℂ ((G.meanMatrix (P.rowHi Γlo Γhi)).map Complex.ofReal) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      spectralRadius ℂ ((G.meanMatrix (P.rowHi Γlo Γhi)).map Complex.ofReal) ≤
          ENNReal.ofReal ϑ ∧
        HasSum
          (fun k : ℕ => ((G.meanMatrix (P.rowHi Γlo Γhi))ᵀ ^ k) *ᵥ (Pi.single s 1 : V → ℝ))
          (G.treeLawVisitation (P.rowHi Γlo Γhi) s) ∧
        ∀ R : V,
          (LawVisitation.visits P.output s R).toReal ≤ G.treeLawVisitation (P.rowHi Γlo Γhi) s R :=
  visits_enclosure_of_row_bounds P.output_isProperLaw (P.isSubcriticalLaw_output)
    (P.bracket_lower_row_nonneg hlo hhi)
    (fun R p => (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi R p).1)
    (fun R p => (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi R p).2) s

/-- **The affine checks under a bracket**, at a priced grammar, for a subsolution `Γ̄^lo` and a
supersolution `Γ̄^hi` of its charge system. With `M̲` and `M̄` the mean matrices of the lower and
the upper row bounds, the visitation `v_s` of the pricing output from `s` is finite, any `x ≥ 0`
with `e_s + M̄ᵀ x ≤ x` lies above it and any `y ≥ 0` with `y ≤ e_s + M̲ᵀ y` lies below it. -/
theorem visits_bracket_affine_checks (P : G.PricedGrammar) (s : V)
    (Γlo Γhi : V → ℝ) (hlo : G.IsSubsolution P.charge P.shares Γlo)
    (hhi : G.IsSupersolution P.charge P.shares Γhi) :
    (∀ R : V, LawVisitation.visits P.output s R ≠ ⊤) ∧
    (∀ x : V → ℝ, (∀ R, 0 ≤ x R) →
      (∀ R, (Pi.single s 1 : V → ℝ) R + ((G.meanMatrix (P.rowHi Γlo Γhi))ᵀ *ᵥ x) R ≤ x R) →
      ∀ R, (LawVisitation.visits P.output s R).toReal ≤ x R) ∧
    ∀ y : V → ℝ, (∀ R, 0 ≤ y R) →
      (∀ R, y R ≤ (Pi.single s 1 : V → ℝ) R + ((G.meanMatrix (P.rowLo Γlo Γhi))ᵀ *ᵥ y) R) →
      ∀ R, y R ≤ (LawVisitation.visits P.output s R).toReal :=
  visits_affine_checks_of_row_bounds P.output_isProperLaw
    (P.isSubcriticalLaw_output)
    (fun R p => (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi R p).1)
    (fun R p => (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi R p).2) s

/-- **The tree-law visitation bounds are monotone in the bracket**, at a priced grammar: for two
brackets, each made of a subsolution and a supersolution of its charge system, with the second
narrower (`Γ̄^lo ≤ Γ̄^lo′`, `Γ̄^hi′ ≤ Γ̄^hi`), the row bounds narrow, the lower tree-law visitation
grows (`v̲_s ≤ v̲′_s`), and a checked vector of the wider bracket (`z > 0`, `ϑ < 1`, `M̄ z ≤ ϑ z`
for the mean matrix `M̄` of its upper row bounds) is one of the narrower bracket, with
`v̄′_s ≤ v̄_s`. -/
theorem bracket_treeLawVisitation_mono (P : G.PricedGrammar) (s : V)
    (Γlo Γhi Γlo' Γhi' : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (hlo' : G.IsSubsolution P.charge P.shares Γlo')
    (hhi' : G.IsSupersolution P.charge P.shares Γhi')
    (hl : ∀ R, Γlo R ≤ Γlo' R) (hh : ∀ R, Γhi' R ≤ Γhi R) :
    (∀ (R : V) (p : G.Production R), P.rowLo Γlo Γhi R p ≤ P.rowLo Γlo' Γhi' R p ∧
      P.rowHi Γlo' Γhi' R p ≤ P.rowHi Γlo Γhi R p) ∧
    (∀ R : V, G.treeLawVisitation (P.rowLo Γlo Γhi) s R ≤ G.treeLawVisitation (P.rowLo Γlo' Γhi') s
        R) ∧
    ∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      (∀ R, (G.meanMatrix (P.rowHi Γlo' Γhi') *ᵥ z) R ≤ ϑ * z R) ∧
      ∀ R : V,
        G.treeLawVisitation (P.rowHi Γlo' Γhi') s R ≤ G.treeLawVisitation (P.rowHi Γlo Γhi) s R :=
  ⟨P.rowBounds_mono hlo hhi hlo' hhi' hl hh,
    treeLawVisitation_mono_of_row_bounds (P.isSubcriticalLaw_output)
      (P.bracket_lower_row_nonneg hlo hhi)
      (fun R p => (P.rowBounds_mono hlo hhi hlo' hhi' hl hh R p).1)
      (fun R p => (P.rowLo_le_output_le_rowHi Γlo' Γhi' hlo' hhi' R p).1)
      (fun R p => (P.rowLo_le_output_le_rowHi Γlo' Γhi' hlo' hhi' R p).2)
      (fun R p => (P.rowBounds_mono hlo hhi hlo' hhi' hl hh R p).2) s⟩

end PricedGrammar

end Skeleton

/-- **The ends of a visit-weighted sum enclose it.** For visits `0 ≤ v̲ ≤ v ≤ v̄` and row values
`φ̲ ≤ φ ≤ φ̄` of either sign, `encloseLo v̲ v̄ φ̲ ≤ Σ_R v(R)·φ(R) ≤ encloseHi v̲ v̄ φ̄`. -/
theorem encloseLo_le_sum_mul_le_encloseHi {V : Type*} [Fintype V]
    {v φ φlo φhi vLo vHi : V → ℝ} (hφ : ∀ R, φlo R ≤ φ R ∧ φ R ≤ φhi R)
    (hv : ∀ R, 0 ≤ vLo R ∧ vLo R ≤ v R ∧ v R ≤ vHi R) :
    encloseLo vLo vHi φlo ≤ ∑ R, v R * φ R ∧ ∑ R, v R * φ R ≤ encloseHi vLo vHi φhi := by
  have hv0 : ∀ R, 0 ≤ v R := fun R => (hv R).1.trans (hv R).2.1
  refine ⟨Finset.sum_le_sum fun R _ => ?_, Finset.sum_le_sum fun R _ => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hφ R).1 (hv0 R))
    rcases le_total 0 (φlo R) with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (hv R).2.1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right (hv R).2.2 h)
  · refine (mul_le_mul_of_nonneg_left (hφ R).2 (hv0 R)).trans ?_
    rcases le_total 0 (φhi R) with h | h
    · exact (mul_le_mul_of_nonneg_right (hv R).2.2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right (hv R).2.1 h).trans (le_max_left _ _)

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Every visit-weighted row functional is enclosed**, at every drawn row assignment (a pricing
output, or the drawn rows of a cut pricing) on a skeleton: the visitation `v_s` is finite, and for
any numbers per rule `φ̲ ≤ φ ≤ φ̄` (either sign) and any `0 ≤ v̲ ≤ v_s ≤ v̄`, `encloseLo v̲ v̄ φ̲ ≤
Σ_R v_s(R)·φ(R) ≤ encloseHi v̲ v̄ φ̄`. -/
theorem visitWeighted_enclosure_of_isDrawnRows {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (φ φlo φhi vLo vHi : V → ℝ) (hφ : ∀ R, φlo R ≤ φ R ∧ φ R ≤ φhi R)
    (hv : ∀ R, 0 ≤ vLo R ∧ vLo R ≤ (LawVisitation.visits Q s R).toReal ∧
      (LawVisitation.visits Q s R).toReal ≤ vHi R) :
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    encloseLo vLo vHi φlo ≤ ∑ R, (LawVisitation.visits Q s R).toReal * φ R ∧
    ∑ R, (LawVisitation.visits Q s R).toReal * φ R ≤ encloseHi vLo vHi φhi :=
  ⟨LawVisitation.visits_ne_top (Skeleton.isProperLaw_of_isDrawnRows hQ)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s,
    encloseLo_le_sum_mul_le_encloseHi hφ hv⟩

end Skeleton

end PricedGrammars
