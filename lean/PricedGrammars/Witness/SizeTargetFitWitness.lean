/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
public import PricedGrammars.Estimation.ShareEstimators
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.DerivationLaw.Census.DressedCensusRadius
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The size-tilted reading of a fit is not the size-constrained maximum likelihood

On the two-rule linear chain `S → ⟨S⟩ | ⟨A⟩`, `A → ⟨A⟩ | a` this module computes the plug-in fit
of a corpus with `n` stays and `n` exits at `S` and `n/3` stays and `n` exits at `A` (stays
`(1/2, 1/4)`, expected size `10/3`), the size-tilted reading of that fit at a parameter `x`
below the radius of convergence `2` (stays `(x/2, x/4)`), and the Lagrange condition of the
corpus log-likelihood on the laws of a fixed expected size at those stays. Both the expected-size
equation `10/3` and the Lagrange condition hold only at `x = 1`: at every other target the tilt
of the fit is not a stationary point of the size-constrained likelihood.

## Main definitions

* `SizeTargetFitWitness.skeleton` — the chain (`S = 0`, `A = 1`; production `true` the stay).
* `SizeTargetFitWitness.rows`, `SizeTargetFitWitness.counts` — rows with stays `p`, `r`; the counts
  of `n` derivations.
* `SizeTargetFitWitness.corpus` — two derivations with weights `1`, `2` carrying the counts of
  three derivations.

## Main results

* `SizeTargetFitWitness.size_target_fit_witness` — the assembled witness.
* `SizeTargetFitWitness.repricedOutput_plugIn` — at `n > 0` the plug-in fit is `rows (1/2) (1/4)` on
  either arm at every positive charge and base share vector.
* `SizeTargetFitWitness.sum_treeLawVisitation_rows` — expected size `1/(1 − p) + 1/(1 − r)` for
  `p, r ∈ [0, 1)`.
* `SizeTargetFitWitness.sizeTiltRows_rows` — the tilt multiplies each stay by `x`, `0 < x < 2`.
* `SizeTargetFitWitness.sum_treeLawVisitation_tilt_eq_iff`, `SizeTargetFitWitness.lagrange_iff` —
  each condition holds only at `x = 1`.
* `Skeleton.derivProductionCount_childlessDeriv`, `Skeleton.derivProductionCount_singleChildDeriv`
  — the uses of a production along a childless or single-child node (any grammar).

## Modeling decisions

* The skeleton, rows and counts are written by their formulas; rows are named, never installed.
* The expected size of rows is the total tree-law visitation `Σ_R v_S(R)`
  (`Skeleton.treeLawVisitation`).
* The Lagrange condition is read as: the two partial derivatives of the log-likelihood are one
  common multiple of those of the expected size, at the stays `(x/2, x/4)`.

## Scope

This module is a witness: one hand-built grammar on which the size-tilted reading of a fit differs
from the size-constrained maximum likelihood; nothing here is a statement about every admissible
grammar beyond the two general node-count lemmas.

## Tags

witness, size target, size tilt, maximum likelihood, Lagrange condition, linear chain
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology Matrix

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The childless derivation of `p` uses the production `q` once if `q = p`, else never. -/
theorem derivProductionCount_childlessDeriv {T : V} (q : G.Production T) {R : V}
    (p : G.Production R) (h : ∀ U, G.mult R p U = 0) :
    derivProductionCount G q (childlessDeriv p h) = productionIndicator G q R p := by
  have : IsEmpty (Σ U, Fin (G.mult R p U)) := ⟨fun c => Fin.elim0 (Fin.cast (h c.1) c.2)⟩
  rw [childlessDeriv, CountFlow.derivProductionCount_node, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]

/-- The single-child derivation of `p` above `σ` uses the production `q` as often as `σ` does,
plus once if `q = p`. -/
theorem derivProductionCount_singleChildDeriv {T : V} (q : G.Production T)
    {R S : V} (p : G.Production R) (h : ∀ U, U ≠ S → G.mult R p U = 0) (hS : G.mult R p S = 1)
    (σ : G.Derivation S) :
    derivProductionCount G q (singleChildDeriv p h σ) =
      productionIndicator G q R p + derivProductionCount G q σ := by
  rw [singleChildDeriv, CountFlow.derivProductionCount_node, Fintype.sum_eq_single
    ⟨S, ⟨0, by omega⟩⟩ fun c hc => absurd (eq_single_occurrence h hS c) hc]
  simp

end Skeleton

namespace SizeTargetFitWitness

open Skeleton DerivationLaw BranchingGap

/-- **The two-rule linear chain** `S → ⟨S⟩ | ⟨A⟩`, `A → ⟨A⟩ | a` on `Fin 2` (`S = 0`, `A = 1`;
production `true` the stay, `false` the exit). -/
abbrev skeleton : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then cond (show Bool from p) (if S = 0 then 1 else 0) (if S = 1 then 1 else 0)
    else cond (show Bool from p) (if S = 1 then 1 else 0) 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The rows with stay probabilities `p` at `S` and `r` at `A`. -/
noncomputable abbrev rows (p r : ℝ) : skeleton.ProdFun :=
  fun R q => if R = 0 then cond (show Bool from q) p (1 - p) else cond (show Bool from q) r (1 - r)

/-- The counts of `n` derivations: `n` stays and `n` exits at `S`, `n/3` stays and `n` exits at
`A`. -/
noncomputable abbrev counts (n : ℝ) : skeleton.ProdFun :=
  fun R p => if R = 0 then n else cond (show Bool from p) (n / 3) n

/-! ### The derivations -/

/-- The exit `a` at `A`. -/
def aExit : skeleton.Derivation 1 :=
  childlessDeriv (R := (1 : Fin 2)) false fun _ => rfl

/-- The stay at `A`, above a derivation from `A`. -/
def aStay (σ : skeleton.Derivation 1) : skeleton.Derivation 1 :=
  singleChildDeriv (R := (1 : Fin 2)) (S := 1) true (fun U hU => by simp [hU]) σ

/-- The exit `⟨A⟩` at `S`, above a derivation from `A`. -/
def sExit (σ : skeleton.Derivation 1) : skeleton.Derivation 0 :=
  singleChildDeriv (R := (0 : Fin 2)) (S := 1) false (fun U hU => by simp [hU]) σ

/-- The stay at `S`, above a derivation from `S`. -/
def sStay (σ : skeleton.Derivation 0) : skeleton.Derivation 0 :=
  singleChildDeriv (R := (0 : Fin 2)) (S := 0) true (fun U hU => by simp [hU]) σ

/-- **The grammar is productive and preconditioned at `S`.** -/
theorem admissible : skeleton.Productive ∧ skeleton.IsPreconditioned 0 := by
  refine ⟨(absorbing_iff_productive skeleton).1 fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · exact ⟨sExit aExit⟩
    · exact ⟨aExit⟩
  · fin_cases R
    · exact (reach_iff_eq_or_reach skeleton).2 (Or.inl rfl)
    · exact (reach_iff_eq_or_reach skeleton).2
        (Or.inr (Relation.TransGen.single ⟨false, by decide⟩))

/-- The witness grammar is admissible from `S` at every positive charge. -/
theorem isAdmissibleGrammar {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.IsAdmissibleGrammar 0 γ :=
  ⟨admissible.2, admissible.1, hγ.isActiveCharge 0⟩

/-- The uses of a production along the four derivation steps. -/
theorem derivProductionCount_steps {T : Fin 2} (q : skeleton.Production T) :
    (∀ σ, derivProductionCount skeleton q (sStay σ) =
      productionIndicator skeleton q 0 true + derivProductionCount skeleton q σ) ∧
    (∀ σ, derivProductionCount skeleton q (sExit σ) =
      productionIndicator skeleton q 0 false + derivProductionCount skeleton q σ) ∧
    (∀ σ, derivProductionCount skeleton q (aStay σ) =
      productionIndicator skeleton q 1 true + derivProductionCount skeleton q σ) ∧
    derivProductionCount skeleton q aExit = productionIndicator skeleton q 1 false :=
  ⟨fun σ => derivProductionCount_singleChildDeriv _ _ _ rfl σ,
    fun σ => derivProductionCount_singleChildDeriv _ _ _ rfl σ,
    fun σ => derivProductionCount_singleChildDeriv _ _ _ rfl σ,
    derivProductionCount_childlessDeriv _ _ _⟩

/-- The two derivations of the witness corpus: `S → ⟨S⟩ → ⟨A⟩ → ⟨A⟩ → a` and
`S → ⟨S⟩ → ⟨A⟩ → a`. -/
def corpusTree : Fin 2 → skeleton.Derivation 0 :=
  ![sStay (sExit (aStay aExit)), sStay (sExit aExit)]

/-- **A corpus with the counts of three derivations**: the two derivations of `corpusTree` with
weights `1` and `2`. -/
noncomputable def corpus : skeleton.Corpus 0 where
  size := 2
  tree := corpusTree
  weight := ![1, 2]
  weight_pos i := by fin_cases i <;> norm_num

/-- The witness corpus has the counts of three derivations. -/
theorem corpus_count : corpus.count = counts 3 := by
  funext R q
  rw [Corpus.count_apply]
  change ∑ i : Fin 2, ![(1 : ℝ), 2] i * (derivProductionCount skeleton q (corpusTree i)).toReal = _
  obtain ⟨h1, h2, h3, h4⟩ := derivProductionCount_steps q
  simp only [corpusTree, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, h3,
    h4]
  fin_cases R <;> cases q <;> simp [productionIndicator, counts] <;> norm_num

/-- **The plug-in fit of the witness counts**: at `n > 0` derivations' counts, on either arm, at
every positive charge and base share vector, the plug-in fit has stays `1/2` at `S` and `1/4` at
`A`. -/
theorem repricedOutput_plugIn (n : ℝ) (hn : 0 < n) (c : skeleton.Corpus 0)
    (hc : c.count = counts n) (cut : Bool) {γ m0 : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) (hm0 : skeleton.IsShareVector m0) :
    (skeleton.cutIf cut).repricedOutput γ
        (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0) =
      rows (1 / 2) (1 / 4) := by
  funext R q
  have hvis : c.IsVisited R := by
    change 0 < c.ruleCount R
    rw [Corpus.ruleCount_apply, hc, Fintype.sum_bool]
    fin_cases R
    · change 0 < n + n
      positivity
    · change 0 < n / 3 + n
      positivity
  rw [c.repricedOutput_plugIn skeleton 0 γ (isAdmissibleGrammar hγ) cut m0 hm0 R hvis q,
    Corpus.ruleCount_apply, hc, Fintype.sum_bool]
  fin_cases R <;> cases q
  · change n / (n + n) = 1 - 1 / 2
    field_simp
    ring
  · change n / (n + n) = 1 / 2
    field_simp
    ring
  · change n / (n / 3 + n) = 1 - 1 / 4
    field_simp
    ring
  · change n / 3 / (n / 3 + n) = 1 / 4
    field_simp
    ring

/-- The mean matrix of the rows with stays `p`, `r`: `M = [[p, 1 − p], [0, r]]`. -/
theorem meanMatrix_rows (p r : ℝ) : skeleton.meanMatrix (rows p r) = !![p, 1 - p; 0, r] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [meanMatrix_apply]

/-- **The expected size of the rows with stays `p, r ∈ [0, 1)`**: `1/(1 − p) + 1/(1 − r)`, the
visits `1/(1 − p)` of `S` and `1/(1 − r)` of `A`. -/
theorem sum_treeLawVisitation_rows {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    ∑ R, skeleton.treeLawVisitation (rows p r) 0 R = 1 / (1 - p) + 1 / (1 - r) := by
  have hp : 0 < 1 - p := sub_pos.2 hp1
  have hr : 0 < 1 - r := sub_pos.2 hr1
  have hA : ∀ i j, 0 ≤ (skeleton.meanMatrix (rows p r))ᵀ i j := by
    rw [meanMatrix_rows]
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hρ := Matrix.spectralRadius_lt_one_of_affine (v := ![1 / (1 - p), 2 / (1 - r)]) hA
    (fun i => by
      fin_cases i
      · change 0 ≤ 1 / (1 - p)
        positivity
      · change 0 ≤ 2 / (1 - r)
        positivity) (fun i => by
      rw [meanMatrix_rows]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring)
  have hy : (![1 / (1 - p), 1 / (1 - r)] : Fin 2 → ℝ) =
      Pi.single 0 1 + (skeleton.meanMatrix (rows p r))ᵀ *ᵥ ![1 / (1 - p), 1 / (1 - r)] := by
    rw [meanMatrix_rows]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
  rw [treeLawVisitation_eq, ← Matrix.eq_neumannSolve_of_spectralRadius_lt_one hρ hy,
    Fin.sum_univ_two]
  simp

/-- **The size tilt of the fit multiplies each stay by `x`**: below the radius of convergence
`2`, the size tilt of the rows with stays `(1/2, 1/4)` at `x` has stays `(x/2, x/4)`. -/
theorem sizeTiltRows_rows {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    skeleton.sizeTiltRows (rows (1 / 2) (1 / 4)) x = rows (x / 2) (x / 4) := by
  have hQpos : skeleton.IsPositiveLaw (rows (1 / 2) (1 / 4)) := by
    intro R q
    fin_cases R <;> cases q <;> norm_num [rows]
  have h4 : 0 < 4 - x := by linarith
  have h2 : 0 < 2 - x := by linarith
  have hfin : ∀ R, sizeTransform skeleton (rows (1 / 2) (1 / 4)) x R ≠ ⊤ :=
    sizeTransform_ne_top_of_postfixed (fun R q => (hQpos R q).le) hx0.le
      (Z := ![3 * x ^ 2 / ((4 - x) * (2 - x)), 3 * x / (4 - x)])
      (fun S => by
        fin_cases S <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> positivity) (fun R => by
        refine le_of_eq ?_
        rw [tiltOp, Fintype.sum_bool, Fin.prod_univ_two, Fin.prod_univ_two]
        fin_cases R
        · change (1 / 2 : ℝ) * x * ((3 * x ^ 2 / ((4 - x) * (2 - x))) ^ 1 *
              (3 * x / (4 - x)) ^ 0) + (1 - 1 / 2) * x * ((3 * x ^ 2 / ((4 - x) * (2 - x))) ^ 0 *
              (3 * x / (4 - x)) ^ 1) = 3 * x ^ 2 / ((4 - x) * (2 - x))
          field_simp
          ring
        · change (1 / 4 : ℝ) * x * ((3 * x ^ 2 / ((4 - x) * (2 - x))) ^ 0 *
              (3 * x / (4 - x)) ^ 1) + (1 - 1 / 4) * x * ((3 * x ^ 2 / ((4 - x) * (2 - x))) ^ 0 *
              (3 * x / (4 - x)) ^ 0) = 3 * x / (4 - x)
          field_simp
          ring)
  have hne : ∀ R, sizeTransform skeleton (rows (1 / 2) (1 / 4)) x R ≠ 0 := fun R =>
    (sizeTransform_pos admissible.1 hQpos hx0 R).ne'
  have hZ : ∀ R, (sizeTransform skeleton (rows (1 / 2) (1 / 4)) x R).toReal ≠ 0 := fun R =>
    (ENNReal.toReal_pos (hne R) (hfin R)).ne'
  have hprop := isProperLaw_sizeTiltRows (fun R q => (hQpos R q).le) hx0.le hfin
    hne
  have hstay : ∀ R, skeleton.sizeTiltRows (rows (1 / 2) (1 / 4)) x R true =
      rows (x / 2) (x / 4) R true := by
    intro R
    rw [sizeTiltRows_apply, Fin.prod_univ_two]
    fin_cases R
    · change 1 / 2 * x * ((sizeTransform skeleton (rows (1 / 2) (1 / 4)) x 0).toReal ^ 1 *
          (sizeTransform skeleton (rows (1 / 2) (1 / 4)) x 1).toReal ^ 0) /
          (sizeTransform skeleton (rows (1 / 2) (1 / 4)) x 0).toReal = x / 2
      rw [pow_one, pow_zero, mul_one, mul_div_assoc, div_self (hZ 0)]
      ring
    · change 1 / 4 * x * ((sizeTransform skeleton (rows (1 / 2) (1 / 4)) x 0).toReal ^ 0 *
          (sizeTransform skeleton (rows (1 / 2) (1 / 4)) x 1).toReal ^ 1) /
          (sizeTransform skeleton (rows (1 / 2) (1 / 4)) x 1).toReal = x / 4
      rw [pow_one, pow_zero, one_mul, mul_div_assoc, div_self (hZ 1)]
      ring
  funext R q
  cases q
  · have hsum := hprop.2 R
    rw [Fintype.sum_bool, hstay R] at hsum
    rw [eq_sub_of_add_eq' hsum]
    fin_cases R <;> rfl
  · exact hstay R

/-- **The tilt meets the fit's expected size only at `x = 1`**: for `0 < x < 2` the expected size
`2/(2 − x) + 4/(4 − x)` of the stays `(x/2, x/4)` is `10/3` exactly at `x = 1`. -/
theorem sum_treeLawVisitation_tilt_eq_iff {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    ∑ R, skeleton.treeLawVisitation (rows (x / 2) (x / 4)) 0 R = 10 / 3 ↔ x = 1 := by
  obtain ⟨hx0, hx2⟩ := hx
  rw [sum_treeLawVisitation_rows (by positivity) (by linarith) (by positivity) (by linarith)]
  have h2 : (1 : ℝ) - x / 2 ≠ 0 := by linarith
  have h4 : (1 : ℝ) - x / 4 ≠ 0 := by linarith
  constructor
  · intro h
    rw [div_add_div _ _ h2 h4, div_eq_div_iff (mul_ne_zero h2 h4) (by norm_num)] at h
    have hq : (x - 1) * (5 * x - 16) = 0 := by linear_combination (-4 : ℝ) * h
    rcases mul_eq_zero.1 hq with h1 | h1
    · linarith
    · linarith
  · rintro rfl
    norm_num

/-- The derivative in the stay `p` at `S` of the corpus log-likelihood, at `p = x/2`. Here
`0 < x < 2` and the stay at `A` is `x/4`. -/
theorem deriv_logLik_stayS (n : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    deriv (fun p => ∑ R, ∑ q : skeleton.Production R, counts n R q *
        Real.log (rows p (x / 4) R q)) (x / 2) =
      n * (x / 2)⁻¹ + n * (-1 / (1 - x / 2)) := by
  obtain ⟨hx0, hx2⟩ := hx
  have hf : (fun p => ∑ R, ∑ q : skeleton.Production R, counts n R q *
        Real.log (rows p (x / 4) R q)) = fun p => n * Real.log p + n * Real.log (1 - p) +
          (n / 3 * Real.log (x / 4) + n * Real.log (1 - x / 4)) := by
    funext p
    simp only [Fin.sum_univ_two, Fintype.sum_bool, counts, rows, Fin.isValue, if_true,
      one_ne_zero, if_false, cond_true, cond_false]
  have hd : HasDerivAt (fun p => n * Real.log p + n * Real.log (1 - p) +
      (n / 3 * Real.log (x / 4) + n * Real.log (1 - x / 4)))
      (n * (x / 2)⁻¹ + n * (-1 / (1 - x / 2))) (x / 2) :=
    (((Real.hasDerivAt_log (by positivity)).const_mul n).add
      ((((hasDerivAt_id' (x / 2)).const_sub 1).log (by linarith)).const_mul n)).add_const _
  rw [hf, hd.deriv]

/-- The derivative in the stay `r` at `A` of the corpus log-likelihood, at `r = x/4`. -/
theorem deriv_logLik_stayA (n : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    deriv (fun r => ∑ R, ∑ q : skeleton.Production R, counts n R q *
        Real.log (rows (x / 2) r R q)) (x / 4) =
      n / 3 * (x / 4)⁻¹ + n * (-1 / (1 - x / 4)) := by
  obtain ⟨hx0, hx2⟩ := hx
  have hf : (fun r => ∑ R, ∑ q : skeleton.Production R, counts n R q *
        Real.log (rows (x / 2) r R q)) = fun r => n / 3 * Real.log r + n * Real.log (1 - r) +
          (n * Real.log (x / 2) + n * Real.log (1 - x / 2)) := by
    funext r
    simp only [Fin.sum_univ_two, Fintype.sum_bool, counts, rows, Fin.isValue, if_true,
      one_ne_zero, if_false, cond_true, cond_false]
    ring
  have hd : HasDerivAt (fun r => n / 3 * Real.log r + n * Real.log (1 - r) +
      (n * Real.log (x / 2) + n * Real.log (1 - x / 2)))
      (n / 3 * (x / 4)⁻¹ + n * (-1 / (1 - x / 4))) (x / 4) :=
    (((Real.hasDerivAt_log (by positivity)).const_mul (n / 3)).add
      ((((hasDerivAt_id' (x / 4)).const_sub 1).log (by linarith)).const_mul n)).add_const _
  rw [hf, hd.deriv]

/-- The derivative in the stay `p` at `S` of the expected size, at `p = x/2`. Here `0 < x < 2` and
the stay at `A` is `x/4`. -/
theorem deriv_size_stayS {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    deriv (fun p => ∑ R, skeleton.treeLawVisitation (rows p (x / 4)) 0 R) (x / 2) =
      -(-1) / (1 - x / 2) ^ 2 := by
  obtain ⟨hx0, hx2⟩ := hx
  have he : (fun p => ∑ R, skeleton.treeLawVisitation (rows p (x / 4)) 0 R) =ᶠ[𝓝 (x / 2)]
      fun p => (1 - p)⁻¹ + (1 - x / 4)⁻¹ := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < x / 2 by positivity)
      (show x / 2 < 1 by linarith)] with p hp
    rw [sum_treeLawVisitation_rows hp.1.le hp.2 (by positivity) (by linarith), one_div, one_div]
  have hd : HasDerivAt (fun p => (1 - p)⁻¹ + (1 - x / 4)⁻¹) (-(-1) / (1 - x / 2) ^ 2) (x / 2) :=
    (((hasDerivAt_id' (x / 2)).const_sub 1).inv (by linarith)).add_const _
  rw [he.deriv_eq, hd.deriv]

/-- The derivative in the stay `r` at `A` of the expected size, at `r = x/4`. Here `0 < x < 2` and
the stay at `S` is `x/2`. -/
theorem deriv_size_stayA {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    deriv (fun r => ∑ R, skeleton.treeLawVisitation (rows (x / 2) r) 0 R) (x / 4) =
      -(-1) / (1 - x / 4) ^ 2 := by
  obtain ⟨hx0, hx2⟩ := hx
  have he : (fun r => ∑ R, skeleton.treeLawVisitation (rows (x / 2) r) 0 R) =ᶠ[𝓝 (x / 4)]
      fun r => (1 - x / 2)⁻¹ + (1 - r)⁻¹ := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < x / 4 by positivity)
      (show x / 4 < 1 by linarith)] with r hr
    rw [sum_treeLawVisitation_rows (by positivity) (by linarith) hr.1.le hr.2, one_div, one_div]
  have hd : HasDerivAt (fun r => (1 - x / 2)⁻¹ + (1 - r)⁻¹) (-(-1) / (1 - x / 4) ^ 2) (x / 4) :=
    (((hasDerivAt_id' (x / 4)).const_sub 1).inv (by linarith)).const_add _
  rw [he.deriv_eq, hd.deriv]

/-- **The Lagrange condition of the size-constrained likelihood holds at the tilt only at
`x = 1`**: at the stays `(x/2, x/4)`, `0 < x < 2`, the partial derivatives of the corpus
log-likelihood of `n > 0` derivations' counts are proportional, with one multiplier, to those of
the expected size exactly when `x = 1`. -/
theorem lagrange_iff (n : ℝ) (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    (∃ lam : ℝ,
      deriv (fun p => ∑ R, ∑ q : skeleton.Production R, counts n R q *
          Real.log (rows p (x / 4) R q)) (x / 2) =
        lam * deriv (fun p => ∑ R, skeleton.treeLawVisitation (rows p (x / 4)) 0 R) (x / 2) ∧
      deriv (fun r => ∑ R, ∑ q : skeleton.Production R, counts n R q *
          Real.log (rows (x / 2) r R q)) (x / 4) =
        lam * deriv (fun r => ∑ R, skeleton.treeLawVisitation (rows (x / 2) r) 0 R) (x / 4)) ↔
      x = 1 := by
  rw [deriv_logLik_stayS n hx, deriv_logLik_stayA n hx, deriv_size_stayS hx, deriv_size_stayA hx]
  obtain ⟨hx0, hx2⟩ := hx
  have h2 : (1 : ℝ) - x / 2 ≠ 0 := by linarith
  have h4 : (1 : ℝ) - x / 4 ≠ 0 := by linarith
  have hx0' : x ≠ 0 := hx0.ne'
  constructor
  · rintro ⟨lam, h1, h3⟩
    have hkey : (n * (x / 2)⁻¹ + n * (-1 / (1 - x / 2))) * (-(-1) / (1 - x / 4) ^ 2) -
        (n / 3 * (x / 4)⁻¹ + n * (-1 / (1 - x / 4))) * (-(-1) / (1 - x / 2) ^ 2) = 0 := by
      rw [h1, h3]
      ring
    have hform : (n * (x / 2)⁻¹ + n * (-1 / (1 - x / 2))) * (-(-1) / (1 - x / 4) ^ 2) -
        (n / 3 * (x / 4)⁻¹ + n * (-1 / (1 - x / 4))) * (-(-1) / (1 - x / 2) ^ 2) =
        128 * n * (1 - x) ^ 2 / (3 * x * (2 - x) ^ 2 * (4 - x) ^ 2) := by
      have h2' : (2 : ℝ) - x ≠ 0 := by linarith
      have h4' : (4 : ℝ) - x ≠ 0 := by linarith
      field_simp
      ring
    rw [hform, div_eq_zero_iff] at hkey
    rcases hkey with h | h
    · have : (1 - x) ^ 2 = 0 := by
        rcases mul_eq_zero.1 h with h' | h'
        · rcases mul_eq_zero.1 h' with h'' | h''
          · norm_num at h''
          · exact absurd h'' hn.ne'
        · exact h'
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    · exfalso
      have : (0 : ℝ) < 3 * x * (2 - x) ^ 2 * (4 - x) ^ 2 := by
        have : (0 : ℝ) < 2 - x := by linarith
        have : (0 : ℝ) < 4 - x := by linarith
        positivity
      linarith
  · rintro rfl
    refine ⟨0, ?_, ?_⟩ <;> ring

/-- **The size tilt of the fit is not the size-constrained maximum likelihood.** On
`S → ⟨S⟩ | ⟨A⟩`, `A → ⟨A⟩ | a`: a corpus with the counts of three derivations exists; at the
counts of `n > 0` derivations the plug-in fit has stays `(1/2, 1/4)` on either arm, at every
positive charge and base share vector, and expected size `10/3`; for `0 < x < 2` the size tilt of
the fit has stays `(x/2, x/4)` and expected size `10/3` only at `x = 1`; and at those stays the
Lagrange condition of the corpus log-likelihood on the laws of a fixed expected size holds only at
`x = 1`. -/
theorem size_target_fit_witness :
    (∃ c : skeleton.Corpus 0, c.count = counts 3) ∧
    (∀ n : ℝ, 0 < n → ∀ c : skeleton.Corpus 0, c.count = counts n →
      ∀ (cut : Bool) (γ m0 : skeleton.ProdFun), skeleton.IsPositiveCharge γ →
        skeleton.IsShareVector m0 →
        (skeleton.cutIf cut).repricedOutput γ
            (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0) =
          rows (1 / 2) (1 / 4)) ∧
    ∑ R, skeleton.treeLawVisitation (rows (1 / 2) (1 / 4)) 0 R = 10 / 3 ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 2,
      skeleton.sizeTiltRows (rows (1 / 2) (1 / 4)) x = rows (x / 2) (x / 4) ∧
      (∑ R, skeleton.treeLawVisitation (rows (x / 2) (x / 4)) 0 R = 10 / 3 ↔ x = 1)) ∧
    ∀ n : ℝ, 0 < n → ∀ x ∈ Set.Ioo (0 : ℝ) 2,
      (∃ lam : ℝ,
        deriv (fun p => ∑ R, ∑ q : skeleton.Production R, counts n R q *
            Real.log (rows p (x / 4) R q)) (x / 2) =
          lam * deriv (fun p => ∑ R, skeleton.treeLawVisitation (rows p (x / 4)) 0 R) (x / 2) ∧
        deriv (fun r => ∑ R, ∑ q : skeleton.Production R, counts n R q *
            Real.log (rows (x / 2) r R q)) (x / 4) =
          lam * deriv (fun r => ∑ R, skeleton.treeLawVisitation (rows (x / 2) r) 0 R) (x / 4)) ↔
        x = 1 := by
  refine ⟨⟨corpus, corpus_count⟩, fun n hn c hc cut γ m0 hγ hm0 =>
    repricedOutput_plugIn n hn c hc cut hγ hm0, ?_, fun x hx =>
    ⟨sizeTiltRows_rows hx.1 hx.2, sum_treeLawVisitation_tilt_eq_iff hx⟩,
    fun n hn x hx => lagrange_iff n hn hx⟩
  rw [sum_treeLawVisitation_rows (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end SizeTargetFitWitness

end PricedGrammars
