/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.Census.CensusPressure
import PricedGrammars.Classical.NonnegMatrix.CirculationCriticality
import PricedGrammars.Classical.SingularityAnalysis.TreeSystemIrreducibleSizeLaw
import PricedGrammars.DerivationLaw.Census.OneRuleSizeLaw
import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
import PricedGrammars.Skeleton.DownClosureSize

/-!
# The size law of a grammar at a critical irreducible law

Let `G` be a skeleton and `Q` nonnegative rows on it. A derivation `τ` from a rule `R` carries
the mass `Q(τ) = Π_{nodes} Q(p|T)` (`Skeleton.Derivation.prob`), its size is its number of
applied productions (`DerivationLaw.nodeCount`), and the mass of size `n` is the stratum sum
`Skeleton.strataSum Q R n 1 = Σ_{|τ| = n} Q(τ)`. With the offspring polynomial system
`𝔉_Q(Y)_T = Σ_p Q(p|T) Π_S Y_S ^ c_p(S)` (`Skeleton.offspringSystem`, `c_p(S)` the number of
references of `p` to `S`), this module identifies the masses of size `n` with the coefficients
of the multitype tree function `y = z 𝔉_Q(y)` (`MonotonePolySystem.treeCoeff`), and reads the
multitype size law `MonotonePolySystem.isEquivalent_treeCoeff` at a critical proper law with an
irreducible mean matrix, where the characteristic point is `ρ = 1`, `τ = 𝟙`: the mass of the
derivations of size `n` from every rule decays like `c_R n^{−3/2}`. It is the multitype form of
the one-rule size law of `PricedGrammars/DerivationLaw/Census/OneRuleSizeLaw.lean`.

## Main results

* `PricedGrammars.Skeleton.strataSum_eq_ofReal_treeCoeff_offspringSystem` — **the size strata
  are the tree function's coefficients**: on a skeleton, at any nonnegative rows,
  for every rule `R` and size `n`, the mass of size `n` from `R` is `[zⁿ] y_R` of the tree
  function of `𝔉_Q` (`toReal_strataSum_eq_treeCoeff_offspringSystem`: the same in `ℝ`).
* `PricedGrammars.Skeleton.isEquivalent_toReal_strataSum_of_isIrreducible` — **the size law at a
  critical irreducible law**: `Q` a proper law, the mean matrix `M_Q = meanMatrix Q`
  irreducible with strictly positive `u ᵥ* M_Q = u` and `M_Q *ᵥ v = v` (criticality), a
  production of positive probability with at least two references (nonlinearity), and from
  every rule two consecutive sizes of positive mass (aperiodicity). Then for every `R` the mass
  of size `n` is `~ v_R √(⟨u, 𝟙⟩ / (2π H)) n^{−3/2}`,
  `H = ⟨u, 𝔉_Q″(𝟙)[v, v]⟩ = Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]`.
* `PricedGrammars.Skeleton.isEquivalent_toReal_strataSum_of_isIrreducible_four_pi` — the same
  with the constant `v_R √(⟨u, 𝟙⟩ / (4π B))`, `B = H / 2` the constant of Kolmogorov's estimate
  for the depth (`Skeleton.tendsto_mul_tsum_lt_height_rowsLaw`).
* `PricedGrammars.Skeleton.exists_isEquivalent_toReal_strataSum_of_realRadius_eq_one` — the same
  from `ρ(M_Q) = 1` (`Matrix.realRadius`): strictly positive fixed vectors with `u ⬝ᵥ v = 1`
  exist, and the size law holds with them.
* `PricedGrammars.Skeleton.isEquivalent_derivPMFOfConsistent_nodeCount_eq` — the size law read on
  the derivation law `CriticalSize.derivPMFOfConsistent` of the rows, under the same hypotheses
  (total mass one is derived, not assumed): `ℙ(|τ| = n)` has the same equivalent.
* `PricedGrammars.Skeleton.exists_strataSum_pos_and_succ_pos` — a sufficient condition for the
  aperiodicity hypothesis: every rule has a production of positive row with no references and
  one with exactly one reference.

## Modeling decisions

* **The law is read, not formed.** `Q` is the caller's: the identification needs only
  nonnegative rows (a weighted grammar), the size law a proper law (`Skeleton.IsProperLaw`). The
  masses are read at `Q`; nothing here forms, edits or installs a law. Masses are in `ℝ≥0∞`
  and the asymptotics in `ℝ` through `ENNReal.toReal`.
* **Route of the identification.** The size transform
  `BranchingGap.sizeTransform G Q x R = Σ_τ x^{|τ|} Q(τ)` solves the root split
  `Z = x 𝔉_Q(Z)` and is its least supersolution (`BranchingGap.sizeTransform_le_of_supersolution`);
  for `0 ≤ x ≤ ρ₀ = 1/(Σ_T 𝔉_Q(𝟙)_T + 1)` the real tree series `y(x)` solves
  `y = x 𝔉_Q(y)`, so `Z ≤ y`, and every Picard iterate of `y` is below `Z` by induction through
  the root split, so `y ≤ Z`. The generating series of the strata then agree with those of the
  tree coefficients on `[0, ρ₀]` coordinatewise, and the coefficients agree by the identity
  theorem for real power series (`eq_of_tsum_mul_pow_eq`).
* **Sizes count applied productions.** On a skeleton a derivation has no leaves,
  so `nodeCount` is its number of nodes.
* **Criticality** is stated, as in
  `PricedGrammars/DerivationLaw/BranchingProcess/CriticalDepthTail.lean`, by strictly positive
  left and right fixed vectors `u`, `v` of the mean matrix; with irreducibility they force
  `ρ(M_Q) = 1` (`Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq`). No normalisation is
  assumed: the constant is unchanged under `u ↦ a u` (numerator and `H` both scale by `a`) and
  `v ↦ b v` (`v R` scales by `b`, `√H` by `b`). The corollary from `ρ(M_Q) = 1` produces
  `u ⬝ᵥ v = 1`.
* **The second derivative.** `H` is written out in grammar terms; it is the closed form at `𝟙` of
  `ℓ ⬝ᵥ MonotonePolySystem.hessian τ v` in the multitype size law (at `τ = 𝟙` the monomial
  weights are `1`), and `MonotonePolySystem.hessianOne` of `𝔉_Q` is its inner sum.
* **Aperiodicity** is the grammar statement "from every rule, two consecutive sizes carry
  positive mass"; through the identification it is exactly the coefficient hypothesis of
  `MonotonePolySystem.isEquivalent_treeCoeff`.
* **Nonlinearity** is "some production of positive probability has `Σ_S c_p(S) ≥ 2`"; without it
  `H = 0`.
* **The derivation law.** `CriticalSize.derivPMFOfConsistent` needs total mass one from every
  rule; it is derived from the other hypotheses inside the statement
  (`Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible`, with `ρ(M_Q) = 1` from the fixed
  vectors), so the law-form theorem carries no consistency hypothesis.

## Scope

* **Irreducible critical laws only.** The size law assumes the mean matrix irreducible on all of
  `V` and `ρ(M_Q) = 1`. A reducible mean matrix (several strongly connected components), and
  subcritical and supercritical laws, are not covered; no statement is made about them here. The
  identification itself holds at every nonnegative rows on a skeleton.
* **Aperiodic laws only.** Periodic laws (the sizes of positive mass from some rule have no two
  consecutive values) are excluded by hypothesis; no statement is made for them. The one-rule
  size law (`PricedGrammars/DerivationLaw/Census/OneRuleSizeLaw.lean`) likewise assumes
  aperiodicity, there as a greatest
  common divisor condition on the numbers of references. `exists_strataSum_pos_and_succ_pos` is a
  sufficient condition only; no characterisation of aperiodicity in terms of the productions is
  given.
* Nonlinearity is a hypothesis; a law all of whose positive-probability productions have at
  most one reference is not covered.
* The statements are first-order equivalences; no error term or local limit law is stated.

## References

* M. Drmota, *Systems of functional equations*, Random Structures Algorithms 10 (1997).
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, §VII.6.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972.

## Tags

multitype branching, critical branching, total progeny, size law, tree function, Perron vector
-/

@[expose] public section

open Asymptotics Filter Set
open scoped ENNReal Matrix Topology

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The size strata are the coefficients of the multitype tree function.** On a skeleton,
at nonnegative rows `Q`, the total mass `Σ_{|τ| = n} Q(τ)` of
the derivations from `R` with `n` applied productions is the `n`-th coefficient of the coordinate
`R` of the tree function `y = z 𝔉_Q(y)` of the offspring system, for every `R` and `n`. -/
theorem strataSum_eq_ofReal_treeCoeff_offspringSystem {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (R : V) (n : ℕ) :
    G.strataSum Q R n 1 = ENNReal.ofReal ((G.offspringSystem Q hQ).treeCoeff R n) := by
  set F := G.offspringSystem Q hQ with hFdef
  have hτ : ∀ S : V, 0 ≤ (1 : V → ℝ) S := fun _ => zero_le_one
  set K : ℝ := ∑ T, F.evalReal 1 T with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun T _ => F.evalReal_nonneg hτ T
  set ρ : ℝ := (K + 1)⁻¹ with hρdef
  have hρ : 0 < ρ := by positivity
  have hsup : ∀ x ∈ Icc 0 ρ, ∀ T, x * F.evalReal 1 T ≤ (1 : V → ℝ) T := by
    intro x hx T
    have hT : F.evalReal 1 T ≤ K :=
      Finset.single_le_sum (fun T _ => F.evalReal_nonneg hτ T) (Finset.mem_univ T)
    calc x * F.evalReal 1 T ≤ ρ * K :=
          mul_le_mul hx.2 hT (F.evalReal_nonneg hτ T) hρ.le
      _ ≤ 1 := by
          rw [hρdef, inv_mul_le_iff₀ (by positivity)]
          linarith
      _ = (1 : V → ℝ) T := rfl
  -- the root split, read in `[0, ∞]` at real arguments
  have hroot : ∀ x : ℝ, 0 ≤ x → ∀ y : V → ℝ, (∀ S, 0 ≤ y S) → ∀ T,
      ∑ p, ENNReal.ofReal x * ENNReal.ofReal (Q T p) * ∏ S, ENNReal.ofReal (y S) ^ G.mult T p S
        = ENNReal.ofReal (x * F.evalReal y T) := by
    intro x hx y hy T
    have h := congrFun (F.eval_ofReal hy) T
    rw [ENNReal.ofReal_mul hx, ← h]
    simp only [MonotonePolySystem.eval, Finset.mul_sum, mul_assoc]
    rfl
  -- the real tree series and its equation
  set yx : ℝ → V → ℝ := fun x T => ∑' n, F.treeCoeff T n * x ^ n with hyx
  have hy0 : ∀ x, 0 ≤ x → ∀ T, 0 ≤ yx x T := fun x hx T =>
    tsum_nonneg fun n => mul_nonneg (F.treeCoeff_nonneg T n) (pow_nonneg hx n)
  have hyeq : ∀ x ∈ Icc 0 ρ, ∀ T, yx x T = x * F.evalReal (yx x) T := by
    intro x hx T
    have h := (MonotonePolySystem.treeFunction_eq_smul_evalComplex hx.1 hτ (hsup x hx)
      (z := (x : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1])).1
    have hc : F.treeFunction (x : ℂ) = fun S => ((yx x S : ℝ) : ℂ) := by
      funext S
      simp only [MonotonePolySystem.treeFunction, hyx, Complex.ofReal_tsum]
      push_cast
      rfl
    have he : F.evalComplex (fun S => ((yx x S : ℝ) : ℂ)) T = ((F.evalReal (yx x) T : ℝ) : ℂ) := by
      simp only [MonotonePolySystem.evalComplex, MonotonePolySystem.evalReal]
      push_cast
      rfl
    have h' := congrFun h T
    rw [hc, Pi.smul_apply, he, smul_eq_mul, ← Complex.ofReal_mul] at h'
    exact Complex.ofReal_injective h'
  -- the size transform is the tree function on `[0, ρ]`
  have hZ : ∀ x ∈ Icc 0 ρ, ∀ T, BranchingGap.sizeTransform G Q x T
      = ENNReal.ofReal (yx x T) := by
    intro x hx
    have hup : ∀ T, BranchingGap.sizeTransform G Q x T ≤ ENNReal.ofReal (yx x T) := by
      refine BranchingGap.sizeTransform_le_of_supersolution G hQ hx.1
        (y := fun T => ENNReal.ofReal (yx x T)) (fun T => ?_)
      rw [hroot x hx.1 _ (hy0 x hx.1), ← hyeq x hx T]
    have hlow : ∀ j T, ENNReal.ofReal ((F.treeIterate j T).eval x)
        ≤ BranchingGap.sizeTransform G Q x T := by
      intro j
      induction j with
      | zero => intro T; simp
      | succ j ih =>
        intro T
        have hj := fun S => (MonotonePolySystem.eval_treeIterate_mem_Icc hx.1 hτ (hsup x hx) j S).1
        rw [MonotonePolySystem.eval_treeIterate_succ, ← hroot x hx.1 _ hj,
          BranchingGap.sizeTransform_node hQ x T]
        gcongr with p _ S _
        exact ih S
    intro T
    have hne : BranchingGap.sizeTransform G Q x T ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup T)
    refine le_antisymm (hup T) ((ENNReal.ofReal_le_iff_le_toReal hne).2 ?_)
    exact Real.tsum_le_of_sum_range_le
      (fun n => mul_nonneg (F.treeCoeff_nonneg T n) (pow_nonneg hx.1 n))
      fun N => (MonotonePolySystem.sum_range_treeCoeff_mul_pow_le hx.1 N T).trans
        ((ENNReal.ofReal_le_iff_le_toReal hne).1 (hlow N T))
  -- read the strata off the size transform
  set s : ℕ → ℝ := fun n => (G.strataSum Q R n 1).toReal with hs
  have hsof : ∀ n, G.strataSum Q R n 1 = ENNReal.ofReal (s n) := fun n =>
    (ENNReal.ofReal_toReal (Skeleton.strataSum_one_ne_top Q R n)).symm
  have hs0 : ∀ n, 0 ≤ s n := fun n => ENNReal.toReal_nonneg
  have hser : ∀ x ∈ Icc 0 ρ, (Summable fun n => s n * x ^ n) ∧
      ∑' n, s n * x ^ n = ∑' n, F.treeCoeff R n * x ^ n := by
    intro x hx
    have hT := hZ x hx R
    have hterm : ∀ n, ENNReal.ofReal x ^ n * G.strataSum Q R n 1
        = ENNReal.ofReal (s n * x ^ n) := fun n => by
      rw [hsof, ENNReal.ofReal_mul (hs0 n), ENNReal.ofReal_pow hx.1, mul_comm]
    rw [BranchingGap.sizeTransform_eq_tsum_strataSum] at hT
    simp only [hterm] at hT
    have hne : ∑' n, ENNReal.ofReal (s n * x ^ n) ≠ ⊤ := by rw [hT]; exact ENNReal.ofReal_ne_top
    have hsum : Summable fun n => s n * x ^ n := by
      have := ENNReal.summable_toReal hne
      simpa [ENNReal.toReal_ofReal (mul_nonneg (hs0 _) (pow_nonneg hx.1 _))] using this
    refine ⟨hsum, ?_⟩
    have := congrArg ENNReal.toReal hT
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (hy0 x hx.1 R)] at this
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (hs0 _) (pow_nonneg hx.1 _))] using this
  have hρmem : ρ ∈ Icc 0 ρ := ⟨hρ.le, le_rfl⟩
  have heq := eq_of_tsum_mul_pow_eq hρ
    (by simpa [Real.norm_of_nonneg (hs0 _)] using (hser ρ hρmem).1)
    (by simpa [Real.norm_of_nonneg (F.treeCoeff_nonneg R _)] using
      MonotonePolySystem.summable_treeCoeff_mul_pow hρ.le hτ (hsup ρ hρmem) R)
    fun x hx => (hser x ⟨hx.1.le, hx.2.le⟩).2
  rw [hsof, show s n = F.treeCoeff R n from congrFun heq n]

/-- The real reading of `strataSum_eq_ofReal_treeCoeff_offspringSystem`: the mass of the derivations
of size `n` from `R` is the tree coefficient `[zⁿ] y_R` of the offspring system, at nonnegative rows
`Q`. -/
theorem toReal_strataSum_eq_treeCoeff_offspringSystem {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (R : V) (n : ℕ) :
    (G.strataSum Q R n 1).toReal = (G.offspringSystem Q hQ).treeCoeff R n := by
  rw [strataSum_eq_ofReal_treeCoeff_offspringSystem hQ,
    ENNReal.toReal_ofReal ((G.offspringSystem Q hQ).treeCoeff_nonneg R n)]

/-- **A sufficient condition for aperiodicity, in grammar terms.** If every rule has a production of
positive row with no references and a production of positive row with exactly one reference, then
from every rule some two consecutive sizes both carry positive mass. -/
theorem exists_strataSum_pos_and_succ_pos {Q : G.ProdFun}
    (hleaf : ∀ R, ∃ p : G.Production R, 0 < Q R p ∧ ∀ S, G.mult R p S = 0)
    (hunit : ∀ R, ∃ p : G.Production R, 0 < Q R p ∧ ∑ S, G.mult R p S = 1) (R : V) :
    ∃ n, 0 < G.strataSum Q R n 1 ∧ 0 < G.strataSum Q R (n + 1) 1 := by
  choose p₀ hp₀ h₀ using hleaf
  let leaf : ∀ S, G.Derivation S := fun S =>
    .node (p₀ S) fun T i => absurd (i.2.trans_eq (h₀ S T)) (Nat.not_lt_zero _)
  have hcount : ∀ S, DerivationLaw.nodeCount (leaf S) = 1 := fun S =>
    nodeCount_node_of_forall_mult_eq_zero G _ _ (h₀ S)
  have hprob : ∀ S, Derivation.prob Q (leaf S) = Q S (p₀ S) := fun S =>
    Derivation.prob_node_of_mult_eq_zero Q _ (h₀ S) _
  obtain ⟨p₁, hp₁, h₁⟩ := hunit R
  refine ⟨1, strataSum_pos_of_derivation Q 1 (leaf R) (hcount R) (by rw [hprob]; exact hp₀ R),
    strataSum_pos_of_derivation Q 1 (.node p₁ fun S _ => leaf S) ?_ ?_⟩
  · rw [DerivationLaw.nodeCount_node_sum]
    simp only [hcount, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, h₁]
  · rw [Derivation.prob_node_const]
    exact mul_pos hp₁ (Finset.prod_pos fun S _ => pow_pos (by rw [hprob]; exact hp₀ S) _)

/-- **The size law at a critical irreducible law.** On a skeleton, let `Q` be a proper law whose
mean matrix `M_Q = meanMatrix Q` is irreducible with strictly positive fixed vectors `u ᵥ* M_Q = u`,
`M_Q *ᵥ v = v` (so `ρ(M_Q) = 1`), with a production of positive probability with at least two
references (counted with multiplicity), and such that from every rule two consecutive sizes carry
positive mass. Then the mass of the derivations of size `n` from `R` satisfies
`~ v_R √(⟨u, 𝟙⟩ / (2π H)) n^{−3/2}`, where
`H = Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²] = ⟨u, 𝔉_Q″(𝟙)[v, v]⟩`. Here `c_p(S)`
is the number of references of `p` to `S`. -/
theorem isEquivalent_toReal_strataSum_of_isIrreducible {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible) {u v : V → ℝ}
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    (haper : ∀ R, ∃ n, 0 < G.strataSum Q R n 1 ∧ 0 < G.strataSum Q R (n + 1) 1) (R : V) :
    IsEquivalent atTop (fun n : ℕ => (G.strataSum Q R n 1).toReal)
      (fun n : ℕ => v R * √((∑ T, u T) / (2 * Real.pi * ∑ T, u T * ∑ p : G.Production T,
        Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2))) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  classical
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hF : F.evalReal 1 = 1 := isProbabilistic_offspringSystem hQ
  have hJ : (1 : ℝ) • F.jacobian 1 = G.meanMatrix Q := by
    rw [one_smul, F.jacobian_one]
    rfl
  have haper' : ∀ R, ∃ n, 0 < F.treeCoeff R n ∧ 0 < F.treeCoeff R (n + 1) := by
    intro R
    obtain ⟨n, h1, h2⟩ := haper R
    rw [strataSum_eq_ofReal_treeCoeff_offspringSystem hQ.1, ENNReal.ofReal_pos] at h1 h2
    exact ⟨n, h1, h2⟩
  have h := MonotonePolySystem.isEquivalent_treeCoeff (F := F) (τ := 1) one_pos
    (fun _ => one_pos)
    (fun T => by rw [hF, one_mul]) (by rw [hJ]; exact hM) hu hv (by rw [hJ]; exact hum)
    (by rw [hJ]; exact hvm) hnl haper' R
  simp_rw [toReal_strataSum_eq_treeCoeff_offspringSystem hQ.1]
  refine h.congr_right (.of_forall fun n => ?_)
  have hH : F.hessian 1 v = fun T => ∑ p : G.Production T,
      Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2) := by
    funext T
    simp [MonotonePolySystem.hessian]
    rfl
  dsimp only
  rw [hF, hH, inv_one, one_pow, mul_one,
    dotProduct_one]
  rfl

/-- **The size law, with the depth-tail constant.** Under the hypotheses of
`isEquivalent_toReal_strataSum_of_isIrreducible`, the mass of the derivations of size `n` from `R`
satisfies `~ v_R √(⟨u, 𝟙⟩ / (4π B)) n^{−3/2}`, where
`B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]` is the constant of Kolmogorov's
estimate for the depth (`tendsto_mul_tsum_lt_height_rowsLaw`) and `c_p(S)` is the number of
references of `p` to `S`. Here `Q` is a proper law with irreducible mean matrix, `u` and `v` are its
strictly positive left and right fixed vectors, some production of positive probability has at least
two references, and from every rule two consecutive sizes carry positive mass. -/
theorem isEquivalent_toReal_strataSum_of_isIrreducible_four_pi
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    (haper : ∀ R, ∃ n, 0 < G.strataSum Q R n 1 ∧ 0 < G.strataSum Q R (n + 1) 1) (R : V) :
    IsEquivalent atTop (fun n : ℕ => (G.strataSum Q R n 1).toReal)
      (fun n : ℕ => v R * √((∑ T, u T) / (4 * Real.pi * ((∑ T, u T * ∑ p : G.Production T,
        Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2))) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine (isEquivalent_toReal_strataSum_of_isIrreducible hQ hM hu hv hum hvm hnl haper
    R).congr_right (.of_forall fun n => ?_)
  dsimp only
  congr 4
  ring

/-- **The size law from `ρ(M_Q) = 1`.** On a skeleton, at a proper law whose mean matrix is
irreducible of spectral radius one, with a production of positive probability with at least two
references and, from every rule, two consecutive sizes of positive mass, there are strictly positive
`u ᵥ* M_Q = u`, `M_Q *ᵥ v = v` with `u ⬝ᵥ v = 1`, and with them the mass of size `n` from every rule
`R` is `~ v_R √(⟨u, 𝟙⟩ / (4π B)) n^{−3/2}`, where
`B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]` and `c_p(S)` is the number of
references of `p` to `S`. -/
theorem exists_isEquivalent_toReal_strataSum_of_realRadius_eq_one [DecidableEq V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    (haper : ∀ R, ∃ n, 0 < G.strataSum Q R n 1 ∧ 0 < G.strataSum Q R (n + 1) 1) :
    ∃ u v : V → ℝ, (∀ R, 0 < u R) ∧ (∀ R, 0 < v R) ∧ u ᵥ* G.meanMatrix Q = u ∧
      G.meanMatrix Q *ᵥ v = v ∧ u ⬝ᵥ v = 1 ∧ ∀ R, IsEquivalent atTop
        (fun n : ℕ => (G.strataSum Q R n 1).toReal)
        (fun n : ℕ => v R * √((∑ T, u T) / (4 * Real.pi * ((∑ T, u T * ∑ p : G.Production T,
          Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) /
            2))) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨u, v, hu, hv, hum, hvm, huv, -⟩ :=
    exists_tendsto_mul_tsum_lt_height_rowsLaw hQ hM hcrit hnl
  exact ⟨u, v, hu, hv, hum, hvm, huv,
    isEquivalent_toReal_strataSum_of_isIrreducible_four_pi hQ hM hu hv hum hvm hnl haper⟩

/-- **The size law on the derivation law.** Under the hypotheses of
`isEquivalent_toReal_strataSum_of_isIrreducible`, the derivations from every rule carry total mass
one (`forall_mass_rowsLaw_eq_one_of_isIrreducible`, at `ρ(M_Q) = 1` given by the fixed vectors), so
the masses of the rows law are a probability law on the derivations from `R`, and the probability
that a derivation has size `n` satisfies `~ v_R √(⟨u, 𝟙⟩ / (2π H)) n^{−3/2}`, where
`H = Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]` and `c_p(S)` is the number of
references of `p` to `S`. Here `Q` is a proper law with irreducible mean matrix, `u` and `v` are its
strictly positive left and right fixed vectors, some production of positive probability has at least
two references, and from every rule two consecutive sizes carry positive mass. -/
theorem isEquivalent_derivPMFOfConsistent_nodeCount_eq {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible) {u v : V → ℝ}
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    (haper : ∀ R, ∃ n, 0 < G.strataSum Q R n 1 ∧ 0 < G.strataSum Q R (n + 1) 1) (R : V) :
    IsEquivalent atTop (fun n : ℕ =>
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) (by
          classical
          have : Nonempty V := ⟨R⟩
          exact forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM
            ((Matrix.realRadius_le_one_iff _).2
              (Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq hM hu hum).le) hnl)
          R).toMeasure {τ | DerivationLaw.nodeCount τ = n}).toReal)
      (fun n : ℕ => v R * √((∑ T, u T) / (2 * Real.pi * ∑ T, u T * ∑ p : G.Production T,
        Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2))) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine (isEquivalent_toReal_strataSum_of_isIrreducible hQ hM hu hv hum hvm hnl haper
    R).congr_left (.of_forall fun n => ?_)
  dsimp only
  rw [PMF.toMeasure_apply_eq_tsum, strataSum_eq_gradedSum Q hQ, DerivationLaw.gradedSum]
  congr 1
  exact tsum_congr fun τ => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, CriticalSize.derivPMFOfConsistent_apply,
      ENNReal.rpow_one]

end PricedGrammars.Skeleton
