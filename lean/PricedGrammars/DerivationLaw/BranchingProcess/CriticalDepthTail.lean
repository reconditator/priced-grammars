/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Classical.PolynomialSystem.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem
public import PricedGrammars.DerivationLaw.Moments.ConsistentFirstMoment
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.CirculationCriticality
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# The depth tail of a derivation at a critical irreducible law

Let `G` be a skeleton and `Q` a proper law on it (rows
`Q(p|R) ≥ 0` summing to one at every rule). A derivation from `R` drawn under `Q` has a node at
depth `n` (the root at depth `0`) exactly when its height — the number of nodes on a longest
root-to-leaf path, `DerivationLaw.height` — exceeds `n`. This module reads Kolmogorov's
estimate for a critical irreducible multitype branching process
(`MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal`) on the derivations of the grammar:
when the mean matrix `M_Q` (`Skeleton.meanMatrix`) is irreducible with strictly positive left and
right fixed vectors `u ᵥ* M_Q = u`, `M_Q *ᵥ v = v`, `u ⬝ᵥ v = 1` (criticality, `ρ(M_Q) = 1`), and
some production referencing at least two rules (with multiplicity) has positive probability,
then for every rule `R`

  `n · Q(a derivation from R has a node at depth n) → v_R / B`,
  `B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]`,

with `c_p(S) = G.mult T p S` the number of references of `p` to `S`. Read as a statement about
heights: `Q(height > n) ~ v_R / (n B)`; at the start rule `s` this is the case `R = s`. `B` is
the quadratic form `½ ⟨u, 𝔉″(𝟙)[v, v]⟩` of the law's offspring system, and it is positive
(`MonotonePolySystem.hessianOne_pos`).

## Main definitions

* `Skeleton.offspringSystem` — the offspring polynomial system `𝔉_Q` of nonnegative rows `Q`:
  `𝔉_Q(Y)_R = Σ_p Q(p|R) Π_S Y_S ^ c_p(S)`, one monomial per production.

## Main results

* `Skeleton.tendsto_mul_tsum_lt_height_rowsLaw` — **Kolmogorov's estimate for the depth of a
  derivation**: on a skeleton, at a proper law `Q` with irreducible `M_Q`, strictly
  positive `u ᵥ* M_Q = u`, `M_Q *ᵥ v = v`, `u ⬝ᵥ v = 1`, and a production of positive probability
  with at least two references, `n` times the mass of the derivations from `R` of height above
  `n` tends to `v_R / B`.
* `Skeleton.exists_tendsto_mul_tsum_lt_height_rowsLaw` — the same estimate stated from
  `ρ(M_Q) = 1` (`Matrix.realRadius`): such `u` and `v` exist, and the limit holds with them.
* `Skeleton.tendsto_mul_derivPMFOfConsistent_lt_height` — the estimate read on the derivation
  law `CriticalSize.derivPMFOfConsistent` of the rows: `n · ℙ(height > n) → v_R / B`.
* `Skeleton.forall_mass_rowsLaw_eq_one_of_isIrreducible` — at a proper law with irreducible
  `M_Q`, `ρ(M_Q) ≤ 1`, and a production of positive probability with at least two references,
  the derivations from every rule carry total mass one (a derivation finishes almost surely).
* `Skeleton.iterate_treeStep_eq_ofReal`, `Skeleton.truncMass_rowsLaw_eq_ofReal` — the
  identification: on a skeleton, at a proper law `Q`, the iteration from zero of the tree operator
  at `w = Q` (`TreeSystem.treeStep`), and the mass of the derivations of height at most `n`
  (`DerivationLaw.truncMass`), are the real iterates `𝔉_Q^n(0)`.
* `Skeleton.isProbabilistic_offspringSystem`, `Skeleton.meanMatrix_offspringSystem`,
  `Skeleton.eval_offspringSystem` — `𝔉_Q` is probabilistic at a proper law, its
  mean matrix is `M_Q`, and its evaluation is the tree operator at `w = Q`.
* `DerivationLaw.tsum_lt_height_add_massAt` — for every offspring law, the mass of the
  derivations of height above `n` plus the mass of those of height at most `n` is the total mass.
* `Skeleton.toReal_tsum_lt_height_rowsLaw_of_mass_eq_one` — **the depth tail is the survival
  vector**: on a skeleton, at a proper law `Q` whose derivations from every rule
  carry total mass one (no criticality or irreducibility assumed), the mass of the derivations
  from `R` of height above `n` is `1 − 𝔉_Q^n(0)_R`.

## Modeling decisions

* **The law is read, not formed.** `Q` is the caller's proper law; its masses are those of the
  rows law `Skeleton.rowsLaw Q hQ` (`DerivationLaw.derivMass`, the product of the rows along a
  derivation). Nothing here forms, edits or installs a law. The masses are read in `ℝ≥0∞` and
  the tail in `ℝ` through `ENNReal.toReal`.
* **The event.** "A derivation from `R` has a node at depth `n`" is `n < DerivationLaw.height τ`,
  and its probability is the mass `Σ_τ [n < height τ] derivMass τ` of the rows law. The derivation
  measure `Skeleton.derivationMeasure` is not used: it is the zero measure off subcriticality. At a
  critical irreducible law with a production of positive probability and at least two references the
  derivations carry total mass one (`forall_mass_rowsLaw_eq_one_of_isIrreducible`), so the masses
  are a probability law (`CriticalSize.derivPMFOfConsistent`), and
  `tendsto_mul_derivPMFOfConsistent_lt_height` states the estimate through it; its hypothesis
  `hcons` (total mass one) is supplied by `forall_mass_rowsLaw_eq_one_of_isIrreducible` under the
  other hypotheses.
* **The polynomial system.** `offspringSystem Q hQ` has the productions of `R` as monomials, the
  coefficient `Q(p|R)` and the exponents `c_p(S)`; its evaluation on `[0, ∞]^V` is the tree
  operator `TreeSystem.treeStep` at `w = ofReal ∘ Q` (the operator whose iteration from zero
  is the depth iteration `Y_n` of the library's depth-tail bounds), its mean matrix is
  `Skeleton.meanMatrix Q` definitionally, and the closed-form second derivative
  `MonotonePolySystem.hessianOne` of the system at `𝟙` is the bracket in `B` definitionally.
  `TreeSystem.iterate_treeStep_productionLaw_eq_truncMass` identifies the same iteration with the
  mass of the derivations of height at most `n`.
* **Criticality and the fixed vectors.** The headline takes the fixed vectors as hypotheses,
  because the limit is stated through them; with irreducibility they force `ρ(M_Q) = 1`
  (`Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq`), and
  `exists_tendsto_mul_tsum_lt_height_rowsLaw` produces them from `ρ(M_Q) = 1`. Only
  `u ⬝ᵥ v = 1` is assumed; the limit `v / B` is invariant under `u ↦ c u`, `v ↦ v / c`.
* **Irreducibility** is Mathlib's `Matrix.IsIrreducible` of `M_Q` on all of `V`: every rule
  reaches every rule through references of productions of positive probability. Strict
  positivity of `Q`, productivity and preconditioning are not assumed.
* **Nonlinearity** is "some production `p` of some rule has `Q(p) > 0` and
  `Σ_S c_p(S) ≥ 2`". It makes `B > 0`; without it every bracket in `B` vanishes and `B = 0`.

## Scope

* This is a bridge: it reads the shipped grammar objects (`Skeleton.meanMatrix`,
  `Skeleton.rowsLaw`, `DerivationLaw.height`, `DerivationLaw.truncMass`, `DerivationLaw.massAt`,
  `TreeSystem.treeStep`) and applies Kolmogorov's estimate for monotone polynomial systems
  (`MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal`) to the law's offspring system.
* **Irreducible critical laws only.** A reducible critical law (a mean matrix with several strongly
  connected components, critical ones among them) is not covered: there the depth tail can decay at
  other polynomial rates (`Skeleton.chain_two_critical_depthMass`), and no statement is made here.
  No aperiodicity is assumed, so periodic irreducible laws are covered. The asymptotics of
  subcritical laws are in `PricedGrammars.DerivationLaw.BranchingProcess.SurvivalLawOnGrammar` (only
  the depth-tail identity, at total mass one, is stated here for them), and supercritical laws (a
  derivation fails to finish with positive probability) are not treated here.
* A law whose positive-probability productions all have at most one reference is excluded by
  hypothesis.
* Only the first-order asymptotic of the depth tail is stated: no limit law of the size or of
  the generation counts given a large depth, and no rate of convergence.

## References

* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967).
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §V.5.

## Tags

critical branching, derivation height, depth tail, Kolmogorov's estimate, Perron vector
-/

@[expose] public section

open Filter
open scoped ENNReal Matrix Topology

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The offspring polynomial system** `𝔉_Q` of nonnegative rows `Q` on a skeleton: one
monomial per production `p` of `R`, with coefficient `Q(p|R)` and the exponent of `Y_S` the number
`c_p(S)` of references of `p` to `S`, so `𝔉_Q(Y)_R = Σ_p Q(p|R) Π_S Y_S ^ c_p(S)`. At a proper
law it is the offspring generating function of the derivation tree read as a multitype
branching process. -/
noncomputable def offspringSystem (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p) :
    MonotonePolySystem V where
  Monomial R := G.Production R
  monomialFintype _ := inferInstance
  coeff := Q
  coeff_nonneg := hQ
  exponent R p S := G.mult R p S

/-- At nonnegative rows `Q`, the mean matrix of the offspring system `𝔉_Q` is the grammar's mean
matrix `M_Q`. -/
theorem meanMatrix_offspringSystem (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p) :
    (G.offspringSystem Q hQ).meanMatrix = G.meanMatrix Q := rfl

/-- At a proper law on a skeleton, the offspring system `𝔉_Q` has `𝔉_Q(𝟙) = 𝟙`. -/
theorem isProbabilistic_offspringSystem {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) : (G.offspringSystem Q hQ.1).IsProbabilistic :=
  (MonotonePolySystem.isProbabilistic_iff _).2 fun R => hQ.2 R

/-- On a skeleton, at nonnegative rows `Q`, the offspring system `𝔉_Q` evaluated on `[0, ∞]^V` is
the tree operator at `w = ofReal ∘ Q`. -/
theorem eval_offspringSystem (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p) :
    (G.offspringSystem Q hQ).eval = TreeSystem.treeStep (fun T p => ENNReal.ofReal (Q T p)) := by
  funext Y R
  rw [TreeSystem.treeStep_apply _ _]
  rfl

/-- **The depth iteration is the real iteration of the offspring system `𝔉_Q`.** On a skeleton, at
nonnegative rows `Q`, the `n`-th iterate from zero of the tree operator at `w = ofReal ∘ Q` is
`ofReal ∘ 𝔉_Q^n(0)`. -/
theorem iterate_treeStep_eq_ofReal (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p)
    (n : ℕ) :
    (TreeSystem.treeStep (G := G) (fun T p => ENNReal.ofReal (Q T p)))^[n] 0 =
      fun R => ENNReal.ofReal ((G.offspringSystem Q hQ).evalReal^[n] 0 R) := by
  rw [← eval_offspringSystem Q hQ]
  exact (G.offspringSystem Q hQ).iterate_eq_ofReal n

/-- **The mass of the derivations of height at most `n`** under a proper law on a skeleton is
`𝔉_Q^n(0)`, with `𝔉_Q` the offspring system of the law `Q`. -/
theorem truncMass_rowsLaw_eq_ofReal {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (n : ℕ) (R : V) :
    DerivationLaw.truncMass (G.rowsLaw Q hQ) n R =
      ENNReal.ofReal ((G.offspringSystem Q hQ.1).evalReal^[n] 0 R) := by
  have h1 := TreeSystem.iterate_treeStep_productionLaw_eq_truncMass (G.rowsLaw Q hQ) n
  have h2 : (fun R p => (G.rowsLaw Q hQ).productionLaw R p)
      = fun T p => ENNReal.ofReal (Q T p) := by
    funext T p; exact rowsLaw_productionLaw_apply G Q hQ T p
  rw [← h1, h2, iterate_treeStep_eq_ofReal Q hQ.1]

end PricedGrammars.Skeleton

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- For every offspring law, the mass of the derivations from `R` of height above `n` plus the
mass of those of height at most `n` is the total mass. -/
theorem tsum_lt_height_add_massAt (L : ProperLaw G) (n : ℕ) (R : V) :
    (∑' τ : G.Derivation R, if n < height τ then derivMass L τ else 0) + massAt L n R =
      mass L R := by
  rw [massAt, mass, ← ENNReal.tsum_add]
  refine tsum_congr fun τ => ?_
  by_cases h : n < height τ
  · rw [if_pos h, if_neg (not_le.2 h), add_zero]
  · rw [if_neg h, if_pos (not_lt.1 h), zero_add]

end PricedGrammars.DerivationLaw

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The mass of the derivations from `R` with a node at depth `n` is `1 - 𝔉_Q^n(0)_R` when every
rule finishes with probability one. Here `Q` is a proper law and `𝔉_Q` is its offspring system. -/
theorem toReal_tsum_lt_height_rowsLaw_of_mass_eq_one {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (n : ℕ) (R : V) :
    (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
      1 - (G.offspringSystem Q hQ.1).evalReal^[n] 0 R := by
  set F := G.offspringSystem Q hQ.1
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have h := DerivationLaw.tsum_lt_height_add_massAt (G.rowsLaw Q hQ) n R
  rw [← DerivationLaw.truncMass_eq_massAt, truncMass_rowsLaw_eq_ofReal hQ, hcons] at h
  have h0 : 0 ≤ F.evalReal^[n] 0 R := F.iterate_evalReal_nonneg n R
  have h1 : F.evalReal^[n] 0 R ≤ 1 := F.iterate_evalReal_le_one hF n R
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h, ENNReal.toReal_sub_of_le
    (ENNReal.ofReal_le_one.2 h1) ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal h0]

/-- **A critical or subcritical irreducible branching law finishes.** At a proper law on a
skeleton whose mean matrix is irreducible with `ρ(M_Q) ≤ 1`, and with a production
of positive probability referencing at least two rules (with multiplicity), the derivations from
every rule carry total mass one. -/
theorem forall_mass_rowsLaw_eq_one_of_isIrreducible [DecidableEq V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) (R : V) :
    DerivationLaw.mass (G.rowsLaw Q hQ) R = 1 := by
  set F := G.offspringSystem Q hQ.1
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have hq : F.leastSolution = 1 :=
    F.leastSolution_eq_one_of_isIrreducible hF hM ((Matrix.realRadius_le_one_iff _).1 hρ) hnl
  have hlim := F.tendsto_iterate_evalReal (R := R) (by rw [hq]; exact ENNReal.one_ne_top)
  rw [hq, Pi.one_apply, ENNReal.toReal_one] at hlim
  refine le_antisymm (DerivationLaw.mass_le_one _ R) ?_
  have hle : ∀ n, ENNReal.ofReal (F.evalReal^[n] 0 R) ≤ DerivationLaw.mass (G.rowsLaw Q hQ) R :=
    fun n => by
      rw [← truncMass_rowsLaw_eq_ofReal hQ, DerivationLaw.truncMass_eq_massAt,
        ← DerivationLaw.tsum_lt_height_add_massAt _ n]
      exact le_add_self
  have h1 := (ENNReal.continuous_ofReal.tendsto 1).comp hlim
  rw [ENNReal.ofReal_one] at h1
  exact le_of_tendsto h1 (Eventually.of_forall hle)

/-- **Kolmogorov's estimate for the depth of a derivation.** On a skeleton, let `Q` be a proper law
whose mean matrix `M_Q` is irreducible, with strictly positive fixed vectors `u ᵥ* M_Q = u`,
`M_Q *ᵥ v = v`, `u ⬝ᵥ v = 1` (so `ρ(M_Q) = 1`), and with a production of positive probability
referencing at least two rules. Then `n` times the probability that a derivation from `R` has a node
at depth `n` (height above `n`) tends to `v_R / B`,
`B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]`. Here `c_p(S)` is the number of
references of `p` to `S`. -/
theorem tendsto_mul_tsum_lt_height_rowsLaw {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible) {u v : V → ℝ}
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) (R : V) :
    Tendsto (fun n : ℕ => (n : ℝ) * (∑' τ : G.Derivation R,
        if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
        else 0).toReal) atTop
      (𝓝 (v R / ((∑ T, u T * ∑ p : G.Production T, Q T p *
        ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2))) := by
  classical
  set F := G.offspringSystem Q hQ.1
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have hK := F.tendsto_mul_one_sub_iterate_evalReal hF hM hu hv hum hvm huv hnl
  have hKR := (continuous_apply R).continuousAt.tendsto.comp hK
  have hρ : (G.meanMatrix Q).realRadius ≤ 1 := by
    have : Nonempty V := ⟨R⟩
    rw [Matrix.realRadius_le_one_iff,
      Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq hM hu hum]
  have hmass := forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM hρ hnl
  have htail : ∀ n : ℕ, (∑' τ : G.Derivation R,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
        else 0).toReal = 1 - F.evalReal^[n] 0 R := by
    intro n
    have h := DerivationLaw.tsum_lt_height_add_massAt (G.rowsLaw Q hQ) n R
    rw [← DerivationLaw.truncMass_eq_massAt, truncMass_rowsLaw_eq_ofReal hQ, hmass] at h
    have h0 : 0 ≤ F.evalReal^[n] 0 R := F.iterate_evalReal_nonneg n R
    have h1 : F.evalReal^[n] 0 R ≤ 1 := F.iterate_evalReal_le_one hF n R
    rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h, ENNReal.toReal_sub_of_le
      (ENNReal.ofReal_le_one.2 h1) ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal h0]
  simp_rw [htail]
  convert hKR using 1
  · funext n; simp
  · simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rfl

/-- **Kolmogorov's estimate, on the derivation law.** On a skeleton, at a proper law `Q` with
irreducible mean matrix `M_Q`, strictly positive `u ᵥ* M_Q = u`, `M_Q *ᵥ v = v` with `u ⬝ᵥ v = 1`, a
production of positive probability with at least two references, and total mass one from every rule,
the masses of the rows law are a probability law on the derivations from `R` (`hcons`, which
`forall_mass_rowsLaw_eq_one_of_isIrreducible` supplies), and `n · ℙ(height > n) → v_R / B`,
`B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]`, `c_p(S)` the number of references
of `p` to `S`. -/
theorem tendsto_mul_derivPMFOfConsistent_lt_height {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible) {u v : V → ℝ}
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (R : V) :
    Tendsto (fun n : ℕ => (n : ℝ) *
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure
          {τ | n < DerivationLaw.height τ}).toReal) atTop
      (𝓝 (v R / ((∑ T, u T * ∑ p : G.Production T, Q T p *
        ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2))) := by
  refine (tendsto_mul_tsum_lt_height_rowsLaw hQ hM hu hv hum hvm huv hnl R).congr
    fun n => ?_
  rw [PMF.toMeasure_apply_eq_tsum]
  congr 2
  exact tsum_congr fun τ => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq,
      CriticalSize.derivPMFOfConsistent_apply]


/-- **Kolmogorov's estimate from `ρ(M_Q) = 1`.** On a skeleton, at a proper law whose mean matrix is
irreducible of spectral radius one, with a production of positive probability referencing at least
two rules, there are strictly positive `u ᵥ* M_Q = u`, `M_Q *ᵥ v = v` with `u ⬝ᵥ v = 1`, and with
them `n · Q(height > n) → v_R / B` at every rule, with
`B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]`, `c_p(S)` the number of references
of `p` to `S`. -/
theorem exists_tendsto_mul_tsum_lt_height_rowsLaw [DecidableEq V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) :
    ∃ u v : V → ℝ, (∀ R, 0 < u R) ∧ (∀ R, 0 < v R) ∧ u ᵥ* G.meanMatrix Q = u ∧
      G.meanMatrix Q *ᵥ v = v ∧ u ⬝ᵥ v = 1 ∧ ∀ R, Tendsto (fun n : ℕ => (n : ℝ) *
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
        (𝓝 (v R / ((∑ T, u T * ∑ p : G.Production T, Q T p *
          ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2))) := by
  have : Nonempty V := ⟨hnl.choose⟩
  set M := G.meanMatrix Q
  have hM0 : ∀ i j, 0 ≤ M i j := hM.nonneg
  obtain ⟨z, r, hz, hr, hzM, -⟩ := Matrix.exists_perron hM
  obtain ⟨w, r', hw, hr', hwM, -⟩ := Matrix.exists_perron hM.transpose
  have hr1 : r = 1 := (Matrix.realRadius_eq_of_mulVec_eq hM0 hz hr.le hzM).symm.trans hcrit
  have hwz : 0 < w ⬝ᵥ z := Finset.sum_pos (fun i _ => mul_pos (hw i) (hz i)) Finset.univ_nonempty
  have hvec : w ᵥ* M = r' • w := by
    funext j
    rw [← Matrix.mulVec_transpose, hwM j, Pi.smul_apply, smul_eq_mul]
  have hrr : r' = r := by
    have h := Matrix.dotProduct_mulVec w M z
    have hz' : M *ᵥ z = r • z := funext fun i => by rw [hzM i, Pi.smul_apply, smul_eq_mul]
    rw [hz', hvec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
    exact (mul_right_cancel₀ hwz.ne' h).symm
  have hu : ∀ i, 0 < ((w ⬝ᵥ z)⁻¹ • w) i := fun i => mul_pos (inv_pos.2 hwz) (hw i)
  have hum : ((w ⬝ᵥ z)⁻¹ • w) ᵥ* M = (w ⬝ᵥ z)⁻¹ • w := by
    rw [Matrix.smul_vecMul, hvec, hrr, hr1, one_smul]
  have hvm : M *ᵥ z = z := funext fun i => by rw [hzM i, hr1, one_mul]
  have huv : ((w ⬝ᵥ z)⁻¹ • w) ⬝ᵥ z = 1 := by
    rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hwz.ne']
  exact ⟨_, z, hu, hz, hum, hvm, huv,
    tendsto_mul_tsum_lt_height_rowsLaw hQ hM hu hz hum hvm huv hnl⟩

end PricedGrammars.Skeleton
