/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Classical.NonnegMatrix.CirculationCriticality
import PricedGrammars.DerivationLaw.Census.MultitypeSizeLaw
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# The conditioned mean matrix entry by entry, and the size law with the depth-tail constant

This module restates two results of the library in the coordinates in which a grammar reader
writes them.

* The mean matrix of the rows given finishing, `M_{w_fin}` with `w_fin = extinctionDualRows w`,
  is the diagonal conjugate of the Jacobian of the offspring system `𝔉_w` at the tree
  total `q` (`Skeleton.meanMatrix_extinctionDualRows`). Read entry by entry, with the ratio of
  tree totals in front: `M_{w_fin}(R, S) = (q_S / q_R) · ∂_S 𝔉_{w,R}(q)`.
* The size law on the derivation law of a critical irreducible proper law `Q`
  (`Skeleton.isEquivalent_derivPMFOfConsistent_nodeCount_eq`) has the constant
  `v_R √(⟨u, 𝟙⟩ / (2π H))`, where `H = ⟨u, 𝔉_Q″(𝟙)[v, v]⟩` and `u`, `v` are the left and right fixed
  vectors of the mean matrix; with `B = H / 2`, the constant of Kolmogorov's estimate for the depth
  (`Skeleton.tendsto_mul_tsum_lt_height_rowsLaw`), it reads `v_R √(⟨u, 𝟙⟩ / (4π B))`, the form of
  the mass statement `Skeleton.isEquivalent_toReal_strataSum_of_isIrreducible_four_pi`.

## Main results

* `PricedGrammars.Skeleton.meanMatrix_extinctionDualRows_apply` — at any nonnegative rows `w`
  on any skeleton, for every pair of rules `R`, `S`,
  `M_{w_fin}(R, S) = q_S / q_R · (𝔉_w)′(q)(R, S)`, `q = extinctionVector w`.
* `PricedGrammars.Skeleton.isEquivalent_derivPMFOfConsistent_nodeCount_eq_four_pi` — on a
  skeleton, at a proper law `Q` whose mean matrix is irreducible with strictly
  positive left and right fixed vectors `u`, `v` (no normalisation), with a production of
  positive probability with at least two references and from every rule two consecutive sizes
  of positive mass: the probability under the derivation law from `R` that a derivation has `n`
  nodes is `~ v_R √(⟨u, 𝟙⟩ / (4π B)) n^{−3/2}`, with
  `B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]`.

## Modeling decisions

* **Orientation of the entry.** The ratio `q_S / q_R` is written in front of the Jacobian entry,
  as the grammar reader writes the conjugate; it is the same real number as the library's
  `diagConj` entry `(𝔉_w)′(q)(R, S) · q_S / q_R`.
* **Division in `ℝ`.** At a rule with `q_R = 0` both sides of the entry identity are `0` (division
  by zero is zero in `ℝ`); no positivity of `q` is assumed.
* **The constant.** `B` is written out as `(Σ_T u_T Σ_p Q(p|T) [⋯]) / 2`; the law is the
  derivation law `CriticalSize.derivPMFOfConsistent` of the rows, whose total-mass-one argument is
  derived from the hypotheses inside the statement exactly as in
  `Skeleton.isEquivalent_derivPMFOfConsistent_nodeCount_eq`. Laws are read, not formed.

## Scope

* Both theorems restate library results in another form and carry their hypotheses unchanged:
  the size law is stated only for proper laws with an irreducible mean matrix, strictly positive
  fixed vectors (so `ρ(M_Q) = 1`), a production with at least two references and two consecutive
  sizes of positive mass from every rule, on a skeleton; reducible, subcritical,
  supercritical, linear and periodic laws are not covered here.
* The size law is a first-order equivalence; no error term or local limit law is stated.
* The entry identity is an identity of real numbers at every pair of rules; it says nothing about
  the spectral radius of `M_{w_fin}` (see `Skeleton.spectralRadius_meanMatrix_extinctionDualRows`).

## Tags

multitype branching, size law, mean matrix, tree total, finishing probabilities, Perron vector
-/

@[expose] public section

open Asymptotics Filter Set
open scoped ENNReal Matrix Topology

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The mean matrix given finishing, entry by entry.** At nonnegative rows `w` with tree
total `q = extinctionVector w`, the mean matrix of the rows given finishing is the conjugate of
the offspring system's Jacobian at `q`: `M_{w_fin}(R, S) = (q_S / q_R) · ∂_S 𝔉_{w,R}(q)` at every
pair of rules. -/
theorem meanMatrix_extinctionDualRows_apply [DecidableEq V] (w : G.ProdFun)
    (hw : ∀ R (p : G.Production R), 0 ≤ w R p) (R S : V) :
    G.meanMatrix (G.extinctionDualRows w) R S =
      G.extinctionVector w S / G.extinctionVector w R *
        (G.offspringSystem w hw).jacobian (G.extinctionVector w) R S := by
  rw [meanMatrix_extinctionDualRows w hw, Matrix.diagConj_apply]
  ring

/-- **The size law on the derivation law, with the depth-tail constant.** Under the hypotheses of
`Skeleton.isEquivalent_derivPMFOfConsistent_nodeCount_eq`, the probability under the derivation law
from `R` that a derivation has `n` nodes satisfies `~ v_R √(⟨u, 𝟙⟩ / (4π B)) n^{−3/2}`, where
`B = ½ Σ_T u_T Σ_p Q(p|T) [(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]` is the constant of Kolmogorov's
estimate for the depth (`Skeleton.tendsto_mul_tsum_lt_height_rowsLaw`) and `c_p(S)` is the number of
references of `p` to `S`. Here `Q` is a proper law with irreducible mean matrix, `u` and `v` are its
strictly positive left and right fixed vectors, some production of positive probability has at least
two references, and from every rule two consecutive sizes carry positive mass. -/
theorem isEquivalent_derivPMFOfConsistent_nodeCount_eq_four_pi
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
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
      (fun n : ℕ => v R * √((∑ T, u T) / (4 * Real.pi * ((∑ T, u T * ∑ p : G.Production T,
        Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2))) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine (isEquivalent_derivPMFOfConsistent_nodeCount_eq hQ hM hu hv hum hvm hnl haper
    R).congr_right (.of_forall fun n => ?_)
  dsimp only
  congr 4
  ring

end PricedGrammars.Skeleton
