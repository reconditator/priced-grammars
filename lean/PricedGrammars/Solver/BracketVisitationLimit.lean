/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Solver.BracketVisitation
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Visitation.LawVisitsBridges
import PricedGrammars.Estimation.CorpusCounts
import PricedGrammars.Solver.BracketIntervalCertificate

/-!
# Enclosures read from a bracket close as the bracket closes

A subsolution `Γ̄^lo` and a supersolution `Γ̄^hi` of a priced grammar's charge system give row
bounds `P̲ ≤ P ≤ P̄` (`PricedGrammar.rowLo`, `PricedGrammar.rowHi`), whose tree-law visitations
`v̲_s`, `v̄_s` (the Neumann solves at `e_s` of the transposed mean matrices) bracket the true
visitation `v_s` when they exist. This module proves that the whole construction closes: along any
family of brackets with `Γ̄^hi − Γ̄^lo → 0`, a checked vector for the upper mean matrix exists
eventually, both tree-law visitation bounds tend to `v_s`, and both ends of a visit-weighted
enclosure tend to the visit-weighted sum `Σ_R v_s(R)·φ_R`, for row enclosures tending to `φ`. The
same holds at the drawn rows of a cut pricing, with the mean matrices built on the full skeleton.

## Main results

* `Skeleton.tendsto_treeLawVisitation_of_tendsto_rows`: row assignments that are eventually
  nonnegative and converge at every production to a proper law with subcritical mean matrix have
  tree-law visitations converging to that law's visitation.
* `Skeleton.bracket_enclosures_close_of_tendsto_rows`: the closing statement for any two
  families of nonnegative row assignments converging to a proper subcritical law.
* `Skeleton.PricedGrammar.bracket_enclosures_close`: at every priced grammar
  and every start, along any filter of brackets whose width tends to `0`.
* `Skeleton.CutPricing.bracket_enclosures_close`: the same at the drawn rows on `G` of every
  cut pricing, the brackets being brackets of the cut solve.

The matrix limits these read are proved in
`PricedGrammars.Classical.NonnegMatrix.NeumannInverse`: along any filter, `A i → A*` with
`1 − A*` a unit gives `(1 − A i)⁻¹ → (1 − A*)⁻¹` (`Matrix.tendsto_inv_one_sub`); the Neumann solve
at a fixed source converges when the limit's powers are entrywise summable and those of `A i` are
eventually so (`Matrix.tendsto_neumannSolve`); if `A i` tends to a nonnegative matrix of spectral
radius below one, one strictly positive `z` and one `ϑ ∈ [0, 1)` satisfy `A i z ≤ ϑ z` eventually
(`Matrix.exists_eventually_mulVec_le`); and a nonnegative matrix with such a vector has entrywise
summable powers (`Matrix.summable_pow_of_mulVec_le`).

## Modeling decisions

* "Along any brackets" is a filter `l` on an index type `ι`; sequences are `l = atTop` on `ℕ`.
* The tree-law visitation of a row assignment is `Skeleton.treeLawVisitation`, the Neumann solve of
  the transposed mean matrix at `e_s`, which is the junk `0` where its series diverges. The limits
  read it eventually, where the checked vector makes the series converge; nothing is claimed at
  the indices before that.
* The true visitation is `LawVisitation.visits` read in `ℝ` through `ENNReal.toReal`, beside its
  finiteness; at a proper law with subcritical mean matrix it equals the Neumann solve there.
* The checked vector is read off the limit matrix (its slack certificate `A* u = u − 𝟙`,
  `u ≥ 𝟙`), so one vector and one `ϑ` serve every index from some point of the filter on.
* The row bounds are read from the charge, the shares and the bracket; no law is installed. The
  rows of the drawn arm are the cut pricing's row bounds read on the productions of `G`.

## Scope

* The limits are qualitative: no rate and no index from which the checked vector exists is given.
* Productivity is not assumed in the two pricing statements.
* The row enclosures `φ̲_i`, `φ̄_i` are only assumed to converge to `φ`; that the ends at a single
  bracket enclose the sum when `φ̲_i ≤ φ ≤ φ̄_i` is not restated here.
* The general statements need the limit law proper with a subcritical mean matrix; the row
  assignments along the filter need only be nonnegative.
-/

@[expose] public section

noncomputable section

open Filter Matrix
open scoped Topology BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {ι : Type*} {l : Filter ι}

/-- The mean matrix is continuous in the assignment, along any filter. -/
theorem tendsto_meanMatrix_of_tendsto_rows {P : ι → G.ProdFun} {Q : G.ProdFun}
    (hP : ∀ R (p : G.Production R), Tendsto (fun i => P i R p) l (𝓝 (Q R p))) :
    Tendsto (fun i => G.meanMatrix (P i)) l (𝓝 (G.meanMatrix Q)) := by
  refine tendsto_pi_nhds.mpr fun R => tendsto_pi_nhds.mpr fun S => ?_
  simp only [meanMatrix_apply]
  exact tendsto_finsetSum _ fun p _ => (hP R p).mul tendsto_const_nhds

variable [DecidableEq V]

/-- **The tree-law visitation is continuous in the rows at a subcritical law.** Row assignments that
are eventually nonnegative and converge at every production to a proper law with subcritical mean
matrix have tree-law visitations converging to that law's tree-law visitation, at every start and
rule. -/
theorem tendsto_treeLawVisitation_of_tendsto_rows {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQs : G.IsSubcriticalLaw Q) {P : ι → G.ProdFun}
    (hnn : ∀ᶠ i in l, ∀ R (p : G.Production R), 0 ≤ P i R p)
    (hP : ∀ R (p : G.Production R), Tendsto (fun i => P i R p) l (𝓝 (Q R p))) (s R : V) :
    Tendsto (fun i => G.treeLawVisitation (P i) s R) l (𝓝 (G.treeLawVisitation Q s R)) := by
  have hM := tendsto_meanMatrix_of_tendsto_rows hP
  obtain ⟨z, ϑ, hz, hϑ0, hϑ, hev⟩ :=
    exists_eventually_mulVec_le (G.meanMatrix_nonneg hQ.1) hQs hM
  have hsum : ∀ᶠ i in l, ∀ a b, Summable fun k => ((G.meanMatrix (P i))ᵀ ^ k) a b := by
    filter_upwards [hnn, hev] with i hi hz'
    exact Matrix.summable_transpose_pow_entry
      (summable_pow_of_mulVec_le (G.meanMatrix_nonneg hi) hz hϑ0 hϑ hz')
  have hT : Tendsto (fun i => (G.meanMatrix (P i))ᵀ) l (𝓝 (G.meanMatrix Q)ᵀ) :=
    (continuous_id.matrix_transpose.tendsto _).comp hM
  have h := tendsto_neumannSolve (Pi.single s 1)
    (Matrix.summable_transpose_pow_entry
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hQs)) hsum hT
  exact ((continuous_apply R).tendsto _).comp h

/-- **The enclosures close, for any converging rows.** Let `Q` be a proper law with subcritical
mean matrix, and `P̲ i`, `P̄ i` nonnegative row assignments converging to `Q` at every production
along a filter; let `φ̲ i`, `φ̄ i` converge to `φ` at every rule. Then a checked vector for the
mean matrix of `P̄ i` exists eventually, the visitation of `Q` is finite, both tree-law visitation
bounds tend to it, and both ends of the visit-weighted enclosure tend to `Σ_R v_s(R)·φ_R`. -/
theorem bracket_enclosures_close_of_tendsto_rows {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQs : G.IsSubcriticalLaw Q) (s : V) {Plo Phi : ι → G.ProdFun}
    (hlo0 : ∀ i R (p : G.Production R), 0 ≤ Plo i R p) (hhi0 : ∀ i R (p : G.Production R), 0 ≤ Phi i
        R p)
    (hPlo : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (Q R p)))
    (hPhi : ∀ R (p : G.Production R), Tendsto (fun i => Phi i R p) l (𝓝 (Q R p)))
    {φ : V → ℝ} {φlo φhi : ι → V → ℝ}
    (hφlo : ∀ R, Tendsto (fun i => φlo i R) l (𝓝 (φ R)))
    (hφhi : ∀ R, Tendsto (fun i => φhi i R) l (𝓝 (φ R))) :
    (∀ᶠ i in l, ∃ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) ∧ ϑ < 1 ∧
      ∀ R, (G.meanMatrix (Phi i) *ᵥ z) R ≤ ϑ * z R) ∧
    (∀ R : V, LawVisitation.visits Q s R ≠ ⊤) ∧
    (∀ R : V,
      Tendsto (fun i => G.treeLawVisitation (Plo i) s R) l
        (𝓝 (LawVisitation.visits Q s R).toReal) ∧
      Tendsto (fun i => G.treeLawVisitation (Phi i) s R) l
        (𝓝 (LawVisitation.visits Q s R).toReal)) ∧
    Tendsto (fun i => encloseLo (G.treeLawVisitation (Plo i) s) (G.treeLawVisitation (Phi i) s) (φlo
        i))
      l (𝓝 (∑ R, (LawVisitation.visits Q s R).toReal * φ R)) ∧
    Tendsto (fun i => encloseHi (G.treeLawVisitation (Plo i) s) (G.treeLawVisitation (Phi i) s) (φhi
        i))
      l (𝓝 (∑ R, (LawVisitation.visits Q s R).toReal * φ R)) := by
  have hv : ∀ R, (LawVisitation.visits Q s R).toReal = G.treeLawVisitation Q s R :=
    LawVisitation.toReal_visits_eq_treeLawVisitation hQ hQs s
  have tlo : ∀ R, Tendsto (fun i => G.treeLawVisitation (Plo i) s R) l
      (𝓝 (G.treeLawVisitation Q s R)) := fun R =>
    tendsto_treeLawVisitation_of_tendsto_rows hQ hQs (Eventually.of_forall hlo0) hPlo s R
  have thi : ∀ R, Tendsto (fun i => G.treeLawVisitation (Phi i) s R) l
      (𝓝 (G.treeLawVisitation Q s R)) := fun R =>
    tendsto_treeLawVisitation_of_tendsto_rows hQ hQs (Eventually.of_forall hhi0) hPhi s R
  refine ⟨?_, LawVisitation.visits_ne_top hQ hQs s, fun R => ?_, ?_, ?_⟩
  · obtain ⟨z, ϑ, hz, -, hϑ, hev⟩ := exists_eventually_mulVec_le (G.meanMatrix_nonneg hQ.1) hQs
      (tendsto_meanMatrix_of_tendsto_rows hPhi)
    filter_upwards [hev] with i hi
    exact ⟨z, ϑ, hz, hϑ, hi⟩
  · rw [hv R]
    exact ⟨tlo R, thi R⟩
  · simp only [hv, encloseLo]
    refine tendsto_finsetSum _ fun R _ => ?_
    rw [← min_self (G.treeLawVisitation Q s R * φ R)]
    exact ((tlo R).mul (hφlo R)).min ((thi R).mul (hφlo R))
  · simp only [hv, encloseHi]
    refine tendsto_finsetSum _ fun R _ => ?_
    rw [← max_self (G.treeLawVisitation Q s R * φ R)]
    exact ((tlo R).mul (hφhi R)).max ((thi R).mul (hφhi R))

namespace PricedGrammar

/-- **The enclosures close as the bracket closes**, at every priced grammar
and every start `s`. Along any filter of brackets `(Γ̄^lo i, Γ̄^hi i)` with `Γ̄^hi i − Γ̄^lo i
→ 0`, and row enclosures `φ̲ i`, `φ̄ i` tending to `φ` at every rule: a checked vector for the upper
mean matrix exists eventually; the true visitation `v_s` is finite; the tree-law visitations of the
row bounds tend to `v_s`; and both ends of the visit-weighted enclosure tend to `Σ_R v_s(R)·φ_R`. -/
theorem bracket_enclosures_close (P : G.PricedGrammar) (s : V)
    {Γlo Γhi : ι → V → ℝ} (hlo : ∀ i, G.IsSubsolution P.charge P.shares (Γlo i))
    (hhi : ∀ i, G.IsSupersolution P.charge P.shares (Γhi i))
    (hclose : Tendsto (fun i => Γhi i - Γlo i) l (𝓝 0)) {φ : V → ℝ} {φlo φhi : ι → V → ℝ}
    (hφlo : ∀ R, Tendsto (fun i => φlo i R) l (𝓝 (φ R)))
    (hφhi : ∀ R, Tendsto (fun i => φhi i R) l (𝓝 (φ R))) :
    (∀ᶠ i in l, ∃ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) ∧ ϑ < 1 ∧
      ∀ R, (G.meanMatrix (P.rowHi (Γlo i) (Γhi i)) *ᵥ z) R ≤ ϑ * z R) ∧
    (∀ R : V, LawVisitation.visits P.output s R ≠ ⊤) ∧
    (∀ R : V,
      Tendsto (fun i => G.treeLawVisitation (P.rowLo (Γlo i) (Γhi i)) s R) l
        (𝓝 (LawVisitation.visits P.output s R).toReal) ∧
      Tendsto (fun i => G.treeLawVisitation (P.rowHi (Γlo i) (Γhi i)) s R) l
        (𝓝 (LawVisitation.visits P.output s R).toReal)) ∧
    Tendsto (fun i => encloseLo (G.treeLawVisitation (P.rowLo (Γlo i) (Γhi i)) s)
        (G.treeLawVisitation (P.rowHi (Γlo i) (Γhi i)) s) (φlo i)) l
      (𝓝 (∑ R, (LawVisitation.visits P.output s R).toReal * φ R)) ∧
    Tendsto (fun i => encloseHi (G.treeLawVisitation (P.rowLo (Γlo i) (Γhi i)) s)
        (G.treeLawVisitation (P.rowHi (Γlo i) (Γhi i)) s) (φhi i)) l
      (𝓝 (∑ R, (LawVisitation.visits P.output s R).toReal * φ R)) :=
  bracket_enclosures_close_of_tendsto_rows P.output_isProperLaw
    (P.isSubcriticalLaw_output) s
    (fun i => P.bracket_lower_row_nonneg (hlo i) (hhi i))
    (fun i R p => le_trans (P.output_isProperLaw.1 R p)
      (P.rowLo_le_output_le_rowHi (Γlo i) (Γhi i) (hlo i) (hhi i) R p).2)
    (fun R p => (P.tendsto_bracket_rows Γlo Γhi hlo hhi hclose R p).1)
    (fun R p => (P.tendsto_bracket_rows Γlo Γhi hlo hhi hclose R p).2) hφlo hφhi

end PricedGrammar

namespace CutPricing

/-- **The enclosures close at the drawn rows of a cut pricing**, at every start `s`. Along any
filter of brackets of the cut solve, `Γ̄^lo i` a subsolution and `Γ̄^hi i` a supersolution of the
cut skeleton's charge system, with `Γ̄^hi i − Γ̄^lo i → 0`, the row bounds read on the productions
of `G`, the mean matrices built with every reference of `G`, and row enclosures tending to `φ`: a
checked vector for the upper mean matrix exists eventually; the visitation `v_s` of the drawn rows
is finite; the tree-law visitations of the row bounds tend to `v_s`; and both enclosure ends tend to
`Σ_R v_s(R)·φ_R`. -/
theorem bracket_enclosures_close (cp : G.CutPricing) (s : V)
    {Γlo Γhi : ι → V → ℝ}
    (hlo : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γlo i))
    (hhi : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γhi i))
    (hclose : Tendsto (fun i => Γhi i - Γlo i) l (𝓝 0)) {φ : V → ℝ} {φlo φhi : ι → V → ℝ}
    (hφlo : ∀ R, Tendsto (fun i => φlo i R) l (𝓝 (φ R)))
    (hφhi : ∀ R, Tendsto (fun i => φhi i R) l (𝓝 (φ R))) :
    (∀ᶠ i in l, ∃ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) ∧ ϑ < 1 ∧
      ∀ R, (G.meanMatrix (cp.rowHi (Γlo i) (Γhi i)) *ᵥ z) R ≤ ϑ * z R) ∧
    (∀ R : V, LawVisitation.visits cp.drawnRows s R ≠ ⊤) ∧
    (∀ R : V,
      Tendsto (fun i => G.treeLawVisitation (cp.rowLo (Γlo i) (Γhi i)) s R) l
        (𝓝 (LawVisitation.visits cp.drawnRows s R).toReal) ∧
      Tendsto (fun i => G.treeLawVisitation (cp.rowHi (Γlo i) (Γhi i)) s R) l
        (𝓝 (LawVisitation.visits cp.drawnRows s R).toReal)) ∧
    Tendsto (fun i => encloseLo (G.treeLawVisitation (cp.rowLo (Γlo i) (Γhi i)) s)
        (G.treeLawVisitation (cp.rowHi (Γlo i) (Γhi i)) s) (φlo i)) l
      (𝓝 (∑ R, (LawVisitation.visits cp.drawnRows s R).toReal * φ R)) ∧
    Tendsto (fun i => encloseHi (G.treeLawVisitation (cp.rowLo (Γlo i) (Γhi i)) s)
        (G.treeLawVisitation (cp.rowHi (Γlo i) (Γhi i)) s) (φhi i)) l
      (𝓝 (∑ R, (LawVisitation.visits cp.drawnRows s R).toReal * φ R)) :=
  bracket_enclosures_close_of_tendsto_rows cp.drawnRows_isProperLaw
    (cp.isSubcriticalLaw_drawnRows) s
    (fun i => PricedGrammar.bracket_lower_row_nonneg cp (hlo i) (hhi i))
    (fun i R p => le_trans (cp.output_isProperLaw.1 R p)
      (PricedGrammar.rowLo_le_output_le_rowHi cp (Γlo i) (Γhi i) (hlo i) (hhi i) R p).2)
    (fun R p => (PricedGrammar.tendsto_bracket_rows cp Γlo Γhi hlo hhi hclose R p).1)
    (fun R p => (PricedGrammar.tendsto_bracket_rows cp Γlo Γhi hlo hhi hclose R p).2) hφlo hφhi

end CutPricing

end Skeleton

end PricedGrammars
