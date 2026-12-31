/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Pricing.ComponentPassSolve
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Moments.DerivationCountSums
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.PricedOutputCharacterization

/-!
# Pointed derivations: counting marked nodes is tree-law visitation

A pointed derivation from a start `s` is a derivation `τ` with one of its nodes marked, given the
mass `Q(τ)` of its derivation, its probability under rows `Q`. For proper subcritical rows, grouped
by what the marked node carries, the pointed derivations have the tree-law visitation
`Gr_Q(s, ·) = G.treeLawVisitation Q s` (the Neumann solve of the transposed mean matrix at `𝟙_s`) as
their masses: those marked at an `R`-node have total mass `Gr_Q(s, R)`, those marked at an
application of `p ∈ R` have total mass `Gr_Q(s, R)·Q(p|R)`, and all of them have total mass
`𝔼|τ| = Σ_R Gr_Q(s, R)`, which at the unit charge is the expected charge of the law, and so the
solved charge of every priced grammar with charge the unit charge and output `Q`, and, when `Q` is
drawn rows on a productive skeleton, the from-zero solve at the shares the chart reads off `Q`.

Normalised by `𝔼|τ|`, the pointed derivations are a law — the size-biased law on derivations
with a uniform node — under which the marked node is labelled `R` with probability
`Gr_Q(s, R)/Σ_S Gr_Q(s, S)`. Drawing instead a derivation from the law itself and a uniform node of
it gives `𝔼[N_R(τ)/|τ|]`, which equals `Gr_Q(s, R)/𝔼|τ|` when the size is the same on every
derivation from `s`; a two-rule witness where it differs is in `PointedNodeWitness`.

## Main results

* `Skeleton.hasSum_prob_one` — for proper subcritical rows the probabilities of the
  derivations from `s` sum to one.
* `Skeleton.hasSum_prob_mul_visitCount`, `Skeleton.hasSum_prob_mul_useCount` — for proper
  subcritical rows, `Σ_τ Q(τ) N_R(τ) = Gr_Q(s, R)` and
  `Σ_τ Q(τ)·useCount⟨R, p⟩(τ) = Gr_Q(s, R)·Q(p|R)`.
* `Skeleton.hasSum_prob_mul_nodeCount` — on a skeleton, for proper subcritical rows,
  `Σ_τ Q(τ)|τ| = Σ_R Gr_Q(s, R)`.
* `Skeleton.sum_treeLawVisitation_eq_expectedCharge_unitCharge` — on a skeleton,
  for proper subcritical rows, `Σ_R Gr_Q(s, R)` is the law's expected charge at the unit
  charge.
* `Skeleton.hasSum_prob_mul_useCount_of_drawnTriple`,
  `Skeleton.sum_treeLawVisitation_eq_solvedCharge_of_unitCharge`,
  `Skeleton.sum_treeLawVisitation_eq_chargedLfp_chartInv` — at the rows of a priced
  grammar or the drawn rows of a cut pricing: with their triple `(m, Γ̄, Γ̄(·))`,
  the use mass in the form `Gr_Q(s, R)·m_p Γ̄(R)/(n_R Γ̄(p))`; and `Σ_R Gr_Q(s, R)` equal
  to the solved charge of every priced grammar with the unit charge and output `Q`, and (on a
  productive skeleton) to `chargedLfp unitCharge (chartInv unitCharge Q) s`.
* `Skeleton.pointed_label_law` — on a skeleton, for proper subcritical rows:
  the size-biased weights sum to one and the label of a uniform node under them has law
  `Gr_Q(s, ·) / Σ_S Gr_Q(s, S)`.
* `Skeleton.uniform_node_label_of_const_size` — on a skeleton, for proper
  subcritical rows whose derivations from `s` all have the same size, `𝔼[N_R/|τ|]` is
  `Gr_Q(s, R)/Σ_S Gr_Q(s, S)`.
* `Skeleton.hasSum_prob_mul_visitCount_of_isDrawnRows`,
  `Skeleton.hasSum_prob_mul_nodeCount_of_isDrawnRows` — derivations marked at a rule, and the
  expected size, at the rows of a priced grammar or the drawn rows of a cut pricing.

## Modeling decisions

* **Sums over derivations are `HasSum`s in `ℝ`.** Each is obtained from the lower integral of a
  count against `derivationMeasure`, which is finite for proper subcritical rows.
* **The size is `DerivationLaw.nodeCount`** (the nodes that apply a production) and the label
  count is `Derivation.visitCount`; they agree in total on a skeleton, the
  standing hypothesis of every statement that uses the size.
* **The tree-law visitation is `treeLawVisitation`**, a Neumann solve read off the rows; no law on
  derivations is built here beyond the derivation law of the rows themselves, and the pointed and
  size-biased laws appear only as the families of their weights.
* **The rows are the output of the pricing.** Some statements take rows that are the output of a
  priced grammar or the drawn rows of a cut pricing, together with the triple they are priced from;
  the other statements need only proper subcritical rows, which every such output is.

## Scope

The rows must be proper and subcritical. The equality `𝔼[N_R/|τ|] = Gr_Q(s, R)/𝔼|τ|` is proved only
when the size is constant on the derivations from `s`; it is false in general
(`PointedNodeWitness.pointed_node_witness`). The identification of `Σ_R Gr_Q(s, R)` with a solved
charge is at the unit charge only.

## Tags

pointed derivation, tree-law visitation, expected size, size-biased law, uniform node, Neumann
series
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The derivation law has total mass one**, as a real sum: for proper subcritical rows the
probabilities of the derivations from `s` sum to one. -/
theorem hasSum_prob_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (s : V) : HasSum (fun τ : G.Derivation s => τ.prob Q) 1 := by
  have h1 := tsum_prob_eq_one hQ hsub s
  have hs : Summable (fun τ : G.Derivation s => τ.prob Q) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at h1
    exact zero_ne_one h1
  exact h1 ▸ hs.hasSum

/-- **The derivations marked at an `R`-node have total mass `Gr_Q(s, R)`**: for proper subcritical
rows, `Σ_τ Q(τ) N_R(τ) = Gr_Q(s, R)`, `Q(τ)` the probability of `τ` under the rows, `N_R(τ)` the
number of its `R`-nodes and `Gr_Q` the tree-law visitation. -/
theorem hasSum_prob_mul_visitCount {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s R : V) :
    HasSum (fun τ : G.Derivation s => τ.prob Q * (τ.visitCount R : ℝ))
      (G.treeLawVisitation Q s R) := by
  have h := hasSum_prob_mul_count hQ hsub s (fun τ => τ.visitCount R)
    (VisitationNeumann.lintegral_visitCount_ne_top G hQ hsub s R)
  rwa [VisitationNeumann.lintegral_visitCount_eq_ofReal G hQ hsub s R, ← treeLawVisitation_eq,
    ENNReal.toReal_ofReal (treeLawVisitation_nonneg hQ.1 s R)] at h

/-- **The derivations marked at an application of `p ∈ R` have total mass `Gr_Q(s, R)·Q(p|R)`**, for
proper subcritical rows `Q`, `Gr_Q` the tree-law visitation. -/
theorem hasSum_prob_mul_useCount {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) {R : V} (p : G.Production R) :
    HasSum (fun τ : G.Derivation s => τ.prob Q * (τ.useCount ⟨R, p⟩ : ℝ))
      (G.treeLawVisitation Q s R * Q R p) := by
  have h := hasSum_prob_mul_count hQ hsub s (fun τ => τ.useCount ⟨R, p⟩)
    (VisitationNeumann.lintegral_useCount_ne_top G hQ hsub s p)
  rwa [VisitationNeumann.lintegral_useCount_eq_ofReal G hQ hsub s p, ← treeLawVisitation_eq,
    ENNReal.toReal_ofReal (mul_nonneg (treeLawVisitation_nonneg hQ.1 s R) (hQ.1 R p))] at h

/-- **All pointed derivations have total mass `𝔼|τ| = Σ_R Gr_Q(s, R)`**, on a skeleton, for proper
subcritical rows `Q`, `Gr_Q` the tree-law visitation and `𝔼|τ|` the expected size. -/
theorem hasSum_prob_mul_nodeCount {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) :
    HasSum (fun τ : G.Derivation s => τ.prob Q * (DerivationLaw.nodeCount τ : ℝ))
      (∑ R, G.treeLawVisitation Q s R) := by
  have h := hasSum_sum (s := Finset.univ) fun R _ => hasSum_prob_mul_visitCount hQ hsub s R
  convert h using 2 with τ
  rw [← Finset.mul_sum, ← sum_visitCount_eq_nodeCount τ, Nat.cast_sum]

/-- **The expected size is the law's expected charge at the unit charge**: for proper subcritical
rows, `Σ_R Gr_Q(s, R)`, `Gr_Q` the tree-law visitation, is the law's expected charge at the unit
charge.
-/
theorem sum_treeLawVisitation_eq_expectedCharge_unitCharge {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    ∑ R, G.treeLawVisitation Q s R = G.expectedCharge G.unitCharge Q s := by
  have hfin : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.derivationMeasure Q hQ s ≠ ⊤ := by
    rw [lintegral_nodeCount_eq_expectedCharge_unitCharge G hQ hsub s]
    exact ENNReal.ofReal_ne_top
  have h := hasSum_prob_mul_count hQ hsub s (fun τ => DerivationLaw.nodeCount τ) hfin
  rw [expectedCharge_unitCharge_eq_toReal_lintegral_nodeCount G hQ hsub s]
  exact (hasSum_prob_mul_nodeCount hQ hsub s).unique h

/-- **Counting derivations marked at an application is the tree-law visitation times the
probability.** On a skeleton, at rows `Q` that are the output of a priced grammar with shares `m`,
solved charges `Γ` and solved charges `w` through the productions, or the drawn rows of a cut
pricing with its cut triple `(m, Γ, w)`, and from every start `s`: the derivations marked at an
application of `p ∈ R` have total mass `Gr_Q(s, R)·m_p Γ(R)/(n_R w(p))`, `Gr_Q` the tree-law
visitation. -/
theorem hasSum_prob_mul_useCount_of_drawnTriple {Q m : G.ProdFun} {Γ : V → ℝ}
    {w : G.ProdFun}
    (hQ : (∃ P : G.PricedGrammar, P.output = Q ∧ P.shares = m ∧ P.solvedCharge = Γ ∧
        P.prodSolvedCharge = w) ∨
      ∃ cp : G.CutPricing, cp.drawnRows = Q ∧ cp.shares = m ∧ cp.solvedCharge = Γ ∧
        cp.prodSolvedCharge = w)
    (s : V) (R : V)
    (p : G.Production R) :
    HasSum (fun τ : G.Derivation s => τ.prob Q * (τ.useCount ⟨R, p⟩ : ℝ))
      (G.treeLawVisitation Q s R * (m R p * Γ R / ((G.n R : ℝ) * w R p))) := by
  have hD := isDrawnRows_of_drawnTriple hQ
  have hp := Skeleton.isProperLaw_of_isDrawnRows hD
  have hsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hD
  rw [← eq_div_of_drawnTriple hQ R p]
  exact hasSum_prob_mul_useCount hp hsub s p

/-- **The total pointed mass is a solved charge at the unit charge.** On a skeleton, at the rows of
a priced grammar or the drawn rows of a cut pricing, from every start `s`, `Σ_R Gr_Q(s, R)`, `Gr_Q`
the tree-law visitation, is the solved charge at `s` of every priced grammar with the unit charge
and output `Q`. -/
theorem sum_treeLawVisitation_eq_solvedCharge_of_unitCharge {Q : G.ProdFun}
    (hQ : IsDrawnRows G Q)
    (s : V)
    (P : G.PricedGrammar) (hPQ : P.output = Q) (hPc : P.charge = G.unitCharge) :
    ∑ R, G.treeLawVisitation Q s R = P.solvedCharge s := by
  have hp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  rw [sum_treeLawVisitation_eq_expectedCharge_unitCharge hp hsub s,
    ← PricedOutputCharacterization.expectedCharge_output P s, hPQ, hPc]

/-- **The total pointed mass is the from-zero solve at the read-off shares.** On a productive
skeleton, at the rows of a priced grammar or the drawn rows of a cut pricing, from every start `s`,
`Σ_R Gr_Q(s, R)`, `Gr_Q` the tree-law visitation, is the from-zero solve at the unit charge and the
shares the chart reads off `Q` at the unit charge. -/
theorem sum_treeLawVisitation_eq_chargedLfp_chartInv
    (hprod : G.Productive) {Q : G.ProdFun} (hQ : IsDrawnRows G Q) (s : V) :
    ∑ R, G.treeLawVisitation Q s R =
      G.chargedLfp G.unitCharge (G.chartInv G.unitCharge Q) s := by
  have hp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have h := CrossAgreement.chargedLfp_chartInv (B := G.unitCharge) hprod
    (fun _ _ => one_pos) hp hpos hsub
  rw [sum_treeLawVisitation_eq_expectedCharge_unitCharge hp hsub s, h]

/-- **The pointed law, and the label of its marked node.** On a skeleton, for proper subcritical
rows and every start `s`: the size-biased weights `Q(τ)|τ|/𝔼|τ|`, `Q(τ)` the probability of `τ`
under the rows and `|τ|` its size, sum to one, and, with the marked node uniform among the nodes of
`τ`, the marked node is labelled `R` with probability `Gr_Q(s, R)/Σ_S Gr_Q(s, S)`, `Gr_Q` the
tree-law visitation. -/
theorem pointed_label_law {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) :
    HasSum (fun τ : G.Derivation s => τ.prob Q * (DerivationLaw.nodeCount τ : ℝ) /
      ∑ S, G.treeLawVisitation Q s S) 1 ∧
    ∀ R : V, HasSum (fun τ : G.Derivation s =>
        τ.prob Q * (DerivationLaw.nodeCount τ : ℝ) / (∑ S, G.treeLawVisitation Q s S) *
          ((τ.visitCount R : ℝ) / (DerivationLaw.nodeCount τ : ℝ)))
      (G.treeLawVisitation Q s R / ∑ S, G.treeLawVisitation Q s S) := by
  have hN := hasSum_prob_mul_nodeCount hQ hsub s
  have hone := hasSum_prob_one hQ hsub s
  have hE : (1 : ℝ) ≤ ∑ S, G.treeLawVisitation Q s S := by
    refine hasSum_le (fun τ => ?_) hone hN
    have h1 : (1 : ℝ) ≤ DerivationLaw.nodeCount τ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (BranchingGap.nodeCount_ne_zero τ)
    have h0 := EntropyLedger.prob_nonneg hQ τ
    nlinarith
  have hE0 : (∑ S, G.treeLawVisitation Q s S) ≠ 0 := by linarith
  refine ⟨?_, fun R => ?_⟩
  · simpa [div_self hE0] using hN.div_const (∑ S, G.treeLawVisitation Q s S)
  · have hfun : (fun τ : G.Derivation s =>
        τ.prob Q * (DerivationLaw.nodeCount τ : ℝ) / (∑ S, G.treeLawVisitation Q s S) *
          ((τ.visitCount R : ℝ) / (DerivationLaw.nodeCount τ : ℝ))) =
        fun τ => τ.prob Q * (τ.visitCount R : ℝ) / ∑ S, G.treeLawVisitation Q s S := by
      funext τ
      have hn : (DerivationLaw.nodeCount τ : ℝ) ≠ 0 := by
        exact_mod_cast BranchingGap.nodeCount_ne_zero τ
      field_simp
    rw [hfun]
    exact (hasSum_prob_mul_visitCount hQ hsub s R).div_const _

/-- **A uniform node of a drawn derivation, at constant size.** On a skeleton, for proper
subcritical rows whose derivations from `s` all have the same size, drawing a derivation from the
law and a node uniformly among its nodes labels it `R` with probability `Gr_Q(s, R)/Σ_S Gr_Q(s, S)`,
`Gr_Q` the tree-law visitation. -/
theorem uniform_node_label_of_const_size {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V)
    (hsize : ∀ τ τ' : G.Derivation s,
      DerivationLaw.nodeCount τ = DerivationLaw.nodeCount τ') (R : V) :
    HasSum (fun τ : G.Derivation s =>
        τ.prob Q * ((τ.visitCount R : ℝ) / (DerivationLaw.nodeCount τ : ℝ)))
      (G.treeLawVisitation Q s R / ∑ S, G.treeLawVisitation Q s S) := by
  have hN := hasSum_prob_mul_nodeCount hQ hsub s
  have hV := hasSum_prob_mul_visitCount hQ hsub s R
  rcases isEmpty_or_nonempty (G.Derivation s) with hemp | hne
  · have h0 : ∑ S, G.treeLawVisitation Q s S = 0 := hN.unique (hasSum_empty)
    have h1 : G.treeLawVisitation Q s R = 0 := hV.unique (hasSum_empty)
    rw [h0, h1, zero_div]
    exact hasSum_empty
  · obtain ⟨τ₀⟩ := hne
    have hone := hasSum_prob_one hQ hsub s
    set n : ℝ := (DerivationLaw.nodeCount τ₀ : ℝ) with hn
    have hconst : ∀ τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ) = n :=
      fun τ => by rw [hn, hsize τ τ₀]
    have hE : ∑ S, G.treeLawVisitation Q s S = n := by
      refine hN.unique ?_
      simpa [hconst] using hone.mul_right n
    rw [hE]
    simpa [hconst, mul_div_assoc] using hV.div_const n

section

open Filter Topology Matrix

/-- **The derivations marked at a rule, at priced rows.** On a skeleton, at rows `Q` that are the
output of a priced grammar or the drawn rows of a cut pricing, and from every start `s`:
`Σ_τ Q(τ)·N_R(τ) = Gr_Q(s, R)`, `Q(τ)` the probability of `τ` under the rows, `N_R(τ)` the number
of its `R`-nodes and `Gr_Q` the tree-law visitation. -/
theorem hasSum_prob_mul_visitCount_of_isDrawnRows {Q : G.ProdFun} (hQ : IsDrawnRows G Q)
    (s R : V) :
    HasSum (fun τ : G.Derivation s => τ.prob Q * (τ.visitCount R : ℝ)) (G.treeLawVisitation Q s R)
        :=
  hasSum_prob_mul_visitCount (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s R

/-- **The expected size at priced rows.** On a skeleton, at rows `Q` that are the output of a priced
grammar or the drawn rows of a cut pricing, and from every start `s`:
`Σ_τ Q(τ)·|τ| = Σ_R Gr_Q(s, R)`, `Q(τ)` the probability of `τ` under the rows, `|τ|` its size and
`Gr_Q` the tree-law visitation. -/
theorem hasSum_prob_mul_nodeCount_of_isDrawnRows {Q : G.ProdFun} (hQ : IsDrawnRows G Q)
    (s : V) :
    HasSum (fun τ : G.Derivation s => τ.prob Q * (DerivationLaw.nodeCount τ : ℝ))
      (∑ R, G.treeLawVisitation Q s R) :=
  hasSum_prob_mul_nodeCount (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s

end

end Skeleton

end PricedGrammars
