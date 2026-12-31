/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.HasLaw
public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Countable.DerivationMeasurable
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Classical.Probability.PMFStrongLaw
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.Finishing

/-!
# The pooled estimate from independent derivations: strong consistency to the exact read-off

Draw finished derivations from a start `s` independently from a law `Q` that finishes from `s`. This
module proves the strong law for the corpus statistics on a countable skeleton (production counts,
visits, accumulated subtree charge per draw converge almost surely, where the limit is finite, to
the expected uses `Gr_Q(s, R)·Q(p|R)`, the tree-law visitation `Gr_Q(s, R)` and
`Gr_Q(s, S)·Γ̄^γ_Q(S)`), that the pooled subtree charge converges to the law's expected charge
`Γ̄^γ_Q` at every visited rule where the visits and the expected charge are finite, and that, at a
positive charge with `Γ̄^γ_Q(s) < ∞`, at every visited rule with finitely many productions the
pooled estimate converges to the exact read-off `Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` of the law, the
read-off of the priced law when `Q` is priced, which is the pricing profile only when that profile
is exact.

## Main results

* `CountableSkeleton.ae_tendsto_count_div`, `CountableSkeleton.ae_tendsto_ruleCount_div`,
  `CountableSkeleton.ae_tendsto_subtreeCharge_div` — the strong law for the counts, visits and
  subtree charge per draw, where the limit is finite.
* `CountableSkeleton.ae_tendsto_pooledCharge` — `Γ̂(S) → Γ̄^γ_Q(S)` almost surely at every rule with
  `0 < Gr_Q(s, S) < ∞` and `Γ̄^γ_Q(S) < ∞`.
* `CountableSkeleton.ae_tendsto_pooledEstimate` — the pooled estimate tends to the exact read-off
  almost surely at every production of a visited rule with finitely many productions; the charge
  positive on every production and `Γ̄^γ_Q(s) < ∞`.
* `CountableSkeleton.ae_forall_derivMass_ne_zero` — almost surely every draw has positive mass; the
  draws need not be independent.

## Modeling decisions

* **The data model**: random derivations `τ i` from `s` on a probability space, pairwise
  independent, each with the law `CountableSkeleton.derivPMF` of `Q` (the masses of the finished
  derivations, a law because `Q` finishes from `s`); the derivations carry the discrete σ-algebra
  (`CountableSkeleton.Derivation.instMeasurableSpace`). The corpora are the unweighted
  `Corpus.ofSeq` of the first `n` draws.
* **Limits in `[0, ∞]`**: sample means are formed in `[0, ∞]` (`PMF.ae_tendsto_sum_div_expect`).
* The statements are per rule (almost surely, at every production of that rule); the rule type is
  not assumed countable.

## Scope

* Only the pooled estimate is treated; the consistency of the plug-in estimate on countable
  skeletons is not proved here (convergence of the counts per draw alone does not give it:
  `CountableSkeleton.InexactChainWitness.tailRunCounts_plugIn_limits`), except where the two
  coincide (a tree of references, `Corpus.pooledEstimate_eq_plugInEstimate`).
* At a rule with infinitely many productions the limit of the pooled estimate is not claimed: the
  denominator `Σ_q cnt(q)·Γ̂(q)/n` exchanges a limit with an infinite sum.
* Weighted corpora are not treated.

## Tags

strong law of large numbers, pooled estimate, consistency, exact read-off, corpus
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

namespace Corpus

variable {s : V} (τ : ℕ → G.Derivation s) (n : ℕ)

/-- The counts of the corpus of the first `n` draws are sums over `range n`. -/
theorem ofSeq_count (R : V) (p : G.Production R) :
    (ofSeq τ n).count R p = ∑ i ∈ range n, (τ i).useCount p := by
  simp only [count_apply, ofSeq, ENNReal.coe_one, one_mul]
  exact Fin.sum_univ_eq_sum_range (fun i => (τ i).useCount p) n

/-- The rule counts of the corpus of the first `n` draws are sums over `range n`. -/
theorem ofSeq_ruleCount (R : V) : (ofSeq τ n).ruleCount R = ∑ i ∈ range n, (τ i).visitCount R := by
  simp only [ruleCount_eq, ofSeq, ENNReal.coe_one, one_mul]
  exact Fin.sum_univ_eq_sum_range (fun i => (τ i).visitCount R) n

/-- The accumulated subtree charges of the corpus of the first `n` draws are sums over
`range n`. -/
theorem ofSeq_subtreeCharge (γ : ∀ R, G.Production R → ℝ≥0) (S : V) :
    (ofSeq τ n).subtreeCharge γ S = ∑ i ∈ range n, Derivation.subtreeCharge γ S (τ i) := by
  simp only [subtreeCharge, ofSeq, ENNReal.coe_one, one_mul]
  exact Fin.sum_univ_eq_sum_range (fun i => Derivation.subtreeCharge γ S (τ i)) n

end Corpus

/-- The ratio of two sample means is the ratio of the sums, from `n = 1` on. -/
theorem div_natCast_div_div_natCast (a b : ℝ≥0∞) {n : ℕ} (hn : 0 < n) :
    a / n / (b / n) = a / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  exact ENNReal.mul_div_mul_right a b (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne'))

/-- **Every draw has positive mass**, almost surely for all draws at once; the draws need not be
independent. Here each draw is a derivation from `s` with the law of `Q`, which finishes from `s`.
-/
theorem ae_forall_derivMass_ne_zero (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → G.Derivation s}
    (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) :
    ∀ᵐ ω ∂P, ∀ i, G.derivMass Q.rows (Y i ω) ≠ 0 := by
  classical
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ ω ∂P, (if G.derivMass Q.rows (Y i ω) = 0 then 1 else 0 : ℝ≥0∞) = 0 := by
    refine PMF.ae_eq_zero_of_expect_eq_zero _ (hlaw i)
      (f := fun σ => if G.derivMass Q.rows σ = 0 then 1 else 0) ?_
    rw [PMF.expect_def, ENNReal.tsum_eq_zero]
    intro σ
    rw [derivPMF_apply]
    split_ifs with h
    · rw [h, zero_mul]
    · exact mul_zero _
  filter_upwards [h] with ω hω h0
  rw [if_pos h0] at hω
  exact one_ne_zero hω

section StrongLaw

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ : ℕ → Ω → G.Derivation s}
  (hlaw : ∀ i, HasLaw (τ i) (G.derivPMF Q.rows hs).toMeasure P)
  (hindep : Pairwise fun i j => τ i ⟂ᵢ[P] τ j)
include hlaw hindep

/-- **The strong law for a statistic of the draws**: for a statistic `f` that is finite at every
derivation and whose mean `Σ_σ Q(σ)·f(σ)` over the derivation masses is finite, the average of `f`
over the first `n` draws converges almost surely to that mean. Here the draws are pairwise
independent derivations from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem ae_tendsto_sum_div_tsum_derivMass (f : G.Derivation s → ℝ≥0∞) (hf : ∀ σ, f σ ≠ ⊤)
    (hfin : ∑' σ, G.derivMass Q.rows σ * f σ ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, f (τ i ω)) / n) atTop
      (𝓝 (∑' σ, G.derivMass Q.rows σ * f σ)) := by
  have h := PMF.ae_tendsto_sum_div_expect (G.derivPMF Q.rows hs) τ hlaw hindep f hf
    (by rwa [PMF.expect_def])
  simpa only [PMF.expect_def, derivPMF_apply] using h

/-- **The production counts per draw converge to the expected uses** `Gr_Q(s, R)·Q(p|R)`, where
these are finite. Here the draws are pairwise independent derivations from `s`, each with the law of
`Q`, which finishes from `s`. -/
theorem ae_tendsto_count_div {R : V} (p : G.Production R)
    (hfin : G.treeLawExpectedUses Q.rows s R p ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).count R p / n) atTop
      (𝓝 (G.treeLawExpectedUses Q.rows s R p)) := by
  have h := ae_tendsto_sum_div_tsum_derivMass Q hs hlaw hindep (fun σ => σ.useCount p)
    (fun σ => Derivation.useCount_ne_top p σ)
    (by rwa [tsum_derivMass_mul_useCount_eq Q hs p])
  rw [tsum_derivMass_mul_useCount_eq Q hs p] at h
  simpa only [Corpus.ofSeq_count] using h

/-- **The rule counts per draw converge to the tree-law visitation** `Gr_Q(s, R)`, where it is
finite. Here the draws are pairwise independent derivations from `s`, each with the law of `Q`,
which finishes from `s`. -/
theorem ae_tendsto_ruleCount_div {R : V} (hfin : G.treeLawVisitation Q.rows s R ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).ruleCount R / n) atTop
      (𝓝 (G.treeLawVisitation Q.rows s R)) := by
  have h := ae_tendsto_sum_div_tsum_derivMass Q hs hlaw hindep (fun σ => σ.visitCount R)
    (fun σ => Derivation.visitCount_ne_top R σ)
    (by rwa [tsum_derivMass_mul_visitCount_eq Q hs R])
  rw [tsum_derivMass_mul_visitCount_eq Q hs R] at h
  simpa only [Corpus.ofSeq_ruleCount] using h

/-- **The accumulated subtree charge per draw converges** to `Gr_Q(s, S)·Γ̄^γ_Q(S)`, where it is
finite. Here the draws are pairwise independent derivations from `s`, each with the law of `Q`,
which finishes from `s`. -/
theorem ae_tendsto_subtreeCharge_div (γ : ∀ R, G.Production R → ℝ≥0) {S : V}
    (hfin : G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).subtreeCharge γ S / n) atTop
      (𝓝 (G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S)) := by
  have hst : ∀ σ : G.Derivation s, Derivation.subtreeCharge γ S σ ≠ ⊤ := fun σ => by
    classical
    exact Derivation.nodeSum_ne_top (fun T σ' => by
      split_ifs
      · exact Derivation.accumulatedCharge_ne_top γ σ'
      · exact ENNReal.zero_ne_top) σ
  have h := ae_tendsto_sum_div_tsum_derivMass Q hs hlaw hindep
    (fun σ => Derivation.subtreeCharge γ S σ) hst
    (by rwa [tsum_derivMass_mul_subtreeCharge γ Q hs S])
  rw [tsum_derivMass_mul_subtreeCharge γ Q hs S] at h
  simpa only [Corpus.ofSeq_subtreeCharge] using h

/-- **The pooled subtree charge converges to the expected charge** at every rule the law visits from
`s` with finite tree-law visitation and finite expected charge. Here the draws are pairwise
independent derivations from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem ae_tendsto_pooledCharge (γ : ∀ R, G.Production R → ℝ≥0) {S : V}
    (hv0 : G.treeLawVisitation Q.rows s S ≠ 0) (hvt : G.treeLawVisitation Q.rows s S ≠ ⊤)
    (hy : G.expectedCharge γ Q.rows S ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).pooledCharge γ S) atTop
      (𝓝 (G.expectedCharge γ Q.rows S)) := by
  filter_upwards [ae_tendsto_subtreeCharge_div Q hs hlaw hindep γ (ENNReal.mul_ne_top hvt hy),
    ae_tendsto_ruleCount_div Q hs hlaw hindep hvt] with ω h1 h2
  have h := ENNReal.Tendsto.div h1 (Or.inr hv0) h2 (Or.inl hvt)
  rw [mul_comm, ENNReal.mul_div_cancel_right hv0 hvt] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_natCast_div_div_natCast _ _ hn

/-- **The pooled estimate is strongly consistent to the exact read-off at a rule with finitely many
productions**: for a law finishing from `s` with finite expected charge at `s` under a charge
positive on every production, at every rule `R` with finitely many productions that the law visits
from `s`, almost surely the pooled estimate of the corpora of the first `n` pairwise independent
draws tends to the exact read-off `Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` at every production of `R`. -/
theorem ae_tendsto_pooledEstimate {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    (hy : G.expectedCharge γ Q.rows s ≠ ⊤) (m0 : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    [Finite (G.Production R)] (hR : G.treeLawVisitation Q.rows s R ≠ 0) :
    ∀ᵐ ω ∂P, ∀ p : G.Production R, Tendsto
      (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).pooledEstimate γ m0 R p) atTop
      (𝓝 (G.chartInv γ Q R p)) := by
  classical
  have : Fintype (G.Production R) := Fintype.ofFinite _
  set y := G.expectedCharge γ Q.rows with hydef
  have hvt : G.treeLawVisitation Q.rows s R ≠ ⊤
      := treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hy R
  have hyR : y R ≠ ⊤ := expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hy hR
  have hQt : ∀ q, Q.rows R q ≠ ⊤ := fun q =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one q)
  have hA : ∀ q : G.Production R, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) n).count R q / n *
        (Corpus.ofSeq (fun i => τ i ω) n).pooledProdCharge γ R q) atTop
      (𝓝 (G.treeLawExpectedUses Q.rows s R q * G.prodCharge γ y q)) := by
    intro q
    by_cases hq : Q.rows R q = 0
    · have hzero : ∀ᵐ ω ∂P, ∀ i, (τ i ω).useCount q = 0 := by
        rw [ae_all_iff]
        intro i
        refine PMF.ae_eq_zero_of_expect_eq_zero _ (hlaw i) (f := fun σ => σ.useCount q) ?_
        rw [PMF.expect_def]
        simp only [derivPMF_apply]
        rw [tsum_derivMass_mul_useCount_eq Q hs q, treeLawExpectedUses_apply, hq, mul_zero]
      filter_upwards [hzero] with ω hω
      rw [treeLawExpectedUses_apply, hq, mul_zero, zero_mul]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [Corpus.ofSeq_count]
      simp [hω]
    · have hS : ∀ S ∈ (G.mult R q).support, G.treeLawVisitation Q.rows s S ≠ 0 := fun S hS =>
        treeLawVisitation_ne_zero_of_mem_support hR hq (Finsupp.mem_support_iff.mp hS)
      have hPC : ∀ᵐ ω ∂P, ∀ S : (G.mult R q).support, Tendsto (fun n : ℕ =>
          (Corpus.ofSeq (fun i => τ i ω) n).pooledCharge γ S) atTop (𝓝 (y S)) := by
        rw [ae_all_iff]
        intro S
        exact ae_tendsto_pooledCharge Q hs hlaw hindep γ (hS S S.2)
          (treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hy S)
          (expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hy (hS S S.2))
      filter_upwards [hPC, ae_tendsto_count_div Q hs hlaw hindep q
        (ENNReal.mul_ne_top hvt (hQt q))] with ω h1 h2
      have hprod : Tendsto (fun n : ℕ =>
          (Corpus.ofSeq (fun i => τ i ω) n).pooledProdCharge γ R q) atTop
          (𝓝 (G.prodCharge γ y q)) := by
        simp only [Corpus.pooledProdCharge, prodCharge]
        refine tendsto_const_nhds.add (tendsto_finsetSum _ fun S hS =>
          ENNReal.Tendsto.const_mul (h1 ⟨S, hS⟩) (Or.inr (ENNReal.natCast_ne_top _)))
      have hpf : G.prodCharge γ y q ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.sum_ne_top.mpr fun S hS' =>
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hy (hS S hS'))⟩
      exact ENNReal.Tendsto.mul h2 (Or.inr hpf) hprod (Or.inr (ENNReal.mul_ne_top hvt (hQt q)))
  filter_upwards [ae_all_iff.mpr hA, ae_tendsto_ruleCount_div Q hs hlaw hindep hvt] with ω hA' hrc p
  have hden := tendsto_finsetSum (Finset.univ : Finset (G.Production R)) fun q _ => hA' q
  have hsum : ∑ q : G.Production R, G.treeLawExpectedUses Q.rows s R q * G.prodCharge γ y q =
      G.treeLawVisitation Q.rows s R * y R := by
    simp_rw [treeLawExpectedUses_apply, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have hf : ∑' q, Q.rows R q * G.prodCharge γ y q = ∑ q, Q.rows R q * G.prodCharge γ y q :=
      tsum_fintype _
    rw [← hf, hydef, ← expectedCharge_eq_tsum_rows_mul_prodCharge]
  have hyR0 : y R ≠ 0 := (expectedCharge_pos hγ Q R).ne'
  rw [hsum] at hden
  have hlim := ENNReal.Tendsto.div (hA' p) (Or.inr (mul_ne_zero hR hyR0)) hden
    (Or.inl (ENNReal.mul_ne_top hvt hyR))
  rw [treeLawExpectedUses_apply, mul_assoc, ENNReal.mul_div_mul_left _ _ hR hvt] at hlim
  refine hlim.congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, (Corpus.ofSeq (fun i => τ i ω) n).ruleCount R ≠ 0 := by
    filter_upwards [hrc.eventually_ne hR] with n hn h0
    exact hn (by rw [h0, ENNReal.zero_div])
  filter_upwards [hev, eventually_gt_atTop 0] with n hn0 hn
  have hf : ∀ f : G.Production R → ℝ≥0∞, ∑' q, f q = ∑ q, f q := fun f => tsum_fintype f
  rw [Corpus.pooledEstimate, shareAtCounts, if_neg (show ¬ G.ruleMass _ R = 0 from hn0), hf]
  have hscale : ∀ q : G.Production R, (Corpus.ofSeq (fun i => τ i ω) n).count R q / n *
      (Corpus.ofSeq (fun i => τ i ω) n).pooledProdCharge γ R q =
      (Corpus.ofSeq (fun i => τ i ω) n).count R q *
        G.prodCharge γ ((Corpus.ofSeq (fun i => τ i ω) n).pooledCharge γ) q * (n : ℝ≥0∞)⁻¹ :=
    fun q => by rw [div_eq_mul_inv, mul_right_comm]; rfl
  simp_rw [hscale]
  rw [← Finset.sum_mul]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne'))

end StrongLaw

end CountableSkeleton

end PricedGrammars
