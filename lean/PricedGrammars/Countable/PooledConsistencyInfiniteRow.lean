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
import PricedGrammars.Classical.Analysis.ENNRealSeriesLimit
import PricedGrammars.Classical.Probability.PMFStrongLaw
import PricedGrammars.Countable.CorpusCountSystemFinite
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PooledConsistency

/-!
# The pooled estimate at a rule with infinitely many productions

The pooled estimate at a rule divides, for each production, the count times the pooled production
charge by the sum of these products over the rule's row. For pairwise independent draws from a law
that finishes from `s`, at a positive charge with finite expected charge at `s`, each product
divided by the number of draws converges almost surely. This module proves that the sum does too,
whatever the number of productions, when the subtree charges at the rules that the rule references
have a finite expected sum, in particular when it references finitely many rules.

## Main results

* `CountableSkeleton.ae_tendsto_pooledEstimate_of_tsum_ne_top` — the strong consistency of the
  pooled estimate at a visited rule `R` where `Σ_S Gr_Q(s, S)·Γ̄^γ_Q(S)`, over the rules `S` that
  `R` references with positive probability, is finite.
* `CountableSkeleton.ae_tendsto_pooledEstimate_of_finite_refs` — the same at a visited rule that
  references finitely many rules with positive probability.
* `CountableSkeleton.ae_tendsto_tsum_count_mul_div` — the strong law for a statistic of the
  productions of one rule.
* `CountableSkeleton.ae_tendsto_tsum_subtreeCharge_div` — the strong law for the subtree charges
  below the rules of a set.
* `CountableSkeleton.Derivation.statisticSumAt_eq_nodeSum` — the sum of a statistic of the
  productions of one rule over the uses of a derivation is a node sum, that of
  `CountableSkeleton.statisticAt`.

## Modeling decisions

* The data are those of `CountableSkeleton.ae_tendsto_pooledEstimate`: pairwise independent draws of
  finished derivations from `s`, each with the law of `Q`, and the unweighted corpora of the first
  `n`.
* A rule counts as referenced by `R` when a production of `R` of positive probability references it.
* The base shares are any numbers: at a visited rule the estimates of large corpora do not read
  them.

## Scope

* The limits hold outside a null set that depends on the rule.
* Nothing is stated at a rule where the sum of the first result is infinite.

## Tags

pooled estimate, strong consistency, dominated convergence
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- A statistic of the productions of one rule, summed over the uses in a derivation. -/
def Derivation.statisticSumAt {R : V} (f : G.Production R → ℝ≥0∞) {s : V} (σ : G.Derivation s) :
    ℝ≥0∞ :=
  ∑' q : G.Production R, σ.useCount q * f q

theorem Derivation.statisticSumAt_charge_ne_top (γ : ∀ R, G.Production R → ℝ≥0) (R : V) {s : V}
    (σ : G.Derivation s) : σ.statisticSumAt (fun q : G.Production R => (γ R q : ℝ≥0∞)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (σ.accumulatedCharge_ne_top γ) ?_
  rw [← Derivation.statisticSum_charge, ← Derivation.tsum_tsum_useCount_mul]
  exact ENNReal.le_tsum (f := fun R => ∑' p, σ.useCount p * (γ R p : ℝ≥0∞)) R

theorem Derivation.statisticSumAt_mult_le (R S : V) {s : V} (σ : G.Derivation s) :
    σ.statisticSumAt (fun q : G.Production R => (G.mult R q S : ℝ≥0∞)) ≤ σ.visitCount S := by
  classical
  rw [Derivation.visitCount_eq_add_countInflow S]
  refine le_add_left ?_
  exact ENNReal.le_tsum (f := fun T => G.meanMatrix σ.counts T S) R

open Classical in
/-- A statistic `f` of the productions of the rule `R` as a statistic of a derivation: `f` of the
root production where the root is at `R`, `0` elsewhere. -/
def statisticAt {R : V} (f : G.Production R → ℝ≥0∞) (T : V) (σ : G.Derivation T) : ℝ≥0∞ :=
  ∑' q : G.Production R, (if (⟨T, σ.root⟩ : Σ T, G.Production T) = ⟨R, q⟩ then 1 else 0) * f q

theorem statisticAt_self {R : V} (f : G.Production R → ℝ≥0∞) (σ : G.Derivation R) :
    statisticAt f R σ = f σ.root := by
  classical
  rw [statisticAt, tsum_eq_single σ.root fun q hq => by
    rw [if_neg fun h => hq (eq_of_heq (Sigma.mk.inj_iff.1 h).2).symm, zero_mul], if_pos rfl,
    one_mul]

theorem statisticAt_of_ne {R T : V} (h : T ≠ R) (f : G.Production R → ℝ≥0∞)
    (σ : G.Derivation T) : statisticAt f T σ = 0 :=
  ENNReal.tsum_eq_zero.2 fun q => by
    rw [if_neg fun he => h (Sigma.mk.inj_iff.1 he).1, zero_mul]

/-- The sum of a statistic of the productions of one rule over the uses of a derivation is the node
sum of `CountableSkeleton.statisticAt`. -/
theorem Derivation.statisticSumAt_eq_nodeSum {R : V} (f : G.Production R → ℝ≥0∞) {s : V}
    (σ : G.Derivation s) : σ.statisticSumAt f = σ.nodeSum (statisticAt f) := by
  classical
  simp only [Derivation.statisticSumAt, Derivation.useCount_eq_nodeSum, ←
      Derivation.nodeSum_mul_const]
  exact (Derivation.nodeSum_tsum _ σ).symm

/-- The visits to a rule are the sum over the uses of its productions of the statistic `1`. -/
theorem Derivation.visitCount_eq_statisticSumAt_one (T : V) {R : V} (σ : G.Derivation R) :
    σ.visitCount T = σ.statisticSumAt fun _ : G.Production T => 1 := by
  rw [Derivation.statisticSumAt, ← Derivation.tsum_useCount]
  exact tsum_congr fun q => (mul_one _).symm

/-- For weights `N` on the productions of `R` that vanish at every production referencing a rule
outside `W`, the weighted sum of the production charges at `x` is the weighted sum of the charges of
the productions plus the sum over the rules `S` of `W` of `x(S)` times the weighted number of
references to `S`. -/
private theorem tsum_mul_prodCharge_eq_add_tsum_subtype (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    {W : Set V} (N : G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞)
    (hN : ∀ q S, G.mult R q S ≠ 0 → S ∉ W → N q = 0) :
    ∑' q, N q * G.prodCharge γ x q =
      ∑' q, N q * (γ R q : ℝ≥0∞) + ∑' S : W, x S * ∑' q, N q * (G.mult R q S : ℝ≥0∞) := by
  simp only [prodCharge_eq_tsum, mul_add, ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm (α := G.Production R)]
  refine congrArg (_ + ·) ?_
  rw [← tsum_subtype_eq_of_support_subset (s := W) fun S hS => ?_]
  · exact tsum_congr fun S => tsum_congr fun q => by ring
  · by_contra hSW
    refine hS (ENNReal.tsum_eq_zero.2 fun q => ?_)
    by_cases hm : G.mult R q S = 0
    · rw [hm, Nat.cast_zero, zero_mul, mul_zero]
    · rw [hN q S hm hSW, zero_mul]

section StrongLaw

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ : ℕ → Ω → G.Derivation s}
  (hlaw : ∀ i, HasLaw (τ i) (G.derivPMF Q.rows hs).toMeasure P)
  (hindep : Pairwise fun i j => τ i ⟂ᵢ[P] τ j)
include hlaw hindep

include hs in
omit hlaw hindep in
theorem tsum_derivMass_mul_statisticSumAt {R : V} (f : G.Production R → ℝ≥0∞) :
    ∑' σ : G.Derivation s, G.derivMass Q.rows σ * σ.statisticSumAt f =
      G.treeLawVisitation Q.rows s R * ∑' q, Q.rows R q * f q := by
  simp only [Derivation.statisticSumAt, ← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_right, tsum_derivMass_mul_useCount_eq Q hs,
    treeLawExpectedUses_apply]

omit hlaw hindep in
theorem tsum_ofSeq_count_mul {R : V} (f : G.Production R → ℝ≥0∞) (σ : ℕ → G.Derivation s)
    (n : ℕ) : ∑' q, (Corpus.ofSeq σ n).count R q * f q = ∑ i ∈ range n, (σ i).statisticSumAt f := by
  simp only [Derivation.statisticSumAt, Corpus.ofSeq_count, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

/-- **The strong law for a statistic of the productions of one rule**, however many they are: for a
statistic `f` whose sum over the uses in each derivation from `s` is finite, with
`Gr_Q(s, R)·Σ_q Q(q|R)·f(q) < ∞`, the sum `Σ_q cnt(q)·f(q)` over the first `n` draws, divided by
`n`, converges almost surely to that product. Here the draws are pairwise independent derivations
from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem ae_tendsto_tsum_count_mul_div {R : V} (f : G.Production R → ℝ≥0∞)
    (hf : ∀ σ : G.Derivation s, σ.statisticSumAt f ≠ ⊤)
    (hfin : G.treeLawVisitation Q.rows s R * ∑' q, Q.rows R q * f q ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (∑' q, (Corpus.ofSeq (fun i => τ i ω) n).count R q * f q) / n) atTop
      (𝓝 (G.treeLawVisitation Q.rows s R * ∑' q, Q.rows R q * f q)) := by
  have he := tsum_derivMass_mul_statisticSumAt Q hs f
  have h := ae_tendsto_sum_div_tsum_derivMass Q hs hlaw hindep (Derivation.statisticSumAt f) hf
    (by rwa [he])
  rw [he] at h
  filter_upwards [h] with ω hω
  exact hω.congr fun n => by rw [tsum_ofSeq_count_mul]

/-- **The strong law for the subtree charges at the rules of a set**: per draw, their sum over the
set converges almost surely to the sum of expected visits times expected charge, where that sum is
finite. Here the draws are pairwise independent derivations from `s`, each with the law of `Q`,
which finishes from `s`. -/
theorem ae_tendsto_tsum_subtreeCharge_div (γ : ∀ R, G.Production R → ℝ≥0) (W : Set V)
    (hW : ∑' S : W, G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      ∑' S : W, (Corpus.ofSeq (fun i => τ i ω) n).subtreeCharge γ S / n) atTop
      (𝓝 (∑' S : W, G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S)) := by
  classical
  have he : ∑' σ : G.Derivation s, G.derivMass Q.rows σ *
      ∑' S : W, Derivation.subtreeCharge γ (S : V) σ =
      ∑' S : W, G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S := by
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun S => tsum_derivMass_mul_subtreeCharge γ Q hs S
  have hne : ∀ σ : G.Derivation s, ∑' S : W, Derivation.subtreeCharge γ (S : V) σ ≠ ⊤ := by
    intro σ
    simp only [Derivation.subtreeCharge]
    rw [← Derivation.nodeSum_tsum]
    refine Derivation.nodeSum_ne_top (fun T σ' => ?_) σ
    refine ne_top_of_le_ne_top (Derivation.accumulatedCharge_ne_top γ σ') ?_
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun S : V => if T = S then σ'.accumulatedCharge γ else 0).trans_eq ?_
    rw [tsum_eq_single T fun S hS => if_neg hS.symm, if_pos rfl]
  have h := ae_tendsto_sum_div_tsum_derivMass Q hs hlaw hindep _ hne (by rwa [he])
  rw [he] at h
  filter_upwards [h] with ω hω
  refine hω.congr fun n => ?_
  simp only [Corpus.ofSeq_subtreeCharge, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

include hs in
omit hindep in
/-- For draws of finished derivations from `s`, each with the law of `Q`, which finishes from `s`:
almost surely no draw uses a production of `R` of probability zero, for all the draws and all such
productions at once. -/
private theorem ae_forall_useCount_eq_zero_of_rows_eq_zero (R : V) :
    ∀ᵐ ω ∂P, ∀ i, ∀ q : G.Production R, Q.rows R q = 0 → (τ i ω).useCount q = 0 := by
  have hmass : ∀ᵐ ω ∂P, ∀ i, (if G.derivMass Q.rows (τ i ω) = 0 then 1 else 0 : ℝ≥0∞) = 0 := by
    rw [ae_all_iff]
    intro i
    refine PMF.ae_eq_zero_of_expect_eq_zero _ (hlaw i)
      (f := fun σ => if G.derivMass Q.rows σ = 0 then 1 else 0) ?_
    rw [PMF.expect_def, ENNReal.tsum_eq_zero]
    intro σ
    rw [derivPMF_apply]
    split_ifs with h
    · rw [h, zero_mul]
    · exact mul_zero _
  filter_upwards [hmass] with ω hω i q hq
  have hz := tsum_derivMass_mul_useCount_eq Q hs q
  rw [treeLawExpectedUses_apply, hq, mul_zero, ENNReal.tsum_eq_zero] at hz
  exact (mul_eq_zero.1 (hz (τ i ω))).resolve_left fun h =>
    one_ne_zero ((if_pos h).symm.trans (hω i))

include hs in
/-- **The count times the pooled production charge, per draw.** For pairwise independent draws from
a law that finishes from `s`, at a positive charge with finite expected charge at `s`, at a
production `q` of a visited rule `R`: almost surely the uses of `q` per draw times the pooled
charge of `q` tend to the expected uses of `q` times the production charge of `q` at the expected
charge. -/
private theorem ae_tendsto_count_div_mul_pooledProdCharge {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (hy : G.expectedCharge γ Q.rows s ≠ ⊤)
    {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0) (q : G.Production R) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) n).count R q / n *
        (Corpus.ofSeq (fun i => τ i ω) n).pooledProdCharge γ R q) atTop
      (𝓝 (G.treeLawExpectedUses Q.rows s R q *
        G.prodCharge γ (G.expectedCharge γ Q.rows) q)) := by
  classical
  set y := G.expectedCharge γ Q.rows with hydef
  have hvt : G.treeLawVisitation Q.rows s R ≠ ⊤ :=
    treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hy R
  have hQt : Q.rows R q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one q)
  by_cases hq : Q.rows R q = 0
  · filter_upwards [ae_forall_useCount_eq_zero_of_rows_eq_zero Q hs hlaw R] with ω hω
    rw [treeLawExpectedUses_apply, hq, mul_zero, zero_mul]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [Corpus.ofSeq_count]
    simp [fun i => hω i q hq]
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
      (ENNReal.mul_ne_top hvt hQt)] with ω h1 h2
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
    exact ENNReal.Tendsto.mul h2 (Or.inr hpf) hprod (Or.inr (ENNReal.mul_ne_top hvt hQt))

/-- **The pooled estimate at a rule with any number of productions**: for a law finishing from `s`
with finite expected charge at `s` under a charge positive on every production, at a visited rule
`R` where the sum over the rules `S` that `R` references with positive probability of the expected
visits times the expected charge, `Σ_S Gr_Q(s, S)·Γ̄^γ_Q(S)`, is finite, almost surely the pooled
estimate of the first `n` pairwise independent draws tends to `Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` at every
production `p` of `R`. -/
theorem ae_tendsto_pooledEstimate_of_tsum_ne_top {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (hy : G.expectedCharge γ Q.rows s ≠ ⊤)
    (m0 : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0)
    (hrefs : ∑' S : {S | ∃ q : G.Production R, Q.rows R q ≠ 0 ∧ G.mult R q S ≠ 0},
      G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ p : G.Production R, Tendsto
      (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).pooledEstimate γ m0 R p) atTop
      (𝓝 (G.chartInv γ Q R p)) := by
  classical
  set y := G.expectedCharge γ Q.rows with hydef
  have hvt : G.treeLawVisitation Q.rows s R ≠ ⊤ :=
    treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hy R
  have hyR : y R ≠ ⊤ := expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hy hR
  have hyR0 : y R ≠ 0 := (expectedCharge_pos hγ Q R).ne'
  have hA : ∀ q : G.Production R, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) n).count R q / n *
        (Corpus.ofSeq (fun i => τ i ω) n).pooledProdCharge γ R q) atTop
      (𝓝 (G.treeLawExpectedUses Q.rows s R q * G.prodCharge γ y q)) := fun q =>
    ae_tendsto_count_div_mul_pooledProdCharge Q hs hlaw hindep hγ hy hR q
  set W : Set V := {S | ∃ q : G.Production R, Q.rows R q ≠ 0 ∧ G.mult R q S ≠ 0} with hW
  have hWv : ∀ S ∈ W, G.treeLawVisitation Q.rows s S ≠ 0 := fun S ⟨q, hq, hm⟩ =>
    treeLawVisitation_ne_zero_of_mem_support hR hq hm
  have hWc : W.Countable := (countable_treeLawVisitation_ne_zero Q hs).mono hWv
  have hsplit : ∀ (N : G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞),
      (∀ q, Q.rows R q = 0 → N q = 0) → ∑' q, N q * G.prodCharge γ x q =
        ∑' q, N q * (γ R q : ℝ≥0∞) + ∑' S : W, x S * ∑' q, N q * (G.mult R q S : ℝ≥0∞) :=
    fun N x hN => tsum_mul_prodCharge_eq_add_tsum_subtype γ N x fun q S hm hS =>
      hN q (by_contra fun hq => hS ⟨q, hq, hm⟩)
  have hsum : ∑' q, Q.rows R q * G.prodCharge γ y q = y R := by
    rw [hydef, ← expectedCharge_eq_tsum_rows_mul_prodCharge]
  have hsum' := (hsplit (Q.rows R) y fun _ => id).symm.trans hsum
  have hγt : G.treeLawVisitation Q.rows s R * ∑' q, Q.rows R q * (γ R q : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top hvt (ne_top_of_le_ne_top hyR (le_of_le_of_eq le_self_add hsum'))
  have hNt : ∀ S, G.treeLawVisitation Q.rows s R * ∑' q, Q.rows R q * (G.mult R q S : ℝ≥0∞) ≠
      ⊤ := fun S => by
    refine ne_top_of_le_ne_top (treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hy S) ?_
    rw [← tsum_derivMass_mul_statisticSumAt Q hs, ← tsum_derivMass_mul_visitCount_eq Q hs S]
    exact ENNReal.tsum_le_tsum fun σ => mul_le_mul_right (σ.statisticSumAt_mult_le R S) _
  have hB : ∀ᵐ ω ∂P, ∀ S ∈ W, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) n).pooledCharge γ S *
        ((∑' q, (Corpus.ofSeq (fun i => τ i ω) n).count R q * (G.mult R q S : ℝ≥0∞)) / n)) atTop
      (𝓝 (y S * (G.treeLawVisitation Q.rows s R *
        ∑' q, Q.rows R q * (G.mult R q S : ℝ≥0∞)))) ∧
      Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).subtreeCharge γ S / n) atTop
        (𝓝 (G.treeLawVisitation Q.rows s S * y S)) := by
    refine (ae_ball_iff hWc).2 fun S hS => ?_
    have hvS := hWv S hS
    have hvSt := treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hy S
    have hyS := expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hy hvS
    filter_upwards [ae_tendsto_tsum_count_mul_div Q hs hlaw hindep
      (fun q : G.Production R => (G.mult R q S : ℝ≥0∞))
      (fun σ => ne_top_of_le_ne_top (Derivation.visitCount_ne_top S σ) (σ.statisticSumAt_mult_le R
          S))
      (hNt S), ae_tendsto_pooledCharge Q hs hlaw hindep γ hvS hvSt hyS,
      ae_tendsto_subtreeCharge_div Q hs hlaw hindep γ (ENNReal.mul_ne_top hvSt hyS)] with ω h1 h2 h3
    refine ⟨?_, h3⟩
    by_cases hS0 : G.treeLawVisitation Q.rows s R *
        ∑' q, Q.rows R q * (G.mult R q S : ℝ≥0∞) = 0
    · obtain ⟨q, hq, hm⟩ := hS
      exact absurd hS0 (mul_ne_zero hR fun h =>
        mul_ne_zero hq (Nat.cast_ne_zero.2 hm) (ENNReal.tsum_eq_zero.1 h q))
    · exact ENNReal.Tendsto.mul h2 (Or.inr (hNt S)) h1 (Or.inr hyS)
  have hG := ae_tendsto_tsum_count_mul_div Q hs hlaw hindep
    (fun q : G.Production R => (γ R q : ℝ≥0∞)) (fun σ => σ.statisticSumAt_charge_ne_top γ R) hγt
  have hpos := ae_forall_useCount_eq_zero_of_rows_eq_zero Q hs hlaw R
  filter_upwards [ae_all_iff.mpr hA, ae_tendsto_ruleCount_div Q hs hlaw hindep hvt, hG, hB, hpos,
    ae_tendsto_tsum_subtreeCharge_div Q hs hlaw hindep γ W hrefs] with ω hA' hrc hG' hB' hω0 hdom p
  have hcnt0 : ∀ n q, Q.rows R q = 0 → (Corpus.ofSeq (fun i => τ i ω) n).count R q = 0 := by
    intro n q hq
    rw [Corpus.ofSeq_count]
    exact Finset.sum_eq_zero fun i _ => hω0 i q hq
  have hden := hG'.add (ENNReal.tendsto_tsum_of_le_of_tendsto_tsum hrefs
    (fun n (S : W) => ?_) (fun S => (hB' S S.2).2) hdom fun S => (hB' S S.2).1)
  swap
  · set c := Corpus.ofSeq (fun i => τ i ω) n with hc
    have hle : ∑' q, c.count R q * (G.mult R q S : ℝ≥0∞) ≤ c.ruleCount S := by
      rw [hc, tsum_ofSeq_count_mul, Corpus.ofSeq_ruleCount]
      exact Finset.sum_le_sum fun i _ => Derivation.statisticSumAt_mult_le R S (τ i ω)
    rw [Corpus.pooledCharge, ← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    calc _ ≤ c.subtreeCharge γ S / c.ruleCount S * c.ruleCount S := mul_le_mul_right hle _
      _ ≤ _ := by rw [mul_comm]; exact ENNReal.mul_div_le
  have hlimeq : G.treeLawVisitation Q.rows s R * ∑' q, Q.rows R q * (γ R q : ℝ≥0∞) +
      ∑' S : W, y S * (G.treeLawVisitation Q.rows s R *
        ∑' q, Q.rows R q * (G.mult R q S : ℝ≥0∞)) = G.treeLawVisitation Q.rows s R * y R := by
    rw [← hsum', mul_add, ← ENNReal.tsum_mul_left (a := G.treeLawVisitation Q.rows s R)
      (f := fun S : W => y S * ∑' q, Q.rows R q * (G.mult R q S : ℝ≥0∞))]
    exact congrArg (_ + ·) (tsum_congr fun S => mul_left_comm _ _ _)
  rw [hlimeq] at hden
  have hlim := ENNReal.Tendsto.div (hA' p) (Or.inr (mul_ne_zero hR hyR0)) hden
    (Or.inl (ENNReal.mul_ne_top hvt hyR))
  rw [treeLawExpectedUses_apply, mul_assoc, ENNReal.mul_div_mul_left _ _ hR hvt] at hlim
  refine hlim.congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, (Corpus.ofSeq (fun i => τ i ω) n).ruleCount R ≠ 0 := by
    filter_upwards [hrc.eventually_ne hR] with n hn h0
    exact hn (by rw [h0, ENNReal.zero_div])
  filter_upwards [hev, eventually_gt_atTop 0] with n hn0 hn
  set c := Corpus.ofSeq (fun i => τ i ω) n with hc
  rw [Corpus.pooledEstimate, shareAtCounts, if_neg (show ¬ G.ruleMass _ R = 0 from hn0),
    hsplit (c.count R) (c.pooledCharge γ) (hcnt0 n)]
  have e1 : (∑' q, c.count R q * (γ R q : ℝ≥0∞)) / n + ∑' S : W, c.pooledCharge γ S *
      ((∑' q, c.count R q * (G.mult R q S : ℝ≥0∞)) / n) =
      (∑' q, c.count R q * (γ R q : ℝ≥0∞) + ∑' S : W, c.pooledCharge γ S *
        ∑' q, c.count R q * (G.mult R q S : ℝ≥0∞)) * (n : ℝ≥0∞)⁻¹ := by
    simp only [div_eq_mul_inv, add_mul, ← ENNReal.tsum_mul_right, mul_assoc]
  have e2 : c.count R p / n * c.pooledProdCharge γ R p =
      c.count R p * G.prodCharge γ (c.pooledCharge γ) p * (n : ℝ≥0∞)⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm]; rfl
  rw [e1, e2]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne'))

/-- **The pooled estimate is strongly consistent at a visited rule that references finitely many
rules** with positive probability, whatever the number of its productions: for a law finishing from
`s` with finite expected charge at `s` under a charge positive on every production, almost surely
the pooled estimate of the first `n` pairwise independent draws tends to the exact read-off at every
production of the rule. -/
theorem ae_tendsto_pooledEstimate_of_finite_refs {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (hy : G.expectedCharge γ Q.rows s ≠ ⊤)
    (m0 : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0)
    (hfin : {S | ∃ q : G.Production R, Q.rows R q ≠ 0 ∧ G.mult R q S ≠ 0}.Finite) :
    ∀ᵐ ω ∂P, ∀ p : G.Production R, Tendsto
      (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).pooledEstimate γ m0 R p) atTop
      (𝓝 (G.chartInv γ Q R p)) := by
  have : Fintype {S | ∃ q : G.Production R, Q.rows R q ≠ 0 ∧ G.mult R q S ≠ 0} := hfin.fintype
  refine ae_tendsto_pooledEstimate_of_tsum_ne_top Q hs hlaw hindep hγ hy m0 hR ?_
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun S _ => ?_
  obtain ⟨q, hq, hm⟩ := S.2
  exact ENNReal.mul_ne_top (treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hy S)
    (expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hy
      (treeLawVisitation_ne_zero_of_mem_support hR hq hm))

end StrongLaw

end CountableSkeleton

end PricedGrammars
