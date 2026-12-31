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
import PricedGrammars.Classical.Analysis.ENNRealLimitSeries
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.Analysis.ENNRealSeriesLimit
import PricedGrammars.Classical.NonnegKernel.ConvergenceNormSemicontinuity
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.IndependentDrawsPlugIn
import PricedGrammars.Countable.IndependentDrawsVisitAverages
import PricedGrammars.Countable.PlugInConsistency
import PricedGrammars.Countable.PooledConsistency
import PricedGrammars.Countable.PooledConsistencyInfiniteRow

/-!
# The part of the average pooled production charge from a set of referenced rules

At a rule `R` a corpus has the average of its pooled production charges over the visits to `R`,
the average pooled production charge at `R`. It is the average charge of the productions used at
`R` plus a series over the rules `S` that `R` references: the references from `R` to `S` per visit
to `R`, times the pooled subtree charge at `S`. This module defines the part of the series that
runs over a set `U` of rules, and its strong consistency: over independent draws it tends almost
surely to its value under the law. For a law that finishes from the start, jointly independent
draws, a positive charge and a visited rule `R` of finite expected charge it reduces the strong
consistency of the pooled estimate at `R` to that of the part from all references, and proves the
latter for the part from finitely many rules, and from rules whose expected visits times expected
charges have a finite sum. Nothing is asked of the expected charge from the start.

## Main definitions

* `CountableSkeleton.Corpus.pooledPart` — the part of the average pooled production charge at a
  rule that comes through the references to a set of rules.
* `CountableSkeleton.PooledPartConsistent` — its strong consistency: almost surely it tends to its
  value under the law.

## Main results

* `CountableSkeleton.ae_tendsto_pooledEstimate_of_pooledPart` — almost surely the pooled estimate
  converges at every production of `R` when the part from all references is strongly consistent.
* `CountableSkeleton.PooledPartConsistent.subset`, `CountableSkeleton.PooledPartConsistent.union` —
  the strong consistency passes to subsets of a set of rules and to the union of two.
* `CountableSkeleton.pooledPartConsistent_of_finite` — finite sets of rules.
* `CountableSkeleton.pooledPartConsistent_of_tsum_ne_top` — sets `U` of rules with
  `Σ_{S ∈ U} Gr_Q(s, S)·Γ̄^γ_Q(S) < ∞`.

## Modeling decisions

* **The data model**: random derivations `Y i` from `s`, jointly independent, each with the law
  `CountableSkeleton.derivPMF` of `Q`; the corpora are the unweighted
  `CountableSkeleton.Corpus.ofSeq` of the first `n`.
* **Notation**: `Gr_Q(S, T)` is the expected number of visits to `T` in a derivation from `S`
  (`CountableSkeleton.treeLawVisitation`), `M_Q(R, S)` the expected number of references from `R` to
  `S` (`CountableSkeleton.meanMatrix`), `Γ̄^γ_Q(S)` the expected charge
  (`CountableSkeleton.expectedCharge`). A rule `R` is visited when `Gr_Q(s, R) ≠ 0`.
* **The pooled part** through a set `U` of rules is the sum over `S ∈ U` of the references from `R`
  to `S` per visit to `R` times the average charge over all visits to `S`, wherever in the draws
  they are.

## Scope

* Joint independence of the draws is assumed, and the charge is positive on every production.
* Nothing is stated here for an infinite set `U` of rules with `Σ_{S ∈ U} Gr_Q(s, S)·Γ̄^γ_Q(S) = ∞`.

## Tags

pooled estimate, strong consistency, referenced rules, subtree charge
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The pooled part and the pooled estimate -/

/-- The part of the average pooled production charge at `R` that comes through the references to
the rules of `U`: `Σ_{S ∈ U} M(R, S)·Γ̂(S)`, `M` the count kernel, the references per visit, and
`Γ̂` the pooled subtree charges of the corpus. -/
def Corpus.pooledPart {s : V} (c : G.Corpus s) (γ : ∀ R, G.Production R → ℝ≥0) (R : V) (U : Set V) :
    ℝ≥0∞ := ∑' S : U, G.countKernel c.count R S * c.pooledCharge γ S

/-- The sum over the productions of the rule of the pooled production charges at the count
frequencies is the average charge of the productions plus the pooled part from all rules. -/
theorem Corpus.tsum_countFreq_mul_pooledProdCharge {s : V} (c : G.Corpus s)
    (γ : ∀ R, G.Production R → ℝ≥0) (R : V) :
    ∑' p, G.countFreq c.count R p * c.pooledProdCharge γ R p =
      G.chargePerNode γ (G.countFreq c.count) R + c.pooledPart γ R Set.univ := by
  change ∑' p, G.countFreq c.count R p * G.prodCharge γ (c.pooledCharge γ) p = _
  rw [← chargePerNode_add_meanMatrix_smul_apply, Pi.add_apply, Corpus.pooledPart, tsum_univ
    fun S => G.countKernel c.count R S * c.pooledCharge γ S]
  rfl

/-- The pooled estimate at a visited rule in terms of the count frequencies. -/
theorem Corpus.pooledEstimate_eq_div {s : V} (c : G.Corpus s) (γ : ∀ R, G.Production R → ℝ≥0)
    (m0 : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : c.ruleCount R ≠ 0) (p : G.Production R) :
    c.pooledEstimate γ m0 R p = G.countFreq c.count R p * c.pooledProdCharge γ R p /
      (G.chargePerNode γ (G.countFreq c.count) R + c.pooledPart γ R Set.univ) := by
  have h0 : G.ruleMass c.count R ≠ 0 := hR
  have ht : G.ruleMass c.count R ≠ ⊤ := c.ruleCount_ne_top R
  rw [← Corpus.tsum_countFreq_mul_pooledProdCharge, Corpus.pooledEstimate, shareAtCounts, if_neg h0,
    ← ENNReal.mul_div_mul_left (G.countFreq c.count R p * c.pooledProdCharge γ R p) _ h0 ht,
    ← ENNReal.tsum_mul_left]
  have h : ∀ q : G.Production R, G.ruleMass c.count R *
      (G.countFreq c.count R q * c.pooledProdCharge γ R q) =
        c.count R q * G.prodCharge γ (c.pooledCharge γ) q := fun q => by
    rw [← mul_assoc, ruleMass_mul_countFreq ht]
    rfl
  rw [h, tsum_congr h]

/-- **Strong consistency of the pooled part through a set of rules**: almost surely the part of the
average pooled production charge at `R` that comes through the references to the rules of `U` tends
to its value under the law, `Σ_{S ∈ U} M_Q(R, S)·Γ̄^γ_Q(S)`. -/
def PooledPartConsistent (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) {s : V} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → G.Derivation s) (R : V) (U : Set V) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => Y i ω) n).pooledPart γ R U) atTop
    (𝓝 (∑' S : U, G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S))

/-! ### Independent draws -/

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → G.Derivation s} (hm : ∀ i, Measurable (Y i))
  (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
include hm hlaw hind

variable {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) {R : V}
  (hv : G.treeLawVisitation Q.rows s R ≠ 0) (hfin : G.expectedCharge γ Q.rows R ≠ ⊤)
include hγ hv hfin

/-- The terms of the pooled estimate at a visited rule `R` of finite expected charge converge almost
surely to their values under the law: the count frequencies, the average charge of the productions,
for each rule the references per visit to `R` times the pooled subtree charge, and the pooled
subtree charge itself where `R` references the rule with positive probability; where it does not, no
draw has a reference from `R` to the rule. Here the charge is positive on every production, and the
draws are jointly independent derivations from `s`, each with the law of `Q`, which finishes from
`s`. -/
theorem ae_tendsto_pooled_terms :
    ∀ᵐ ω ∂P, (∀ p : G.Production R, Tendsto (fun n : ℕ =>
        G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count R p) atTop (𝓝 (Q.rows R p))) ∧
      Tendsto (fun n : ℕ => G.chargePerNode γ
        (G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count) R) atTop
        (𝓝 (G.chargePerNode γ Q.rows R)) ∧
      ∀ S, Tendsto (fun n : ℕ => G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S *
        (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S) atTop
        (𝓝 (G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S)) ∧
      (G.meanMatrix Q.rows R S ≠ 0 → Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S) atTop
        (𝓝 (G.expectedCharge γ Q.rows S))) ∧
      (G.meanMatrix Q.rows R S = 0 → ∀ n : ℕ,
        G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S = 0) := by
  classical
  have hvt := treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hfin
  have hfreq : ∀ᵐ ω ∂P, ∀ p : G.Production R, Tendsto (fun n : ℕ =>
      G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count R p) atTop (𝓝 (Q.rows R p)) := by
    refine ae_all_iff.2 fun p => ?_
    have h := ae_tendsto_tsum_countFreq_mul Q hs hm hlaw hind hv (hvt R)
      (fun q => if q = p then 1 else 0) (fun q => by split_ifs <;> simp)
    simpa only [mul_ite, mul_one, mul_zero, tsum_ite_eq] using h
  have hvis : ∀ S, G.meanMatrix Q.rows R S ≠ 0 → G.treeLawVisitation Q.rows s S ≠ 0 := fun S hS =>
    let ⟨_, hq, hm⟩ := (meanMatrix_ne_zero_iff Q.rows R S).1 hS
    treeLawVisitation_ne_zero_of_mem_support hv hq hm
  have hSfin : ∀ S, G.meanMatrix Q.rows R S ≠ 0 → G.expectedCharge γ Q.rows S ≠ ⊤ := fun S hS =>
    expectedCharge_ne_top_of_treeLawVisitation_ne_zero γ Q.rows hfin
      ((NonnegKernel.green_apply_ne_zero_iff _ _ _).2 (Relation.ReflTransGen.single hS))
  have hterm : ∀ᵐ ω ∂P, ∀ S ∈ {S | G.meanMatrix Q.rows R S ≠ 0},
      Tendsto (fun n : ℕ => G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S *
        (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S) atTop
        (𝓝 (G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S)) ∧
      Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S) atTop
        (𝓝 (G.expectedCharge γ Q.rows S)) := by
    refine (ae_ball_iff ((countable_treeLawVisitation_ne_zero Q hs).mono hvis)).2 fun S hS => ?_
    filter_upwards [ae_tendsto_tsum_countFreq_mul Q hs hm hlaw hind hv (hvt R)
      (fun q => (G.mult R q S : ℝ≥0∞)) (fun q => ENNReal.natCast_ne_top _),
      ae_tendsto_pooledCharge_of_iIndepFun Q hs hm hlaw hind hγ (hvis S hS) (hSfin S hS)]
      with ω h1 h2
    refine ⟨ENNReal.Tendsto.mul h1 (Or.inr (hSfin S hS)) h2 (Or.inr ?_), h2⟩
    refine ne_top_of_le_ne_top (treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hfin S) ?_
    rw [treeLawVisitation_apply, NonnegKernel.green_apply]
    exact (by rw [pow_one] : G.meanMatrix Q.rows R S = (G.meanMatrix Q.rows ^ 1) R S).le.trans
      (ENNReal.le_tsum (f := fun n => (G.meanMatrix Q.rows ^ n) R S) 1)
  filter_upwards [hfreq, ae_tendsto_tsum_countFreq_mul Q hs hm hlaw hind hv (hvt R)
    (fun q => (γ R q : ℝ≥0∞)) (fun q => ENNReal.coe_ne_top), hterm,
    ae_forall_derivMass_ne_zero Q hs hlaw] with ω h1 h2 h3 h4
  refine ⟨h1, h2, fun S => ?_⟩
  by_cases hS : G.meanMatrix Q.rows R S = 0
  · have h0 : ∀ n, G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S = 0 := fun n => by
      refine ENNReal.tsum_eq_zero.2 fun q => ?_
      rcases mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 hS q) with hq | hq
      · have hz : ∀ i, (Y i ω).useCount q = 0 := fun i => by
          have hz := tsum_derivMass_mul_useCount_eq Q hs q
          rw [treeLawExpectedUses_apply, hq, mul_zero, ENNReal.tsum_eq_zero] at hz
          exact (mul_eq_zero.1 (hz (Y i ω))).resolve_left (h4 i)
        rw [countFreq_apply, Corpus.ofSeq_count, Finset.sum_eq_zero fun i _ => hz i,
          ENNReal.zero_div, zero_mul]
      · rw [hq, mul_zero]
    refine ⟨?_, fun h => absurd hS h, fun _ => h0⟩
    simp only [h0, hS, zero_mul]
    exact tendsto_const_nhds
  · exact ⟨(h3 S hS).1, fun _ => (h3 S hS).2, fun h => absurd h hS⟩

omit hm hlaw hind hγ hv hfin [IsProbabilityMeasure P] in
/-- The expected charge at a rule is the charge per node plus the sum, over all rules, of the
expected references times the expected charge. -/
theorem expectedCharge_eq_add_tsum_meanMatrix_mul (γ : ∀ R, G.Production R → ℝ≥0) (R : V) :
    G.expectedCharge γ Q.rows R = G.chargePerNode γ Q.rows R +
      ∑' S : (Set.univ : Set V), G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S := by
  rw [tsum_univ fun S => G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S]
  exact congrFun (expectedCharge_eq γ Q.rows) R

omit hm hlaw hind hγ hv in
/-- The part of a finite expected charge that comes from the references to a set of rules is
finite. -/
theorem tsum_meanMatrix_mul_expectedCharge_ne_top (U : Set V) :
    ∑' S : U, G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S ≠ ⊤ := by
  refine ne_top_of_le_ne_top hfin ?_
  rw [expectedCharge_eq_add_tsum_meanMatrix_mul, tsum_univ
    fun S => G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S]
  exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    fun S => G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S).trans le_add_self

omit [IsProbabilityMeasure P] hm hlaw hind hv in
/-- The pooled estimate along a filter, at a positive charge: at a rule `R` of finite expected
charge, visited in the corpora from some point on, where the count frequencies, the average charge
of the productions, the pooled subtree charges of the referenced rules and the part of the average
pooled production charge from the references all tend to their values under the law, so do the
average pooled production charge and the pooled estimate at every production. -/
theorem tendsto_pooledEstimate_of_pooledPart (m0 : ∀ R, G.Production R → ℝ≥0∞) {β : Type*}
    {l : Filter β} {c : β → G.Corpus s}
    (hrow : ∀ p : G.Production R, Tendsto (fun n => G.countFreq (c n).count R p) l
      (𝓝 (Q.rows R p)))
    (hown : Tendsto (fun n => G.chargePerNode γ (G.countFreq (c n).count) R) l
      (𝓝 (G.chargePerNode γ Q.rows R)))
    (hsub : ∀ S, G.meanMatrix Q.rows R S ≠ 0 → Tendsto (fun n => (c n).pooledCharge γ S) l
      (𝓝 (G.expectedCharge γ Q.rows S)))
    (hpart : Tendsto (fun n => (c n).pooledPart γ R Set.univ) l (𝓝 (∑' S : (Set.univ : Set V),
      G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S)))
    (hvis : ∀ᶠ n in l, G.ruleMass (c n).count R ≠ 0) :
    Tendsto (fun n => ∑' p, G.countFreq (c n).count R p * (c n).pooledProdCharge γ R p) l
        (𝓝 (G.expectedCharge γ Q.rows R)) ∧
      ∀ p : G.Production R, Tendsto (fun n => (c n).pooledEstimate γ m0 R p) l
        (𝓝 (G.chartInv γ Q R p)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨tendsto_bot, fun _ => tendsto_bot⟩
  have hden : Tendsto (fun n => ∑' p, G.countFreq (c n).count R p *
      (c n).pooledProdCharge γ R p) l (𝓝 (G.expectedCharge γ Q.rows R)) := by
    simp_rw [Corpus.tsum_countFreq_mul_pooledProdCharge]
    rw [expectedCharge_eq_add_tsum_meanMatrix_mul]
    exact hown.add hpart
  refine ⟨hden, fun p => ?_⟩
  -- the numerator: the term of one production in the sum over the row
  have hnum : Tendsto (fun n => G.countFreq (c n).count R p * (c n).pooledProdCharge γ R p) l
      (𝓝 (Q.rows R p * G.prodCharge γ (G.expectedCharge γ Q.rows) p)) := by
    have heq : ∑' p, Q.rows R p * G.prodCharge γ (G.expectedCharge γ Q.rows) p =
        G.expectedCharge γ Q.rows R := by
      rw [← expectedCharge_eq_tsum_rows_mul_prodCharge]
    refine ENNReal.tendsto_apply_of_le_liminf_of_tendsto_tsum
      (f := fun n p => G.countFreq (c n).count R p * (c n).pooledProdCharge γ R p)
      (g := fun p => Q.rows R p * G.prodCharge γ (G.expectedCharge γ Q.rows) p)
      (by rwa [heq]) (by rwa [heq]) (fun q => ?_) p
    by_cases hq : Q.rows R q = 0
    · rw [hq, zero_mul]
      exact zero_le
    · exact ENNReal.mul_le_liminf_mul (hrow q).liminf_eq.ge (prodCharge_le_liminf q fun S hS =>
        (hsub S ((meanMatrix_ne_zero_iff Q.rows R S).2 ⟨q, hq, hS⟩)).liminf_eq.ge)
  have hdiv := ENNReal.Tendsto.div hnum (Or.inr (expectedCharge_pos hγ Q R).ne') hden
    (Or.inl hfin)
  refine hdiv.congr' ?_
  filter_upwards [hvis] with n hn
  rw [Corpus.pooledEstimate_eq_div _ _ _ hn, Corpus.tsum_countFreq_mul_pooledProdCharge]

/-- **The pooled estimate converges where its part from the references does**: at a visited rule `R`
of finite expected charge, where almost surely the pooled part `Σ_S M(R, S)·Γ̂(S)` tends to
`Σ_S M_Q(R, S)·Γ̄^γ_Q(S)`, almost surely the average of the pooled production charges over the
visits to `R` tends to `Γ̄^γ_Q(R)` and the pooled estimate tends to the exact read-off at every
production. Here the charge is positive on every production, and the draws are jointly independent
derivations from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem ae_tendsto_pooledEstimate_of_pooledPart (m0 : ∀ R, G.Production R → ℝ≥0∞)
    (h : PooledPartConsistent γ Q P Y R Set.univ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∑' p,
        G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count R p *
          (Corpus.ofSeq (fun i => Y i ω) n).pooledProdCharge γ R p) atTop
        (𝓝 (G.expectedCharge γ Q.rows R)) ∧
      ∀ p : G.Production R, Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => Y i ω) n).pooledEstimate γ m0 R p) atTop
        (𝓝 (G.chartInv γ Q R p)) := by
  filter_upwards [h, ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin,
    ae_forall_rows_le_liminf_countFreq Q hs hm hlaw hind] with ω h1 h2 h3
  exact tendsto_pooledEstimate_of_pooledPart Q hγ hfin m0 h2.1 h2.2.1 (fun S => (h2.2.2 S).2.1) h1
    (h3 R hv).2

/-- Consistency through a set of rules passes to its subsets. Here `R` is a visited rule of finite
expected charge, the charge is positive on every production, and the draws are jointly independent
derivations from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem PooledPartConsistent.subset {U U' : Set V} (h : PooledPartConsistent γ Q P Y R U)
    (hU : U' ⊆ U) : PooledPartConsistent γ Q P Y R U' := by
  filter_upwards [h, ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin] with ω h1 h2
  have hsplit : ∀ f : V → ℝ≥0∞, ∑' S : U, f S = ∑' S : U', f S + ∑' S : (U \ U' : Set V), f S :=
    fun f => by
      rw [← ENNReal.summable.tsum_union_disjoint Set.disjoint_sdiff_right ENNReal.summable,
        Set.union_sdiff_cancel hU]
  have hlow : ∀ A : Set V, ∑' S : A, G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S ≤
      liminf (fun n : ℕ => (Corpus.ofSeq (fun i => Y i ω) n).pooledPart γ R A) atTop := fun A =>
    (ENNReal.tsum_le_tsum fun S : A => (h2.2.2 S).1.liminf_eq.ge).trans
      (ENNReal.tsum_liminf_le_liminf_tsum _)
  refine ENNReal.tendsto_left_of_tendsto_add ?_ ?_ (hlow U') (hlow (U \ U'))
  · rw [← hsplit fun S => G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S]
    exact tsum_meanMatrix_mul_expectedCharge_ne_top Q hfin U
  · rw [← hsplit fun S => G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S]
    exact h1.congr fun n => hsplit fun S =>
      G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S *
        (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S

/-- Consistency through two sets of rules gives consistency through their union. Here `R` is a
visited rule of finite expected charge, the charge is positive on every production, and the draws
are jointly independent derivations from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem PooledPartConsistent.union {U U' : Set V} (h : PooledPartConsistent γ Q P Y R U)
    (h' : PooledPartConsistent γ Q P Y R U') : PooledPartConsistent γ Q P Y R (U ∪ U') := by
  have h2 := PooledPartConsistent.subset Q hs hm hlaw hind hγ hv hfin h'
    (Set.sdiff_subset (t := U))
  have hsplit : ∀ f : V → ℝ≥0∞, ∑' S : (U ∪ U' : Set V), f S =
      ∑' S : U, f S + ∑' S : (U' \ U : Set V), f S := fun f => by
    rw [← ENNReal.summable.tsum_union_disjoint Set.disjoint_sdiff_right ENNReal.summable,
      Set.union_sdiff_self]
  filter_upwards [h, h2] with ω h1 h2
  rw [hsplit fun S => G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S]
  exact (h1.add h2).congr fun n => (hsplit fun S =>
    G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S *
      (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S).symm

/-- **Finitely many referenced rules**: at a visited rule `R` of finite expected charge the pooled
part through a finite set of rules is strongly consistent. Here the charge is positive on every
production, and the draws are jointly independent derivations from `s`, each with the law of `Q`,
which finishes from `s`. -/
theorem pooledPartConsistent_of_finite {U : Set V} (hU : U.Finite) :
    PooledPartConsistent γ Q P Y R U := by
  have : Fintype U := hU.fintype
  filter_upwards [ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin] with ω h2
  simp only [Corpus.pooledPart, tsum_fintype]
  exact tendsto_finsetSum _ fun S _ => (h2.2.2 S).1

/-- **Referenced rules with a finite sum**: at a visited rule `R` of finite expected charge the
pooled part through a set `U` of rules with `Σ_{S ∈ U} Gr_Q(s, S)·Γ̄^γ_Q(S) < ∞` is strongly
consistent, with no hypothesis on the expected charge from the start. Here the charge is positive on
every production, and the draws are jointly independent derivations from `s`, each with the law of
`Q`, which finishes from `s`. -/
theorem pooledPartConsistent_of_tsum_ne_top {U : Set V}
    (hU : ∑' S : U, G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S ≠ ⊤) :
    PooledPartConsistent γ Q P Y R U := by
  have hterms := ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin
  by_cases h0 : ∀ S ∈ U, G.meanMatrix Q.rows R S = 0
  · filter_upwards [hterms] with ω h2
    have h3 : ∑' S : U, G.meanMatrix Q.rows R S * G.expectedCharge γ Q.rows S = 0 :=
      ENNReal.tsum_eq_zero.2 fun S => by rw [h0 S S.2, zero_mul]
    rw [h3]
    refine tendsto_const_nhds.congr fun n => ?_
    exact (ENNReal.tsum_eq_zero.2 fun S : U => by
      rw [(h2.2.2 S).2.2 (h0 S S.2) n, zero_mul]).symm
  push Not at h0
  obtain ⟨S₀, hS₀, hRS⟩ := h0
  have hpair : Pairwise fun i j => Y i ⟂ᵢ[P] Y j := fun i j hij => hind.indepFun hij
  have hterm : ∀ S : U, G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S ≠ ⊤ :=
    fun S => ENNReal.ne_top_of_tsum_ne_top hU S
  have hvR : G.treeLawVisitation Q.rows s R ≠ ⊤ := by
    intro htop
    refine hterm ⟨S₀, hS₀⟩ (ENNReal.mul_eq_top.2 (Or.inr ⟨?_, (expectedCharge_pos hγ Q S₀).ne'⟩))
    have hle : G.treeLawVisitation Q.rows s R * G.meanMatrix Q.rows R S₀ ≤
        G.treeLawVisitation Q.rows s S₀ := by
      simp only [treeLawVisitation_apply]
      conv_rhs => rw [NonnegKernel.green_eq_one_add_green_mul]
      exact le_add_left (ENNReal.le_tsum
        (f := fun T => (G.meanMatrix Q.rows).green s T * G.meanMatrix Q.rows T S₀) R)
    rw [htop, ENNReal.top_mul hRS] at hle
    exact top_le_iff.1 hle
  have hsub : ∀ᵐ ω ∂P, ∀ S ∈ U, G.treeLawVisitation Q.rows s S ≠ 0 → Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => Y i ω) n).subtreeCharge γ S / n) atTop
      (𝓝 (G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S)) := by
    have h := (ae_ball_iff (countable_treeLawVisitation_ne_zero Q hs)).2 fun S _ =>
      show ∀ᵐ ω ∂P, S ∈ U → Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => Y i ω) n).subtreeCharge γ S / n) atTop
        (𝓝 (G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S)) from by
      by_cases hS : S ∈ U
      · exact (ae_tendsto_subtreeCharge_div Q hs hlaw hpair γ (hterm ⟨S, hS⟩)).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => absurd h hS
    exact h.mono fun ω h S hS hv => h S hv hS
  filter_upwards [hterms, hsub, ae_tendsto_ruleCount_div Q hs hlaw hpair hvR,
    ae_tendsto_tsum_subtreeCharge_div Q hs hlaw hpair γ U hU,
    ae_forall_derivMass_ne_zero Q hs hlaw] with ω h2 h3 h4 h5 h6
  have key : ∀ (a : ℝ≥0∞) (n : ℕ), 0 < n → a / n / ((Corpus.ofSeq (fun i => Y i ω) n).ruleCount R /
      n) = a / (Corpus.ofSeq (fun i => Y i ω) n).ruleCount R := fun a n hn =>
    div_natCast_div_div_natCast _ _ hn
  have hlim : ∀ {a : ℕ → ℝ≥0∞} {b : ℝ≥0∞}, Tendsto (fun n : ℕ => a n / n) atTop (𝓝 b) →
      Tendsto (fun n : ℕ => a n / (Corpus.ofSeq (fun i => Y i ω) n).ruleCount R) atTop
        (𝓝 (b / G.treeLawVisitation Q.rows s R)) := fun {a b} h => by
    refine (ENNReal.Tendsto.div h (Or.inr hv) h4 (Or.inl hvR)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using key _ n hn
  refine ENNReal.tendsto_tsum_of_le_of_tendsto_tsum
    (g := fun n (S : U) => (Corpus.ofSeq (fun i => Y i ω) n).subtreeCharge γ S /
      (Corpus.ofSeq (fun i => Y i ω) n).ruleCount R)
    (g' := fun S : U => G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S /
      G.treeLawVisitation Q.rows s R) ?_ (fun n S => ?_) (fun S => ?_) ?_ fun S => (h2.2.2 S).1
  · simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hU (ENNReal.inv_ne_top.2 hv)
  · set c := Corpus.ofSeq (fun i => Y i ω) n with hc
    have hle : ∑' q, c.count R q * (G.mult R q S : ℝ≥0∞) ≤ c.ruleCount S := by
      rw [hc, tsum_ofSeq_count_mul, Corpus.ofSeq_ruleCount]
      exact Finset.sum_le_sum fun i _ => Derivation.statisticSumAt_mult_le R S (Y i ω)
    have hker : G.countKernel c.count R S =
        (∑' q, c.count R q * (G.mult R q S : ℝ≥0∞)) / c.ruleCount R := by
      rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun q => by rw [countFreq_apply, div_eq_mul_inv, mul_right_comm]; rfl
    rw [hker, Corpus.pooledCharge, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    refine ENNReal.div_le_div_right ?_ _
    calc _ ≤ c.ruleCount S * (c.subtreeCharge γ S / c.ruleCount S) := mul_le_mul_left hle _
      _ ≤ _ := ENNReal.mul_div_le
  · by_cases hS : G.treeLawVisitation Q.rows s S = 0
    · have h0 : ∀ n, (Corpus.ofSeq (fun i => Y i ω) n).subtreeCharge γ S = 0 := fun n => by
        classical
        rw [Corpus.ofSeq_subtreeCharge]
        exact Finset.sum_eq_zero fun i _ => Derivation.nodeSum_eq_zero_of_visitCount_eq_zero
          (fun R hR _ => if_neg hR) _
          (Derivation.visitCount_eq_zero_of_treeLawVisitation_eq_zero Q hs hS _ (h6 i))
      simp only [h0, hS, zero_mul, ENNReal.zero_div]
      exact tendsto_const_nhds
    · exact hlim (h3 S S.2 hS)
  · have h7 := hlim (a := fun n => ∑' S : U, (Corpus.ofSeq (fun i => Y i ω) n).subtreeCharge γ S)
      (h5.congr fun n => by simp only [div_eq_mul_inv, ENNReal.tsum_mul_right])
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right] at h7 ⊢
    exact h7

end Draws

end CountableSkeleton

end PricedGrammars
