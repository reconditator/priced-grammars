/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.HasLaw
public import PricedGrammars.Countable.DerivationMeasurable
public import PricedGrammars.Countable.ForestCounts
import PricedGrammars.Classical.Probability.ReverseSupermartingaleLimit
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.ForestCountSolution
import PricedGrammars.Countable.PooledConsistency

/-!
# The count system of independent draws, averaged

The production counts of `n` independent derivations from a start `s`, from which the law finishes,
have for their probabilities the coefficients of the count series of a forest of derivations with
`n` trees from `s`. This module carries the means over forests with given counts to the draws. At a
rule that is visited from `s` the least solution of the count system of the first `n` draws has a
mean of at most the expected charge; and at every rule, over the event that `n + 1` draws have given
counts, the least solution of the first `n` is on average at most that of these counts.

## Main definitions

* `CountableSkeleton.drawCounts` — the integer counts of the first `n` draws.

## Main results

* `CountableSkeleton.measure_drawCounts_eq` — the law of the counts of `n` draws.
* `CountableSkeleton.setLIntegral_countSystemSolution_drawCounts_le` — the least solution at one
  draw fewer is on average at most the least solution.
* `CountableSkeleton.lintegral_countSystemSolution_drawCounts_le` — at a visited rule the mean of
  the least solution is at most the expected charge.
* `CountableSkeleton.ae_tendsto_countSystemSolution_drawCounts` — at a visited rule of finite
  expected charge the least solutions tend to it almost surely, where it is almost surely at most
  their lower limit.

## Modeling decisions

* The draws are jointly independent, each with the law `CountableSkeleton.derivPMF` of a law that
  finishes from the start. The mean and the limit of the solution are taken at a rule visited from
  the start.
* The charge is any nonnegative charge.

## Scope

* The lower bound of the lower limit is a hypothesis here.
* The expected charge from the start may be infinite.

## Tags

independent draws, count system, solved charge, reverse supermartingale, consistency
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset MvPowerSeries
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

open ENNReal (weightedSeries coeff_weightedSeries seriesTotal seriesTotal_mul
  seriesTotal_weighted_statisticSeries seriesTotal_statisticSeries)

variable {V : Type*} {G : CountableSkeleton V}

section Law

variable (Q : G.ProperLaw)

/-- The total of the count series of a rule is the probability that a derivation from it
finishes. -/
theorem seriesTotal_countSeries (R : V) :
    seriesTotal (countSeries Q.rows R) = G.extinctionVector Q.rows R := by
  rw [countSeries, seriesTotal_statisticSeries, tsum_derivMass]

/-- The count series of a rule, each coefficient times the charge of its count vector, has the
expected charge for its total, at a rule from which the law finishes. -/
theorem seriesTotal_weighted_charge_countSeries (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (hR : G.extinctionVector Q.rows R = 1) :
    seriesTotal (weightedSeries (IntegerCounts.charge γ) (countSeries Q.rows R)) =
      G.expectedCharge γ Q.rows R := by
  rw [countSeries, seriesTotal_weighted_statisticSeries,
    ← tsum_derivMass_mul_accumulatedCharge_eq γ Q hR]
  exact tsum_congr fun τ => by rw [Derivation.charge_useVector, mul_comm]

/-- **The mean of the least solution is at most the expected charge**: summed over the forests with
roots `ρ` against their masses, whose total is at most one, the least solution at a rule `R` of the
count system of the forest is at most the expected charge at `R`, for a law that finishes from
`R`. -/
theorem seriesTotal_weighted_countSystemSolution_le (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (hR : G.extinctionVector Q.rows R = 1) (ρ : V →₀ ℕ)
    (hρ : seriesTotal (forestSeries Q.rows ρ) ≤ 1) :
    seriesTotal (weightedSeries (fun M => G.countSystemSolution γ (IntegerCounts.toCounts M) R)
      (forestSeries Q.rows ρ)) ≤ G.expectedCharge γ Q.rows R := by
  have hQ := Q.rows_ne_top
  calc seriesTotal (weightedSeries (fun M => G.countSystemSolution γ (IntegerCounts.toCounts M) R)
        (forestSeries Q.rows ρ))
      = seriesTotal (countSeries Q.rows R * weightedSeries
          (fun M => G.countSystemSolution γ (IntegerCounts.toCounts M) R)
            (forestSeries Q.rows ρ)) := by
        rw [seriesTotal_mul, seriesTotal_countSeries, hR, one_mul]
    _ ≤ seriesTotal (weightedSeries (IntegerCounts.charge γ) (countSeries Q.rows R) *
          forestSeries Q.rows ρ) := by
        refine ENNReal.tsum_le_tsum fun N => ?_
        rw [coeff_weighted_charge_countSeries_mul γ hQ]
        have h := coeff_forestSeries_mul_weighted_le Q.rows γ N (Finsupp.single R 1) ρ R
        rwa [forestSeries_single, pow_one] at h
    _ = G.expectedCharge γ Q.rows R * seriesTotal (forestSeries Q.rows ρ) := by
        rw [seriesTotal_mul, seriesTotal_weighted_charge_countSeries Q γ hR]
    _ ≤ G.expectedCharge γ Q.rows R := mul_le_of_le_one_right' hρ

end Law

/-! ### Independent draws -/

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → G.Derivation s}

/-- **The integer counts of the first `n` draws.** -/
def drawCounts (σ : ℕ → G.Derivation s) (n : ℕ) : G.IntegerCounts :=
  ∑ i ∈ range n, (σ i).useVector

/-- The integer counts of the first `n` draws are the counts of their corpus. -/
theorem toCounts_drawCounts (σ : ℕ → G.Derivation s) (n : ℕ) :
    (drawCounts σ n).toCounts = (Corpus.ofSeq σ n).count := by
  funext R p
  rw [Corpus.ofSeq_count, IntegerCounts.toCounts, drawCounts, Finsupp.finsetSum_apply,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Derivation.counts_apply, ← Derivation.toCounts_useVector]
  rfl

variable (hm : ∀ i, Measurable (Y i))

include hm in
theorem measurableSet_drawCounts_eq (n : ℕ) (N : G.IntegerCounts) :
    MeasurableSet {ω | drawCounts (fun i => Y i ω) n = N} := by
  have h : {ω | drawCounts (fun i => Y i ω) n = N} = (fun ω (i : Fin n) => Y i ω) ⁻¹'
      {u | ∑ i, (u i).useVector = N} := by
    ext ω
    simp only [drawCounts, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Finset.sum_range fun i => (Y i ω).useVector]
  rw [h]
  exact (measurable_pi_iff.2 fun i : Fin n => hm i) (Set.to_countable _).measurableSet

variable (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
include hlaw

/-- The probability that a draw has given counts is a coefficient of the count series. Here the
draws are of a law that finishes from the start. -/
theorem measure_useVector_eq (i : ℕ) (N : G.IntegerCounts) :
    P {ω | (Y i ω).useVector = N} = coeff N (countSeries Q.rows s) := by
  rw [(hlaw i).measure_eq (p := fun τ => τ.useVector = N) (Derivation.measurableSet _),
    PMF.toMeasure_apply _ (Derivation.measurableSet _)]
  rfl

include hm hind

/-- For independent draws from the start, the counts of the first `n` and the counts of the next one
are independent, those of the next one with the coefficients of the count series for their
probabilities. Here the draws are of a law that finishes from the start. -/
theorem measure_drawCounts_inter (n : ℕ) (N M : G.IntegerCounts) :
    P ({ω | drawCounts (fun i => Y i ω) n = N} ∩ {ω | (Y n ω).useVector = M}) =
      P {ω | drawCounts (fun i => Y i ω) n = N} * coeff M (countSeries Q.rows s) := by
  have hI := indepFun_fin_tail hm hind n
  have h0 : Measurable fun w : ℕ → G.Derivation s => w 0 := measurable_pi_apply 0
  have hM : MeasurableSet {w : ℕ → G.Derivation s | (w 0).useVector = M} :=
    h0 (Derivation.measurableSet {τ | τ.useVector = M})
  have h := hI.measure_inter_preimage_eq_mul {u | ∑ i, (u i).useVector = N}
    {w : ℕ → G.Derivation s | (w 0).useVector = M} (Set.to_countable _).measurableSet hM
  have h1 : {ω | drawCounts (fun i => Y i ω) n = N} = (fun ω (i : Fin n) => Y i ω) ⁻¹'
      {u | ∑ i, (u i).useVector = N} := by
    ext ω
    simp only [drawCounts, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Finset.sum_range fun i => (Y i ω).useVector]
  rw [← measure_useVector_eq Q hs hlaw n M, h1]
  exact h

/-- For independent draws from the start, let the counts of the first `n` have the coefficients of
the count series of a forest with `n` trees from the start for their probabilities. A function of
these counts, integrated over the event that the first `n + 1` draws have the counts `N`, is the
coefficient at `N` of the count series of one tree times that of the forest with its coefficients
multiplied by the function. Here the draws are of a law that finishes from the start. -/
theorem setLIntegral_drawCounts_succ (X : G.IntegerCounts → ℝ≥0∞) (n : ℕ) (N : G.IntegerCounts)
    (hn : ∀ M, P {ω | drawCounts (fun i => Y i ω) n = M} =
      coeff M (forestSeries Q.rows (Finsupp.single s n))) :
    ∫⁻ ω in {ω | drawCounts (fun i => Y i ω) (n + 1) = N}, X (drawCounts (fun i => Y i ω) n) ∂P =
      coeff N (countSeries Q.rows s *
        weightedSeries X (forestSeries Q.rows (Finsupp.single s n))) := by
  classical
  set A : G.IntegerCounts × G.IntegerCounts → Set Ω := fun x =>
    {ω | drawCounts (fun i => Y i ω) n = x.2} ∩ {ω | (Y n ω).useVector = x.1} with hA
  have hAm : ∀ x, MeasurableSet (A x) := fun x =>
    (measurableSet_drawCounts_eq hm n x.2).inter
      (hm n (Derivation.measurableSet {τ | τ.useVector = x.1}))
  have hU : {ω | drawCounts (fun i => Y i ω) (n + 1) = N} = ⋃ x ∈ antidiagonal N, A x := by
    ext ω
    simp only [Set.mem_iUnion, hA, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_antidiagonal,
      exists_prop, drawCounts, sum_range_succ]
    constructor
    · intro h
      exact ⟨((Y n ω).useVector, ∑ i ∈ range n, (Y i ω).useVector),
        by rw [← h, add_comm], rfl, rfl⟩
    · rintro ⟨x, hx, h1, h2⟩
      rw [h1, h2, add_comm, hx]
  have hdisj : Set.PairwiseDisjoint (↑(antidiagonal N)) A := fun x _ y _ hxy =>
    Set.disjoint_left.2 fun ω h1 h2 =>
      hxy (Prod.ext (h1.2.symm.trans h2.2) (h1.1.symm.trans h2.1))
  rw [hU, lintegral_biUnion_finset hdisj fun x _ => hAm x, coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [setLIntegral_congr_fun (g := fun _ => X x.2) (hAm x) fun ω hω => congrArg X hω.1,
    setLIntegral_const, measure_drawCounts_inter Q hs hm hlaw hind n, hn, coeff_weightedSeries]
  ring

/-- **The law of the counts of `n` independent draws**: the probability of a count vector is its
coefficient in the count series of a forest with `n` trees from the start. Here the draws are of a
law that finishes from the start. -/
theorem measure_drawCounts_eq [IsProbabilityMeasure P] (n : ℕ) (N : G.IntegerCounts) :
    P {ω | drawCounts (fun i => Y i ω) n = N} =
      coeff N (forestSeries Q.rows (Finsupp.single s n)) := by
  classical
  induction n generalizing N with
  | zero =>
    rw [Finsupp.single_zero, forestSeries_zero, coeff_one]
    simp only [drawCounts, range_zero, sum_empty]
    split_ifs with h
    · simp [h]
    · simp [Ne.symm h]
  | succ n ih =>
    have h := setLIntegral_drawCounts_succ Q hs hm hlaw hind (fun _ => 1) n N ih
    rw [setLIntegral_const, one_mul] at h
    have h1 : weightedSeries (fun _ => 1) (forestSeries Q.rows (Finsupp.single s n)) =
        forestSeries Q.rows (Finsupp.single s n) := by
      ext M
      rw [coeff_weightedSeries, one_mul]
    rw [h, h1, ← forestSeries_single_add, ← Finsupp.single_add, add_comm 1 n]

/-- **One draw fewer**: for independent draws from the start, over the event that the first `n + 1`
draws have the counts `N`, the least solution of the count system of the first `n` has a mean, at
every rule, of at most the least solution of the count system of `N`. Here the draws are of a law
that finishes from the start. -/
theorem setLIntegral_countSystemSolution_drawCounts_le [IsProbabilityMeasure P]
    (γ : ∀ R, G.Production R → ℝ≥0) (R : V) (n : ℕ) (N : G.IntegerCounts) :
    ∫⁻ ω in {ω | drawCounts (fun i => Y i ω) (n + 1) = N},
        G.countSystemSolution γ (drawCounts (fun i => Y i ω) n).toCounts R ∂P ≤
      G.countSystemSolution γ N.toCounts R *
        P {ω | drawCounts (fun i => Y i ω) (n + 1) = N} := by
  rw [setLIntegral_drawCounts_succ Q hs hm hlaw hind
      (fun M => G.countSystemSolution γ (IntegerCounts.toCounts M) R) n N
      (measure_drawCounts_eq Q hs hm hlaw hind n), measure_drawCounts_eq Q hs hm hlaw hind,
    add_comm n 1, Finsupp.single_add]
  have h := coeff_forestSeries_mul_weighted_le Q.rows γ N (Finsupp.single s 1)
    (Finsupp.single s n) R
  rwa [forestSeries_single, pow_one] at h

/-- The mean of a function of the counts of `n` independent draws is at most the total of the count
series of the forest with its coefficients multiplied by the function. Here the draws are of a law
that finishes from the start. -/
theorem lintegral_drawCounts_le [IsProbabilityMeasure P] (X : G.IntegerCounts → ℝ≥0∞) (n : ℕ) :
    ∫⁻ ω, X (drawCounts (fun i => Y i ω) n) ∂P ≤
      seriesTotal (weightedSeries X (forestSeries Q.rows (Finsupp.single s n))) := by
  set T : Set G.IntegerCounts := Set.range fun u : Fin n → G.Derivation s => ∑ i, (u i).useVector
  have hT : Countable T := (Set.countable_range _).to_subtype
  have hU : (Set.univ : Set Ω) = ⋃ N : T, {ω | drawCounts (fun i => Y i ω) n = N} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨⟨_, fun i => Y i ω, rfl⟩, Finset.sum_range fun i => (Y i ω).useVector⟩
  rw [← setLIntegral_univ, hU]
  refine (lintegral_iUnion_le _ _).trans ?_
  have h1 : ∀ N : T, ∫⁻ ω in {ω | drawCounts (fun i => Y i ω) n = N},
      X (drawCounts (fun i => Y i ω) n) ∂P =
        coeff (N : G.IntegerCounts)
          (weightedSeries X (forestSeries Q.rows (Finsupp.single s n))) := fun N => by
    rw [setLIntegral_congr_fun (g := fun _ => X N)
        (measurableSet_drawCounts_eq hm n N) fun ω hω => congrArg X hω,
      setLIntegral_const, measure_drawCounts_eq Q hs hm hlaw hind, coeff_weightedSeries]
  rw [tsum_congr h1]
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _

/-- **The mean bound for independent draws**: at every rule the law visits from the start the least
solution of the count system of the first `n` draws has a mean of at most the expected charge. Here
the draws are of a law that finishes from the start. -/
theorem lintegral_countSystemSolution_drawCounts_le [IsProbabilityMeasure P]
    (γ : ∀ R, G.Production R → ℝ≥0) {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0) (n : ℕ) :
    ∫⁻ ω, G.countSystemSolution γ (drawCounts (fun i => Y i ω) n).toCounts R ∂P ≤
      G.expectedCharge γ Q.rows R := by
  refine (lintegral_drawCounts_le Q hs hm hlaw hind
    (fun M => G.countSystemSolution γ (IntegerCounts.toCounts M) R) n).trans
    (seriesTotal_weighted_countSystemSolution_le Q γ
      (extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hR) _ (le_of_eq ?_))
  rw [forestSeries_single]
  induction n with
  | zero =>
    classical
    rw [pow_zero, seriesTotal, tsum_eq_single 0 fun N hN => by rw [coeff_one, if_neg hN],
      coeff_zero_one]
  | succ n ih => rw [pow_succ, seriesTotal_mul, ih, seriesTotal_countSeries, hs, one_mul]

/-- **The least solutions of independent draws converge under a lower bound**: at a rule the law
visits from the start with a finite expected charge there, if almost surely the expected charge is
at most the lower limit of the least solutions, they tend to it almost surely. Here the draws are of
a law that finishes from the start. -/
theorem ae_tendsto_countSystemSolution_drawCounts [IsProbabilityMeasure P]
    (γ : ∀ R, G.Production R → ℝ≥0) {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0)
    (hfin : G.expectedCharge γ Q.rows R ≠ ⊤)
    (hlow : ∀ᵐ ω ∂P, G.expectedCharge γ Q.rows R ≤ liminf (fun n =>
      G.countSystemSolution γ (drawCounts (fun i => Y i ω) n).toCounts R) atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n => G.countSystemSolution γ
      (drawCounts (fun i => Y i ω) n).toCounts R) atTop (𝓝 (G.expectedCharge γ Q.rows R)) :=
  ae_tendsto_of_sum_statistic Derivation.useVector
    (fun N : G.IntegerCounts => G.countSystemSolution γ N.toCounts R) hm hind
    (fun n N => setLIntegral_countSystemSolution_drawCounts_le Q hs hm hlaw hind γ R n N) hfin
    (fun n => lintegral_countSystemSolution_drawCounts_le Q hs hm hlaw hind γ hR n) hlow

end Draws

end CountableSkeleton

end PricedGrammars
