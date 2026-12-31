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
import PricedGrammars.Classical.NonnegKernel.ConvergenceNormSemicontinuity
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.IndependentDrawsFrequencies
import PricedGrammars.Countable.PlugInConsistency

/-!
# The plug-in from independent draws, at any expected charge from the start

Draw finished derivations from a start `s` independently from a law `Q` that finishes from `s`. This
module proves that almost surely, at once at every rule the law visits from `s`, the solution of the
count system of the first `n` draws tends to the law's expected charge there, finite or infinite,
and that, at a charge positive on every production, the plug-in estimate tends to the exact read-off
of the law at every production of a visited rule of finite expected charge. Nothing is asked of the
expected charge from `s`.

## Main results

* `CountableSkeleton.ae_tendsto_countSystemSolution_of_iIndepFun` — the almost sure limits of the
  solved charges in `[0, ∞]`, at any charge.
* `CountableSkeleton.ae_tendsto_plugIn_of_iIndepFun` — the limits of the solved charges, and of the
  shares at the visited rules of finite expected charge, at a charge positive on every production.
* `CountableSkeleton.expectedCharge_le_liminf_of_rows_le_liminf` — at a visited rule the expected
  charge is at most the lower limit of the solutions, when the probability of each production of
  each visited rule is at most the lower limit of its count frequency.
* `CountableSkeleton.tendsto_countSystemShares_of_tendsto_countSystemSolution` — under the same
  condition, at a charge positive on every production, where the solution converges to a finite
  expected charge at a visited rule whose count is in the end positive and finite, the shares
  converge there.

## Modeling decisions

* **The data model**: random derivations `Y i` from `s`, jointly independent, each with the law
  `CountableSkeleton.derivPMF` of `Q`; the corpora are the unweighted
  `CountableSkeleton.Corpus.ofSeq` of the first `n`.
* **Limits in `[0, ∞]`**: at a visited rule of infinite expected charge the solutions tend to `∞`.
* **One exceptional set** serves all visited rules and all their productions; the rule type is not
  assumed countable.

## Scope

* Joint independence is assumed; `CountableSkeleton.ae_tendsto_plugIn` has pairwise independence and
  a finite expected charge from the start.
* The shares are not treated at a rule of infinite expected charge.

## Tags

plug-in estimate, strong consistency, count system, reverse supermartingale, infinite mean
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

section Limits

variable (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) {s : V} {β : Type*} {l : Filter β}
  {N : β → ∀ R, G.Production R → ℝ≥0∞}

/-- **The expected charge is at most the lower limit of the solutions**, at every rule the law
visits from `s`, when at every visited rule the probability of each production is at most the lower
limit of its count frequency. -/
theorem expectedCharge_le_liminf_of_rows_le_liminf [l.NeBot]
    (hrow : ∀ T, G.treeLawVisitation Q.rows s T ≠ 0 → ∀ p : G.Production T,
      Q.rows T p ≤ liminf (fun n => G.countFreq (N n) T p) l)
    {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0) :
    G.expectedCharge γ Q.rows R ≤ liminf (fun n => G.countSystemSolution γ (N n) R) l := by
  classical
  set z : V → ℝ≥0∞ := fun T => if G.treeLawVisitation Q.rows s T = 0 then ⊤ else
    liminf (fun n => G.countSystemSolution γ (N n) T) l with hz
  have hle : G.expectedCharge γ Q.rows ≤ z := by
    refine expectedCharge_le_of_le fun T => ?_
    by_cases hT : G.treeLawVisitation Q.rows s T = 0
    · simp only [hz, if_pos hT]
      exact le_top
    rw [chargePerNode_add_meanMatrix_smul_apply]
    simp only [hz, if_neg hT]
    have hx : ∀ n, G.countSystemSolution γ (N n) T = ∑' p, G.countFreq (N n) T p *
        G.prodCharge γ (G.countSystemSolution γ (N n)) p := fun n => by
      exact expectedCharge_eq_tsum_rows_mul_prodCharge γ (G.countFreq (N n)) T
    simp_rw [hx]
    refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (ENNReal.tsum_liminf_le_liminf_tsum _)
    by_cases hp : Q.rows T p = 0
    · rw [hp, zero_mul]
      exact zero_le
    refine ENNReal.mul_le_liminf_mul (hrow T hT p) (prodCharge_le_liminf p fun S hS => ?_)
    simp only [if_neg (treeLawVisitation_ne_zero_of_mem_support hT hp hS)]
    exact le_rfl
  simpa only [hz, if_neg hR] using hle R

/-- **The shares converge with the solution**: let the charge be positive on every production, and
the probability of each production of each visited rule be at most the lower limit of its count
frequency. At a visited rule of finite expected charge where the solution of the count systems tends
to the expected charge, and where the count of the rule is in the end positive and finite, the share
map at the counts, read at that solution, tends to the exact read-off at every production, at any
base shares. -/
theorem tendsto_countSystemShares_of_tendsto_countSystemSolution {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (m0 : ∀ R, G.Production R → ℝ≥0∞)
    (hrow : ∀ T, G.treeLawVisitation Q.rows s T ≠ 0 → ∀ p : G.Production T,
      Q.rows T p ≤ liminf (fun n => G.countFreq (N n) T p) l)
    {R : V} (hR : G.treeLawVisitation Q.rows s R ≠ 0)
    (hfin : G.expectedCharge γ Q.rows R ≠ ⊤)
    (h0 : ∀ᶠ n in l, G.ruleMass (N n) R ≠ 0) (ht : ∀ᶠ n in l, G.ruleMass (N n) R ≠ ⊤)
    (hx : Tendsto (fun n => G.countSystemSolution γ (N n) R) l
      (𝓝 (G.expectedCharge γ Q.rows R))) (p : G.Production R) :
    Tendsto (fun n => G.countSystemShares γ m0 (N n) R p) l (𝓝 (G.chartInv γ Q R p)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have heq : ∀ P : ∀ R, G.Production R → ℝ≥0∞, ∑' p, P R p *
      G.prodCharge γ (G.expectedCharge γ P) p = G.expectedCharge γ P R := fun P => by
    rw [← expectedCharge_eq_tsum_rows_mul_prodCharge]
  have hterm : Tendsto (fun n => G.countFreq (N n) R p *
      G.prodCharge γ (G.countSystemSolution γ (N n)) p) l
      (𝓝 (Q.rows R p * G.prodCharge γ (G.expectedCharge γ Q.rows) p)) := by
    refine ENNReal.tendsto_apply_of_le_liminf_of_tendsto_tsum
      (f := fun n p => G.countFreq (N n) R p * G.prodCharge γ (G.countSystemSolution γ (N n)) p)
      (g := fun p => Q.rows R p * G.prodCharge γ (G.expectedCharge γ Q.rows) p) ?_ ?_
      (fun q => ?_) p
    · rwa [heq]
    · rw [heq]
      exact hx.congr fun n => (heq (G.countFreq (N n))).symm
    · by_cases hq : Q.rows R q = 0
      · rw [hq, zero_mul]
        exact zero_le
      · exact ENNReal.mul_le_liminf_mul (hrow R hR q) (prodCharge_le_liminf q fun S hS =>
          expectedCharge_le_liminf_of_rows_le_liminf γ Q hrow
            (treeLawVisitation_ne_zero_of_mem_support hR hq hS))
  have h := ENNReal.Tendsto.div hterm (Or.inr (expectedCharge_pos hγ Q R).ne') hx (Or.inl hfin)
  refine h.congr' ?_
  filter_upwards [h0, ht] with n hm0' hmt'
  rw [countSystemShares, shareAtCounts, if_neg hm0',
    ← isCountSystemSolution_countSystemSolution γ (N n) R hm0' hmt',
    ← ruleMass_mul_countFreq hmt' p, mul_assoc, ENNReal.mul_div_mul_left _ _ hm0' hmt']

end Limits

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → G.Derivation s} (hm : ∀ i, Measurable (Y i))
  (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
include hm hlaw hind

omit [IsProbabilityMeasure P] in
/-- **No row is lost, and every visited rule has counts**: almost surely over independent draws from
the start, at once at every visited rule, the probability of each production is at most the lower
limit of its count frequency, and the rule is visited from some `n` on. Here the draws are of a law
that finishes from the start. -/
theorem ae_forall_rows_le_liminf_countFreq :
    ∀ᵐ ω ∂P, ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 →
      (∀ p : G.Production R, Q.rows R p ≤ liminf (fun n =>
        G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count R p) atTop) ∧
      ∀ᶠ n : ℕ in atTop, G.ruleMass (Corpus.ofSeq (fun i => Y i ω) n).count R ≠ 0 := by
  refine (ae_ball_iff (countable_treeLawVisitation_ne_zero Q hs)).2 fun R hR => ?_
  filter_upwards [ae_all_iff.2 fun p => ae_rows_le_liminf_countFreq Q hs hm hlaw hind hR p]
    with ω hω
  simp_rw [toCounts_drawCounts] at hω
  refine ⟨fun p => (hω p).2, ?_⟩
  filter_upwards [(hω (Classical.arbitrary _)).1] with n hn
  rw [← toCounts_drawCounts, IntegerCounts.ruleMass_toCounts]
  exact Nat.cast_ne_zero.2 hn.ne'

/-- **The solved charges of independent draws are strongly consistent**, with no hypothesis on any
expected charge: almost surely, at every rule `R` the law visits from `s`, the solution of the count
system of the first `n` draws tends in `[0, ∞]` to `Γ̄^γ_Q(R)`. Here the draws are of a law that
finishes from `s`. -/
theorem ae_tendsto_countSystemSolution_of_iIndepFun (γ : ∀ R, G.Production R → ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 →
      Tendsto (fun n : ℕ =>
        G.countSystemSolution γ (Corpus.ofSeq (fun i => Y i ω) n).count R) atTop
        (𝓝 (G.expectedCharge γ Q.rows R)) := by
  have hlow : ∀ᵐ ω ∂P, ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → G.expectedCharge γ Q.rows R ≤
      liminf (fun n => G.countSystemSolution γ (Corpus.ofSeq (fun i => Y i ω) n).count R)
        atTop := by
    filter_upwards [ae_forall_rows_le_liminf_countFreq Q hs hm hlaw hind] with ω hω R hR
    exact expectedCharge_le_liminf_of_rows_le_liminf γ Q (fun T hT => (hω T hT).1) hR
  refine (ae_ball_iff (countable_treeLawVisitation_ne_zero Q hs)).2 fun R hR => ?_
  have hR' : G.treeLawVisitation Q.rows s R ≠ 0 := hR
  by_cases hfin : G.expectedCharge γ Q.rows R = ⊤
  · filter_upwards [hlow] with ω hω
    rw [hfin]
    exact tendsto_of_le_liminf_of_limsup_le (hfin ▸ hω R hR') le_top
  · have h := ae_tendsto_countSystemSolution_drawCounts Q hs hm hlaw hind γ hR' hfin
      (by simp_rw [toCounts_drawCounts]; exact hlow.mono fun ω hω => hω R hR')
    simpa only [toCounts_drawCounts] using h

/-- **The plug-in is strongly consistent whatever the expected charge from the start**: for a law
finishing from `s`, under a charge positive on every production, almost surely, at every rule `R`
the law visits from `s`, the solution of the count system of the first `n` independent draws tends
in `[0, ∞]` to `Γ̄^γ_Q(R)`, and where that is finite the plug-in estimate tends to the exact
read-off `Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` at every production of `R`, at any base shares. -/
theorem ae_tendsto_plugIn_of_iIndepFun {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (m0 : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ᵐ ω ∂P, ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 →
      Tendsto (fun n : ℕ =>
        G.countSystemSolution γ (Corpus.ofSeq (fun i => Y i ω) n).count R) atTop
        (𝓝 (G.expectedCharge γ Q.rows R)) ∧
      (G.expectedCharge γ Q.rows R ≠ ⊤ → ∀ p, Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => Y i ω) n).plugInEstimate γ m0 R p) atTop
        (𝓝 (G.chartInv γ Q R p))) := by
  filter_upwards [ae_forall_rows_le_liminf_countFreq Q hs hm hlaw hind,
    ae_tendsto_countSystemSolution_of_iIndepFun Q hs hm hlaw hind γ] with ω hω hx R hR
  refine ⟨hx R hR, fun hfin p => ?_⟩
  exact tendsto_countSystemShares_of_tendsto_countSystemSolution Q hγ m0
    (fun T hT => (hω T hT).1) hR hfin (hω R hR).2
    (Eventually.of_forall fun n => by
      rw [← toCounts_drawCounts, IntegerCounts.ruleMass_toCounts]
      exact ENNReal.natCast_ne_top _) (hx R hR) p

end Draws

end CountableSkeleton

end PricedGrammars
