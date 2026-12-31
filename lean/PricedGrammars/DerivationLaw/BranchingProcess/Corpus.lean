/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment
public import PricedGrammars.DerivationLaw.BranchingProcess.Fringe
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Complete derivations are countable, and the statistics a share estimator is built from

The complete derivations from a rule form a countable type, which carries the discrete σ-algebra.
On it stand the per-tree statistics a share estimator is built from: the
subtree-size total at a rule (an instance of the fringe decomposition of
`PricedGrammars.DerivationLaw.BranchingProcess.Fringe`) and the count of one named
production, with the
expectation of the latter. The nonvanishing of an expected visit count, which a pooled ratio
of two such statistics needs in its denominator, is discharged from reachability along
positive-probability productions.

## Main definitions

* `derivSubtreeTotal` — the total size of the subtrees rooted at the `S`-labelled nodes of a
  derivation.
* `productionIndicator`, `derivProductionCount` — the per-production count statistic.
* `Reaches` — reachability along positive-probability productions.

## Main results

Unless stated otherwise the offspring law `L` is subcritical (`IsSubcritical L`).

* `instCountableDerivation` — the complete derivations from a rule form a
  countable type.
* The strong law for one corpus statistic of finite mean, `DerivationLaw.tendsto_derivStat_ae`, is
  in `PricedGrammars.Estimation.CorpusCounts`.
* `expect_derivProductionCount` — the expected number of uses of a production `p` of `R` in a
  derivation is the expected number of `R`-nodes times `p`'s offspring probability.
* `expect_derivVisits_ne_zero_of_reaches` — the expected visit count of a rule reachable from
  the start along positive-probability productions is nonzero.
* `toMeasure_derivPMF_lt_height` — the derivations from `R` of height above `n` carry
  probability `1 − massAt L n R`.

## Modeling decisions

* **The corpus.** The strong law (`DerivationLaw.tendsto_derivStat_ae`) reads a corpus as an i.i.d.
  sequence `W : ℕ → Ω → G.Derivation R` on an arbitrary probability space, every draw with the same
  law on the derivations from `R`. The i.i.d. hypothesis is across the corpus, one draw per tree;
  within a tree nothing is assumed independent.
* **Countability and measurability.** `Derivation` is a reflexive indexed inductive family,
  so no deriving handler applies; `instCountableDerivation` exhausts it by height
  (`height_le_finite`). The derivation type carries the discrete σ-algebra, so every per-tree
  statistic and every singleton is measurable.
* **Integration against a `PMF`.** The bridge is
  `PricedGrammars.Classical.Probability.PMFIntegral`: `PMF.lintegral_toMeasure` computes a
  Lebesgue integral
  against `PMF.toMeasure` as the `ℝ≥0∞` expectation `PMF.expect`; `PMF.integrable_toReal`
  and `PMF.integral_toReal` convert a finite `ℝ≥0∞` expectation into `Integrable`/`∫`
  statements about the real-valued observable `a ↦ (f a).toReal`, which is the form the
  strong law of mathlib takes. Nothing in that bridge is specific to derivations.
* **Per-tree statistics.** Every statistic is an `ℝ≥0∞`-valued function of one complete derivation;
  a pooled estimator divides the corpus sum of one statistic by the corpus sum of another,
  and the two sums are jointly distributed, not independent.
* **Production counts.** `derivProductionCount` counts the uses of one named production as a
  per-node statistic (`productionIndicator`); `expect_derivProductionCount` is its expectation, the
  visit count of the production's source times its offspring probability.

## Scope

* No strong law, and no convergence theorem for a pooled ratio or an assembled share estimator, is
  stated here, and no finiteness of expected visits or sizes is proved here.
* No rate, central limit theorem or finite-sample bound is stated here.

## Tags

branching process, corpus, strong law of large numbers, estimator, consistency
-/

@[expose] public section

open scoped ENNReal Matrix Topology
open PricedGrammars
open MeasureTheory Filter

universe u

namespace PricedGrammars.DerivationLaw

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Countability of the derivation type

`Derivation` is an indexed inductive family whose `children` field is a
function into the family itself, so neither `inferInstance` nor a deriving
handler produces a `Countable` instance. The route taken here is to exhaust the
type by height: the derivations of height at most `n` form a finite type, and every
derivation has some height. -/

omit [DecidableEq V] in
/-- The encoding used to bound the derivations of height `≤ n+1`: a derivation is
its production together with an offspring tuple of derivations of height `≤ n`. -/
private def encodeHeight {n : ℕ} {R : V} :
    ∀ w : G.Derivation R, height w ≤ n + 1 →
      Option (Σ p : G.Production R, ∀ c : Σ S : V, Fin (G.mult R p S),
        {v : G.Derivation c.1 // height v ≤ n})
  | .node p ch, hle =>
      some ⟨p, fun c => ⟨ch c.1 c.2, (height_node_le_succ p ch n).mp hle c⟩⟩

omit [DecidableEq V] in
/-- The height encoding is injective: a derivation is recovered from its root production
together with its offspring. -/
private lemma encodeHeight_inj {n : ℕ} {R : V} (w₁ w₂ : G.Derivation R)
    (h₁ : height w₁ ≤ n + 1) (h₂ : height w₂ ≤ n + 1)
    (h : encodeHeight w₁ h₁ = encodeHeight w₂ h₂) : w₁ = w₂ := by
  cases w₁ with
  | node p₁ ch₁ =>
      cases w₂ with
      | node p₂ ch₂ =>
          simp only [encodeHeight] at h
          injection h with h'
          have hp : p₁ = p₂ := congrArg Sigma.fst h'
          subst hp
          rw [Sigma.mk.injEq] at h'
          have hf := eq_of_heq h'.2
          have hch : ch₁ = ch₂ := by
            funext S i
            exact congrArg Subtype.val (congrFun hf ⟨S, i⟩)
          rw [hch]

omit [DecidableEq V] in
/-- **The derivations of bounded height form a finite type.** The induction step
injects a derivation of height `≤ n+1` into its root production together with its offspring,
each member of which has height `≤ n`. -/
lemma height_le_finite : ∀ (n : ℕ) (R : V),
    Finite {w : G.Derivation R // height w ≤ n} := by
  intro n
  induction n with
  | zero =>
      intro R
      have : Subsingleton {w : G.Derivation R // height w ≤ 0} := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨w₁, h₁⟩ := a
        obtain ⟨w₂, h₂⟩ := b
        cases w₁ with
        | node p ch => exact absurd h₁ (height_node_ne_zero p ch)
      exact Finite.of_subsingleton
  | succ n ih =>
      intro R
      have : ∀ p : G.Production R,
          Finite (∀ c : Σ S : V, Fin (G.mult R p S),
            {v : G.Derivation c.1 // height v ≤ n}) := by
        intro p
        have : ∀ c : Σ S : V, Fin (G.mult R p S),
            Finite {v : G.Derivation c.1 // height v ≤ n} := fun c => ih c.1
        infer_instance
      exact Finite.of_injective
        (β := Option (Σ p : G.Production R, ∀ c : Σ S : V, Fin (G.mult R p S),
          {v : G.Derivation c.1 // height v ≤ n}))
        (fun w => encodeHeight w.1 w.2)
        (fun a b hab => Subtype.ext (encodeHeight_inj a.1 b.1 a.2 b.2 hab))

/-- **The complete derivations from a rule form a countable type.** Every derivation has a
height, and the derivations of each height are finitely many, so the type is a
countable union of finite sets. -/
instance instCountableDerivation (G : Skeleton V) (R : V) :
    Countable (G.Derivation R) := by
  classical
  rw [← Set.countable_univ_iff]
  have hcover : (Set.univ : Set (G.Derivation R)) = ⋃ n : ℕ, {w | height w ≤ n} := by
    ext w
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨height w, le_rfl⟩
  rw [hcover]
  exact Set.countable_iUnion fun n =>
    (Set.finite_coe_iff.mp (height_le_finite n R)).countable

/-- The discrete σ-algebra on the derivation type: every set of derivations is measurable.
Nothing coarser is wanted — the type is countable, and every statistic of a
derivation should be a random variable. -/
instance instMeasurableSpaceDerivation (G : Skeleton V) (R : V) :
    MeasurableSpace (G.Derivation R) := ⊤

/-- Under the discrete σ-algebra every singleton of the derivation type is
measurable. -/
instance instDiscreteMeasurableSpaceDerivation (G : Skeleton V) (R : V) :
    DiscreteMeasurableSpace (G.Derivation R) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end PricedGrammars.DerivationLaw

/-! ### Integration against a `PMF` on a countable space

The library's finiteness statements are all of the form
`PMF.expect p f ≠ ⊤` for `f` valued in `ℝ≥0∞`. Bochner integration wants
`Integrable` for a real-valued function. These three lemmas are the conversion,
and they are the reason countability was needed: `lintegral_countable'` is the
only route from a Lebesgue integral against `PMF.toMeasure` back to the tsum
that defines `PMF.expect`. -/

namespace PricedGrammars.PMF

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

end PricedGrammars.PMF

namespace PricedGrammars.DerivationLaw

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The subtree-size statistic -/

/-- The subtree-size statistic at `S`: the total size of the subtrees rooted at the
`S`-labelled nodes of one complete derivation. -/
noncomputable def derivSubtreeTotal (G : Skeleton V) (S : V) {R : V}
    (w : G.Derivation R) : ℝ≥0∞ :=
  derivFringeTotal (fun _ v => derivSize G v) S w

/-! ### The corpus itself

Nothing above assumes the corpus exists. It does: mathlib's product-measure
construction supplies an i.i.d. sequence with any prescribed law, and
`PMF.toMeasure` of `PricedGrammars.DerivationLaw.derivPMF` is a probability measure
on a countable measurable space. -/

/-! ### Production counts

The second per-rule statistic: how often a *single named production* is used. It is an
instance of the per-production statistic machinery — the statistic equal to `1` at a node
labelled `R`
expanding by `p` and nothing anywhere else — so
`depthStat_eq` at depth `0` gives the root-production identity and
`expect_derivTotalStat` gives the whole-tree count. No new unfolding of the
tree type is needed. -/

open scoped Classical in
/-- The statistic equal to `1` at a node labelled `R` which expands by the production
`p`, and `0` at every other node. The pair is compared as an element of
`Σ T, G.Production T`, which avoids transporting `q` along an equality of rules;
`G.Production T` carries no `DecidableEq`, hence the classical instance. -/
noncomputable def productionIndicator (G : Skeleton V) {R : V} (p : G.Production R) :
    ∀ T : V, G.Production T → ℝ≥0∞ :=
  fun T q => if (⟨T, q⟩ : Σ U : V, G.Production U) = ⟨R, p⟩ then 1 else 0

/-- The single-production indicator takes the value `1` at its own production. -/
@[simp] lemma productionIndicator_self (G : Skeleton V) {R : V} (p : G.Production R) :
    productionIndicator G p R p = 1 := by
  classical
  simp [productionIndicator]

/-- The single-production indicator vanishes at every other production of every other
rule. -/
lemma productionIndicator_eq_zero (G : Skeleton V) {R : V} (p : G.Production R)
    {T : V} (q : G.Production T) (h : (⟨T, q⟩ : Σ U : V, G.Production U) ≠ ⟨R, p⟩) :
    productionIndicator G p T q = 0 := by
  classical
  simp [productionIndicator, h]

/-- **The mean statistic of a single-production indicator is that production's probability**,
concentrated at the production's source. This is the one-step identity the count half
of the estimator rests on. -/
lemma statRowMean_productionIndicator (L : ProperLaw G) {R : V} (p : G.Production R) :
    statRowMean L (productionIndicator G p) = Pi.single R (L.productionLaw R p) := by
  classical
  funext T
  by_cases hT : T = R
  · subst hT
    rw [Pi.single_eq_same, statRowMean,
      Finset.sum_eq_single_of_mem p (Finset.mem_univ p) ?_]
    · rw [productionIndicator_self, mul_one]
    · intro q _ hq
      refine mul_eq_zero_of_right _ (productionIndicator_eq_zero G p q fun hcon => hq ?_)
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hcon
      exact hcon
  · rw [Pi.single_eq_of_ne hT, statRowMean]
    refine Finset.sum_eq_zero fun q _ => ?_
    exact mul_eq_zero_of_right _
      (productionIndicator_eq_zero G p q fun hcon => hT (congrArg Sigma.fst hcon))

/-- A matrix applied to a one-hot vector with an arbitrary value. -/
lemma mulVec_single_apply_of_comm {α : Type*} [NonAssocSemiring α]
    (M : Matrix V V α) (T s : V) (c : α) : (M *ᵥ Pi.single T c) s = M s T * c := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']

/-- The number of times a derivation uses the production `p` of the rule `R`: the
total of the single-production indicator statistic over all the derivation's nodes. -/
noncomputable def derivProductionCount (G : Skeleton V) {R : V}
    (p : G.Production R) {s : V} (w : G.Derivation s) : ℝ≥0∞ :=
  derivTotalStat (productionIndicator G p) w

/-- **The expected production count.** The expected number of uses of the production `p` of `R` in a
derivation from `s` is the expected number of `R`-nodes times `p`'s offspring probability. Here `L`
is subcritical. -/
theorem expect_derivProductionCount (L : ProperLaw G) (hsub : IsSubcritical L)
    {R : V} (p : G.Production R) (s : V) :
    PMF.expect (derivPMF L hsub s) (fun w => derivProductionCount G p w)
      = (PMF.expect (derivPMF L hsub s) (fun w => derivVisits G w R))
        * L.productionLaw R p := by
  have hexp : PMF.expect (derivPMF L hsub s) (fun w => derivProductionCount G p w)
      = ∑' k, ((lawMeanMatrix L ^ k) *ᵥ statRowMean L (productionIndicator G p)) s :=
    expect_derivTotalStat L hsub (productionIndicator G p) s
  rw [hexp, statRowMean_productionIndicator,
    tsum_congr fun k => mulVec_single_apply_of_comm (lawMeanMatrix L ^ k) R s (L.productionLaw R p),
    ENNReal.tsum_mul_right, expect_derivVisits L hsub s R]

/-! ### Reachability and the positivity of the visit count

The nonvanishing `v_s(S) ≠ 0` of an expected visit count holds for
every rule reachable from `s` along productions of positive probability. `Reaches`
is that reachability relation, and it is exactly what makes some power of the
mean matrix nonzero at `(s, S)`. -/

/-- **Reachability with positive probability**: `S` is reached from `s` by a chain, possibly empty,
of positive-probability productions, each referencing the next rule of the chain. -/
inductive Reaches (L : ProperLaw G) : V → V → Prop
  | refl (s : V) : Reaches L s s
  | step {s T S : V} (hst : Reaches L s T) (q : G.Production T)
      (hq : L.productionLaw T q ≠ 0) (hm : G.mult T q S ≠ 0) : Reaches L s S

/-- A finite `ℝ≥0∞` sum with one nonzero term is nonzero. -/
private lemma sum_ne_zero_of_term_ne_zero {ι : Type*} [Fintype ι] (f : ι → ℝ≥0∞)
    (i : ι) (h : f i ≠ 0) : ∑ j, f j ≠ 0 := by
  intro h0
  refine h (le_antisymm ?_ zero_le)
  rw [← h0]
  exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)

omit [DecidableEq V] in
/-- A positive-probability production with a nonzero reference multiplicity makes
the corresponding mean-matrix entry nonzero. -/
lemma lawMeanMatrix_ne_zero_of_production (L : ProperLaw G) {T S : V} (q : G.Production T)
    (hq : L.productionLaw T q ≠ 0) (hm : G.mult T q S ≠ 0) :
    lawMeanMatrix L T S ≠ 0 := by
  classical
  rw [lawMeanMatrix_apply L S]
  exact sum_ne_zero_of_term_ne_zero _ q (mul_ne_zero hq (by exact_mod_cast hm))

/-- Reachability makes some power of the mean matrix nonzero. -/
lemma exists_pow_ne_zero_of_reaches {L : ProperLaw G} {s S : V}
    (h : Reaches L s S) : ∃ k, (lawMeanMatrix L ^ k) s S ≠ 0 := by
  classical
  induction h with
  | refl => exact ⟨0, by rw [pow_zero, Matrix.one_apply_eq]; exact one_ne_zero⟩
  | step hst q hq hm ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact sum_ne_zero_of_term_ne_zero _ _
        (mul_ne_zero hk (lawMeanMatrix_ne_zero_of_production L q hq hm))

/-- **The visit count of a reachable rule is nonzero**: the expected number of visits to a rule
reachable from the start along positive-probability productions is nonzero. Here `L` is subcritical.
-/
theorem expect_derivVisits_ne_zero_of_reaches (L : ProperLaw G)
    (hsub : IsSubcritical L) {s S : V} (h : Reaches L s S) :
    PMF.expect (derivPMF L hsub s) (fun w => derivVisits G w S) ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_pow_ne_zero_of_reaches h
  rw [expect_derivVisits L hsub s S]
  intro h0
  refine hk (le_antisymm ?_ zero_le)
  rw [← h0]
  exact ENNReal.le_tsum k

end PricedGrammars.DerivationLaw

namespace PricedGrammars.Skeleton

open scoped BigOperators in
/-- **Every set of derivations with their rules is measurable**: the σ-algebra on
`Σ T, Derivation T` is the sum of the discrete σ-algebras of the derivations from each rule. -/
instance instDiscreteMeasurableSpaceSigmaDerivation {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) : DiscreteMeasurableSpace ((T : V) ×
    G.Derivation T) :=
  ⟨fun _ => MeasurableSpace.measurableSet_iInf.mpr fun _ => trivial⟩

end PricedGrammars.Skeleton

namespace PricedGrammars.DerivationLaw

open Matrix in
open scoped BigOperators NNReal in
/-- **The depth tail of the derivation law**: under a subcritical offspring law, the derivations
from `R` of height above `n` carry probability `1 − massAt L n R`. -/
theorem toMeasure_derivPMF_lt_height {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (L : PricedGrammars.DerivationLaw.ProperLaw G)
    (hsub : PricedGrammars.DerivationLaw.IsSubcritical L) (n : ℕ) (R : V) :
    ((PricedGrammars.DerivationLaw.derivPMF L hsub R).toMeasure : Set (G.Derivation R) → ENNReal)
      {τ | n < PricedGrammars.DerivationLaw.height τ} =
      (1 : ENNReal) - PricedGrammars.DerivationLaw.massAt L n R := by
  have hc : {τ : G.Derivation R | n < height τ} = {τ | height τ ≤ n}ᶜ := by
    ext τ
    simp [not_le]
  rw [hc, measure_compl (MeasurableSet.of_discrete) (measure_ne_top _ _), measure_univ,
    PMF.toMeasure_apply_eq_tsum, massAt]
  congr 1
  exact tsum_congr fun τ => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, derivPMF_apply]

end PricedGrammars.DerivationLaw
