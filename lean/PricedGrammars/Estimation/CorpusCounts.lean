/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Moments.ChargedDerivationReward
public import PricedGrammars.DerivationLaw.Visitation.CountFlow
public import PricedGrammars.Pricing.ComponentSystems
public import PricedGrammars.Pricing.CountSystem
public import PricedGrammars.Solver.ExpectedChargeCertificates
import Mathlib.Probability.StrongLaw
import PricedGrammars.Classical.Probability.PMFIntegral

/-!
# Corpora, count vectors, flow conservation and the share map at counts

A corpus is data: a finite family of complete derivations from a start rule, each carrying a
positive provenance weight. This file names what is read off it and the count-level objects the
estimators are built from, at a general charge and general shares.

* **Counts.** `cnt(p) = Σ_i ω_i·#{nodes of τ_i applying p}`, `cnt(R) = Σ_{p ∈ R} cnt(p)`; a rule
  is *visited* when `cnt(R) > 0`.
* **Accumulated subtree charge.** `Γ^Σ(S) = Σ_i ω_i·Σ_{S-nodes u of τ_i} X^γ(subtree at u)`, with
  `X^γ` the charge summed over a derivation; its **pooled** reading `Γ̂(S) = Γ^Σ(S)/cnt(S)` and the
  pooled production charges `Γ̂(p) = γ(p) + Σ_S c_p(S)·Γ̂(S)`. On the cut skeleton the subtree is
  replaced by its piece (the part that stays inside the components).
* **Count vectors.** A nonnegative `N` on productions *conserves flow* with root mass `a ≥ 0`
  when `N(R) = a(R) + Σ_q N(q)·c_q(R)`, and is *anchored* when every rule with `N(R) > 0` is
  reached from a rule with `a > 0` along productions with `N > 0`. Its **count matrix**
  `M_N(R,S) = Σ_p N(p)·c_p(S)/N(R)` and the **count system** `N(R)·x(R) = Σ_p N(p)·γ_x(p)` at a
  charge `γ` are statistics of `N`; the root mass of the cut skeleton adds the counted
  references crossing a component boundary.
* **The share map at counts** `𝔪_x[N]_p = n_R·N(p)·γ_x(p)/Σ_q N(q)·γ_x(q)` at rules with
  `N(R) > 0`, and the base shares `m⁰` elsewhere.
* **Targets.** Expected-count targets and frequency targets, with the root mass `a_f` and the
  counts `f/a_f` of a frequency target.
* **The data model.** A sequence of independent derivations, each with a given law.

## Main definitions

The rule mass, the counted inflow, the count matrix, the per-visit charge and the count system
with its Neumann solve are in `PricedGrammars.Pricing.CountSystem`.

* `Skeleton.ConservesFlow`, `Skeleton.IsAnchored` — flow conservation with a root
  mass, and anchoring.
* `Skeleton.cutRootMass` — the root mass of a count vector read on the cut skeleton.
* `Skeleton.shareAtCounts` — the share map at counts with its base-share fallback.
* `Skeleton.IsCountTarget`, `Skeleton.IsFrequencyTarget`,
  `Skeleton.frequencyRootMass`, `Skeleton.frequencyTargetCounts` — targets.
* `Skeleton.Corpus` — a finite weighted family of complete derivations from a start;
  `Corpus.unweighted`, `Corpus.ofSeq`.
* `Corpus.count`, `Corpus.ruleCount`, `Corpus.IsVisited`, `Corpus.totalWeight`,
  `Corpus.rootMass` — counts, visited rules, and the root mass of the corpus.
* `Skeleton.pieceAccumulatedCharge_apply` — the unfolding of the charge summed over the piece
  of a derivation on the cut skeleton (`Skeleton.accumulatedCharge` and
  `Skeleton.pieceAccumulatedCharge` are in
  `PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw`).
* `Corpus.subtreeCharge`, `Corpus.pooledCharge`, `Corpus.pooledProdCharge` — `Γ^Σ`, `Γ̂`, `Γ̂(·)`.
* `Corpus.pieceSubtreeCharge`, `Corpus.piecePooledCharge`, `Corpus.piecePooledProdCharge` — their
  readings on the cut skeleton.
* `Skeleton.IsDataSample` — the data model.

## Main results

Mostly definitional lemmas: unfolding equations, the two branches of the share map at counts, the
fields of the constructed corpora, and the well-typedness fact that the drawn rows of a cut
pricing are a proper assignment on the full skeleton. Beyond these:

* `Skeleton.ruleMass_pos_of_conservesFlow` — under flow conservation, a rule referenced by a
  production of positive count has positive mass.
* `Skeleton.countMatrix_eq_meanMatrix_countFreq` — the count matrix is the mean matrix of
  the relative frequencies `N(p)/N(R)`.
* `Skeleton.ruleMass_countInflow_const_mul` — scaling the counts by `c` scales the rule mass
  and the counted inflow by `c`.
* `Skeleton.ConservesFlow.add` — the sum of two count vectors conserving flow with root
  masses `a` and `a'` conserves flow with root mass `a + a'`, on every skeleton.
* `Skeleton.IsAnchored.add` — the sum of two flow-conserving count vectors, each anchored
  at its root mass, is anchored at the sum of the root masses, on every skeleton.
* `Skeleton.ConservesFlow.const_mul` — a count vector conserving flow with root mass `a`,
  scaled by `c ≥ 0`, conserves flow with root mass `c • a`, on every skeleton.
* `Skeleton.IsAnchored.const_mul` — a count vector anchored at `a`, scaled by `c > 0`, is
  anchored at `c • a`, on every skeleton.
* `Skeleton.ConservesFlow.exists_cycle_of_not_isAnchored` — a count vector that
  conserves flow and is not anchored has positive mass on a cycle of the productions it uses that no
  rule of positive root mass reaches through them.
* `DerivationLaw.tendsto_derivStat_ae` — the strong law for one corpus statistic: for an i.i.d.
  corpus of complete derivations and any `ℝ≥0∞`-valued statistic of finite expectation, the sample
  means converge almost surely to that expectation.
* `Skeleton.IsDataSample.ae_tendsto_integral` — the strong law along a data sample: the
  sample means of a real statistic integrable under the sampled law converge almost surely to its
  mean.
* `Skeleton.countFreq_ruleMass_nonneg`, `Skeleton.countCharge_eq_chargePerNode_countFreq`,
  `Skeleton.countSystemSolution_eq_expectedCharge_countFreq` — at counts `N ≥ 0` the count
  frequencies are nonnegative; at every count vector and charge the per-visit charge is the charge
  per node of the count frequencies and the Neumann solve of the count system is their expected
  charge, junk values included.
* `Skeleton.ruleMass_pos_of_usedReaches` — a flow with root mass `𝟙_s` that is positive on the
  marked productions of every reached rule of positive mass carries positive mass at every rule
  reached from `s` along marked productions.

## Modeling decisions

* **Counts are data, not rows.** No object here forms a probability row from counts, and none
  installs one. The count matrix and the per-visit charge are statistics of a count vector,
  written directly as quotients by `N(R)`; the count system is solved in pricing coordinates;
  shares are read from counts by the share row `rowShareAt` at a state. No count is
  smoothed, floored or given a pseudocount.
* **The charge is a separate argument.** Every charge is a `G.ProdFun`; the skeleton's `cost` field
  is never read.
* **A corpus is indexed by `Fin size`.** Its derivations and provenance weights are families on
  `Fin size`, so a corpus is a plain value with no universe parameter and feeds every
  family-indexed object (`c.tree`). The provenance restriction on weights (fixed before any
  score, not computed from a pricing) is a hypothesis of the statements that use a corpus, not
  a field. `Corpus.ofSeq` takes the first `n` terms of a sequence of derivations and weights,
  so a sample path of the data model gives a growing corpus. The empty corpus (`size = 0`) is a
  value; statements needing a nonempty corpus ask `0 < c.size`.
* **Counts pass through the derivation counters.** `cnt(p)` sums the `derivProductionCount` and
  `cnt(R)` is `Σ_p cnt(p)` (the definition of a rule count by its productions). Counters are
  `ℝ≥0∞`-valued; each is read through `toReal`. JUNK VALUE: `toReal ⊤ = 0`, never reached on a
  complete derivation (`CountFlow.derivProductionCount_ne_top`).
* **Accumulated charge.** `accumulatedCharge γ` is the `derivTotalStat` of the `chargeStat γ` (the
  charge read through `ENNReal.ofReal`). JUNK VALUE: a negative charge value
  is read as `0`; on a charge positive on the productions a corpus applies nothing is lost. The
  subtree charge is the fringe total `derivFringeTotal` of it (the sum of the statistic
  over the subtrees rooted at the `S`-nodes).
* **Pieces.** On the cut skeleton the accumulated charge of the subtree at `u` is replaced by the
  accumulated charge of its piece (`Skeleton.piece`): the charge summed over the nodes reached from
  `u` without crossing a component boundary. The charge is read on the cut skeleton, whose
  productions are those of `G`, so a `G.ProdFun` is passed unchanged.
* **Pooled estimates.** `Γ̂(S) = Γ^Σ(S)/cnt(S)` pools numerator and denominator over the whole
  corpus. JUNK VALUE: `0` at an unvisited rule (Lean's `a / 0 = 0`). `Γ̂(p)` is the production
  charge at `Γ̂`, defined at every production; it is the intended value exactly when
  every rule `p` references is visited, otherwise the unvisited references contribute `0`.
* **Count system.** The count system and its Neumann solve (`Skeleton.countSystemSolution`,
  with its junk values) are those of `PricedGrammars.Pricing.CountSystem`. On the cut
  skeleton the same objects are read at `Condensation.cutGraph G` (same productions), with the
  root mass `Skeleton.cutRootMass`.
* **Anchoring** uses the `CountFlow.UsedReaches` along productions with `N > 0`, from
  some rule of positive root mass, so it covers every root mass, not only a single start.
* **Share map at counts.** At a rule with `N(R) > 0` it is `rowShareAt γ x R (N R)`; elsewhere it
  is `m⁰`. JUNK VALUE: `rowShareAt`'s `0` where `Σ_q N(q)·γ_x(q) = 0`. A rule with `N(R) < 0`
  (not a count vector) takes `m⁰`.
* **Frequency targets.** `frequencyRootMass f s = f(s) − Σ_q f(q)·c_q(s)`, and
  `frequencyTargetCounts f s = f/a_f`. JUNK VALUE: the counts are `0` when `a_f = 0`.
* **The data model is a predicate on a sequence of random derivations**: every draw has the given
  law and the draws are mutually independent (`HasLaw`, `iIndepFun`). The law `μ` is an
  argument, any measure on the derivations from the start; in pricing coordinates it is an
  output, such as a priced grammar's derivation law (`PricedGrammar.derivationMeasure`, junk
  zero measure off subcriticality). Tree weights are a deterministic sequence, so they are
  independent of the draws by construction.

## Scope

Objects, definitional lemmas, the statements listed above, and the closure of flow conservation
and anchoring under sums and under scaling by a constant (`c ≥ 0` for flow conservation, `c > 0`
for anchoring). Nothing here proves that the counts of a corpus conserve flow or are anchored,
that the powers of the count matrix are summable (spectral radius below one), that the solution
of the count system is positive, that the share map at counts is a closed share vector with the
stated support, that the pooled estimates converge, that a cut reading conserves flow on the cut
skeleton, that the cut law of a cut pricing is subcritical, or that a frequency target is
attainable. No estimator is built here.

## Tags

corpus, counts, subtree charge, pooled estimate, flow conservation, anchoring, count system,
share map, target, data model
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory ProbabilityTheory Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Count vectors, flow, anchoring -/

/-- Unfolding the rule mass. -/
@[simp]
lemma ruleMass_apply (N : G.ProdFun) (R : V) : G.ruleMass N R = ∑ p : G.Production R, N R p := rfl

/-- A function `N` on productions **conserves flow with root mass `a`**: it is nonnegative, the
root mass is nonnegative, and at every rule `N(R) = a(R) + Σ_q N(q)·c_q(R)`. -/
structure ConservesFlow (N : G.ProdFun) (a : V → ℝ) : Prop where
  /-- The count vector is nonnegative on every production. -/
  count_nonneg : ∀ R (p : G.Production R), 0 ≤ N R p
  /-- The root mass is nonnegative at every rule. -/
  root_nonneg : ∀ R, 0 ≤ a R
  /-- The balance at every rule: mass in the rule equals root mass plus counted inflow. -/
  balance : ∀ R, G.ruleMass N R = a R + G.countInflow N R

/-- A function `N` on productions is **anchored at the root mass `a`**: every rule with
`N(R) > 0` is reached from some rule `T` with `a(T) > 0` along a chain of productions with
`N > 0` (the `CountFlow.UsedReaches`). -/
def IsAnchored (N : G.ProdFun) (a : V → ℝ) : Prop :=
  ∀ R, 0 < G.ruleMass N R → ∃ T, 0 < a T ∧ CountFlow.UsedReaches G (fun T q => 0 < N T q) T R

/-! ### The share map at counts -/

/-- **The share map at counts** `𝔪_x[N]` at a charge `γ`, base shares `m⁰` and state `x`: at a
rule with `N(R) > 0` the share row `rowShareAt γ x R (N R)`, i.e.
`n_R·N(p)·γ_x(p) / Σ_q N(q)·γ_x(q)`; at every other rule the base shares `m⁰`. JUNK VALUE:
`rowShareAt`'s `0` where `Σ_q N(q)·γ_x(q) = 0`. -/
noncomputable def shareAtCounts (γ m0 : G.ProdFun) (x : V → ℝ) (N : G.ProdFun) : G.ProdFun :=
  fun R p => if 0 < G.ruleMass N R then G.rowShareAt γ x R (N R) p else m0 R p

/-- At a rule with positive mass the share map at counts is the share row of the counts. -/
lemma shareAtCounts_of_pos (γ m0 : G.ProdFun) (x : V → ℝ) (N : G.ProdFun) {R : V}
    (hR : 0 < G.ruleMass N R) (p : G.Production R) :
    G.shareAtCounts γ m0 x N R p = G.rowShareAt γ x R (N R) p := if_pos hR

/-- At a rule without positive mass the share map at counts is the base shares. -/
lemma shareAtCounts_of_not_pos (γ m0 : G.ProdFun) (x : V → ℝ) (N : G.ProdFun) {R : V}
    (hR : ¬ 0 < G.ruleMass N R) (p : G.Production R) :
    G.shareAtCounts γ m0 x N R p = m0 R p := if_neg hR

/-! ### Targets -/

/-- An **expected-count target**: a function on productions, strictly positive everywhere (the
same positivity condition as a positive charge). -/
def IsCountTarget (N : G.ProdFun) : Prop := G.IsPositiveCharge N

/-- A **frequency target**: a strictly positive function on productions summing to one over all
productions of all rules. -/
def IsFrequencyTarget (f : G.ProdFun) : Prop :=
  (∀ R (p : G.Production R), 0 < f R p) ∧ ∑ R : V, G.ruleMass f R = 1

/-- **The root mass of a frequency target** at the start `s`:
`a_f := f(s) − Σ_q f(q)·c_q(s)`. -/
def frequencyRootMass (f : G.ProdFun) (s : V) : ℝ := G.ruleMass f s - G.countInflow f s

/-- Unfolding the root mass of a frequency target. -/
lemma frequencyRootMass_eq (f : G.ProdFun) (s : V) :
    G.frequencyRootMass f s = G.ruleMass f s - G.countInflow f s := rfl

/-- **The counts of a frequency target** at the start `s`: `N := f / a_f`. JUNK VALUE: `0` when
`a_f = 0`. -/
noncomputable def frequencyTargetCounts (f : G.ProdFun) (s : V) : G.ProdFun :=
  fun R p => f R p / G.frequencyRootMass f s

/-- Unfolding the counts of a frequency target. -/
@[simp]
lemma frequencyTargetCounts_apply (f : G.ProdFun) (s : V) (R : V) (p : G.Production R) :
    G.frequencyTargetCounts f s R p = f R p / G.frequencyRootMass f s := rfl

/-! ### The count system solve and the cut root mass -/

section Decidable

variable [DecidableEq V]

/-- **The root mass on the cut skeleton** of a count vector `N` with root mass `a`:
`a_cut(R) := a(R) + Σ_q N(q)·c_q(R)` over the productions `q` of rules `T` whose component does not
contain `R` (the counted references crossing a component boundary). -/
noncomputable def cutRootMass (N : G.ProdFun) (a : V → ℝ) : V → ℝ :=
  fun R => a R + ∑ T : V, ∑ q : G.Production T,
    N T q * (if R ∈ Condensation.component G T then 0 else (G.mult T q R : ℝ))

/-- Unfolding the root mass on the cut skeleton. -/
lemma cutRootMass_apply (N : G.ProdFun) (a : V → ℝ) (R : V) :
    G.cutRootMass N a R = a R + ∑ T : V, ∑ q : G.Production T,
      N T q * (if R ∈ Condensation.component G T then 0 else (G.mult T q R : ℝ)) := rfl

end Decidable

/-! ### The data model -/

/-- **A data sample** from a law `μ` on the derivations from `s`: a sequence of random derivations
on a probability space `(Ω, P)`, each with law `μ`, mutually independent. -/
structure IsDataSample {Ω : Type*} [MeasurableSpace Ω] {s : V} (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (μ : Measure (G.Derivation s)) : Prop where
  /-- Every draw has law `μ`. -/
  hasLaw : ∀ i, HasLaw (τ i) μ P
  /-- The draws are mutually independent. -/
  indep : iIndepFun τ P

/-! ### Corpora -/

/-- A **corpus** from a start rule `s`: finitely many complete derivations from `s`, indexed by
`Fin size`, each with a strictly positive provenance weight. -/
structure Corpus (s : V) where
  /-- The number of derivations. -/
  size : ℕ
  /-- The derivations. -/
  tree : Fin size → G.Derivation s
  /-- The provenance weight of each derivation. -/
  weight : Fin size → ℝ
  /-- Every provenance weight is strictly positive. -/
  weight_pos : ∀ i, 0 < weight i

namespace Corpus

variable {G} {s : V}

/-- The **unweighted corpus** of a finite family of derivations: every weight is `1`. -/
def unweighted {n : ℕ} (τ : Fin n → G.Derivation s) : G.Corpus s where
  size := n
  tree := τ
  weight := fun _ => 1
  weight_pos := fun _ => one_pos

/-- The **corpus of the first `n` terms** of a sequence of derivations `τ` with a sequence of
strictly positive weights `ω`. -/
def ofSeq (τ : ℕ → G.Derivation s) (ω : ℕ → ℝ) (hω : ∀ i, 0 < ω i) (n : ℕ) : G.Corpus s where
  size := n
  tree := fun i => τ i
  weight := fun i => ω i
  weight_pos := fun i => hω i

/-- The size of the corpus of the first `n` terms is `n`. -/
@[simp]
lemma ofSeq_size (τ : ℕ → G.Derivation s) (ω : ℕ → ℝ) (hω : ∀ i, 0 < ω i) (n : ℕ) :
    (ofSeq τ ω hω n).size = n := rfl

/-- The derivations of the corpus of the first `n` terms. -/
@[simp]
lemma ofSeq_tree (τ : ℕ → G.Derivation s) (ω : ℕ → ℝ) (hω : ∀ i, 0 < ω i) (n : ℕ)
    (i : Fin n) : (ofSeq τ ω hω n).tree i = τ i := rfl

/-- The weights of the corpus of the first `n` terms. -/
@[simp]
lemma ofSeq_weight (τ : ℕ → G.Derivation s) (ω : ℕ → ℝ) (hω : ∀ i, 0 < ω i) (n : ℕ)
    (i : Fin n) : (ofSeq τ ω hω n).weight i = ω i := rfl

section Counts

variable [DecidableEq V]

/-- **The production counts** of a corpus: `cnt(p) := Σ_i ω_i·#{nodes of τ_i applying p}`, over
the `derivProductionCount`. -/
noncomputable def count (c : G.Corpus s) : G.ProdFun :=
  fun _ p => ∑ i, c.weight i * (DerivationLaw.derivProductionCount G p (c.tree i)).toReal

/-- Unfolding the production counts. -/
@[simp]
lemma count_apply (c : G.Corpus s) (R : V) (p : G.Production R) :
    c.count R p =
      ∑ i, c.weight i * (DerivationLaw.derivProductionCount G p (c.tree i)).toReal := rfl

/-- **The rule counts** of a corpus: `cnt(R) := Σ_{p ∈ R} cnt(p)`. -/
noncomputable def ruleCount (c : G.Corpus s) : V → ℝ := G.ruleMass c.count

/-- Unfolding the rule counts. -/
lemma ruleCount_apply (c : G.Corpus s) (R : V) : c.ruleCount R = ∑ p : G.Production R, c.count R p
    :=
  rfl

/-- A rule is **visited** by a corpus when its rule count is positive. -/
def IsVisited (c : G.Corpus s) (R : V) : Prop := 0 < c.ruleCount R

/-- **The total weight** `Σ_i ω_i` of a corpus. -/
def totalWeight (c : G.Corpus s) : ℝ := ∑ i, c.weight i

/-- **The root mass of a corpus**: the total weight at the start rule, `0` elsewhere. -/
noncomputable def rootMass (c : G.Corpus s) : V → ℝ := fun R => if R = s then c.totalWeight else 0

/-- Unfolding the root mass of a corpus. -/
lemma rootMass_apply (c : G.Corpus s) (R : V) :
    c.rootMass R = if R = s then c.totalWeight else 0 := rfl

end Counts

end Corpus

/-! ### Accumulated and pooled subtree charges -/

variable [DecidableEq V]

/-- Unfolding the accumulated piece charge. -/
lemma pieceAccumulatedCharge_apply (γ : G.ProdFun) (T : V) (w : G.Derivation T) :
    G.pieceAccumulatedCharge γ T w =
      DerivationLaw.derivTotalStat
        (DerivationLaw.chargeStat (G := Condensation.cutGraph G) γ) (G.piece w) := rfl

namespace Corpus

variable {G} {s : V}

/-- **The accumulated subtree charge** of a corpus at a rule `S`:
`Γ^Σ(S) := Σ_i ω_i·Σ_{S-nodes u of τ_i} (accumulated charge of the subtree at u)`, the
fringe total of the accumulated charge. JUNK VALUE: a negative charge `γ_p` enters as `0`. -/
noncomputable def subtreeCharge (c : G.Corpus s) (γ : G.ProdFun) : V → ℝ :=
  fun S => ∑ i, c.weight i *
    (DerivationLaw.derivFringeTotal (G.accumulatedCharge γ) S (c.tree i)).toReal

/-- Unfolding the accumulated subtree charge. -/
lemma subtreeCharge_apply (c : G.Corpus s) (γ : G.ProdFun) (S : V) :
    c.subtreeCharge γ S = ∑ i, c.weight i *
      (DerivationLaw.derivFringeTotal (G.accumulatedCharge γ) S (c.tree i)).toReal := rfl

/-- **The pooled subtree charge** `Γ̂(S) := Γ^Σ(S)/cnt(S)`, pooled over the whole corpus. JUNK
VALUE: `0` at an unvisited rule. -/
noncomputable def pooledCharge (c : G.Corpus s) (γ : G.ProdFun) : V → ℝ :=
  fun S => c.subtreeCharge γ S / c.ruleCount S

/-- Unfolding the pooled subtree charge. -/
lemma pooledCharge_apply (c : G.Corpus s) (γ : G.ProdFun) (S : V) :
    c.pooledCharge γ S = c.subtreeCharge γ S / c.ruleCount S := rfl

/-- **The pooled production charges** `Γ̂(p) := γ(p) + Σ_S c_p(S)·Γ̂(S)`, the production
charges at the pooled subtree charge. Unvisited references contribute `0` (the junk value of
`pooledCharge`). -/
noncomputable def pooledProdCharge (c : G.Corpus s) (γ : G.ProdFun) : G.ProdFun :=
  G.prodChargeFun γ (c.pooledCharge γ)

/-- Unfolding the pooled production charges. -/
lemma pooledProdCharge_apply (c : G.Corpus s) (γ : G.ProdFun) (R : V) (p : G.Production R) :
    c.pooledProdCharge γ R p = γ R p + ∑ S, (G.mult R p S : ℝ) * c.pooledCharge γ S := rfl

/-- **The piece charge** of a corpus at a rule `S`:
`Γ^{Σ,cut}(S) := Σ_i ω_i·Σ_{S-nodes u of τ_i} (charge summed over the subtree's piece at u)`. JUNK
VALUE: a negative charge `γ_p` enters as `0`. -/
noncomputable def pieceSubtreeCharge (c : G.Corpus s) (γ : G.ProdFun) : V → ℝ :=
  fun S => ∑ i, c.weight i *
    (DerivationLaw.derivFringeTotal (G.pieceAccumulatedCharge γ) S (c.tree i)).toReal

/-- Unfolding the piece charge. -/
lemma pieceSubtreeCharge_apply (c : G.Corpus s) (γ : G.ProdFun) (S : V) :
    c.pieceSubtreeCharge γ S = ∑ i, c.weight i *
      (DerivationLaw.derivFringeTotal (G.pieceAccumulatedCharge γ) S (c.tree i)).toReal := rfl

/-- **The pooled piece charge** `Γ̂^cut(S) := Γ^{Σ,cut}(S)/cnt(S)`. JUNK VALUE: `0` at an unvisited
rule. -/
noncomputable def piecePooledCharge (c : G.Corpus s) (γ : G.ProdFun) : V → ℝ :=
  fun S => c.pieceSubtreeCharge γ S / c.ruleCount S

/-- Unfolding the pooled piece charge. -/
lemma piecePooledCharge_apply (c : G.Corpus s) (γ : G.ProdFun) (S : V) :
    c.piecePooledCharge γ S = c.pieceSubtreeCharge γ S / c.ruleCount S := rfl

/-- **The pooled piece production charges** on the cut skeleton:
`Γ̂^cut(p) := γ(p) + Σ_{S in the class of R} c_p(S)·Γ̂^cut(S)`, the production charges of
the cut skeleton at the pooled piece charge. -/
noncomputable def piecePooledProdCharge (c : G.Corpus s) (γ : G.ProdFun) : G.ProdFun :=
  (Condensation.cutGraph G).prodChargeFun γ (c.piecePooledCharge γ)

/-- Unfolding the pooled piece production charges. -/
lemma piecePooledProdCharge_apply (c : G.Corpus s) (γ : G.ProdFun) (R : V) (p : G.Production R) :
    c.piecePooledProdCharge γ R p =
      γ R p + ∑ S, ((Condensation.cutGraph G).mult R p S : ℝ) * c.piecePooledCharge γ S := rfl

end Corpus

/-! ### The laws of the data model -/

namespace CutPricing

variable {G}

/-- The drawn rows of a cut pricing are a proper assignment on the full skeleton (they are the
output of a priced grammar with the same productions). -/
lemma drawnRows_isProperLaw (cp : G.CutPricing) : G.IsProperLaw cp.drawnRows :=
  cp.output_isProperLaw

end CutPricing

open Filter Topology in
/-- Under flow conservation, a rule referenced by a production of positive count has positive
mass. -/
theorem ruleMass_pos_of_conservesFlow {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {N : G.ProdFun} {a : V → ℝ}
    (hflow : G.ConservesFlow N a) {R : V} {p : G.Production R} {S : V} (hp : (0 : ℝ) < N R p)
    (hm : G.mult R p S ≠ (0 : ℕ)) : (0 : ℝ) < G.ruleMass N S := by
  have hterm : N R p ≤ N R p * (G.mult R p S : ℝ) :=
    le_mul_of_one_le_right hp.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  have hin : N R p * (G.mult R p S : ℝ) ≤ G.countInflow N S := by
    rw [countInflow_apply]
    have hnn : ∀ T (q : G.Production T), 0 ≤ N T q * (G.mult T q S : ℝ) := fun T q =>
      mul_nonneg (hflow.count_nonneg T q) (Nat.cast_nonneg _)
    calc N R p * (G.mult R p S : ℝ) ≤ ∑ q : G.Production R, N R q * (G.mult R q S : ℝ) :=
          Finset.single_le_sum (fun q _ => hnn R q) (Finset.mem_univ p)
      _ ≤ ∑ T : V, ∑ q : G.Production T, N T q * (G.mult T q S : ℝ) :=
          Finset.single_le_sum (f := fun T => ∑ q : G.Production T, N T q * (G.mult T q S : ℝ))
            (fun T _ => Finset.sum_nonneg fun q _ => hnn T q) (Finset.mem_univ R)
  rw [hflow.balance S]
  linarith [hflow.root_nonneg S]

/-- **A flow carries positive mass at every rule it reaches.** Let `N` conserve flow with root mass
`𝟙_s` and let `used` mark productions such that at every rule reached from `s` along marked
productions and carrying positive mass, each marked production has positive count. Then every rule
reached from `s` along marked productions carries positive mass. -/
theorem ruleMass_pos_of_usedReaches {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {used : (T : V) → G.Production T → Prop}
    {N : G.ProdFun} (hN : G.ConservesFlow N (Pi.single s 1))
    (hpos : ∀ R (p : G.Production R), CountFlow.UsedReaches G used s R → 0 < G.ruleMass N R →
      used R p → 0 < N R p)
    {R : V} (hR : CountFlow.UsedReaches G used s R) : 0 < G.ruleMass N R := by
  induction hR with
  | refl =>
    rw [hN.balance s, Pi.single_eq_same, countInflow_apply]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun T _ =>
      Finset.sum_nonneg fun q _ => mul_nonneg (hN.count_nonneg T q) (Nat.cast_nonneg _))
  | step h q hq hm ih => exact ruleMass_pos_of_conservesFlow hN (hpos _ q h ih hq) hm

open Filter Topology in
/-- The count matrix is the mean matrix of the relative frequencies `N(p)/N(R)`. -/
theorem countMatrix_eq_meanMatrix_countFreq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (N : G.ProdFun) : G.countMatrix N =
    G.meanMatrix (PricedGrammars.CountFlow.countFreq G N (G.ruleMass N)) := by
  funext R S
  rw [countMatrix_apply, meanMatrix_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [CountFlow.countFreq]
  split_ifs with h
  · rw [h, div_zero, zero_mul]
  · rw [div_mul_eq_mul_div]

open Filter Topology in
/-- The rule mass and the counted inflow scale with the counts: scaling the counts by `c` scales
both by `c`. -/
theorem ruleMass_countInflow_const_mul {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (N : G.ProdFun) (c : ℝ) (R : V) : G.ruleMass (fun
    R p ↦ c * N R p) R = c * G.ruleMass N R ∧ G.countInflow (fun R p ↦ c * N R p) R = c *
    G.countInflow N R := by
  refine ⟨by rw [ruleMass_apply, ruleMass_apply, Finset.mul_sum], ?_⟩
  rw [countInflow_apply, countInflow_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => mul_assoc _ _ _

open PricedGrammars.DerivationLaw in
/-- **Flow conservation adds.** The sum of two count vectors conserving flow with root masses `a`
and `a'` conserves flow with root mass `a + a'`. -/
theorem ConservesFlow.add {V : Type*} [Fintype V] {H : PricedGrammars.Skeleton V}
    {N N' : H.ProdFun} {a a' : V → ℝ} (h : H.ConservesFlow N a) (h' : H.ConservesFlow N' a') :
    H.ConservesFlow (fun R p ↦ N R p + N' R p) (a + a') := by
  refine ⟨fun R p => add_nonneg (h.count_nonneg R p) (h'.count_nonneg R p),
    fun R => add_nonneg (h.root_nonneg R) (h'.root_nonneg R), fun R => ?_⟩
  have e1 := h.balance R
  have e2 := h'.balance R
  simp only [ruleMass_apply, countInflow_apply, Pi.add_apply] at e1 e2 ⊢
  simp only [add_mul, Finset.sum_add_distrib]
  rw [e1, e2]
  ring

open PricedGrammars.DerivationLaw in
/-- **Anchoring adds.** The sum of two flow-conserving count vectors, each anchored at its root
mass, is anchored at the sum of the root masses. -/
theorem IsAnchored.add {V : Type*} [Fintype V] {H : PricedGrammars.Skeleton V}
    {N N' : H.ProdFun} {a a' : V → ℝ} (h : H.ConservesFlow N a) (ha : H.IsAnchored N a)
    (h' : H.ConservesFlow N' a') (ha' : H.IsAnchored N' a') : H.IsAnchored (fun R p ↦ N R p + N' R
    p) (a + a') := by
  intro R hR
  have hsplit : H.ruleMass (fun R p => N R p + N' R p) R = H.ruleMass N R + H.ruleMass N' R := by
    simp only [ruleMass_apply, Finset.sum_add_distrib]
  rw [hsplit] at hR
  by_cases h1 : 0 < H.ruleMass N R
  · obtain ⟨T, hT, hreach⟩ := ha R h1
    exact ⟨T, add_pos_of_pos_of_nonneg hT (h'.root_nonneg T), hreach.mono fun U q hq =>
      add_pos_of_pos_of_nonneg hq (h'.count_nonneg U q)⟩
  · have h2 : 0 < H.ruleMass N' R := by
      have := not_lt.mp h1
      linarith
    obtain ⟨T, hT, hreach⟩ := ha' R h2
    exact ⟨T, add_pos_of_nonneg_of_pos (h.root_nonneg T) hT, hreach.mono fun U q hq =>
      add_pos_of_nonneg_of_pos (h.count_nonneg U q) hq⟩

/-- **Flow scales.** A count vector conserving flow with root mass `a`, scaled by `c ≥ 0`,
conserves flow with root mass `c • a`. -/
theorem ConservesFlow.const_mul {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} {N : H.ProdFun} {a : V → ℝ}
    (h : H.ConservesFlow N a) {c : ℝ} (hc : (0 : ℝ) ≤ c) : H.ConservesFlow (fun R p ↦ c * N R p) (c
    • a) := by
  refine ⟨fun R p => mul_nonneg hc (h.count_nonneg R p),
    fun R => mul_nonneg hc (h.root_nonneg R), fun R => ?_⟩
  have e := h.balance R
  simp only [ruleMass_apply, countInflow_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
  simp only [← Finset.mul_sum, mul_assoc, e]
  ring

/-- **Anchoring scales.** A count vector anchored at the root mass `a`, scaled by `c > 0`, is
anchored at `c • a`. -/
theorem IsAnchored.const_mul {V : Type*} [Fintype V] {H : PricedGrammars.Skeleton V}
    {N : H.ProdFun} {a : V → ℝ} (h : H.IsAnchored N a) {c : ℝ} (hc : (0 : ℝ) < c) : H.IsAnchored
    (fun R p ↦ c * N R p) (c • a) := by
  intro R hR
  have hR' : 0 < H.ruleMass N R := by
    rw [ruleMass_apply, ← Finset.mul_sum] at hR
    exact pos_of_mul_pos_right hR hc.le
  obtain ⟨T, hT, hreach⟩ := h R hR'
  exact ⟨T, by simpa [smul_eq_mul] using mul_pos hc hT,
    hreach.mono fun U q hq => mul_pos hc hq⟩

end Skeleton

namespace Skeleton

variable {V : Type} [Fintype V] {G : Skeleton V} {s : V}

open Filter Topology in
/-- **The strong law along a data sample.** Along independent draws `τ_0, τ_1, …` of a law `μ`
on the derivations from `s`, the sample means of a `μ`-integrable real statistic `f` converge
almost surely to `𝔼_μ f`. -/
theorem IsDataSample.ae_tendsto_integral {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {τs : ℕ → Ω → G.Derivation s} {μ : Measure (G.Derivation s)} (h : G.IsDataSample Pr τs μ)
    {f : G.Derivation s → ℝ} (hf : Integrable f μ) :
    ∀ᵐ o ∂Pr, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (τs i o)) / (n : ℝ)) atTop
      (𝓝 (∫ τ, f τ ∂μ)) := by
  have hfm : Measurable f := Measurable.of_discrete
  have hfs : AEStronglyMeasurable f μ := hfm.stronglyMeasurable.aestronglyMeasurable
  have hid : ∀ i, IdentDistrib (τs i) (τs 0) Pr Pr := fun i =>
    ⟨(h.hasLaw i).aemeasurable, (h.hasLaw 0).aemeasurable,
      by rw [(h.hasLaw i).map_eq, (h.hasLaw 0).map_eq]⟩
  have hint : Integrable (f ∘ τs 0) Pr := by
    rw [← (h.hasLaw 0).map_eq] at hf
    exact (integrable_map_measure hf.1 (h.hasLaw 0).aemeasurable).mp hf
  have hmean : ∫ o, (f ∘ τs 0) o ∂Pr = ∫ τ, f τ ∂μ := (h.hasLaw 0).integral_comp hfs
  have hSL := strong_law_ae_real (fun i => f ∘ τs i) hint
    (fun i j hij => (h.indep.indepFun hij).comp hfm hfm) (fun i => (hid i).comp hfm)
  rw [hmean] at hSL
  exact hSL

end Skeleton

namespace DerivationLaw

/-! ### The strong law for per-tree statistics -/

open Filter Topology

universe u

variable {V : Type u} [Fintype V] {G : Skeleton V}

/-- **The corpus average of one per-tree statistic.** For an i.i.d. corpus of
complete derivations and any `ℝ≥0∞`-valued statistic of finite expectation, the
sample means converge almost surely to that expectation. -/
theorem tendsto_derivStat_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : V} (p : PMF (G.Derivation R)) (W : ℕ → Ω → G.Derivation R)
    (hlaw : ∀ i, HasLaw (W i) p.toMeasure P) (hindep : iIndepFun W P)
    (χ : G.Derivation R → ℝ≥0∞) (hχ : PMF.expect p χ ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        (∑ i ∈ Finset.range n, (χ (W i ω)).toReal) / n)
      atTop (𝓝 (PMF.expect p χ).toReal) := by
  set g : G.Derivation R → ℝ := fun w => (χ w).toReal with hg
  have hgm : Measurable g := Measurable.of_discrete
  have hgs : AEStronglyMeasurable g p.toMeasure :=
    hgm.stronglyMeasurable.aestronglyMeasurable
  set X : ℕ → Ω → ℝ := fun i => g ∘ W i with hX
  have hidW : ∀ i, IdentDistrib (W i) (W 0) P P := fun i =>
    ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable,
      by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩
  have hint : Integrable (X 0) P := by
    have h0 : Integrable g p.toMeasure := PMF.integrable_toReal p χ hχ
    rw [← (hlaw 0).map_eq] at h0
    exact (integrable_map_measure h0.1 (hlaw 0).aemeasurable).mp h0
  have hmean : P[X 0] = (PMF.expect p χ).toReal := by
    rw [hX, (hlaw 0).integral_comp hgs]
    exact PMF.integral_toReal p χ hχ
  have hSL := strong_law_ae_real X hint
    (fun i j hij => (hindep.indepFun hij).comp hgm hgm)
    (fun i => (hidW i).comp hgm)
  rw [hmean] at hSL
  exact hSL

end DerivationLaw

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The count frequencies of counts `N ≥ 0` are nonnegative. -/
theorem countFreq_ruleMass_nonneg {N : G.ProdFun} (hN : ∀ R p, 0 ≤ N R p) (R : V)
    (p : G.Production R) :
    0 ≤ CountFlow.countFreq G N (G.ruleMass N) R p := by
  rw [CountFlow.countFreq]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hN R p) (Finset.sum_nonneg fun q _ => hN R q)

/-- **The per-visit charge is the charge per node of the count frequencies**: on a finite skeleton,
`Σ_p N(p)·γ(p)/N(R) = Σ_p (N(p)/N(R))·γ(p)`, both `0` at a rule of zero mass. -/
theorem countCharge_eq_chargePerNode_countFreq (γ N : G.ProdFun) :
    G.countCharge γ N = G.chargePerNode γ (CountFlow.countFreq G N (G.ruleMass N)) := by
  funext R
  rw [countCharge_apply, chargePerNode_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [CountFlow.countFreq]
  split_ifs with h
  · rw [h, div_zero, zero_mul]
  · rw [div_mul_eq_mul_div]

/-- **The count system's Neumann solve is the expected charge of the count frequencies**: on a
finite skeleton, `Σ_k M_N^k d_N` is the expected charge of the count frequencies `N(p)/N(R)`, at
every count vector and every charge, junk values included. -/
theorem countSystemSolution_eq_expectedCharge_countFreq [DecidableEq V] (γ N : G.ProdFun) :
    G.countSystemSolution γ N =
      G.expectedCharge γ (CountFlow.countFreq G N (G.ruleMass N)) := by
  rw [countSystemSolution, expectedCharge, countMatrix_eq_meanMatrix_countFreq,
    countCharge_eq_chargePerNode_countFreq]

/-- **A flow that is not anchored circulates on a cycle its root does not reach.** For a count
vector `N` that conserves flow with root mass `a` and is not anchored at `a`, some rule of positive
mass lies on a cycle of productions `N` uses and is reached from no rule of positive root mass
through productions `N` uses. -/
theorem ConservesFlow.exists_cycle_of_not_isAnchored {N : G.ProdFun} {a : V → ℝ}
    (h : G.ConservesFlow N a) (hna : ¬ G.IsAnchored N a) :
    ∃ R, 0 < G.ruleMass N R ∧
      (∀ T, 0 < a T → ¬ CountFlow.UsedReaches G (fun T q => 0 < N T q) T R) ∧
      ∃ S, ∃ q : G.Production S, 0 < N S q ∧ G.mult S q R ≠ 0 ∧
        CountFlow.UsedReaches G (fun T q => 0 < N T q) R S := by
  classical
  set used : (T : V) → G.Production T → Prop := fun T q => 0 < N T q
  let U : V → Prop := fun R =>
    0 < G.ruleMass N R ∧ ∀ T, 0 < a T → ¬ CountFlow.UsedReaches G used T R
  have hpred : ∀ R : {R // U R}, ∃ S : {R // U R}, ∃ q : G.Production S.1,
      0 < N S q ∧ G.mult S q R ≠ 0 := by
    rintro ⟨R, hR, hreach⟩
    have ha : a R = 0 := le_antisymm (not_lt.1 fun h0 => hreach R h0 .refl) (h.root_nonneg R)
    have hin : 0 < G.countInflow N R := by
      have := h.balance R
      rw [ha, zero_add] at this
      exact this ▸ hR
    rw [countInflow_apply] at hin
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hin.ne'
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    have hN : 0 < N S q := (h.count_nonneg S q).lt_of_ne' (left_ne_zero_of_mul hq)
    have hc : G.mult S q R ≠ 0 := fun h0 => hq (by rw [h0, Nat.cast_zero, mul_zero])
    refine ⟨⟨S, ?_, fun T hT hTS => hreach T hT (hTS.step q hN hc)⟩, q, hN, hc⟩
    rw [ruleMass_apply]
    exact hN.trans_le (Finset.single_le_sum (fun p _ => h.count_nonneg S p) (Finset.mem_univ q))
  choose f q hq hc using hpred
  obtain ⟨R₀⟩ : Nonempty {R // U R} := by
    simp only [IsAnchored, not_forall, not_exists, not_and] at hna
    obtain ⟨R, hR, hR'⟩ := hna
    exact ⟨⟨R, hR, hR'⟩⟩
  have hiter : ∀ (n : ℕ) (R : {R // U R}), CountFlow.UsedReaches G used (f^[n] R).1 R.1 := by
    intro n
    induction n with
    | zero => exact fun R => .refl
    | succ n ih => exact fun R => (ih (f R)).step (q R) (hq R) (hc R)
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] R₀
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hf.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  set R := f^[i] R₀ with hRdef
  have hper : f^[n] (f R) = R := by
    rw [← Function.iterate_succ_apply, hRdef, ← Function.iterate_add_apply]
    exact (congrArg (fun k => f^[k] R₀) (by omega)).trans hf.symm
  refine ⟨R, R.2.1, R.2.2, f R, q R, hq R, hc R, ?_⟩
  have := hiter n (f R)
  rwa [hper] at this

end Skeleton

end PricedGrammars
