/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.DerivationLaw.BranchingProcess.Census
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMass
public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
public import PricedGrammars.DerivationLaw.Moments.ChargedDerivationReward
public import PricedGrammars.DerivationLaw.Moments.ProductionAverages
public import PricedGrammars.Pricing.ComponentSystems
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.DerivationLaw.BranchingProcess.GradedStrata
import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.Variance

/-!
# The law read off the priced rows, and what is measured on it

A priced grammar outputs rows `P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))`. This file names the derivation law
those rows define and the quantities measured on it: the productions a derivation applies and the
rules its nodes carry, a real statistic summed along a derivation, the probability of a derivation,
the derivation measure, the expected visits, the expected applications, the mean of a statistic, the
Shannon entropy and diversity of the law, and — written at a state — the share
averages and gaps of a rule, the share moments, Lehmer means and row generating function and the
least output. The row entropy and the entropy ledger are defined in `DerivationEntropy`.

## Main definitions

* `Skeleton.Derivation.uses`, `Skeleton.Derivation.labels` — the multiset of
  productions applied in a derivation and the multiset of rules carried by its nodes.
* `Skeleton.Derivation.useCount`, `Skeleton.Derivation.visitCount` — how often
  a production is applied, how many nodes carry a rule.
* `Skeleton.Derivation.pathStat`, `Skeleton.Derivation.prob` — `X^f(τ)`, the sum
  of a signed statistic over the applications of `τ`, and `P(τ)`, the product of the rows over
  them.
* `Skeleton.rowsLaw` — the offspring law whose rows are a proper assignment.
* `Skeleton.derivationMeasure` — the law of the derivations from a start.
* `Skeleton.expectedVisits`, `Skeleton.expectedUses`, `Skeleton.statMean` —
  `v_s(R)`, `t_s(p)` and `𝔼[X^f_s]` under that law.
* `Skeleton.derivationEntropy`, `Skeleton.derivationDiversity` — `H(s)` and
  `eff(s) = exp H(s)`.
* `Skeleton.shareAvg`, `Skeleton.shareGap` — `ū^m_R(g) = n_R⁻¹·Σ_p m_p·g(p)` and
  `Gap^m_R(g) = ū^m_R(g) − ⟨g⟩_R` at `(γ, m, Γ̄)`.
* `Skeleton.shareMoment`, `Skeleton.shareLehmer`, `Skeleton.rowGen` —
  `mom^m_ξ(R) = ū^m_R(γ_{Γ̄}^ξ)`, `L^m_ξ = mom^m_ξ/mom^m_{ξ−1}`, `ψ^m_R(ξ) = ln mom^m_ξ(R)` (real
  `ξ`).
* `Skeleton.leastOutput` — `P_min = min_{R,p} P(p|R)`.
* `Skeleton.PricedGrammar.law` and the `PricedGrammar` readings of the law-level objects.
  The row entropy `Skeleton.rowEntropy`
  (`H_R = ln(n_R/Γ̄(R)) + Σ_p P(p|R)·ln γ_{Γ̄}(p) − Σ_p P(p|R)·ln m_p`), the entropy ledger
  `Skeleton.entropyLedger` (`H(·) = Σ_k M^k H_·`) and the entropy reading
  `Skeleton.PricedGrammar.derivationEntropy` are defined in `DerivationEntropy`.
* `Skeleton.accumulatedCharge`, `Skeleton.pieceAccumulatedCharge` — the charge `γ`
  summed over the nodes of a derivation, and over the nodes of its piece on the cut skeleton
  (`Condensation.cutGraph`), both read through `ENNReal.ofReal` (JUNK VALUE: a negative charge
  value is read as `0`).

## Main results

Only definitional lemmas: the recursion equations of `uses` and `labels`, unfolding equations, the
recursion equations of the statistic and the likelihood at a node
(`Skeleton.Derivation.pathStat_node`, `Skeleton.Derivation.prob_node`) with the nonnegativity of the
likelihood at nonnegative rows, the number of applications is `nodeCount`, and the rows of a priced
grammar are a proper assignment (the well-typedness of `PricedGrammar.law`, from the row sum and
nonnegativity of the charged rows, `Skeleton.sum_chargedPAtShares` and
`Skeleton.chargedPAtShares_nonneg` of `ChargedAtShares`). Three further readings identify `rowsLaw`
with the constructions: `Skeleton.rowsLaw_eq_ofAssignment` (it is the offspring law of the
assignment), `Skeleton.rowsLaw_productionLaw_apply` and `Skeleton.weight_rowsLaw` (the weight it
gives a production is the row's value, the weight it gives a derivation is `P(τ)`).

Beyond those:

* `Skeleton.Derivation.log_prob_sub_log_prob_eq_sum` — the log of a probability ratio of a
  derivation is the use-count sum of the row log ratios, at rows positive at every production the
  derivation applies.
* `Skeleton.ae_mem_and_prob_pos_cond` — the law of proper subcritical rows conditioned on a set
  lives on the set, at derivations of positive probability.
* `Skeleton.toReal_derivationMeasure_eq_tsum_indicator` — proper subcritical rows: the mass of a
  set of derivations, read in `ℝ`, is the sum of their probabilities.
* `Skeleton.Derivation.card_filter_uses_node` — the applications satisfying a predicate
  at a node: one if the root's does, plus those of the children.
* `Skeleton.pathStat_sub`, `Skeleton.ChargeStatistic.pathStat_nonneg` — the total of a
  difference of statistics is the difference of the totals, and a nonnegative statistic has a
  nonnegative total.
* `Skeleton.prodProb_rowsLaw`, `Skeleton.meanMatrix_prodProb_rowsLaw`,
  `Skeleton.PricedGrammar.prodProb_law`,
  `Skeleton.PricedGrammar.meanMatrix_prodProb_law` — the offspring probabilities of the
  law of a proper assignment are the rows themselves, and its mean matrix is the mean matrix of
  the rows; at a priced grammar, the output rows and the priced mean matrix.
* `Skeleton.pricedAvg_pricingOutput_prodChargeFun_mul` — **the ladder**
  `⟨γ_{Γ̄}·g⟩_R = Γ̄(R)·ū^m_R(g)`: against the pricing output, multiplying by the production charge
  turns a priced average into the share average scaled by `Γ̄(R)`. Only the nonvanishing
  of the production charges is used.
* `EntropyLedger.prob_eq_treeProb` — the likelihood of a derivation read through the multiset of
  its applications is the recursive product down the derivation, with
  `EntropyLedger.prob_nonneg`, `EntropyLedger.prob_le_one` and
  `EntropyLedger.negMulLog_prob_nonneg` the range of the likelihood and of its entropy integrand
  at proper rows.
* `RootConditioning.prob_pos` — the likelihood of a derivation is positive at a strictly positive
  row
  assignment.
* `RootConditioning.derivationMeasure_singleton`, `RootConditioning.measure_rootApplies` — at a
  subcritical
  proper assignment, the mass the derivation law gives one derivation is its likelihood, and the
  mass it gives the event that the root applies a fixed production is that production's row
  entry.
* `RootConditioning.cond_apply_node`, `RootConditioning.cond_apply_of_not_mem` — the law conditioned
  on that event gives, at proper, strictly positive, subcritical rows, a derivation of the event the
  product of the likelihoods of the sub-derivations hanging below the root, and it gives no mass off
  the event.
* `Skeleton.Derivation.fst_mem_of_mem_uses` — the productions a derivation applies belong
  to rules of every reference-closed set containing its root.
* `Skeleton.Derivation.mul_nodeCount_le_pathStat`,
  `Skeleton.Derivation.pathStat_le_mul_nodeCount` — the accumulated charge against the
  size; `Skeleton.Derivation.pathStat_unitCharge` — the accumulated unit charge is the
  node count.
* `Skeleton.derivationMeasure_singleton_ne_zero` — a proper, strictly positive, subcritical law
  charges every derivation.
* `Skeleton.isSubcritical_rowsLaw_of_ne_zero`,
  `Skeleton.isProbabilityMeasure_derivationMeasure_of_ne_zero` — a derivation law that
  charges some set is the law of subcritical rows, and is then a probability law from every rule.
* `Skeleton.Derivation.log_prob_eq_sum` — when every production a derivation applies has
  a positive row, `ln P(τ)` is the use-count sum of the logarithms of the rows.
* `Skeleton.Derivation.prob_pos_of_useCount`,
  `Skeleton.Derivation.pos_of_prob_pos` — at nonnegative rows (for the converse), a
  derivation has positive likelihood exactly when every production it applies has a positive row.
* `Skeleton.exists_prob_pos_of_derivationMeasure_pos`,
  `Skeleton.derivationMeasure_pos_of_mem` — at proper subcritical rows, a set of
  derivations of positive mass holds a derivation of positive likelihood, and a set holding a
  derivation whose applied productions all have positive rows has positive mass.
* `Skeleton.prob_congr_of_closed`, `Skeleton.derivationMeasure_congr_of_closed` — two row
  assignments agreeing on a set closed under the references of its nonzero rows give every
  derivation from that set the same likelihood, and (proper and subcritical) the same law.
* `Skeleton.tsum_prob_eq_one`, `SizeEquipartition.derivationMeasure_eq_tsum` — at proper
  subcritical rows the likelihoods of the derivations from a start sum to one, and the mass of a
  set of derivations is the sum of their likelihoods.
* `Skeleton.one_le_derivationDiversity` — the diversity is at least one at proper rows.
* `Skeleton.PricedGrammar.lintegral_eq_sum_setLIntegral_rootApplies` — the mean of `f` over the
  derivations from `R` under a priced grammar is the sum over the productions `p` of `R` of its mean
  on the event that the root applies `p`.
* `NaturalDomain.pathStat_mono`, `NaturalDomain.pathStat_add_sum_smul` —
  the score `X^θ(τ)` of a derivation is monotone in the table `θ` and affine along a slice
  `θ + Σ_i l_i • f_i`.
* `NaturalDomain.exists_plug` — on a productive skeleton, when `s` reaches `R`, a map from the
  derivations from `R` into those from `s` that keeps every score difference.
* `Skeleton.sum_sum_mul_of_isProperLaw` — on a skeleton, at proper rows `Q`,
  `Σ_R Σ_p v(R)·Q(p|R) = Σ_R v(R)` for every real vector `v`.

## Modeling decisions

* **Laws are outputs.** The only law formed here is `rowsLaw Q hQ`, whose row at `R` is `Q(·|R)`
  itself; it is instantiated at the output of a priced grammar (`PricedGrammar.law`), at the
  rows a later module draws, or at an external law read by the chart. No row is reweighted,
  tilted, mixed, floored, normalised or totalised: `rowsLaw` takes the proof that `Q` is a
  proper assignment (`IsProperLaw` of the pricing module) as an argument, so there is no
  substitute row.
* **A derivation is read through its applications.** `uses τ` is the multiset of productions
  `⟨R, p⟩` applied at the nodes of `τ`; the statistic `X^f(τ)` is the sum of `f` over it and
  `P(τ)` the product of `Q` over it. `labels τ` is the
  multiset of rules of all nodes, leaves included, so `visitCount R τ` counts every node carrying
  `R`.
* **The derivation measure.** `derivationMeasure Q hQ s` is the `derivPMF` of `rowsLaw Q hQ`
  as a measure on the discrete σ-algebra of the corpus module (`Corpus`).
  JUNK VALUE: the zero measure when `rowsLaw Q hQ` is not subcritical (`IsSubcritical`).
* **Expectations.** `expectedVisits` and `expectedUses` are the `toReal` of lower integrals of
  counts. JUNK VALUE: `0` when the lower integral is `∞`, and `0` under the zero measure.
  `statMean` is the Bochner integral of a signed statistic. JUNK VALUE: `0` when the statistic is
  not integrable.
* **Entropy of the law.** `derivationEntropy Q s = Σ'_τ −P(τ)·ln P(τ)` over all derivations from
  `s`, a real `tsum`. JUNK VALUE: `0` when the family is not summable (Lean's `tsum`).
  `derivationDiversity` is its exponential and inherits that junk value as `1`.
* **Row objects at a state.** The share average, gap, moments, Lehmer means, generating
  function, row entropy and ledger take the charge `γ`, the shares `m` and a candidate
  state `x` and read the production charges `γ_x = prodChargeFun γ x` and the
  output `P = pricingOutput γ m x` of the sibling pricing module. The priced average, variance and
  covariance are the `pricedAvg` and `pricedCov` at `P`; the conditional mean and the row
  sources are the `prodCharge`, `Skeleton.varSource` and `covSource`; the size of a
  derivation is the `nodeCount`.
* **Division, logarithm and power conventions.** `shareAvg` divides by `n_R`;
  `shareLehmer` divides by `mom^m_{ξ−1}` (`0` where it vanishes); `rowGen` and `rowEntropy` use
  `Real.log` (`log 0 = 0`, `log x = log |x|`); `shareMoment` uses the real power `γ_{Γ̄}^ξ` (Lean's
  `rpow`, which at a negative base is not the analytic power; the production charges are positive at
  a priced grammar, a theorem).
* **The least output** is the `leastCharge` of the output assignment, the minimum over
  all productions of the skeleton; it needs at least one production (`Nonempty` instance).
* **The ledger** is the `Matrix.neumannSolve` of the mean matrix and the row entropy.
  JUNK VALUE: `0` at every coordinate whose series is not summable.
* **Counting a production.** `useCount` compares productions with classical decidable equality
  (the production types carry no decidable equality).

## Scope

Objects, definitional lemmas, the two readings of the likelihood, the masses the derivation law
gives a single derivation and a root production, the size bounds on an accumulated charge, the
reading back of subcriticality from a derivation law that charges some set, the logarithm of the
likelihood as a use-count sum, the positivity of a likelihood and of the mass of a set, the order
and affine structure of the score in the table, the plugging of derivations into a context
(which needs a productive skeleton), and the row-sum identity of proper rows. Nothing
here proves that a derivation law is subcritical at a priced grammar — subcriticality, or a nonzero
derivation law, is a hypothesis of every mass statement here — that the expected visits solve
`v = 𝟙_s + Mᵀ·v` or are finite, that the expected applications factor through the visits, that
the mean of a statistic solves its linear system, that the row entropy is the Shannon entropy of the
row, that the ledger equals the derivation entropy, or any bound on the share gap, moments or Lehmer
means. Beyond the almost-sure statement on an arbitrary set, the conditioned law is measured only
at the root and only at a single production.

## Tags

derivation law, priced rows, visitation, statistic, entropy, diversity, share average
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### Reading a derivation -/

namespace Derivation

variable {G : Skeleton V}

/-- **The applications of a derivation**: the multiset of productions `⟨R, p⟩` applied at its
nodes, one entry per application node. -/
def uses : ∀ {R : V}, G.Derivation R → Multiset (Σ T : V, G.Production T)
  | R, .node p ch => ⟨R, p⟩ ::ₘ ∑ c : Σ S : V, Fin (G.mult R p S), uses (ch c.1 c.2)

/-- **The labels of a derivation**: the multiset of rules carried by its nodes, one entry per
node, leaves included. -/
def labels : ∀ {R : V}, G.Derivation R → Multiset V
  | R, .node p ch => R ::ₘ ∑ c : Σ S : V, Fin (G.mult R p S), labels (ch c.1 c.2)

/-- The applications at a node: its own production and those of its children. -/
@[simp]
lemma uses_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).uses =
      ⟨R, p⟩ ::ₘ ∑ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).uses :=
  rfl

/-- The labels at a node: its own rule and those of its children. -/
@[simp]
lemma labels_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).labels =
      R ::ₘ ∑ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).labels :=
  rfl

/-- The number of applications of a derivation is the `nodeCount`, the size `|τ|`. -/
lemma card_uses {R : V} (τ : G.Derivation R) :
    Multiset.card τ.uses = DerivationLaw.nodeCount τ := by
  induction τ with
  | node p ch ih =>
    simp only [uses_node, Multiset.card_cons, Multiset.card_sum, ih, DerivationLaw.nodeCount,
      add_comm]

/-- **The applications satisfying a predicate at a node**: one if the root's does, plus those of
the children. -/
theorem card_filter_uses_node
    {W : Type*} [Fintype W] {H : Skeleton W} (p : (Σ y : W, H.Production y) → Prop)
    [DecidablePred p] {x : W}
    (e : H.Production x) (ch : ∀ y, Fin (H.mult x e y) → H.Derivation y) :
    Multiset.card ((Derivation.node e ch).uses.filter p) = (if p ⟨x, e⟩ then 1 else 0) +
      ∑ z : Σ y, Fin (H.mult x e y), Multiset.card ((ch z.1 z.2).uses.filter p) := by
  rw [Derivation.uses_node, Multiset.filter_cons, Multiset.card_add]
  congr 1
  · split_ifs <;> rfl
  · rw [← Multiset.countP_eq_card_filter, ← Multiset.coe_countPAddMonoidHom, map_sum]
    simp only [Multiset.coe_countPAddMonoidHom, Multiset.countP_eq_card_filter]

/-- **The number of nodes carrying a rule** `S` in a derivation, leaves included. -/
def visitCount [DecidableEq V] (S : V) {R : V} (τ : G.Derivation R) : ℕ :=
  τ.labels.count S

open scoped Classical in
/-- **The number of applications of a production** `q = ⟨T, p⟩` in a derivation (equality of
productions decided classically). -/
noncomputable def useCount (q : Σ T : V, G.Production T) {R : V} (τ : G.Derivation R) : ℕ :=
  τ.uses.count q

/-- **The statistic** `X^f(τ) = Σ_{u ∈ τ} f(p_u)`: a real, possibly signed, production function
summed over the applications of a derivation. The size is `f ≡ 1`, the accumulated charge
`f = γ`. -/
def pathStat (f : G.ProdFun) {R : V} (τ : G.Derivation R) : ℝ :=
  (τ.uses.map fun q => f q.1 q.2).sum

/-- **The probability of a derivation** under rows `Q`: `P(τ) = Π_{u ∈ τ} Q(p_u | R_u)`, the
product of the rows over the applications. -/
def prob (Q : G.ProdFun) {R : V} (τ : G.Derivation R) : ℝ :=
  (τ.uses.map fun q => Q q.1 q.2).prod

/-- Unfolding the statistic. -/
lemma pathStat_eq (f : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.pathStat f = (τ.uses.map fun q => f q.1 q.2).sum := rfl

/-- Unfolding the probability of a derivation. -/
lemma prob_eq (Q : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.prob Q = (τ.uses.map fun q => Q q.1 q.2).prod := rfl

/-- The total of a statistic over the applications of a node is the production's own value plus
the totals of its offspring. -/
lemma pathStat_node (f : G.ProdFun) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Skeleton.Derivation.node p ch).pathStat f
      = f R p + ∑ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).pathStat f := by
  classical
  have hsum : ∀ s : Finset (Σ S : V, Fin (G.mult R p S)),
      (((∑ c ∈ s, (ch c.1 c.2).uses).map fun q => f q.1 q.2).sum)
        = ∑ c ∈ s, ((ch c.1 c.2).uses.map fun q => f q.1 q.2).sum := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
  rw [Skeleton.Derivation.pathStat_eq, Skeleton.Derivation.uses_node,
    Multiset.map_cons, Multiset.sum_cons]
  exact congrArg (fun x : ℝ => f R p + x) (hsum Finset.univ)

/-- The likelihood of a derivation at a node is its production's value times the likelihoods of
its offspring. -/
lemma prob_node (Q : G.ProdFun) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Skeleton.Derivation.node p ch).prob Q
      = Q R p * ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob Q := by
  classical
  have hprod : ∀ s : Finset (Σ S : V, Fin (G.mult R p S)),
      (((∑ c ∈ s, (ch c.1 c.2).uses).map fun q => Q q.1 q.2).prod)
        = ∏ c ∈ s, ((ch c.1 c.2).uses.map fun q => Q q.1 q.2).prod := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]
  rw [Skeleton.Derivation.prob_eq, Skeleton.Derivation.uses_node,
    Multiset.map_cons, Multiset.prod_cons]
  exact congrArg (fun x : ℝ => Q R p * x) (hprod Finset.univ)

/-- A nonnegative assignment gives every derivation a nonnegative likelihood. -/
lemma prob_nonneg {Q : G.ProdFun} (hQ : ∀ (T : V) (q : G.Production T), 0 ≤ Q T q) {R : V}
    (τ : G.Derivation R) : 0 ≤ τ.prob Q := by
  rw [Skeleton.Derivation.prob_eq]
  refine Multiset.prod_nonneg fun x hx => ?_
  obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hx
  exact hQ q.1 q.2

/-- **A derivation of positive probability applies only productions of nonzero probability.** -/
theorem ne_zero_of_prob_pos {P : G.ProdFun} {R : V} {τ : G.Derivation R}
    (h : 0 < τ.prob P) : ∀ q ∈ τ.uses, P q.1 q.2 ≠ 0 := by
  intro q hq h0
  have : τ.prob P = 0 := by
    rw [Derivation.prob_eq]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨q, hq, h0⟩)
  exact h.ne' this

/-- A derivation of nonzero probability applies no production of zero row. -/
theorem row_ne_zero_of_prob_ne_zero {Q : G.ProdFun} {R : V} {τ : G.Derivation R}
    (h : τ.prob Q ≠ 0) : ∀ q ∈ τ.uses, Q q.1 q.2 ≠ 0 := by
  intro q hq hzero
  apply h
  rw [Derivation.prob_eq]
  exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨q, hq, hzero⟩)

/-- **The productions a derivation applies belong to its reach.** If a set of rules contains the
root of a derivation and is closed under the references of its rules, every production the
derivation applies is a production of one of its rules. -/
theorem fst_mem_of_mem_uses {D : Set V}
    (hD : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ 0 → S ∈ D) {T : V}
    (τ : G.Derivation T) (hT : T ∈ D) : ∀ u ∈ τ.uses, u.1 ∈ D := by
  induction τ with
  | @node R p ch ih =>
    intro u hu
    rw [Derivation.uses_node, Multiset.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hT
    · obtain ⟨c, -, hc⟩ := Multiset.mem_sum.1 hu
      exact ih c.1 c.2 (hD R hT p c.1 c.2.pos.ne') u hc

end Derivation

/-! ### The statistic of a derivation -/

section Statistic

variable {G : Skeleton V}

/-- The total of a difference of statistics is the difference of the totals. -/
lemma pathStat_sub (f g : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.pathStat (fun T p => f T p - g T p) = τ.pathStat f - τ.pathStat g := by
  simp only [Derivation.pathStat_eq]
  exact Multiset.sum_map_sub

namespace ChargeStatistic

/-- A statistic with nonnegative values is nonnegative on every derivation. -/
lemma pathStat_nonneg {f : G.ProdFun} (hf : ∀ (T : V) (q : G.Production T), 0 ≤ f T q) {R : V}
    (τ : G.Derivation R) : 0 ≤ τ.pathStat f := by
  rw [Derivation.pathStat_eq]
  refine Multiset.sum_nonneg fun x hx => ?_
  obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hx
  exact hf q.1 q.2

end ChargeStatistic

end Statistic

/-! ### The law of the rows -/

section Law

variable (G : Skeleton V)

/-- The row sums of a proper assignment, read in `ℝ≥0∞`, are one at every rule. -/
lemma IsProperLaw.sum_ofReal {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (R : V) : ∑ p : G.Production R, ENNReal.ofReal (Q R p) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hQ.1 R p), hQ.2 R, ENNReal.ofReal_one]

/-- **The offspring law of a proper assignment**: at every rule, the row `Q(·|R)` read as a
probability mass function. It takes the properness of the rows as an argument; no row is substituted
or modified. -/
noncomputable def rowsLaw (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    DerivationLaw.ProperLaw G where
  productionLaw R :=
    PMF.ofFintype (fun p => ENNReal.ofReal (Q R p)) (hQ.sum_ofReal R)

/-- The row of `rowsLaw` at a production is the proper assignment's value. -/
@[simp]
lemma rowsLaw_productionLaw_apply (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (R : V)
    (p : G.Production R) : (G.rowsLaw Q hQ).productionLaw R p = ENNReal.ofReal (Q R p) := rfl

variable [DecidableEq V]

open scoped Classical in
/-- **The derivation measure** from a start `s` under proper rows `Q`: the derivation law of
`rowsLaw Q hQ`, as a measure on the discrete σ-algebra of derivations. JUNK VALUE: the zero
measure when `rowsLaw Q hQ` is not subcritical. -/
noncomputable def derivationMeasure (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) :
    Measure (G.Derivation s) :=
  if h : DerivationLaw.IsSubcritical (G.rowsLaw Q hQ) then
    (DerivationLaw.derivPMF (G.rowsLaw Q hQ) h s).toMeasure
  else 0

/-- Under subcriticality the derivation measure of proper rows is the derivation law. -/
lemma derivationMeasure_of_isSubcritical (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V)
    (h : DerivationLaw.IsSubcritical (G.rowsLaw Q hQ)) :
    G.derivationMeasure Q hQ s = (DerivationLaw.derivPMF (G.rowsLaw Q hQ) h s).toMeasure :=
  dif_pos h

/-- Without subcriticality the derivation measure of proper rows is the zero measure (junk value).
-/
lemma derivationMeasure_of_not_isSubcritical (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V)
    (h : ¬ DerivationLaw.IsSubcritical (G.rowsLaw Q hQ)) :
    G.derivationMeasure Q hQ s = 0 :=
  dif_neg h

/-- **The expected visits** `v_s(R)`: the expected number of nodes carrying `R` in a derivation
from `s`. JUNK VALUE: `0` when that expectation is infinite, and `0` off subcriticality. -/
noncomputable def expectedVisits (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s R : V) : ℝ :=
  (∫⁻ τ, (τ.visitCount R : ℝ≥0∞) ∂G.derivationMeasure Q hQ s).toReal

/-- **The expected applications** `t_s(p)` of a production `p` of `R` in a derivation from `s`.
JUNK VALUE: `0` when that expectation is infinite, and `0` off subcriticality. -/
noncomputable def expectedUses (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) {R : V}
    (p : G.Production R) : ℝ :=
  (∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.derivationMeasure Q hQ s).toReal

/-- **The mean of a statistic** `𝔼[X^f_s]` over derivations from `s`. JUNK VALUE: `0` when the
statistic is not integrable, and `0` off subcriticality. -/
noncomputable def statMean (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (f : G.ProdFun) (s : V) : ℝ :=
  ∫ τ, τ.pathStat f ∂G.derivationMeasure Q hQ s

/-- Unfolding the expected visits under proper rows. -/
lemma expectedVisits_eq (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s R : V) :
    G.expectedVisits Q hQ s R =
      (∫⁻ τ, (τ.visitCount R : ℝ≥0∞) ∂G.derivationMeasure Q hQ s).toReal := rfl

/-- Unfolding the expected applications under proper rows. -/
lemma expectedUses_eq (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V) {R : V} (p : G.Production R) :
    G.expectedUses Q hQ s p =
      (∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.derivationMeasure Q hQ s).toReal := rfl

/-- Unfolding the mean of a statistic under proper rows. -/
lemma statMean_eq (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (f : G.ProdFun) (s : V) :
    G.statMean Q hQ f s = ∫ τ, τ.pathStat f ∂G.derivationMeasure Q hQ s := rfl

end Law

/-! ### The law of the rows against the constructions -/

section RowsLawWeight

/-- The offspring law of proper rows is the offspring law of the assignment. -/
theorem rowsLaw_eq_ofAssignment (G : Skeleton V) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    G.rowsLaw Q hQ = DerivationLaw.ofAssignment Q hQ.1 (fun R => hQ.2 R) := rfl

/-- The weight a derivation carries under the law of proper rows is its likelihood. -/
lemma weight_rowsLaw {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q) {R : V}
    (τ : G.Derivation R) :
    DerivationLaw.derivMass (G.rowsLaw Q hQ) τ = ENNReal.ofReal (τ.prob Q) := by
  induction τ with
  | @node R' p ch ih =>
      rw [DerivationLaw.weight_node, Derivation.prob_node, rowsLaw_productionLaw_apply G Q hQ R' p,
        ENNReal.ofReal_mul (hQ.1 R' p),
        ENNReal.ofReal_prod_of_nonneg fun c _ => Derivation.prob_nonneg hQ.1 (ch c.1 c.2)]
      exact congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal (Q R' p) * x)
        (Finset.prod_congr rfl fun c _ => ih c.1 c.2)

section RowsLawProb

variable {G : Skeleton V}

/-- The offspring probabilities of the law of a proper row assignment are the rows. -/
lemma prodProb_rowsLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    DerivationLaw.prodProb (G.rowsLaw Q hQ) = Q := by
  funext R p
  have hlaw : G.rowsLaw Q hQ = DerivationLaw.ofAssignment Q hQ.1 (fun R => hQ.2 R) := rfl
  rw [hlaw, DerivationLaw.prodProb_ofAssignment]

/-- The mean matrix of the law of a proper row assignment is the mean matrix of the rows. -/
lemma meanMatrix_prodProb_rowsLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    G.meanMatrix (DerivationLaw.prodProb (G.rowsLaw Q hQ)) = G.meanMatrix Q := by
  rw [prodProb_rowsLaw hQ]

end RowsLawProb

end RowsLawWeight

section Entropy

variable (G : Skeleton V)

/-- **The entropy of the derivation law** from `s` under rows `Q`:
`H(s) = Σ'_τ −P(τ)·ln P(τ)` over all derivations from `s`. JUNK VALUE: `0` when the family is not
summable. -/
noncomputable def derivationEntropy (Q : G.ProdFun) (s : V) : ℝ :=
  ∑' τ : G.Derivation s, Real.negMulLog (τ.prob Q)

/-- **The diversity of the derivation law** from `s`: `eff(s) = exp H(s)`. It inherits the junk
value of `derivationEntropy` as `1`. -/
noncomputable def derivationDiversity (Q : G.ProdFun) (s : V) : ℝ :=
  Real.exp (G.derivationEntropy Q s)

/-- Unfolding the derivation entropy. -/
lemma derivationEntropy_eq (Q : G.ProdFun) (s : V) :
    G.derivationEntropy Q s = ∑' τ : G.Derivation s, Real.negMulLog (τ.prob Q) := rfl

/-- Unfolding the diversity. -/
lemma derivationDiversity_eq (Q : G.ProdFun) (s : V) :
    G.derivationDiversity Q s = Real.exp (G.derivationEntropy Q s) := rfl

end Entropy

/-! ### Row objects at a state -/

section Rows

variable (G : Skeleton V)

/-- **The share average** `ū^m_R(g) = n_R⁻¹·Σ_p m_p·g(p)` of a function of the productions of
`R`. -/
noncomputable def shareAvg (m : G.ProdFun) (R : V) (g : G.Production R → ℝ) : ℝ :=
  (∑ p : G.Production R, m R p * g p) / (G.n R : ℝ)

/-- Unfolding the share average. -/
@[simp]
lemma shareAvg_apply (m : G.ProdFun) (R : V) (g : G.Production R → ℝ) :
    G.shareAvg m R g = (∑ p : G.Production R, m R p * g p) / (G.n R : ℝ) := rfl

/-- **The share gap** `Gap^m_R(g) = ū^m_R(g) − ⟨g⟩_R`, with `⟨g⟩_R` the priced average
`pricedAvg` at the output of `(γ, m, Γ)`. -/
noncomputable def shareGap (γ m : G.ProdFun) (Γ : V → ℝ) (R : V) (g : G.Production R → ℝ) : ℝ :=
  G.shareAvg m R g - G.pricedAvg (G.pricingOutput γ m Γ) R g

/-- **The share moment** `mom^m_ξ(R) = ū^m_R(γ_Γ^ξ)` of the production charges
`γ_Γ = prodChargeFun γ Γ`,
at a real order `ξ` (real power `rpow`). -/
noncomputable def shareMoment (γ m : G.ProdFun) (Γ : V → ℝ) (R : V) (ξ : ℝ) : ℝ :=
  G.shareAvg m R fun p => G.prodChargeFun γ Γ R p ^ ξ

/-- **The share Lehmer mean** `L^m_ξ(R) = mom^m_ξ(R)/mom^m_{ξ−1}(R)`. JUNK VALUE: `0` where
`mom^m_{ξ−1}(R) = 0`. -/
noncomputable def shareLehmer (γ m : G.ProdFun) (x : V → ℝ) (R : V) (ξ : ℝ) : ℝ :=
  G.shareMoment γ m x R ξ / G.shareMoment γ m x R (ξ - 1)

/-- Unfolding the share Lehmer mean. -/
lemma shareLehmer_eq (γ m : G.ProdFun) (x : V → ℝ) (R : V) (ξ : ℝ) :
    G.shareLehmer γ m x R ξ = G.shareMoment γ m x R ξ / G.shareMoment γ m x R (ξ - 1) := rfl

/-- **The row generating function** `ψ^m_R(ξ) = ln mom^m_ξ(R)` (real `ξ`; `Real.log`). JUNK VALUE:
`0` where the moment is `0`. -/
noncomputable def rowGen (γ m : G.ProdFun) (x : V → ℝ) (R : V) (ξ : ℝ) : ℝ :=
  Real.log (G.shareMoment γ m x R ξ)

/-- Unfolding the row generating function. -/
lemma rowGen_eq (γ m : G.ProdFun) (x : V → ℝ) (R : V) (ξ : ℝ) :
    G.rowGen γ m x R ξ = Real.log (G.shareMoment γ m x R ξ) := rfl

/-- **The least output** `P_min = min_{R,p} P(p|R)` of `(γ, m, Γ)`: the `leastCharge` of
the output assignment, over all productions of the skeleton. -/
noncomputable def leastOutput [Nonempty ((R : V) × G.Production R)] (γ m : G.ProdFun) (Γ : V → ℝ) :
    ℝ :=
  G.leastCharge (G.pricingOutput γ m Γ)

variable [DecidableEq V]

end Rows

/-! ### The ladder at a charge, shares and a trial state -/

section Ladder

variable {G : Skeleton V} {γ m : G.ProdFun} {x : V → ℝ} {R : V}

/-- **The ladder.** Against the pricing output of `(γ, m, x)`, multiplying a function of the
productions by the production charge converts its priced average into the share average scaled by
`x(R)`: `⟨γ_x·g⟩_R = x(R)·ū^m_R(g)`. Only the nonvanishing of the production charges is
used. -/
theorem pricedAvg_pricingOutput_prodChargeFun_mul
    (hw : ∀ p : G.Production R, G.prodCharge γ x p ≠ 0) (g : G.Production R → ℝ) :
    G.pricedAvg (G.pricingOutput γ m x) R (fun p => G.prodChargeFun γ x R p * g p)
      = x R * G.shareAvg m R g := by
  have hterm : ∀ p : G.Production R,
      G.pricingOutput γ m x R p * (G.prodChargeFun γ x R p * g p)
        = x R / (G.n R : ℝ) * (m R p * g p) := by
    intro p
    have hp : G.pricingOutput γ m x R p * G.prodChargeFun γ x R p
        = G.chargedPAtShares γ m x p * G.prodCharge γ x p := rfl
    rw [← mul_assoc, hp, chargedPAtShares_mul_prodCharge (hw p)]
    ring
  rw [pricedAvg, Finset.sum_congr rfl fun p _ => hterm p, ← Finset.mul_sum, shareAvg,
    div_mul_eq_mul_div, mul_div_assoc]

end Ladder

/-! ### Readings at a priced grammar -/

namespace PricedGrammar

variable {G : Skeleton V}

/-- The output of a priced grammar is a proper assignment: nonnegative, with rows summing to one at
every rule (`chargedPAtShares_nonneg` and `sum_chargedPAtShares`). -/
lemma output_isProperLaw (P : G.PricedGrammar) : G.IsProperLaw P.output := by
  have hw : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge P.charge P.solvedCharge p := fun R p
      =>
    add_pos_of_pos_of_nonneg (P.charge_pos R p)
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (P.solvedCharge_nonneg S))
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · exact chargedPAtShares_nonneg (fun R p => (P.isShareVector.1 R p).le) P.solvedCharge_nonneg
      (fun R p => (hw R p).le) p
  · exact sum_chargedPAtShares P.isShareVector.1 P.chargedPhiAtShares_solvedCharge hw

/-- **The derivation law of a priced grammar**: the offspring law of its output rows. -/
noncomputable def law (P : G.PricedGrammar) : DerivationLaw.ProperLaw G :=
  G.rowsLaw P.output P.output_isProperLaw

/-- The rows of the law of a priced grammar are its output. -/
@[simp]
lemma law_productionLaw_apply (P : G.PricedGrammar) (R : V) (p : G.Production R)
    :
    P.law.productionLaw R p
        = ENNReal.ofReal (G.pricingOutput P.charge P.shares P.solvedCharge R p) := rfl

/-- **The diversity of the derivation law** of a priced grammar from `s`. -/
noncomputable def derivationDiversity (P : G.PricedGrammar) (s : V) : ℝ :=
  G.derivationDiversity P.output s

/-- The diversity of a priced grammar unfolds. -/
@[simp]
lemma derivationDiversity_eq (P : G.PricedGrammar) (s : V) :
    P.derivationDiversity s = G.derivationDiversity P.output s := rfl

/-- The offspring probabilities of the derivation law of a priced grammar are its output rows. -/
lemma prodProb_law (P : G.PricedGrammar) (R : V) (p : G.Production R) :
    DerivationLaw.prodProb P.law R p = P.output R p := by
  have hlaw : P.law = DerivationLaw.ofAssignment P.output
      P.output_isProperLaw.1 (fun R => P.output_isProperLaw.2 R) := rfl
  rw [hlaw, DerivationLaw.prodProb_ofAssignment]

/-- The mean matrix of the derivation law of a priced grammar is its mean matrix. -/
lemma meanMatrix_prodProb_law (P : G.PricedGrammar) :
    G.meanMatrix (DerivationLaw.prodProb P.law) = P.meanMat := by
  ext R S
  rw [meanMatrix_apply, PricedGrammar.meanMat_eq, meanMat_apply]
  exact Finset.sum_congr rfl fun p _ => by
    rw [P.prodProb_law R p, PricedGrammar.output_eq]

variable [DecidableEq V]

/-- **The derivation measure** of a priced grammar from `s`. -/
noncomputable def derivationMeasure (P : G.PricedGrammar) (s : V) : Measure (G.Derivation s) :=
  G.derivationMeasure P.output P.output_isProperLaw s

/-- The derivation measure of a priced grammar unfolds. -/
@[simp]
lemma derivationMeasure_eq (P : G.PricedGrammar) (s : V) :
    P.derivationMeasure s = G.derivationMeasure P.output P.output_isProperLaw s := rfl

/-- **The expected visits** `v_s(R)` of a priced grammar. -/
noncomputable def expectedVisits (P : G.PricedGrammar) (s R : V) : ℝ :=
  G.expectedVisits P.output P.output_isProperLaw s R

/-- The expected visits of a priced grammar unfold. -/
@[simp]
lemma expectedVisits_eq (P : G.PricedGrammar) (s R : V) :
    P.expectedVisits s R = G.expectedVisits P.output P.output_isProperLaw s R := rfl

/-- **The expected applications** `t_s(p)` of a priced grammar. -/
noncomputable def expectedUses (P : G.PricedGrammar) (s : V) {R : V} (p : G.Production R) : ℝ :=
  G.expectedUses P.output P.output_isProperLaw s p

/-- The expected applications of a priced grammar unfold. -/
@[simp]
lemma expectedUses_eq (P : G.PricedGrammar) (s : V) {R : V} (p : G.Production R) :
    P.expectedUses s p = G.expectedUses P.output P.output_isProperLaw s p := rfl

/-- **The mean of a statistic** `𝔼[X^f_s]` under a priced grammar. -/
noncomputable def statMean (P : G.PricedGrammar) (f : G.ProdFun) (s : V) : ℝ :=
  G.statMean P.output P.output_isProperLaw f s

/-- The mean of a statistic under a priced grammar unfolds. -/
@[simp]
lemma statMean_eq (P : G.PricedGrammar) (f : G.ProdFun) (s : V) :
    P.statMean f s = G.statMean P.output P.output_isProperLaw f s := rfl

end PricedGrammar

end Skeleton

/-! ### The two readings of the likelihood of a derivation -/

namespace EntropyLedger

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The product of a mapped finite sum of multisets is the product of the mapped summands. -/
theorem prod_map_finsetSum {ι A M : Type*} [CommMonoid M] (f : A → M) (s : Finset ι)
    (m : ι → Multiset A) :
    (Multiset.map f (∑ i ∈ s, m i)).prod = ∏ i ∈ s, (Multiset.map f (m i)).prod := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]

/-- **The two readings of the likelihood agree.** The product of the rows over the multiset of
applications of a derivation is the recursive product down the derivation. -/
theorem prob_eq_treeProb (Q : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.prob Q = ResidualLedger.treeProb G Q τ := by
  induction τ with
  | node p ch ih =>
      rw [Derivation.prob_eq, Derivation.uses_node, Multiset.map_cons, Multiset.prod_cons,
        prod_map_finsetSum]
      exact congrArg _ (Finset.prod_congr rfl fun c _ => ih c.1 c.2)

/-- The likelihood of a derivation under proper rows is nonnegative. -/
theorem prob_nonneg {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V} (τ : G.Derivation R) :
    0 ≤ τ.prob Q := by
  rw [prob_eq_treeProb]
  exact ResidualLedger.treeProb_nonneg G hQ.1 τ

/-- The likelihood of a derivation under proper rows is at most one. -/
theorem prob_le_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V} (τ : G.Derivation R) :
    τ.prob Q ≤ 1 := by
  have h := ResidualLedger.sum_treeProb_le_one G hQ.1 (fun S => Or.inl (hQ.2 S)) {τ}
  rw [Finset.sum_singleton] at h
  rw [prob_eq_treeProb]
  exact h

/-- The entropy integrand of a derivation under proper rows is nonnegative. -/
theorem negMulLog_prob_nonneg {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (τ : G.Derivation R) : 0 ≤ Real.negMulLog (τ.prob Q) :=
  Real.negMulLog_nonneg (prob_nonneg hQ τ) (prob_le_one hQ τ)

end EntropyLedger

/-! ### The mass of a derivation and of a root production -/

namespace RootConditioning

open Skeleton DerivationLaw ProbabilityTheory

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The likelihood of a derivation is positive at a strictly positive row assignment. -/
theorem prob_pos {Q : G.ProdFun} (hpos : ∀ (S : V) (q : G.Production S), 0 < Q S q) {R : V}
    (τ : G.Derivation R) : 0 < τ.prob Q := by
  induction τ with
  | node p ch ih =>
      rw [Skeleton.Derivation.prob_node]
      exact mul_pos (hpos _ p) (Finset.prod_pos fun c _ => ih c.1 c.2)

section Cond

variable [DecidableEq V] (G) {Q : G.ProdFun}

/-- The mass the derivation law gives a single derivation. Here `Q` is proper and subcritical. -/
theorem derivationMeasure_singleton (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {R : V}
    (τ : G.Derivation R) :
    G.derivationMeasure Q hQ R {τ} = ENNReal.ofReal (τ.prob Q) := by
  have hL : IsSubcritical (G.rowsLaw Q hQ) :=
    DerivationLaw.isSubcritical_ofAssignment hQ.1 (fun R => hQ.2 R) hsub
  rw [G.derivationMeasure_of_isSubcritical Q hQ R hL,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete),
    DerivationLaw.derivPMF_apply, Skeleton.weight_rowsLaw Q hQ]

/-- The mass of the event that the root applies a fixed production is the row's value there. Here
`Q` is proper and subcritical. -/
theorem measure_rootApplies (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {R : V}
    (p : G.Production R) :
    G.derivationMeasure Q hQ R {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch} =
      ENNReal.ofReal (Q R p) := by
  have hL : IsSubcritical (G.rowsLaw Q hQ) :=
    DerivationLaw.isSubcritical_ofAssignment hQ.1 (fun R => hQ.2 R) hsub
  set E : Set (G.Derivation R) := {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}
    with hE
  have hmeas : G.derivationMeasure Q hQ R E
      = ∑' τ : G.Derivation R, E.indicator (fun τ => derivMass (G.rowsLaw Q hQ) τ) τ := by
    rw [G.derivationMeasure_of_isSubcritical Q hQ R hL,
      PMF.toMeasure_apply _ (MeasurableSet.of_discrete (s := E))]
    exact tsum_congr fun τ => by
      by_cases hτ : τ ∈ E
      · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, DerivationLaw.derivPMF_apply]
      · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ]
  have hsupp : Function.support
      (fun τ : G.Derivation R => E.indicator (fun τ => derivMass (G.rowsLaw Q hQ) τ) τ)
      ⊆ Set.range (fun c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1) =>
        (Derivation.node p (fun S i => c ⟨S, i⟩) : G.Derivation R)) := by
    rw [range_node_eq p]
    intro τ hτ
    by_contra hmem
    exact hτ (Set.indicator_of_notMem hmem _)
  rw [hmeas, ← (node_injective p).tsum_eq hsupp]
  have hval : ∀ c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1),
      E.indicator (fun τ => derivMass (G.rowsLaw Q hQ) τ)
          (Derivation.node p (fun S i => c ⟨S, i⟩)) =
        (G.rowsLaw Q hQ).productionLaw R p * ∏ z, derivMass (G.rowsLaw Q hQ) (c z) := by
    intro c
    have hmem : (Derivation.node p (fun S i => c ⟨S, i⟩) : G.Derivation R) ∈ E := ⟨_, rfl⟩
    rw [Set.indicator_of_mem hmem, DerivationLaw.weight_node]
  rw [tsum_congr hval, Skeleton.rowsLaw_productionLaw_apply G Q hQ, ENNReal.tsum_mul_left,
    DerivationLaw.tsum_weight_offspring (G.rowsLaw Q hQ) hL p, mul_one]

/-- The conditioned law gives a derivation whose root applies the production the product of the
likelihoods of the sub-derivations hanging below it. Here `Q` is proper, subcritical and strictly
positive. -/
theorem cond_apply_node (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (hpos : ∀ (S : V) (q : G.Production S), 0 < Q S q) {R : V} (p : G.Production R)
    (c : ∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1) :
    (ProbabilityTheory.cond (G.derivationMeasure Q hQ R)
        {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch})
      {(Derivation.node p (fun S i => c ⟨S, i⟩) : G.Derivation R)} =
      ENNReal.ofReal (∏ z, (c z).prob Q) := by
  set E : Set (G.Derivation R) := {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}
    with hE
  have hmem : (Derivation.node p (fun S i => c ⟨S, i⟩) : G.Derivation R) ∈ E := ⟨_, rfl⟩
  have hinter : E ∩ {(Derivation.node p (fun S i => c ⟨S, i⟩) : G.Derivation R)} =
      {(Derivation.node p (fun S i => c ⟨S, i⟩) : G.Derivation R)} :=
    Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hmem)
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hinter,
    measure_rootApplies G hQ hsub p, derivationMeasure_singleton G hQ hsub,
    Skeleton.Derivation.prob_node, ENNReal.ofReal_mul (hQ.1 R p),
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr (hpos R p)).ne' ENNReal.ofReal_ne_top]

/-- The derivation law of proper rows from `R`, conditioned on the event that the root applies `p`,
gives no mass off that event. -/
theorem cond_apply_of_not_mem (hQ : G.IsProperLaw Q) {R : V} (p : G.Production R)
    {τ : G.Derivation R} (hτ : τ ∉ {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) :
    (ProbabilityTheory.cond (G.derivationMeasure Q hQ R)
        {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}) {τ} = 0 := by
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    Set.inter_singleton_eq_empty.mpr hτ, measure_empty, mul_zero]

end Cond

end RootConditioning

namespace BranchingGap

variable {V : Type*} [Fintype V]

/-- Every derivation has at least one node. -/
lemma nodeCount_ne_zero {G : Skeleton V} {R : V}
    (τ : G.Derivation R) : DerivationLaw.nodeCount τ ≠ 0 := by
  cases τ with
  | node p ch => rw [DerivationLaw.nodeCount_node]; omega

end BranchingGap

/-- **Proper rows have diversity at least one**: every derivation has likelihood in `[0,1]`, so the
entropy family is nonnegative, and so is its sum (junk value `0` included). -/
theorem Skeleton.one_le_derivationDiversity {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V) :
    (1 : ℝ) ≤ G.derivationDiversity Q s := by
  rw [derivationDiversity_eq, derivationEntropy_eq]
  exact Real.one_le_exp (tsum_nonneg fun τ => EntropyLedger.negMulLog_prob_nonneg hQ τ)

/-- **The likelihood of a derivation from a rule of a reference-closed set reads the rows only
on that set.** -/
theorem Skeleton.prob_congr_of_reachClosed {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {D : Finset V}
    (hD : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ (0 : ℕ) → S ∈ D) {Q Q' :
        G.ProdFun}
    (hQ : ∀ T ∈ D, ∀ (p : G.Production T), Q T p = Q' T p) {T : V} (τ : G.Derivation T) (hT : T ∈ D)
        :
    PricedGrammars.Skeleton.Derivation.prob Q τ =
    PricedGrammars.Skeleton.Derivation.prob Q' τ := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.prob_node, Derivation.prob_node, hQ R hT p]
    refine congrArg _ (Finset.prod_congr rfl fun c _ => ih c.1 c.2 (hD R hT p c.1 ?_))
    exact c.2.pos.ne'

/-- The probability of a node whose children depend only on their rule. -/
theorem Skeleton.Derivation.prob_node_const {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) {R : V} (p : G.Production R)
    (f : (S : V) → G.Derivation S) : PricedGrammars.Skeleton.Derivation.prob Q
    (PricedGrammars.Skeleton.Derivation.node p fun S _ ↦ f S) = Q R p * ∏ S,
    PricedGrammars.Skeleton.Derivation.prob Q (f S) ^ G.mult R p S := by
  rw [Derivation.prob_node, Fintype.prod_sigma]
  simp

section

open PricedGrammars.Skeleton

/-- The applications of a node whose children depend only on their rule. -/
theorem Skeleton.Derivation.uses_node_const {V : Type*} [Fintype V]
    {G : Skeleton V} {R : V}
    (p : G.Production R) (f : ∀ S, G.Derivation S) :
    (Derivation.node p fun S _ => f S).uses = ⟨R, p⟩ ::ₘ ∑ S, G.mult R p S • (f S).uses := by
  rw [Derivation.uses_node, Fintype.sum_sigma]
  simp

/-- The applications of a node with no reference: its own. -/
theorem Skeleton.Derivation.uses_node_of_mult_eq_zero {V : Type*} [Fintype V]
    {G : Skeleton V}
    {R : V} (p : G.Production R) (h : ∀ S, G.mult R p S = 0)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).uses = {⟨R, p⟩} := by
  have : IsEmpty (Σ S : V, Fin (G.mult R p S)) := ⟨fun c => (Fin.cast (h c.1) c.2).elim0⟩
  rw [Derivation.uses_node, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

/-- The probability of a node with no reference is its row. -/
theorem Skeleton.Derivation.prob_node_of_mult_eq_zero {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) {R : V} (p : G.Production R)
    (h : ∀ (S : V), G.mult R p S = (0 : ℕ)) (ch : (S : V) → Fin (G.mult R p S) → G.Derivation S) :
    PricedGrammars.Skeleton.Derivation.prob Q
    (PricedGrammars.Skeleton.Derivation.node p ch) = Q R p := by
  have : IsEmpty (Σ S : V, Fin (G.mult R p S)) := ⟨fun c => (Fin.cast (h c.1) c.2).elim0⟩
  rw [Derivation.prob_node, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

/-- **The probability of a derivation, production by production**: the product, over every
production, of its row raised to the number of times the derivation applies it. -/
theorem Skeleton.Derivation.prob_eq_prod_pow_useCount {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (Q : G.ProdFun) {R : V} (τ : G.Derivation R) :
    PricedGrammars.Skeleton.Derivation.prob Q τ = ∏ T, ∏ p, Q T p ^
    PricedGrammars.Skeleton.Derivation.useCount (Sigma.mk T p) τ := by
  classical
  rw [Derivation.prob_eq, Finset.prod_multiset_map_count,
    Finset.prod_subset (Finset.subset_univ τ.uses.toFinset) fun x _ hx => by
      rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hx
      rw [hx, pow_zero],
    ← Finset.univ_sigma_univ, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun T _ => Finset.prod_congr rfl fun p _ => ?_
  unfold Derivation.useCount
  congr

/-- **Likelihoods read only a closed set.** If two assignments agree on a set `D` closed under the
references of the productions of nonzero row, they give every derivation rooted in `D` the same
likelihood. -/
theorem Skeleton.prob_congr_of_closed {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q Q' : G.ProdFun} {D : V → Prop}
    (hD : ∀ (T : V), D T → ∀ (p : G.Production T), Q T p ≠ (0 : ℝ) → ∀ (S : V), G.mult T p S ≠ (0 :
        ℕ) →
      D S)
    (hQQ : ∀ (T : V), D T → ∀ (p : G.Production T), Q T p = Q' T p) {T : V} (τ : G.Derivation T) :
    D T → PricedGrammars.Skeleton.Derivation.prob
    Q τ = PricedGrammars.Skeleton.Derivation.prob Q' τ := by
  induction τ with
  | @node R p ch ih =>
    intro hT
    rw [Derivation.prob_node, Derivation.prob_node, ← hQQ R hT p]
    by_cases hp : Q R p = 0
    · rw [hp, zero_mul, zero_mul]
    · congr 1
      refine Finset.prod_congr rfl fun c _ => ih c.1 c.2 (hD R hT p hp c.1 ?_)
      exact fun h0 => (h0 ▸ c.2).elim0

/-- **Laws read only a closed set.** Two proper subcritical assignments that agree on a set
containing the start and closed under the references of the productions of positive row have the
same law from the start. -/
theorem Skeleton.derivationMeasure_congr_of_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q Q' : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (hQ' : G.IsProperLaw Q') (hsub' : G.IsSubcriticalLaw Q')
    {D : V → Prop}
    (hD : ∀ (T : V), D T → ∀ (p : G.Production T), Q T p ≠ (0 : ℝ) → ∀ (S : V), G.mult T p S ≠ (0 :
        ℕ) →
      D S)
    (hQQ : ∀ (T : V), D T → ∀ (p : G.Production T), Q T p = Q' T p) {s : V} (hs : D s) :
    G.derivationMeasure Q hQ s = G.derivationMeasure Q' hQ' s := by
  refine Measure.ext_iff_singleton.mpr fun τ => ?_
  rw [RootConditioning.derivationMeasure_singleton G hQ hsub τ,
    RootConditioning.derivationMeasure_singleton G hQ' hsub' τ, prob_congr_of_closed hD hQQ τ hs]

open Filter in
open scoped Topology in
/-- **The derivation law of a set, as a sum over its derivations**: under subcritical proper rows,
the mass of a set of derivations is the sum of their likelihoods. -/
theorem SizeEquipartition.derivationMeasure_eq_tsum {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} (S : Set (G.Derivation s)) : (G.derivationMeasure Q hQp
    s : Set (G.Derivation s) → ENNReal) S = ∑' (τ : G.Derivation s),
    S.indicator (fun τ ↦ ENNReal.ofReal
    (PricedGrammars.Skeleton.Derivation.prob Q τ)) τ := by
  rw [← Measure.tsum_indicator_apply_singleton _ S (MeasurableSet.of_discrete)]
  refine tsum_congr fun τ => ?_
  by_cases h : τ ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
      RootConditioning.derivationMeasure_singleton G hQp hsub τ]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

namespace Skeleton

/-- **The mass of a set of derivations, read in `ℝ`**: at proper subcritical rows `Q`, the
derivation law gives a set `O` of derivations the sum over `O` of their probabilities. -/
theorem toReal_derivationMeasure_eq_tsum_indicator {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {s : V}
    (O : Set (G.Derivation s)) :
    (G.derivationMeasure Q hQ s O).toReal = ∑' σ, O.indicator (fun σ => σ.prob Q) σ := by
  rw [SizeEquipartition.derivationMeasure_eq_tsum hQ hsub O,
    ENNReal.tsum_toReal_eq fun σ => ?_]
  · refine tsum_congr fun σ => ?_
    by_cases h : σ ∈ O
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
        ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 σ)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.toReal_zero]
  · classical
    rw [Set.indicator_apply]
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top

end Skeleton

/-- **The derivation probabilities of proper subcritical rows sum to one**: every derivation from
`s` terminates, so the probabilities of the finite derivations from `s` exhaust the mass. -/
theorem Skeleton.tsum_prob_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) : ∑' (τ : G.Derivation s),
    PricedGrammars.Skeleton.Derivation.prob Q τ = (1 : ℝ) := by
  have hL : DerivationLaw.IsSubcritical (G.rowsLaw Q hQ) :=
    DerivationLaw.isSubcritical_ofAssignment hQ.1 (fun R => hQ.2 R) hsub
  have h1 := PMF.tsum_coe (DerivationLaw.derivPMF (G.rowsLaw Q hQ) hL s)
  simp only [DerivationLaw.derivPMF_apply, Skeleton.weight_rowsLaw] at h1
  calc ∑' τ : G.Derivation s, τ.prob Q
      = ∑' τ : G.Derivation s, (ENNReal.ofReal (τ.prob Q)).toReal :=
        tsum_congr fun τ => (ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ)).symm
    _ = (∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q)).toReal :=
        (ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top).symm
    _ = 1 := by rw [h1, ENNReal.toReal_one]

open Set in
/-- **A ceiling `a` on the charge `B` of every applied production caps the accumulated charge**:
`Γ_B(τ) ≤ a·|τ|`. -/
theorem Skeleton.Derivation.pathStat_le_mul_nodeCount {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {B : G.ProdFun} {a : ℝ} {T : V}
    (τ : G.Derivation T) (h : ∀ u ∈ τ.uses, B u.fst u.snd ≤ a) :
    PricedGrammars.Skeleton.Derivation.pathStat B τ ≤ a *
    (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ℝ) := by
  rw [Derivation.pathStat_eq, ← Derivation.card_uses, mul_comm, ← nsmul_eq_mul,
    ← Multiset.card_map (fun q => B q.1 q.2)]
  refine Multiset.sum_le_card_nsmul _ _ fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hx
  exact h u hu

/-- **The accumulated unit charge is the node count**: every application of a production adds
one. -/
theorem Skeleton.Derivation.pathStat_unitCharge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} (τ : G.Derivation R) :
    PricedGrammars.Skeleton.Derivation.pathStat G.unitCharge τ =
    (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ℝ) := by
  rw [Derivation.pathStat_eq, ← Derivation.card_uses]
  simp [unitCharge]

/-- **A derivation law that charges an event comes from subcritical rows.** The derivation
measure of proper rows is the zero measure off subcriticality, so a positive mass anywhere forces
the offspring law of the rows to be subcritical. -/
theorem Skeleton.isSubcritical_rowsLaw_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} {Q : G.ProdFun} {hQ : G.IsProperLaw Q}
    {A : Set (G.Derivation s)}
    (hA : (G.derivationMeasure Q hQ s : Set (G.Derivation s) → ENNReal) A ≠ (0 : ENNReal)) :
    PricedGrammars.DerivationLaw.IsSubcritical (G.rowsLaw Q hQ) := by
  by_contra hL
  exact hA (by rw [G.derivationMeasure_of_not_isSubcritical Q hQ s hL, Measure.coe_zero,
    Pi.zero_apply])

/-- **A derivation law that charges an event is a probability law, from every rule.** -/
theorem Skeleton.isProbabilityMeasure_derivationMeasure_of_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {s : V} {Q : G.ProdFun}
    {hQ : G.IsProperLaw Q} {A : Set (G.Derivation s)}
    (hA : (G.derivationMeasure Q hQ s : Set (G.Derivation s) → ENNReal) A ≠ (0 : ENNReal)) (T : V)
    :
    MeasureTheory.IsProbabilityMeasure (G.derivationMeasure Q hQ T) := by
  rw [G.derivationMeasure_of_isSubcritical Q hQ T (isSubcritical_rowsLaw_of_ne_zero hA)]
  infer_instance

open Filter Topology in
open scoped NNReal in
/-- **A proper, strictly positive, subcritical law charges every derivation.** -/
theorem Skeleton.derivationMeasure_singleton_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V} (τ : G.Derivation s) :
    (G.derivationMeasure P hPp s : Set (G.Derivation s) → ENNReal) {τ} ≠ (0 : ENNReal) := by
  rw [RootConditioning.derivationMeasure_singleton G hPp hPsub τ]
  exact (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hPpos τ)).ne'

open Set in
/-- **A floor `a` on the charge `B` of every applied production floors the accumulated charge**:
`a·|τ| ≤ Γ_B(τ)`. -/
theorem Skeleton.Derivation.mul_nodeCount_le_pathStat {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {B : G.ProdFun} {a : ℝ} {T : V}
    (τ : G.Derivation T) (h : ∀ u ∈ τ.uses, a ≤ B u.fst u.snd) : a *
    (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ℝ) ≤
    PricedGrammars.Skeleton.Derivation.pathStat B τ := by
  rw [Derivation.pathStat_eq, ← Derivation.card_uses, mul_comm, ← nsmul_eq_mul,
    ← Multiset.card_map (fun q => B q.1 q.2)]
  refine Multiset.card_nsmul_le_sum fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hx
  exact h u hu

open ProbabilityTheory in
/-- The logarithm of the probability of a derivation all of whose applied productions have a
positive row is the sum of the use counts times the logarithms of the rows. -/
theorem Skeleton.Derivation.log_prob_eq_sum {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} {R : V} {τ : G.Derivation R}
    (h : ∀ (T : V) (p : G.Production T), (0 : ℕ) <
        PricedGrammars.Skeleton.Derivation.useCount (Sigma.mk T p) τ → (0 : ℝ) < Q
            T p) :
    Real.log (PricedGrammars.Skeleton.Derivation.prob Q τ) = ∑ T, ∑ p,
    (↑(PricedGrammars.Skeleton.Derivation.useCount (Sigma.mk T p) τ) : ℝ) *
    Real.log (Q T p) := by
  have hne : ∀ T (p : G.Production T), Q T p ^ τ.useCount ⟨T, p⟩ ≠ 0 := fun T p => by
    rcases Nat.eq_zero_or_pos (τ.useCount ⟨T, p⟩) with h0 | h0
    · rw [h0, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (h T p h0).ne'
  rw [Derivation.prob_eq_prod_pow_useCount, Real.log_prod fun T _ =>
    Finset.prod_ne_zero_iff.2 fun p _ => hne T p]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Real.log_prod fun p _ => hne T p]
  exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _

open ProbabilityTheory in
/-- A derivation all of whose applied productions have a positive row has positive
probability. -/
theorem Skeleton.Derivation.prob_pos_of_useCount {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} {R : V} {τ : G.Derivation R}
    (h : ∀ (T : V) (p : G.Production T), (0 : ℕ) <
        PricedGrammars.Skeleton.Derivation.useCount (Sigma.mk T p) τ → (0 : ℝ) < Q
            T p) :
    (0 : ℝ) < PricedGrammars.Skeleton.Derivation.prob Q τ := by
  rw [Derivation.prob_eq_prod_pow_useCount]
  refine Finset.prod_pos fun T _ => Finset.prod_pos fun p _ => ?_
  rcases Nat.eq_zero_or_pos (τ.useCount ⟨T, p⟩) with h0 | h0
  · rw [h0, pow_zero]; exact one_pos
  · exact pow_pos (h T p h0) _

open ProbabilityTheory in
/-- At nonnegative rows, in a derivation of positive probability, every applied production has a
positive row. -/
theorem Skeleton.Derivation.pos_of_prob_pos {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ (T : V) (p : G.Production T), (0 : ℝ) ≤ Q T p) {R : V} {τ : G.Derivation R}
    (hτ : (0 : ℝ) < PricedGrammars.Skeleton.Derivation.prob Q τ) {T : V}
    {p : G.Production T}
    (hp : (0 : ℕ) < PricedGrammars.Skeleton.Derivation.useCount (Sigma.mk T p) τ) :
    (0 : ℝ) < Q T p := by
  rcases (hQ T p).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [Derivation.prob_eq_prod_pow_useCount] at hτ
    refine hτ.ne' (Finset.prod_eq_zero (Finset.mem_univ T) (Finset.prod_eq_zero
      (Finset.mem_univ p) ?_))
    rw [← h, zero_pow hp.ne']

open ProbabilityTheory in
/-- **An observation of positive mass under a derivation law holds a derivation of positive
probability.** Here `Q` is proper and subcritical. -/
theorem Skeleton.exists_prob_pos_of_derivationMeasure_pos {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {s : V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {O : Set (G.Derivation s)}
    (hO : (0 : ENNReal) < (G.derivationMeasure Q hQ s : Set (G.Derivation s) → ENNReal) O) : ∃ τ ∈
    O, (0 : ℝ) < PricedGrammars.Skeleton.Derivation.prob Q τ := by
  by_contra h
  push Not at h
  rw [SizeEquipartition.derivationMeasure_eq_tsum hQ hsub, pos_iff_ne_zero] at hO
  refine hO (ENNReal.tsum_eq_zero.2 fun τ => ?_)
  by_cases hτ : τ ∈ O
  · rw [Set.indicator_of_mem hτ, ENNReal.ofReal_eq_zero]; exact h τ hτ
  · rw [Set.indicator_of_notMem hτ]

open ProbabilityTheory in
/-- **An observation holding a derivation whose applied productions all have positive rows has
positive mass.** Here `Q` is proper and subcritical. -/
theorem Skeleton.derivationMeasure_pos_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {O : Set (G.Derivation s)} {τ : G.Derivation s} (hτ : τ ∈ O)
    (h : ∀ (T : V) (p : G.Production T), (0 : ℕ) <
        PricedGrammars.Skeleton.Derivation.useCount (Sigma.mk T p) τ → (0 : ℝ) < Q
            T p) :
    (0 : ENNReal) < (G.derivationMeasure Q hQ s : Set (G.Derivation s) → ENNReal) O := by
  refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.2 hτ))
  rw [RootConditioning.derivationMeasure_singleton G hQ hsub, ENNReal.ofReal_pos]
  exact Derivation.prob_pos_of_useCount h

namespace Skeleton

section

open ProbabilityTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

omit [DecidableEq V] in
/-- **The log of a probability ratio of a derivation is the use-count sum of the row log ratios**,
for rows `Q`, `Q'` positive at every production the derivation `τ` applies:
`ln Q'(τ) − ln Q(τ) = Σ_p N_p(τ)·(ln Q'(p) − ln Q(p))`. -/
theorem Derivation.log_prob_sub_log_prob_eq_sum {Q Q' : G.ProdFun} {τ : G.Derivation s}
    (h : ∀ T (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ → 0 < Q T p)
    (h' : ∀ T (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ → 0 < Q' T p) :
    Real.log (τ.prob Q') - Real.log (τ.prob Q) = ∑ T, ∑ p : G.Production T,
      (τ.useCount ⟨T, p⟩ : ℝ) * (Real.log (Q' T p) - Real.log (Q T p)) := by
  rw [Derivation.log_prob_eq_sum h', Derivation.log_prob_eq_sum h]
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- **The conditioned law of a proper subcritical row assignment lives on the set, at derivations
of positive probability**: under the law of `Q` from `s` conditioned on `O`, almost every
derivation `τ` lies in `O` and has `Q(τ) > 0`. -/
theorem ae_mem_and_prob_pos_cond {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (O : Set (G.Derivation s)) :
    ∀ᵐ τ ∂(G.derivationMeasure Q hQ s)[|O], τ ∈ O ∧ 0 < τ.prob Q := by
  refine ae_iff_of_countable.2 fun τ hτ => ?_
  rw [cond_apply (MeasurableSet.of_discrete)] at hτ
  have hτi := right_ne_zero_of_mul hτ
  have hτO : τ ∈ O := by
    by_contra h
    rw [Set.inter_singleton_eq_empty.2 h, measure_empty] at hτi
    exact hτi rfl
  rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hτO),
    RootConditioning.derivationMeasure_singleton G hQ hsub] at hτi
  exact ⟨hτO, ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hτi)⟩

end

end Skeleton

open PricedGrammars.CountFlow PricedGrammars.DerivationLaw in
open scoped Topology in
/-- The `ℕ`-valued production count is the `ℝ≥0∞`-valued one. -/
theorem ResidualLedger.prodCount_cast {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {T : V} (q : G.Production T) {R : V}
    (t : G.Derivation R) : (↑(PricedGrammars.ResidualLedger.prodCount G q t) : ENNReal) =
    PricedGrammars.DerivationLaw.derivProductionCount G q t := by
  classical
  induction t with
  | @node R' p ch ih =>
      rw [prodCount, derivProductionCount_node, Nat.cast_add, Nat.cast_sum]
      congr 1
      · by_cases hp : (⟨R', p⟩ : Σ U : V, G.Production U) = ⟨T, q⟩
        · rw [if_pos hp]
          have : productionIndicator G q R' p = 1 := by
            rw [productionIndicator, if_pos hp]
          rw [this]
          simp
        · rw [if_neg hp, productionIndicator_eq_zero G q p hp]
          simp
      · exact Finset.sum_congr rfl fun c _ => ih c.1 c.2

/-- Under strictly positive values, the probability of a derivation is the exponential of the
accumulated logarithm of the values. -/
theorem Skeleton.Derivation.prob_eq_exp_pathStat {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {f : G.ProdFun}
    (hf : ∀ (T : V) (p : G.Production T), (0 : ℝ) < f T p) {R : V} (τ : G.Derivation R) :
    PricedGrammars.Skeleton.Derivation.prob f τ = Real.exp
    (PricedGrammars.Skeleton.Derivation.pathStat (fun T p ↦ Real.log (f T p)) τ) :=
    by
  rw [prob_eq, pathStat_eq, Real.exp_multiset_sum, Multiset.map_map]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun q _ => (Real.exp_log (hf q.1 q.2)).symm)

/-- **The size is the total of the visit counts**, on a skeleton:
`Σ_R N_R(τ) = |τ|`. -/
theorem Skeleton.sum_visitCount_eq_nodeCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} (τ : G.Derivation s) :
    ∑ R, PricedGrammars.Skeleton.Derivation.visitCount R τ =
    PricedGrammars.DerivationLaw.nodeCount τ := by
  have hcard : ∀ {s : V} (τ : G.Derivation s),
      Multiset.card τ.labels = DerivationLaw.nodeCount τ := by
    intro s τ
    induction τ with
    | node p ch ih =>
      simp only [Derivation.labels_node, Multiset.card_cons, Multiset.card_sum, ih,
        DerivationLaw.nodeCount_node, add_comm]
  simp only [Derivation.visitCount]
  rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a), hcard]

open ProbabilityTheory Filter Topology Classical in
/-- **A statistic of a derivation is a count-weighted sum**: `X^f(τ) = Σ_a cnt_τ(a)·f(a)`. -/
theorem Skeleton.pathStat_eq_sum_useCount {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (f : G.ProdFun) {R : V} (τ : G.Derivation R) :
    PricedGrammars.Skeleton.Derivation.pathStat f τ = ∑ a,
    (↑(PricedGrammars.Skeleton.Derivation.useCount a τ) : ℝ) * f a.fst a.snd := by
  rw [Derivation.pathStat_eq, Finset.sum_multiset_map_count]
  refine Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => ?_) |>.trans ?_
  · rw [Multiset.count_eq_zero.2 (fun h => ha (Multiset.mem_toFinset.2 h)), zero_smul]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [nsmul_eq_mul]
    rfl

open ProbabilityTheory Filter Topology Classical in
/-- **The counts of a derivation sum to its size.** -/
theorem Skeleton.sum_useCount_eq_nodeCount {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} (τ : G.Derivation R) : ∑ a,
    (↑(PricedGrammars.Skeleton.Derivation.useCount a τ) : ℝ) =
    (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ℝ) := by
  have h := pathStat_eq_sum_useCount (fun _ _ => (1 : ℝ)) τ
  simp only [mul_one] at h
  rw [← h, Derivation.pathStat_eq, Multiset.map_const', Multiset.sum_replicate,
    Derivation.card_uses, nsmul_eq_mul, mul_one]

open ProbabilityTheory Filter Topology Classical in
/-- **Comparison of derivation probabilities**: nonnegative rows at most `(1 + ε)` times other rows
give every derivation at most `(1 + ε)^{|τ|}` times its probability. -/
theorem Skeleton.prob_le_pow_mul_prob {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q Q' : G.ProdFun} {ε : ℝ}
    (h0 : ∀ (T : V) (p : G.Production T), (0 : ℝ) ≤ Q T p)
    (hle : ∀ (T : V) (p : G.Production T), Q T p ≤ ((1 : ℝ) + ε) * Q' T p) {R : V}
    (τ : G.Derivation R) : PricedGrammars.Skeleton.Derivation.prob Q τ ≤ ((1 : ℝ) +
    ε) ^ PricedGrammars.DerivationLaw.nodeCount τ *
    PricedGrammars.Skeleton.Derivation.prob Q' τ := by
  have hsum : ∑ a : Σ T : V, G.Production T, τ.useCount a = DerivationLaw.nodeCount τ := by
    exact_mod_cast sum_useCount_eq_nodeCount τ
  rw [Derivation.prob_eq_prod_pow_useCount, Derivation.prob_eq_prod_pow_useCount,
    ← hsum, ← Finset.prod_pow_eq_pow_sum, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun T _ => Finset.prod_nonneg fun p _ => pow_nonneg (h0 T p) _)
    fun T _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p _ => pow_nonneg (h0 T p) _) fun p _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (h0 T p) (hle T p) _

open PricedGrammars.CountFlow PricedGrammars.DerivationLaw in
open scoped Topology in
/-- The `ℕ`-valued visit count is the `ℝ≥0∞`-valued one. -/
theorem ResidualLedger.visitCount_cast {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (S : V) {R : V} (t : G.Derivation R) :
    (↑(PricedGrammars.ResidualLedger.visitCount G S t) : ENNReal) =
    PricedGrammars.DerivationLaw.derivVisits G t S := by
  induction t with
  | @node R' p ch ih =>
      rw [visitCount, derivVisits_node, Nat.cast_add, Nat.cast_sum]
      congr 1
      · split_ifs <;> simp
      · exact Finset.sum_congr rfl fun c _ => ih c.1 c.2

open ProbabilityTheory Filter Topology Classical in
/-- **At positive rows the probability of a derivation is the exponential of its
log-likelihood**: `P(τ) = exp(Σ_a cnt_τ(a)·ln Q(a))`. -/
theorem Skeleton.prob_eq_exp_sum {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ (T : V) (p : G.Production T), (0 : ℝ) < Q T p) {R : V} (τ : G.Derivation R) :
    PricedGrammars.Skeleton.Derivation.prob Q τ = Real.exp (∑ a,
    (↑(PricedGrammars.Skeleton.Derivation.useCount a τ) : ℝ) * Real.log (Q a.fst
    a.snd)) := by
  rw [Derivation.prob_eq_prod_pow_useCount, Real.exp_sum, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun T _ => Finset.prod_congr rfl fun p _ => ?_
  rw [Real.exp_nat_mul, Real.exp_log (hQ T p)]

end

namespace Skeleton

/-! ### Accumulated charges of a derivation -/

section AccumulatedCharge

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The accumulated charge** of a derivation: the charge `γ` summed over its nodes, the
`derivTotalStat` of `chargeStat γ`. JUNK VALUE: negative charge values are read as
`0`. -/
noncomputable def accumulatedCharge (γ : G.ProdFun) : ∀ T : V, G.Derivation T → ℝ≥0∞ :=
  fun _ w => DerivationLaw.derivTotalStat (DerivationLaw.chargeStat γ) w

/-- Unfolding the accumulated charge. -/
lemma accumulatedCharge_apply (γ : G.ProdFun) (T : V) (w : G.Derivation T) :
    G.accumulatedCharge γ T w =
      DerivationLaw.derivTotalStat (DerivationLaw.chargeStat γ) w := rfl

variable [DecidableEq V]

/-- **The accumulated piece charge** of a derivation: the charge `γ`, read on the cut skeleton,
summed over the nodes of the piece of the derivation (the nodes reached from its root without
crossing a component boundary). JUNK VALUE: negative charge values are read as `0`. -/
noncomputable def pieceAccumulatedCharge (γ : G.ProdFun) : ∀ T : V, G.Derivation T → ℝ≥0∞ :=
  fun _ w => DerivationLaw.derivTotalStat
    (DerivationLaw.chargeStat (G := Condensation.cutGraph G) γ) (G.piece w)

open ProbabilityTheory in
/-- **Splitting a mean by the production at the root**: the mean of `f` over derivations from `R`
under a priced grammar is the sum over the productions `p` of `R` of its mean on the event that the
root applies `p`. -/
theorem PricedGrammar.lintegral_eq_sum_setLIntegral_rootApplies {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar) (R : V)
    (f : G.Derivation R → ENNReal) : ∫⁻ (σ : G.Derivation R), f σ ∂P.derivationMeasure R = ∑ p, ∫⁻
    (σ : G.Derivation R) in {σ | ∃ ch, σ = PricedGrammars.Skeleton.Derivation.node p ch}, f σ
    ∂P.derivationMeasure R := by
  simp_rw [← lintegral_indicator (MeasurableSet.of_discrete)]
  rw [← lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  refine lintegral_congr fun σ => ?_
  cases σ with
  | node q ch =>
      rw [Finset.sum_eq_single q]
      · exact (Set.indicator_of_mem (show Derivation.node q ch ∈
          {σ : G.Derivation R | ∃ ch', σ = Derivation.node q ch'} from ⟨ch, rfl⟩) _).symm
      · intro p _ hp
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨ch', h⟩
        exact hp (Derivation.node.inj h).1.symm
      · intro h; exact absurd (Finset.mem_univ q) h

end AccumulatedCharge

end Skeleton

open Filter Topology PricedGrammars.Skeleton PricedGrammars.DerivationLaw
    PricedGrammars.BranchingGap in
/-- The score of a derivation is monotone in the log-weight table. -/
theorem NaturalDomain.pathStat_mono {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {θ θ' : G.ProdFun} (h : θ ≤ θ') {R : V} (τ : G.Derivation R) :
    PricedGrammars.Skeleton.Derivation.pathStat θ τ ≤ PricedGrammars.Skeleton.Derivation.pathStat θ'
    τ := by
  rw [pathStat_eq_sum_useCount, pathStat_eq_sum_useCount]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a.1 a.2) (Nat.cast_nonneg _)

open Filter Topology PricedGrammars.Skeleton PricedGrammars.DerivationLaw
    PricedGrammars.BranchingGap in
/-- The score of a derivation along an affine slice `θ + Σ_i l_i • f_i`. -/
theorem NaturalDomain.pathStat_add_sum_smul {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    (θ : G.ProdFun) {k : ℕ} (l : Fin k → ℝ) (f : Fin k → G.ProdFun) {R : V} (τ : G.Derivation R) :
    PricedGrammars.Skeleton.Derivation.pathStat (θ + ∑ i, l i • f i) τ =
    PricedGrammars.Skeleton.Derivation.pathStat θ τ + ∑ i, l i *
    PricedGrammars.Skeleton.Derivation.pathStat (f i) τ := by
  simp only [pathStat_eq_sum_useCount, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section

open PricedGrammars.NaturalDomain PricedGrammars.Skeleton PricedGrammars.DerivationLaw
    PricedGrammars.BranchingGap
variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Plugging into a context**: on a productive skeleton, when `s` reaches `R` there is a map
from the derivations from `R` to the derivations from `s` that moves every score difference
unchanged. -/
theorem NaturalDomain.exists_plug (hG : G.Productive) {s R : V} (h : G.Reach s R) :
    ∃ plug : G.Derivation R → G.Derivation s, ∀ (f : G.ProdFun) (τ τ' : G.Derivation R),
      (plug τ).pathStat f - (plug τ').pathStat f = τ.pathStat f - τ'.pathStat f := by
  classical
  induction h with
  | refl => exact ⟨id, fun _ _ _ => rfl⟩
  | @step T S _ q _ hm ih =>
    obtain ⟨plug, hplug⟩ := ih
    have d : ∀ U, G.Derivation U := fun U =>
      Classical.choice (G.nonempty_derivation_of_isProductive (hG U))
    let i0 : Fin (G.mult T q S) := ⟨0, Nat.pos_of_ne_zero hm⟩
    let ch : G.Derivation S → ∀ U, Fin (G.mult T q U) → G.Derivation U := fun τ =>
      Function.update (fun U _ => d U) S (Function.update (fun _ => d S) i0 τ)
    refine ⟨fun τ => plug (Derivation.node q (ch τ)), fun f τ τ' => ?_⟩
    rw [hplug, Derivation.pathStat_node, Derivation.pathStat_node, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨S, i0⟩]
    · simp [ch]
    · rintro ⟨U, i⟩ _ hne
      by_cases hU : U = S
      · subst hU
        have hi : i ≠ i0 := fun h => hne (by rw [h])
        simp [ch, hi]
      · simp [ch, hU]
    · simp

end

open InformationTheory in
/-- **The total uses of proper rows are their total visitation**: on a grammar,
`Σ_R Σ_p v(R)·Q(p|R) = Σ_R v(R)` for every vector `v` and proper rows `Q`. -/
theorem Skeleton.sum_sum_mul_of_isProperLaw {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (v : V → ℝ) : ∑ R, ∑ p, v R * Q R p = ∑ R, v R := by
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [← Finset.mul_sum, hQ.2 R, mul_one]

end PricedGrammars
