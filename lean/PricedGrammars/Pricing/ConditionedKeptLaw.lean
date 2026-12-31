/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.DepthLimit
public import PricedGrammars.StructureChange.SharePolicy
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredMask
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.DepthLimitDerivations

/-!
# A law conditioned on the kept derivations: a kept set and a height bound

Deleting productions (a kept set `A`) or bounding the height of a derivation (the depth-limited
skeleton at a bound `K`) keeps a subset of the derivations of `G`. A law `Q` of `G` conditioned
on that subset is again a branching law on the new skeleton: its rows are the Doob transform of
`Q` by the probability of finishing inside the subset,

  `Q'(p | R) = Q(p | R) · Π_S z(S)^{c_p(S)} / z(R)`,

where `z(R)` is the probability, under `Q`, that a derivation from `R` stays in the subset. This
file names `z` and these rows for both subsets, and the share vector whose pricing they are.

* **The kept probability.** `keptMass Q A τ` is the probability of the derivation `τ` under `Q` when
  every production it applies is kept, and `0` otherwise; `keptProb Q A R` sums it over the
  derivations from `R`. It satisfies the one-step equation
  `z(R) = Σ_{p ∈ A R} Q(p | R) · Π_S z(S)^{c_p(S)}` and is at most one under a proper law; when
  every production is kept and the rows are nonnegative, the kept weight of a derivation is its
  probability. At nonnegative rows the kept weight is the probability restricted to the kept
  derivations, so under a proper subcritical law `keptProb Q A R` is the mass the derivation law
  from `R` gives them.
* **The height-bounded mass.** `heightMass Q n R` is the probability, under `Q`, that a
  derivation from `R` has height at most `n`, by the one-step recursion; under a proper law it is
  the truncated extinction mass.
* **The conditioned rows** on the masked skeleton of a kept set, on the restriction along a
  family at a start that derives within it (no junk value at a rule of the restriction), and on
  the depth-limited skeleton (where the copy `(R, d)` conditions on height at most `K - d`).
* **The law-keeping share vectors**: the share vectors the chart reads off, at a charge of the new
  skeleton, the conditioned rows of the pricing `chart γ m` of `G`.

## Main definitions

* `Skeleton.keptMass`, `Skeleton.keptProb` — the kept probability.
* `Skeleton.maskConditionedRows` — the conditioned rows on `G.maskSub A` of a kept set `A`.
* `Skeleton.keptConditionedRows`, `Skeleton.maskConditionedRowsAt` — the conditioned rows on the
  restriction along a family `K` at a start `s` deriving within `K` (`restrictToKept K s hs`);
  `maskConditionedRowsAt` is `keptConditionedRows` under the name its users read.
* `Skeleton.maskLawShares`, `Skeleton.maskLawSharesAt` — the share vectors the chart reads off them
  (the rows taken at the pricing of `G`).
* `Skeleton.maskAgreement` — at a rule every rule it reaches keeping all its productions,
  `G` agrees, below the rule, with the masked skeleton of a kept set.
* `Skeleton.heightMass` — the height-bounded finishing mass.
* `Skeleton.depthConditionedRows`, `Skeleton.depthLawShares` — the conditioned rows on
  the depth-limited skeleton at an unrefused bound and the share vector the chart reads off them.

## Main results

* `keptProb_recursion` — the one-step equation.
* `keptProb_eq_sum_maskSub`, `toReal_keptProb_eq_sum` — the one-step equation as a sum over the
  productions of the family at the rule, for any family (in `ℝ≥0∞`, and in `ℝ` under a proper
  law).
* `maskSub_reach_iff_of_agree` — two families keeping the same productions at every rule reached
  along the second have the same reach, for any two families;
  `maskSub_reach_iff_of_agree_keptSet` reads it on the masked skeletons of two kept sets.
* `keptMass_node`, `keptMass_univ_eq_ofReal_prob` — the weight at a node (zero at a deleted
  production); with every production kept and nonnegative rows, the weight is the derivation's
  probability.
* `keptMass_le_weight`, `keptProb_le_one`, `keptProb_ne_top` — bounds under a proper law.
* `keptMass_eq_indicator` — at nonnegative rows, the kept weight of a derivation is its
  probability when every production it applies is kept, and `0` otherwise.
* `derivationMeasure_setOf_forall_mem_uses` — at proper subcritical rows, the derivation law
  from `s` gives the derivations applying only kept productions the mass `keptProb Q K s`.
* `keptProb_ne_zero_of_isMaskProductive`, `keptProb_eq_zero_of_not_isMaskProductive` — a rule that
  derives within the kept family has positive kept probability under a law positive on it; on a
  skeleton, a rule that does not has kept probability zero.
* `sum_maskConditionedRows`, `maskConditionedRows_pos` — on the masked skeleton of a kept set, under
  a proper law, the conditioned rows sum to one where the rule's kept probability is positive, and
  are positive where the row entry and the kept probabilities of the rule and of its referenced
  rules are positive.
* `sum_keptConditionedRows`, `keptConditionedRows_pos`, `isProperLaw_keptConditionedRows`,
  `isProperLaw_maskConditionedRowsAt`, `isPositiveLaw_maskConditionedRowsAt` — the conditioned rows
  are a strictly positive proper law on the restriction along `K`, under a proper law positive on
  `K`.
* `heightMass_nonneg`, `ofReal_heightMass`, `exists_height_le_of_heightMass_ne_zero`,
  `heightMass_pos_of_isMaskProductive` — the height-bounded mass, its identity with the truncated
  extinction mass, and its support.
* `isMaskProductive_growRule_of_not_isGrowRefused` —
  every surviving copy of a depth limit that is not refused
  derives within the depth kept set of the depth replication.
* `sum_depthConditionedRows`, `depthConditionedRows_pos`, `isProperLaw_depthConditionedRows`,
  `isPositiveLaw_depthConditionedRows` — the same for the depth-limited skeleton when it is not
  refused.
* `keptMass_eq_univ_of_reach`, `keptProb_eq_one_of_reach`, `maskConditionedRows_eq_of_reach` —
  below a fully kept region nothing is lost to a mask: the kept weight is the unmasked one, the
  kept probability is one under a proper subcritical law, and the conditioned rows are the rows.

## Modeling decisions

* **Pricing coordinates.** The conditioned rows only NAME a target law. What a grammar installs
  is the share vector `maskLawShares` / `depthLawShares` that the chart reads off the target at a
  charge of the new skeleton (the family's, supplied by the caller); no probability row is ever
  edited or installed.
* **Finishing is read on `G`.** The kept probability is computed on `G` for any family of
  productions, kept set or not: a rule with no kept production cannot finish (weight `0`).
* **The masked skeleton only of a kept set; the conditioned law at a start on the restriction.**
  `G.maskSub A` is formed only for a kept set (a production kept at every rule). The conditioning at
  a start, which prunes the rules that can no longer finish, is read on the restriction along the
  family (`restrictToKept`): its rules all derive within the family, so under a proper law positive
  on the family the rows carry no junk value there. Statements about reach along an arbitrary family
  are stated on the plain relation `CountFlow.UsedReaches`, with no masked skeleton formed.
* **Values in `ℝ≥0∞`, rows in `ℝ`.** The kept probability is an infinite sum and lives in
  `ℝ≥0∞`; the rows read its real part. The height-bounded mass is a finite recursion and is
  real-valued.
* **Universes.** The kept-set part is stated over `V : Type*`; the depth-limit part over
  `V : Type`, as the depth-limited skeleton is.

## Scope

Proved: the one-step equations, the bounds, the support of both masses, the kept probability as the
derivation law's mass on the kept derivations (proper subcritical rows), and that the conditioned
rows on the restriction along a family and on the depth limit are strictly positive proper laws,
under a proper law positive on the family (at the depth limit, under a strictly positive law and a
bound that is not refused). The identity of the conditioned rows on the restriction along the
support of a law with its extinction-dual rows is not stated here (it needs the finishing
probabilities, read in a later module). NOT proved here: that the conditioned rows are subcritical
(needed, with properness and positivity, for `Skeleton.isShareVector_lawShares` and
`Skeleton.chart_lawShares` to apply), and the per-derivation identity — that the probability of a
kept derivation under the conditioned rows is its probability under `Q` divided by the kept
probability of the root — which is what makes the law vector keep the conditioned law. These remain
for the statements that use these definitions.

## Tags

conditioned law, Doob transform, kept set, depth limit, chart, share vector
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

section Kept

variable {V : Type*} [Fintype V] (G : Skeleton V)

open Classical in
/-- **The kept weight of a derivation**: its probability under the rows `Q`, `Π Q(p_u | R_u)` over
its nodes, when every production it applies lies in the kept set `A`, and `0` otherwise. The rows
enter through `ENNReal.ofReal`, so a negative entry counts as `0`. -/
noncomputable def keptMass (Q : G.ProdFun) (A : ∀ R, Finset (G.Production R)) :
    ∀ {R : V}, G.Derivation R → ℝ≥0∞
  | R, .node p ch =>
      (if p ∈ A R then ENNReal.ofReal (Q R p) else 0) *
        ∏ c : Σ S : V, Fin (G.mult R p S), keptMass Q A (ch c.1 c.2)

/-- **The kept probability** of a rule `R`: the total kept weight of the derivations from `R` —
under a law `Q`, the probability that a derivation from `R` applies only kept productions. -/
noncomputable def keptProb (Q : G.ProdFun) (A : ∀ R, Finset (G.Production R)) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, G.keptMass Q A τ

variable {G}

open Classical in
/-- The kept weight of a node: the kept row entry times the kept weights of the children. -/
theorem keptMass_node (Q : G.ProdFun) (A : ∀ R, Finset (G.Production R)) {R : V} (p : G.Production
    R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    G.keptMass Q A (.node p ch) =
      (if p ∈ A R then ENNReal.ofReal (Q R p) else 0) *
        ∏ c : Σ S : V, Fin (G.mult R p S), G.keptMass Q A (ch c.1 c.2) := by
  rw [keptMass]

/-- **When every production is kept** the kept weight of a derivation is its probability under
nonnegative rows. -/
theorem keptMass_univ_eq_ofReal_prob {Q : G.ProdFun} (hQ : ∀ T q, 0 ≤ Q T q) :
    ∀ {R : V} (τ : G.Derivation R),
      G.keptMass Q (fun _ => Finset.univ) τ = ENNReal.ofReal (τ.prob Q)
  | R, .node p ch => by
    classical
    rw [keptMass_node, if_pos (Finset.mem_univ p), Derivation.prob_node,
      ENNReal.ofReal_mul (hQ R p),
      ENNReal.ofReal_prod_of_nonneg fun c _ => Derivation.prob_nonneg hQ _]
    exact congrArg _ (Finset.prod_congr rfl fun c _ => keptMass_univ_eq_ofReal_prob hQ _)

/-- Unfolding the kept probability. -/
theorem keptProb_eq (Q : G.ProdFun) (A : ∀ R, Finset (G.Production R)) (R : V) :
    G.keptProb Q A R = ∑' τ : G.Derivation R, G.keptMass Q A τ := rfl

open Classical in
/-- **The one-step equation of the kept probability**: at a rule `R`,
`z(R) = Σ_p [p ∈ A R] Q(p | R) · Π_S z(S)^{c_p(S)}`. -/
theorem keptProb_recursion (Q : G.ProdFun) (A : ∀ R, Finset (G.Production R)) {R : V}
    :
    G.keptProb Q A R = ∑ p : G.Production R,
      (if p ∈ A R then ENNReal.ofReal (Q R p) else 0) *
        ∏ S : V, G.keptProb Q A S ^ G.mult R p S :=
  tsum_derivation _ (fun _ w => G.keptMass Q A w) _
    fun p ch => keptMass_node Q A p ch

/-- **The one-step equation over the kept productions**: at a rule `R`,
`z(R) = Σ_{p ∈ A R} Q(p | R) · Π_S z(S)^{c_p(S)}`, for any
family `A` of productions (the sum is empty, and `z(R) = 0`, at a rule where `A` keeps
nothing). -/
theorem keptProb_eq_sum_maskSub (Q : G.ProdFun) (A : ∀ R, Finset (G.Production R)) {R : V}
    :
    G.keptProb Q A R = ∑ p ∈ A R,
      ENNReal.ofReal (Q R p) * ∏ S : V, G.keptProb Q A S ^ G.mult R p S := by
  classical
  rw [keptProb_recursion Q A]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- **The kept weight is at most the weight** of the derivation under the law of the rows. Here the
rows form a proper law. -/
theorem keptMass_le_weight {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (A : ∀ R, Finset (G.Production R)) : ∀ {R : V} (τ : G.Derivation R),
      G.keptMass Q A τ ≤ derivMass (G.rowsLaw Q hQ) τ
  | R, .node p ch => by
    classical
    rw [keptMass_node]
    change _ ≤ (G.rowsLaw Q hQ).productionLaw R p *
      ∏ c : Σ S : V, Fin (G.mult R p S), derivMass (G.rowsLaw Q hQ) (ch c.1 c.2)
    have he : (G.rowsLaw Q hQ).productionLaw R p = ENNReal.ofReal (Q R p) := by
      exact G.rowsLaw_productionLaw_apply Q hQ R p
    rw [he]
    refine mul_le_mul' ?_ (Finset.prod_le_prod' fun c _ => keptMass_le_weight hQ A _)
    split_ifs
    · exact le_rfl
    · exact zero_le

/-- **The kept probability is at most one** under a proper law. -/
theorem keptProb_le_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (A : ∀ R, Finset (G.Production R))
    (R : V) : G.keptProb Q A R ≤ 1 :=
  (ENNReal.tsum_le_tsum fun τ => keptMass_le_weight hQ A τ).trans (mass_le_one _ R)

/-- The kept probability is finite under a proper law. -/
theorem keptProb_ne_top {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (A : ∀ R, Finset (G.Production R))
    (R : V) : G.keptProb Q A R ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (keptProb_le_one hQ A R)

/-- **A rule that derives within the kept family has positive kept probability** under a law
positive on the kept productions: deriving within `A` means a kept production whose every
referenced rule again derives within `A`. No masked skeleton is formed. -/
theorem keptProb_ne_zero_of_isMaskProductive {Q : G.ProdFun} {A : ∀ R, Finset (G.Production R)}
    (hpos : ∀ R, ∀ p ∈ A R, 0 < Q R p) {R : V} (hR : G.IsMaskProductive A R) :
    G.keptProb Q A R ≠ 0 := by
  classical
  induction hR with
  | @step R p hp _ ih =>
    rw [keptProb_recursion Q A]
    intro h0
    have hterm := Finset.sum_eq_zero_iff.1 h0 p (Finset.mem_univ _)
    rw [if_pos hp] at hterm
    refine (mul_ne_zero (ENNReal.ofReal_pos.2 (hpos R p hp)).ne'
      (Finset.prod_ne_zero_iff.2 fun S _ => ?_)) hterm
    by_cases hm : G.mult R p S = 0
    · rw [hm, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (ih S hm)

/-- **A derivation of positive kept weight derives within the kept family**: a
derivation from `R` whose kept weight is not zero applies only kept productions, so
`R` derives within `A`. -/
theorem isMaskProductive_of_keptMass_ne_zero {Q : G.ProdFun}
    {A : ∀ R, Finset (G.Production R)} :
    ∀ {R : V} (τ : G.Derivation R), G.keptMass Q A τ ≠ 0 → G.IsMaskProductive A R
  | R, .node p ch, hτ => by
    classical
    rw [keptMass_node] at hτ
    obtain ⟨hp, hch⟩ := mul_ne_zero_iff.1 hτ
    have hpA : p ∈ A R := by
      by_contra h
      rw [if_neg h] at hp
      exact hp rfl
    refine .step p hpA fun S hS => ?_
    exact isMaskProductive_of_keptMass_ne_zero _
      (Finset.prod_ne_zero_iff.1 hch ⟨S, ⟨0, Nat.pos_of_ne_zero hS⟩⟩ (Finset.mem_univ _))

/-- **A rule that does not derive within the kept family has kept probability zero**, on a
skeleton. -/
theorem keptProb_eq_zero_of_not_isMaskProductive (Q : G.ProdFun)
    (A : ∀ R, Finset (G.Production R)) {R : V} (hR : ¬ G.IsMaskProductive A R) :
    G.keptProb Q A R = 0 :=
  ENNReal.tsum_eq_zero.2 fun τ =>
    by_contra fun h => hR (isMaskProductive_of_keptMass_ne_zero τ h)

/-! ### The conditioned rows on the masked skeleton -/

variable (G)

/-- **The rows of `Q` conditioned on the kept derivations**, read on the masked skeleton of a kept
set: at a kept production `p` of `R`, `Q(p | R) · Π_S z(S)^{c_p(S)} / z(R)` with `z` the real part
of the kept probability. They name the target law of a kept set; what a grammar installs is the
share vector `maskLawShares` the chart reads off them, never these rows. JUNK VALUE: `0` where
`z(R) = 0` (a rule that cannot finish through kept productions) or where `z` is infinite (only for
an improper `Q`). -/
noncomputable def maskConditionedRows (Q : G.ProdFun) (A : G.KeptSet) : (G.maskSub A).ProdFun :=
  fun R p => Q R p.1 * (∏ S : V, (G.keptProb Q A S).toReal ^ G.mult R p.1 S) /
    (G.keptProb Q A R).toReal

/-- **The rows of `Q` conditioned on the kept derivations, read on the restriction along `K`** at
a start `s` that derives within `K`: at a production `p` of a rule `R` of the restriction,
`Q(p | R) · Π_S z(S)^{c_p(S)} / z(R)`, `z` the real part of the kept probability. Every rule of
the restriction derives within `K`, so under a proper law positive on `K` the value `z(R)` is
positive and finite there
(`keptProb_ne_zero_of_isMaskProductive`, `keptProb_ne_top`): no junk value at
a rule of the restriction. They name the target law; what a grammar installs is the share vector
`maskLawSharesAt` the chart reads off them, never these rows. -/
noncomputable def keptConditionedRows (Q : G.ProdFun) (K : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive K s) : (G.restrictToKept K s hs).ProdFun :=
  fun R p => Q R.1 p.1 * (∏ S : V, (G.keptProb Q K S).toReal ^ G.mult R.1 p.1 S) /
    (G.keptProb Q K R.1).toReal

/-- **The conditioned rows at the start `s`**: the rows of `Q` conditioned on the derivations
applying only productions of `K`, read on the restriction along `K` at `s` (the rules `s` reaches
through kept productions that still derive within `K`); the rows `keptConditionedRows`. -/
noncomputable def maskConditionedRowsAt (s : V) (Q : G.ProdFun) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s) : (G.restrictToKept K s hs).ProdFun :=
  G.keptConditionedRows Q K s hs

variable {G}

/-- Unfolding the conditioned rows. -/
theorem maskConditionedRows_apply (Q : G.ProdFun) (A : G.KeptSet) (R : V)
    (p : (G.maskSub A).Production R) :
    G.maskConditionedRows Q A R p = Q R p.1 * (∏ S : V, (G.keptProb Q A S).toReal ^
      G.mult R p.1 S) / (G.keptProb Q A R).toReal := rfl

/-- Unfolding the conditioned rows on the restriction along `K`. Here the start derives within `K`.
-/
theorem keptConditionedRows_apply (Q : G.ProdFun) (K : ∀ R, Finset (G.Production R)) {s : V}
    (hs : G.IsMaskProductive K s) (R : {R : V // R ∈ G.keptReachSet K s hs})
    (p : (G.restrictToKept K s hs).Production R) :
    G.keptConditionedRows Q K s hs R p = Q R.1 p.1 * (∏ S : V, (G.keptProb Q K S).toReal ^
      G.mult R.1 p.1 S) / (G.keptProb Q K R.1).toReal := rfl

/-- **The real one-step equation over the kept productions** under a proper law, for any family
`A` of productions: at a rule `R`,
`z(R) = Σ_{p ∈ A R} Q(p | R) · Π_S z(S)^{c_p(S)}` with `z` the real part of the kept
probability. -/
theorem toReal_keptProb_eq_sum {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (A : ∀ R, Finset (G.Production R)) {R : V} :
    (G.keptProb Q A R).toReal = ∑ p ∈ A R,
      Q R p * ∏ S : V, (G.keptProb Q A S).toReal ^ G.mult R p S := by
  rw [keptProb_eq_sum_maskSub Q A, ENNReal.toReal_sum fun p _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (keptProb_ne_top hQ A S))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hQ.1 R p), ENNReal.toReal_prod]
  simp only [ENNReal.toReal_pow]

/-- **The conditioned rows sum to one** at every rule of the masked skeleton with a kept
production and positive kept probability, under a proper law. -/
theorem sum_maskConditionedRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {A : G.KeptSet} {R : V}
    (hz : G.keptProb Q A R ≠ 0) :
    ∑ p : (G.maskSub A).Production R, G.maskConditionedRows Q A R p = 1 := by
  have hzr : (G.keptProb Q A R).toReal ≠ 0 :=
    (ENNReal.toReal_pos hz (keptProb_ne_top hQ A R)).ne'
  simp only [maskConditionedRows_apply]
  rw [← Finset.sum_div, ← div_self hzr, toReal_keptProb_eq_sum hQ A]
  exact congrArg (· / _) (Finset.sum_coe_sort (A R) fun p =>
    Q R p * ∏ S : V, (G.keptProb Q A S).toReal ^ G.mult R p S)

/-- **The conditioned rows are positive** at a kept production of positive row entry whose rule
and referenced rules all have positive kept probability, under a proper law. -/
theorem maskConditionedRows_pos {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {A : G.KeptSet} {R : V} (p : (G.maskSub A).Production R) (hp : 0 < Q R p.1)
    (hz : G.keptProb Q A R ≠ 0) (hS : ∀ S, G.mult R p.1 S ≠ 0 → G.keptProb Q A S ≠ 0) :
    0 < G.maskConditionedRows Q A R p := by
  rw [maskConditionedRows_apply]
  refine div_pos (mul_pos hp (Finset.prod_pos fun S _ => ?_))
    (ENNReal.toReal_pos hz (keptProb_ne_top hQ A R))
  by_cases hm : G.mult R p.1 S = 0
  · rw [hm, pow_zero]; exact one_pos
  · exact pow_pos (ENNReal.toReal_pos (hS S hm) (keptProb_ne_top hQ A S)) _

/-- **The real one-step equation read on the restriction along `K`**: at a rule `R` of the
restriction, under a proper law, `z(R)` is the sum over the productions of the restriction of
`Q(p | R) · Π_S z(S)^{c_p(S)}`, provided every kept production of `R` referencing a rule that does
not derive within `K` loses that rule's kept probability (`hzero`; it always does,
`keptProb_eq_zero_of_not_isMaskProductive`). Here the start derives within `K`. -/
theorem toReal_keptProb_eq_sum_restrictToKept {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {K : ∀ R, Finset (G.Production R)} {s : V} (hs : G.IsMaskProductive K s)
    (R : {R : V // R ∈ G.keptReachSet K s hs})
    (hzero : ∀ p ∈ K R.1, ∀ S, G.mult R.1 p S ≠ 0 → ¬ G.IsMaskProductive K S →
      G.keptProb Q K S = 0) :
    (G.keptProb Q K R.1).toReal = ∑ p : (G.restrictToKept K s hs).Production R,
      Q R.1 p.1 * ∏ S : V, (G.keptProb Q K S).toReal ^ G.mult R.1 p.1 S := by
  classical
  have hterm : ∀ p : G.Production R.1,
      ((if p ∈ K R.1 then ENNReal.ofReal (Q R.1 p) else 0) *
        ∏ S : V, G.keptProb Q K S ^ G.mult R.1 p S).toReal =
      if p ∈ G.keptProductiveMask K R.1 then
        Q R.1 p * ∏ S : V, (G.keptProb Q K S).toReal ^ G.mult R.1 p S else 0 := by
    intro p
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
    simp only [ENNReal.toReal_pow]
    by_cases hp : p ∈ G.keptProductiveMask K R.1
    · rw [if_pos ((G.mem_keptProductiveMask K).1 hp).1, if_pos hp,
        ENNReal.toReal_ofReal (hQ.1 _ p)]
    · rw [if_neg hp]
      by_cases hpK : p ∈ K R.1
      · obtain ⟨S, hS, hg⟩ : ∃ S, G.mult R.1 p S ≠ 0 ∧ ¬ G.IsMaskProductive K S := by
          by_contra h
          exact hp ((G.mem_keptProductiveMask K).2
            ⟨hpK, fun S hS => by_contra fun hg => h ⟨S, hS, hg⟩⟩)
        rw [Finset.prod_eq_zero (Finset.mem_univ S)
          (by rw [hzero p hpK S hS hg, ENNReal.toReal_zero, zero_pow hS]), mul_zero]
      · rw [if_neg hpK, ENNReal.toReal_zero, zero_mul]
  rw [keptProb_recursion Q K, ENNReal.toReal_sum fun p _ => ENNReal.mul_ne_top
    (by split_ifs <;> simp) (ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top
      (keptProb_ne_top hQ K S))]
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.sum_filter]
  change _ = ∑ p : {q : G.Production R.1 // q ∈ G.keptProductiveMask K R.1},
    Q R.1 p.1 * ∏ S : V, (G.keptProb Q K S).toReal ^ G.mult R.1 p.1 S
  rw [Finset.sum_coe_sort (G.keptProductiveMask K R.1) (fun p => Q R.1 p *
    ∏ S : V, (G.keptProb Q K S).toReal ^ G.mult R.1 p S)]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- **The conditioned rows on the restriction along `K` sum to one** at a rule `R` of the
restriction, under a proper law positive on `K`, provided (as in
`toReal_keptProb_eq_sum_restrictToKept`) a kept production of `R` referencing a rule that does not
derive within `K` loses that rule's kept probability. Here the start derives within `K`. -/
theorem sum_keptConditionedRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {K : ∀ R, Finset (G.Production R)} (hpos : ∀ R, ∀ p ∈ K R, 0 < Q R p) {s : V}
    (hs : G.IsMaskProductive K s) (R : {R : V // R ∈ G.keptReachSet K s hs})
    (hzero : ∀ p ∈ K R.1, ∀ S, G.mult R.1 p S ≠ 0 → ¬ G.IsMaskProductive K S →
      G.keptProb Q K S = 0) :
    ∑ p : (G.restrictToKept K s hs).Production R, G.keptConditionedRows Q K s hs R p = 1 := by
  have hzr : (G.keptProb Q K R.1).toReal ≠ 0 :=
    (ENNReal.toReal_pos (keptProb_ne_zero_of_isMaskProductive hpos
      (G.isMaskProductive_of_mem_keptReachSet K hs R.2)) (keptProb_ne_top hQ K R.1)).ne'
  simp only [keptConditionedRows_apply]
  rw [← Finset.sum_div, ← toReal_keptProb_eq_sum_restrictToKept hQ hs R hzero, div_self hzr]

/-- **The conditioned rows on the restriction along `K` are positive** at every production of every
rule of the restriction, under a proper law positive on `K`. Here the start derives within `K`. -/
theorem keptConditionedRows_pos {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {K : ∀ R, Finset (G.Production R)} (hpos : ∀ R, ∀ p ∈ K R, 0 < Q R p) {s : V}
    (hs : G.IsMaskProductive K s) (R : {R : V // R ∈ G.keptReachSet K s hs})
    (p : (G.restrictToKept K s hs).Production R) :
    0 < G.keptConditionedRows Q K s hs R p := by
  have hp := (G.mem_keptProductiveMask K).1 p.2
  rw [keptConditionedRows_apply]
  refine div_pos (mul_pos (hpos R.1 p.1 hp.1) (Finset.prod_pos fun S _ => ?_))
    (ENNReal.toReal_pos (keptProb_ne_zero_of_isMaskProductive hpos
      (G.isMaskProductive_of_mem_keptReachSet K hs R.2)) (keptProb_ne_top hQ K R.1))
  by_cases hm : G.mult R.1 p.1 S = 0
  · rw [hm, pow_zero]; exact one_pos
  · exact pow_pos (ENNReal.toReal_pos (keptProb_ne_zero_of_isMaskProductive hpos (hp.2 S hm))
      (keptProb_ne_top hQ K S)) _

/-- **The conditioned rows are a proper law on the restriction along `K`**, under a proper law
positive on `K`: no hypothesis on the rules the start reaches. Here the start derives within `K`. -/
theorem isProperLaw_keptConditionedRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {K : ∀ R, Finset (G.Production R)} (hpos : ∀ R, ∀ p ∈ K R, 0 < Q R p) {s : V}
    (hs : G.IsMaskProductive K s) :
    (G.restrictToKept K s hs).IsProperLaw (G.keptConditionedRows Q K s hs) :=
  ⟨fun R p => (keptConditionedRows_pos hQ hpos hs R p).le, fun R =>
    sum_keptConditionedRows hQ hpos hs R fun _ _ _ _ hS =>
      keptProb_eq_zero_of_not_isMaskProductive Q K hS⟩

/-- **The conditioned rows at the start are a proper law on the restriction along `K`**, under a
proper law positive on `K`. Here the start derives within `K`. -/
theorem isProperLaw_maskConditionedRowsAt {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {K : ∀ R, Finset (G.Production R)} (hpos : ∀ R, ∀ p ∈ K R, 0 < Q R p) {s : V}
    (hs : G.IsMaskProductive K s) :
    (G.restrictToKept K s hs).IsProperLaw (G.maskConditionedRowsAt s Q K hs) :=
  isProperLaw_keptConditionedRows hQ hpos hs

/-- **The conditioned rows at the start are strictly positive on the restriction along `K`**, under
a proper law positive on `K`. Here the start derives within `K`. -/
theorem isPositiveLaw_maskConditionedRowsAt {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {K : ∀ R, Finset (G.Production R)} (hpos : ∀ R, ∀ p ∈ K R, 0 < Q R p) {s : V}
    (hs : G.IsMaskProductive K s) :
    (G.restrictToKept K s hs).IsPositiveLaw (G.maskConditionedRowsAt s Q K hs) :=
  fun R p => keptConditionedRows_pos hQ hpos hs R p

end Kept

section KeptLaw

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The share vector keeping the law conditioned on a kept set**, on the masked skeleton: the
share vector the chart reads off, at a charge `γ'` of `G.maskSub A` (the family's, supplied by the
caller), the conditioned rows of the pricing `chart γ m` of `G`. This is the installed object; the
conditioned rows only name its target. JUNK VALUE: the junk of `maskConditionedRows` and of
`chartInv`. -/
noncomputable def maskLawShares (A : G.KeptSet) (γ' : (G.maskSub A).ProdFun)
    (γ m : G.ProdFun) : (G.maskSub A).ProdFun :=
  (G.maskSub A).lawShares γ' (G.maskConditionedRows (G.chart γ m) A)

/-- **The share vector keeping the conditioned law at the start `s`**, on the restriction along
`K` at `s`: the share vector the chart reads off, at a charge `γ'` of the restriction, the
conditioned rows `maskConditionedRowsAt` of the pricing `chart γ m` of `G`. The installed object is
this share vector, never the rows. JUNK VALUE: the junk of `chartInv`, and of the rows where
`chart γ m` is not a proper law positive on `K`. -/
noncomputable def maskLawSharesAt (s : V) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s) (γ' : (G.restrictToKept K s hs).ProdFun) (γ m : G.ProdFun) :
    (G.restrictToKept K s hs).ProdFun :=
  (G.restrictToKept K s hs).lawShares γ' (G.maskConditionedRowsAt s (G.chart γ m) K hs)

end KeptLaw

/-! ### The height-bounded mass and the depth limit -/

section Height

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The height-bounded finishing mass** `heightMass Q n R`: under the rows `Q`, the probability
that a derivation from `R` has height at most `n`, by the one-step recursion — `0` at height
`0`, and `Σ_p Q(p | R) · Π_S heightMass Q n S ^ c_p(S)` at height `n + 1`. No junk value; for
rows that are not a proper law it is the same polynomial recursion. -/
noncomputable def heightMass (Q : G.ProdFun) : ℕ → V → ℝ
  | 0, _ => 0
  | n + 1, R =>
      ∑ p : G.Production R, Q R p * ∏ S : V, heightMass Q n S ^ G.mult R p S

variable {G}

/-- The height-bounded mass at height `0`. -/
theorem heightMass_zero (Q : G.ProdFun) (R : V) :
    G.heightMass Q 0 R = 0 := rfl

/-- **The one-step recursion** of the height-bounded mass at a rule. -/
theorem heightMass_succ (Q : G.ProdFun) (n : ℕ) {R : V} :
    G.heightMass Q (n + 1) R = ∑ p : G.Production R, Q R p * ∏ S : V, G.heightMass Q n S ^ G.mult R
        p S :=
  rfl

/-- The height-bounded mass is nonnegative for nonnegative rows. -/
theorem heightMass_nonneg {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) :
    ∀ (n : ℕ) (R : V), 0 ≤ G.heightMass Q n R
  | 0, R => by rw [heightMass_zero]
  | n + 1, R => by
    rw [heightMass_succ Q n]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hQ R p)
      (Finset.prod_nonneg fun S _ => pow_nonneg (heightMass_nonneg hQ n S) _)

/-- **A positive height-bounded mass is witnessed by a derivation** of height at most the bound. -/
theorem exists_height_le_of_heightMass_ne_zero (Q : G.ProdFun) :
    ∀ (n : ℕ) {R : V}, G.heightMass Q n R ≠ 0 → ∃ τ : G.Derivation R, height τ ≤ n
  | 0, R, h => by
    exact absurd (heightMass_zero Q R) h
  | n + 1, R, h => by
    classical
    rw [heightMass_succ Q n] at h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hprod := (mul_ne_zero_iff.1 hp).2
    have hS : ∀ S, G.mult R p S ≠ 0 → G.heightMass Q n S ≠ 0 := fun S hm h0 =>
      Finset.prod_ne_zero_iff.1 hprod S (Finset.mem_univ _) (by rw [h0, zero_pow hm])
    have hw : ∀ S (i : Fin (G.mult R p S)), ∃ τ : G.Derivation S, height τ ≤ n := fun S i =>
      exists_height_le_of_heightMass_ne_zero Q n (hS S (Fin.pos i).ne')
    refine ⟨.node p fun S i => (hw S i).choose, (height_node_le_succ p _ n).2 fun c => ?_⟩
    exact (hw c.1 c.2).choose_spec

/-- **The height-bounded mass is the truncated extinction mass** of the law of a proper `Q`. -/
theorem ofReal_heightMass {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    ∀ (n : ℕ) (R : V), ENNReal.ofReal (G.heightMass Q n R) = truncMass (G.rowsLaw Q hQ) n R
  | 0, R => by
    rw [heightMass_zero, truncMass_zero, ENNReal.ofReal_zero]
  | n + 1, R => by
    rw [heightMass_succ Q n, truncMass_succ _,
      ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hQ.1 R p)
        (Finset.prod_nonneg fun S _ => pow_nonneg (heightMass_nonneg hQ.1 n S) _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.ofReal_mul (hQ.1 R p), ENNReal.ofReal_prod_of_nonneg fun S _ =>
      pow_nonneg (heightMass_nonneg hQ.1 n S) _]
    simp only [Skeleton.rowsLaw_productionLaw_apply]
    refine congrArg _ (Finset.prod_congr rfl fun S _ => ?_)
    rw [ENNReal.ofReal_pow (heightMass_nonneg hQ.1 n S), ofReal_heightMass hQ n S]

end Height

section DepthLimit

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A copy that derives within the depth kept set has positive height-bounded mass**: under a
strictly positive law, a copy `(R, k)` of the depth replication deriving within `G.depthMask K`
gives `R` a positive probability of finishing within height `K - k`. -/
theorem heightMass_pos_of_isMaskProductive {K : ℕ} [NeZero K] {Q : G.ProdFun}
    (hpos : G.IsPositiveLaw Q) {y : Σ _ : V, Fin K}
    (h : (G.depthReplicate K).IsMaskProductive (G.depthMask K) y) :
    0 < G.heightMass Q (K - y.2) y.1 := by
  induction h with
  | @step y e he _ ih =>
    obtain ⟨R, d⟩ := y
    have hd := d.isLt
    have hK : K - (d : ℕ) = (K - d - 1) + 1 := by omega
    dsimp only
    rw [hK, heightMass_succ Q _]
    have hnn : ∀ q ∈ Finset.univ,
        0 ≤ Q R q * ∏ S : V, G.heightMass Q (K - d - 1) S ^ G.mult R q S :=
      fun q _ => mul_nonneg (hpos R q).le (Finset.prod_nonneg fun S _ =>
        pow_nonneg (heightMass_nonneg (fun R p => (hpos R p).le) _ S) _)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_univ (G.depthForgetProduction
        e)))
    refine mul_pos (hpos R _) (Finset.prod_pos fun S _ => ?_)
    by_cases hm : G.mult R (G.depthForgetProduction e) S = 0
    · rw [hm, pow_zero]; exact one_pos
    · have hlt : (d : ℕ) + 1 < K := by
        by_contra hge
        exact hm ((G.mem_depthMask_of_last (by dsimp only; omega) e).1 he S)
      have hmult := G.depthReplicate_mult_succ hlt he S
      have := ih ⟨S, ⟨(d : ℕ) + 1, hlt⟩⟩ (by rw [hmult]; exact hm)
      refine pow_pos ?_ _
      simpa [Nat.sub_sub] using this

variable (G) (s : V) (K : ℕ) [NeZero K]

/-- **The rows of `Q` conditioned on height at most `K`**, read on the depth-limited skeleton at
an unrefused bound (`hr`, under which the skeleton is formed): at
the surviving copy `(R, d)` and the surviving copy of a production `p` of `R`,
`Q(p | R) · Π_S heightMass Q (K - d - 1) S ^ c_p(S) / heightMass Q (K - d) R` — the derivation
below a copy at depth `d` conditioned on height at most `K - d`. They name the target law of the
depth limit; what a grammar installs is the share vector `depthLawShares` the chart reads off them,
never these rows. JUNK VALUE: `0` at a copy whose height-bounded mass vanishes. -/
noncomputable def depthConditionedRows (hr : ¬ G.IsGrowRefused s K) (Q : G.ProdFun) :
    (G.growGrammar s K hr).ProdFun :=
  fun x e => Q x.1.1 (G.depthForgetProduction e.1) *
    (∏ S : V, G.heightMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (G.depthForgetProduction e.1) S) /
      G.heightMass Q (K - x.1.2) x.1.1

/-- **The share vector keeping the law conditioned on height at most `K`**: the share vector the
chart reads off, at a charge `γ'` of the depth-limited skeleton (the family's on each copy, supplied
by the caller), the conditioned rows of the pricing `chart γ m` of `G`. This is the installed
object; the rows only name its target. JUNK VALUE: the junk of `depthConditionedRows` and of
`chartInv`. -/
noncomputable def depthLawShares (hr : ¬ G.IsGrowRefused s K) (γ' : (G.growGrammar s K hr).ProdFun)
    (γ m : G.ProdFun) : (G.growGrammar s K hr).ProdFun :=
  (G.growGrammar s K hr).lawShares γ' (G.depthConditionedRows s K hr (G.chart γ m))

variable {G s K}

/-- Unfolding the conditioned rows of the depth limit. Here the depth limit at the bound `K` is not
refused. -/
theorem depthConditionedRows_apply (hr : ¬ G.IsGrowRefused s K) (Q : G.ProdFun)
    (x : G.GrowRule s K hr) (e : (G.growGrammar s K hr).Production x) :
    G.depthConditionedRows s K hr Q x e = Q x.1.1 (G.depthForgetProduction e.1) *
      (∏ S : V, G.heightMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (G.depthForgetProduction e.1) S) /
        G.heightMass Q (K - x.1.2) x.1.1 := rfl

/-- **The conditioned rows of the depth limit sum to one** at every surviving copy of positive
height-bounded mass, on a skeleton. Every production of `R` of positive conditioned weight has a
surviving copy, so the sum over the surviving copies is the one-step recursion of the height-bounded
mass. Here the depth limit at the bound `K` is not refused. -/
theorem sum_depthConditionedRows (hr : ¬ G.IsGrowRefused s K) (Q : G.ProdFun)
    (x : G.GrowRule s K hr) (hx : G.heightMass Q (K - x.1.2) x.1.1 ≠ 0) :
    ∑ e : (G.growGrammar s K hr).Production x, G.depthConditionedRows s K hr Q x e = 1 := by
  simp only [depthConditionedRows_apply]
  rw [← Finset.sum_div, div_eq_one_iff_eq hx]
  have hd := x.1.2.isLt
  have hK : K - (x.1.2 : ℕ) = (K - x.1.2 - 1) + 1 := by omega
  conv_rhs => rw [hK, heightMass_succ Q _]
  refine Fintype.sum_of_injective (fun e : (G.growGrammar s K hr).Production x
      => G.depthForgetProduction e.1)
    (fun e₁ e₂ h => Subtype.ext (G.eq_of_mem_depthMask
      ((mem_keptProductiveMask _ _).1 e₁.2).1 ((mem_keptProductiveMask _ _).1 e₂.2).1 h))
    _ _ (fun p hp => ?_) (fun _ => rfl)
  by_contra hF
  apply hp
  have hprod := (mul_ne_zero_iff.1 hF).2
  have hS : ∀ S, G.mult x.1.1 p S ≠ 0 → G.heightMass Q (K - x.1.2 - 1) S ≠ 0 := fun S hm h0 =>
    Finset.prod_ne_zero_iff.1 hprod S (Finset.mem_univ _) (by rw [h0, zero_pow hm])
  have hw : ∀ S (i : Fin (G.mult x.1.1 p S)),
      ∃ τ : G.Derivation S, height τ ≤ K - x.1.2 - 1 := fun S i =>
    exists_height_le_of_heightMass_ne_zero Q _ (hS S (Fin.pos i).ne')
  let ch : ∀ S, Fin (G.mult x.1.1 p S) → G.Derivation S := fun S i => (hw S i).choose
  have hh : height (Derivation.node p ch) + (x.1.2 : ℕ) ≤ K := by
    have := (height_node_le_succ p ch (K - x.1.2 - 1)).2 fun c => (hw c.1 c.2).choose_spec
    omega
  exact ⟨⟨G.depthCopy p x.1.2 (succ_lt_of_height_node_add_le p ch hh),
    G.depthCopy_mem_keptProductiveMask p ch x.1.2 hh⟩, rfl⟩

/-- **The conditioned rows of the depth limit are positive** at every production of a surviving copy
that derives within the depth kept set, under a strictly positive law. Here the depth limit at the
bound `K` is not refused. -/
theorem depthConditionedRows_pos {Q : G.ProdFun} (hpos : G.IsPositiveLaw Q)
    (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr)
    (hx : (G.depthReplicate K).IsMaskProductive (G.depthMask K) x.1)
    (e : (G.growGrammar s K hr).Production x) :
    0 < G.depthConditionedRows s K hr Q x e := by
  rw [depthConditionedRows_apply]
  refine div_pos (mul_pos (hpos _ _) (Finset.prod_pos fun S _ => ?_))
    (heightMass_pos_of_isMaskProductive hpos hx)
  by_cases hm : G.mult x.1.1 (G.depthForgetProduction e.1) S = 0
  · rw [hm, pow_zero]; exact one_pos
  · have hd := x.1.2.isLt
    have hlt : (x.1.2 : ℕ) + 1 < K := by
      by_contra hge
      exact hm ((G.mem_depthMask_of_last (by omega) e.1).1
        ((mem_keptProductiveMask _ _).1 e.2).1 S)
    have hmult := G.depthReplicate_mult_succ (R := x.1.1) (d := x.1.2) hlt
      ((mem_keptProductiveMask _ _).1 e.2).1 S
    have hgen : (G.depthReplicate K).IsMaskProductive (G.depthMask K)
        ⟨S, ⟨(x.1.2 : ℕ) + 1, hlt⟩⟩ :=
      ((mem_keptProductiveMask _ _).1 e.2).2 _ (by rw [hmult]; exact hm)
    have := heightMass_pos_of_isMaskProductive hpos hgen
    refine pow_pos ?_ _
    simpa [Nat.sub_sub] using this

/-- Every surviving copy of a depth limit that is not refused derives within the depth kept set
of the depth replication. -/
theorem isMaskProductive_growRule_of_not_isGrowRefused (hnr : ¬ G.IsGrowRefused s K)
    (x : G.GrowRule s K hnr) : (G.depthReplicate K).IsMaskProductive (G.depthMask K) x.1 :=
  (G.depthReplicate K).isMaskProductive_of_mem_keptReachSet _ _ x.2

/-- **The conditioned rows of the depth limit are a proper law** on the depth-limited skeleton when
it is not refused, under a strictly positive law, on a skeleton. -/
theorem isProperLaw_depthConditionedRows {Q : G.ProdFun}
    (hpos : G.IsPositiveLaw Q) (hnr : ¬ G.IsGrowRefused s K) :
    (G.growGrammar s K hnr).IsProperLaw (G.depthConditionedRows s K hnr Q) :=
  ⟨fun x e =>
    (depthConditionedRows_pos hpos hnr x
      (isMaskProductive_growRule_of_not_isGrowRefused hnr x) e).le,
    fun x => sum_depthConditionedRows hnr Q x
      (heightMass_pos_of_isMaskProductive hpos
        (isMaskProductive_growRule_of_not_isGrowRefused hnr x)).ne'⟩

/-- **The conditioned rows of the depth limit are strictly positive** on the depth-limited skeleton
when it is not refused, under a strictly positive law. -/
theorem isPositiveLaw_depthConditionedRows {Q : G.ProdFun} (hpos : G.IsPositiveLaw Q)
    (hnr : ¬ G.IsGrowRefused s K) :
    (G.growGrammar s K hnr).IsPositiveLaw (G.depthConditionedRows s K hnr Q) :=
  fun x e => depthConditionedRows_pos hpos hnr x
    (isMaskProductive_growRule_of_not_isGrowRefused hnr x) e

/-- **Where every production is kept, a skeleton agrees with its mask**: from a rule every rule of
whose reach keeps all its productions, the reachable rules are the same in `G` and in the masked
skeleton, with the same productions, multiplicities and surcharges. -/
noncomputable def maskAgreement {V : Type} [Fintype V]
    {G : PricedGrammars.Skeleton V} (A : G.KeptSet) (U : V)
    (hU : ∀ (T : V), G.Reach U T → A T = Finset.univ) : G.ReachAgreement (G.maskSub A) U U where
  ruleEquiv := Equiv.subtypeEquivRight fun X => by
    constructor
    · intro h
      induction h with
      | refl => exact CountFlow.UsedReaches.refl
      | @step T S hT q _ hm ih =>
        exact ih.step ⟨q, by rw [hU T hT]; exact Finset.mem_univ q⟩ trivial hm
    · intro h
      exact (G.reach_iff_eq_or_reach).2 (((G.maskSub A).reach_iff_eq_or_reach).1 h |>.imp id
        (Condensation.reach_of_reach_maskSub_keptSet G A))
  ruleEquiv_root := rfl
  productionEquiv X := ((Equiv.subtypeUnivEquiv fun p => by
    rw [hU X.1 X.2]
    exact Finset.mem_univ p).symm : G.Production X.1 ≃ (G.maskSub A).Production X.1)
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

end DepthLimit

section KeptReach

variable {V : Type} [Fintype V] {G : Skeleton V}

/-- **Below a fully kept region the kept weight is the unmasked one**: on a derivation from a rule
every rule of whose reach keeps all its productions, the kept weight under `A` is the kept weight
when every production is kept. -/
theorem keptMass_eq_univ_of_reach (Q : G.ProdFun) (A : ∀ R, Finset (G.Production R)) :
    ∀ {R : V} (τ : G.Derivation R), (∀ T, G.Reach R T → A T = Finset.univ) →
      G.keptMass Q A τ = G.keptMass Q (fun _ => Finset.univ) τ
  | R, .node p ch, hA => by
    classical
    rw [keptMass_node, keptMass_node, if_pos (Finset.mem_univ p),
      if_pos (by rw [hA R CountFlow.UsedReaches.refl]; exact Finset.mem_univ p)]
    refine congrArg _ (Finset.prod_congr rfl fun c _ => keptMass_eq_univ_of_reach Q A _
      fun T hT => hA T (CountFlow.UsedReaches.trans ?_ hT))
    exact CountFlow.UsedReaches.refl.step p trivial c.2.pos.ne'

variable [DecidableEq V]

/-- **Below a fully kept region nothing is lost to the mask**: under a proper subcritical law, at
a rule every rule of whose reach keeps all its productions, the kept probability is one. -/
theorem keptProb_eq_one_of_reach {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (A : ∀ R, Finset (G.Production R)) {R : V}
    (hA : ∀ T, G.Reach R T → A T = Finset.univ) : G.keptProb Q A R = 1 := by
  rw [keptProb_eq, ← tsum_ofReal_prob_eq_one hQ hsub R]
  exact tsum_congr fun τ => (keptMass_eq_univ_of_reach Q A τ hA).trans
    (keptMass_univ_eq_ofReal_prob hQ.1 τ)

/-- **Below a fully kept region the conditioned rows are the rows**: under a proper subcritical
law, at a rule every rule of whose reach keeps all its productions, the rows conditioned on the
kept derivations are the rows themselves. -/
theorem maskConditionedRows_eq_of_reach {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (A : G.KeptSet) {R : V}
    (hA : ∀ T, G.Reach R T → A T = Finset.univ) (p : (G.maskSub A).Production R) :
    G.maskConditionedRows Q A R p = Q R p.1 := by
  rw [maskConditionedRows_apply, keptProb_eq_one_of_reach hQ hsub A hA, ENNReal.toReal_one,
    div_one, Finset.prod_eq_one, mul_one]
  intro S _
  by_cases hS : G.mult R p.1 S = 0
  · rw [hS, pow_zero]
  · rw [keptProb_eq_one_of_reach hQ hsub A fun T hT =>
      hA T (CountFlow.UsedReaches.trans (CountFlow.UsedReaches.refl.step p.1 trivial hS) hT),
      ENNReal.toReal_one, one_pow]

/-- **Two families agreeing along a reach have the same reach**: for any two families `A` and `B`
of productions (possibly empty at some rule) keeping the same productions at every rule reached
from `U` along `B`, a rule is reached from `U` along `A` exactly when it is reached along `B`. -/
theorem maskSub_reach_iff_of_agree {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (A B : ∀ R, Finset (G.Production R)) (U : V)
    (hAB : ∀ (T : V), CountFlow.UsedReaches G (fun Y q => q ∈ B Y) U T → A T = B T) (X : V) :
    CountFlow.UsedReaches G (fun Y q => q ∈ A Y) U X ↔
      CountFlow.UsedReaches G (fun Y q => q ∈ B Y) U X := by
  constructor
  · intro h
    induction h with
    | refl => exact CountFlow.UsedReaches.refl
    | @step T S _ q hq hm ih =>
      exact ih.step q (by rw [← hAB T ih]; exact hq) hm
  · intro h
    induction h with
    | refl => exact CountFlow.UsedReaches.refl
    | @step T S hT q hq hm ih =>
      exact ih.step q (by rw [hAB T hT]; exact hq) hm

/-- **Two kept sets agreeing along a masked reach have the same masked reach**: if the kept sets
`A` and `B` keep the same productions at every rule the `B`-masked skeleton reaches from `U`, a
rule is reached from `U` in the `A`-masked skeleton exactly when it is in the `B`-masked one. -/
theorem maskSub_reach_iff_of_agree_keptSet {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (A B : G.KeptSet) (U : V)
    (hAB : ∀ (T : V), (G.maskSub B).Reach U T → A T = B T) (X : V) :
    (G.maskSub A).Reach U X ↔ (G.maskSub B).Reach U X :=
  ((mem_reachSet _).symm.trans mem_reachSet_maskSub_iff_usedReaches).trans
    ((G.maskSub_reach_iff_of_agree A B U (fun T hT => hAB T ((mem_reachSet _).1
      (mem_reachSet_maskSub_iff_usedReaches.2 hT))) X).trans
        ((mem_reachSet _).symm.trans mem_reachSet_maskSub_iff_usedReaches).symm)

/-- **Two kept sets agreeing on a reach give agreeing skeletons**: if the kept sets `A` and `B`
keep the same productions at every rule the `B`-masked skeleton reaches from `U`, the two masked
skeletons agree from `U`, rule for rule and production for production. -/
noncomputable def maskSubAgreement {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (A B : G.KeptSet) (U : V)
    (hAB : ∀ (T : V), (G.maskSub B).Reach U T → A T = B T) : (G.maskSub A).ReachAgreement (G.maskSub
    B) U U where
  ruleEquiv := Equiv.subtypeEquivRight (G.maskSub_reach_iff_of_agree_keptSet A B U hAB)
  ruleEquiv_root := rfl
  productionEquiv X := Equiv.subtypeEquivRight fun p => by
    change p ∈ A X.1 ↔ p ∈ B X.1
    rw [hAB X.1 ((G.maskSub_reach_iff_of_agree_keptSet A B U hAB X.1).1 X.2)]
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

/-- A set closed under references and holding the start holds every rule the start reaches along
the productions of a family `A`. -/
theorem maskSub_reach_mem_of_closed {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (A : (R : V) → Finset (G.Production R)) {D : Finset V}
    (hclosed : ∀ T ∈ D, ∀ (p : G.Production T) (S : V), G.mult T p S ≠ (0 : ℕ) → S ∈ D) {s R : V}
    (hs : s ∈ D) (h : CountFlow.UsedReaches G (fun T q => q ∈ A T) s R) : R ∈ D := by
  induction h with
  | refl => exact hs
  | @step T S _ q _ hm ih => exact hclosed T ih q S hm

/-- If the start lies outside `D` and the rules outside `D` enter `D` only at `X`, every rule of
`D` the start reaches along the productions of a family `A` is reached through `X`: the start
reaches `X` along them. -/
theorem maskSub_reach_entry_of_mem {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (A : (R : V) → Finset (G.Production R)) {D : Finset V}
    {X : V} (hentry : ∀ T ∉ D, ∀ (p : G.Production T), ∀ S ∈ D, G.mult T p S ≠ (0 : ℕ) → S = X)
    {s R : V} (hs : s ∉ D) (h : CountFlow.UsedReaches G (fun T q => q ∈ A T) s R) (hR : R ∈ D) :
    CountFlow.UsedReaches G (fun T q => q ∈ A T) s X := by
  induction h with
  | refl => exact absurd hR hs
  | @step T S hT q hq hm ih =>
    by_cases hTD : T ∈ D
    · exact ih hTD
    · rw [← hentry T hTD q S hR hm]
      exact hT.step q hq hm

end KeptReach

section KeptIndicator

open MeasureTheory Finset

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The kept weight of a derivation** is its probability when every production it applies is
kept, and `0` otherwise, at nonnegative rows. -/
theorem keptMass_eq_indicator {Q : G.ProdFun} (hQ : ∀ T q, 0 ≤ Q T q)
    (K : ∀ R, Finset (G.Production R)) :
    ∀ {R : V} (τ : G.Derivation R),
      G.keptMass Q K τ = {τ : G.Derivation R | ∀ q ∈ τ.uses, q.2 ∈ K q.1}.indicator
        (fun τ => ENNReal.ofReal (τ.prob Q)) τ
  | R, .node p ch => by
    classical
    have ih := fun c : Σ S : V, Fin (G.mult R p S) => keptMass_eq_indicator hQ K (ch c.1 c.2)
    have hmem : ∀ q, q ∈ (Derivation.node p ch).uses ↔
        q = ⟨R, p⟩ ∨ ∃ c : Σ S : V, Fin (G.mult R p S), q ∈ (ch c.1 c.2).uses := by
      intro q
      rw [Derivation.uses_node, Multiset.mem_cons, Multiset.mem_sum]
      simp
    rw [keptMass_node, Set.indicator_apply, Derivation.prob_node]
    simp only [Set.mem_ofPred_eq]
    by_cases hp : p ∈ K R
    · by_cases hall : ∀ c : Σ S : V, Fin (G.mult R p S),
          ∀ q ∈ (ch c.1 c.2).uses, q.2 ∈ K q.1
      · have hin : ∀ q ∈ (Derivation.node p ch).uses, q.2 ∈ K q.1 := by
          intro q hq
          rcases (hmem q).1 hq with rfl | ⟨c, hc⟩
          · exact hp
          · exact hall c q hc
        rw [if_pos hp, if_pos hin, ENNReal.ofReal_mul (hQ R p),
          ENNReal.ofReal_prod_of_nonneg fun c _ => by
            rw [Derivation.prob_eq]
            refine Multiset.prod_nonneg fun x hx => ?_
            obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hx
            exact hQ _ _]
        refine congrArg _ (Finset.prod_congr rfl fun c _ => ?_)
        rw [ih c]
        exact Set.indicator_of_mem (s := {τ : G.Derivation c.1 | ∀ q ∈ τ.uses, q.2 ∈ K q.1})
          (hall c) _
      · push Not at hall
        obtain ⟨c, q, hq, hqK⟩ := hall
        have hnot : ¬ ∀ q ∈ (Derivation.node p ch).uses, q.2 ∈ K q.1 :=
          fun h => hqK (h q ((hmem q).2 (Or.inr ⟨c, hq⟩)))
        rw [if_neg hnot, Finset.prod_eq_zero (Finset.mem_univ c), mul_zero]
        rw [ih c, Set.indicator_of_notMem]
        exact fun h => hqK (h q hq)
    · have hnot : ¬ ∀ q ∈ (Derivation.node p ch).uses, q.2 ∈ K q.1 :=
        fun h => hp (h ⟨R, p⟩ ((hmem _).2 (Or.inl rfl)))
      rw [if_neg hp, if_neg hnot, zero_mul]

end KeptIndicator

section KeptIndicatorLaw

open MeasureTheory Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The derivation law of the kept derivations is the kept probability**: at proper subcritical
rows, the derivations from `s` applying only productions of the kept family `K` have mass
`keptProb Q K s`. -/
theorem derivationMeasure_setOf_forall_mem_uses (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (K : ∀ R, Finset (G.Production R)) (s : V) :
    G.derivationMeasure Q hQp s {τ | ∀ q ∈ τ.uses, q.2 ∈ K q.1} = G.keptProb Q K s := by
  rw [SizeEquipartition.derivationMeasure_eq_tsum hQp hsub, keptProb_eq]
  exact tsum_congr fun τ => (keptMass_eq_indicator hQp.1 K τ).symm

end KeptIndicatorLaw

end Skeleton

end PricedGrammars
