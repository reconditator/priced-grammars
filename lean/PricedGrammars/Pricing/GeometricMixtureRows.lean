/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.StructureChange.SharePolicy
import PricedGrammars.DerivationLaw.BranchingProcess.OffspringProduct
import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
import PricedGrammars.DerivationLaw.Divergence.TwoLawComponentOrder
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredSystem
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.ImportedLawSupport

/-!
# The rows of the geometric mixture: proper, generating, subcritical, chart-defined

Two row assignments `P` and `Q` on one skeleton and an order `α ∈ [0, 1]` name the mixture weights
`ω_α(p) = P(p|R)^α·Q(p|R)^{1−α}`, the two-law powered sums `Z^{(α)}`, the geometric mixture
`μ_α(τ) = P(τ)^α·Q(τ)^{1−α}/Z^{(α)}(s)` and its rows
`Q_α(p|R) = ω_α(p)·Π_S Z^{(α)}(S)^{c_p(S)}/Z^{(α)}(R)` (`PricedGrammars.Pricing.GeometricMixture`).
This file proves that, when `P` is proper and subcritical (zeros allowed) and `Q` is proper,
subcritical and strictly positive, on a skeleton, the rows `Q_α` are a proper subcritical law that
generates `μ_α` from every start, and that, at two priced laws on a productive skeleton, they are
the pricing output of exactly one share vector at every positive charge.

## Main results

* `Skeleton.Derivation.prob_geometricMixtureWeights` — at nonnegative `P`, `Q`, the
  likelihood of a derivation under the mixture weights is `P(τ)^α·Q(τ)^{1−α}` where
  `P(τ) > 0`, and `0` elsewhere, at every order.
* `Skeleton.sizeTransform_geometricMixtureWeights`,
  `Skeleton.namedRows_geometricMixtureWeights` — at nonnegative `P` and strictly
  positive `Q`, every order: the weighted series of the mixture weights is `Z^{(α)}`, and `Q_α` is
  the named law of the mixture weights (`Skeleton.namedRows` of
  `SizeTilt`).
* `Skeleton.isProperLaw_geometricMixtureRows`,
  `Skeleton.geometricMixtureRows_pos_of_pos`, `Skeleton.prob_geometricMixtureRows` —
  at proper subcritical `P` (zeros allowed), proper subcritical strictly positive `Q`,
  `α ∈ [0, 1]`: `Q_α` is proper, strictly positive where
  `P` is, and the product of `Q_α` along a derivation from any start `s` is `μ_α`. With
  `0 < Z^{(α)} ≤ 1` (`Skeleton.twoLawPoweredSum_pos`,
  `Skeleton.twoLawPoweredSum_le_one`, of `TwoLawPoweredSystem`), `μ_α` sums to one
  (`hasSum_geometricMixtureLaw`), and `Q_α` is the named law of the weights.
* `Skeleton.geometricMixtureLaw_size_bound`,
  `Skeleton.isSubcriticalLaw_geometricMixtureRows` — same hypotheses: the weighted mean
  inequality at every derivation, `𝔼_{μ_α}|τ| ≤ (α 𝔼_P|τ| + (1−α) 𝔼_Q|τ|)/Z^{(α)}(s)`, finite, and
  `Q_α` subcritical on the whole skeleton.
* `Skeleton.geometricMixtureRows_one`, `Skeleton.geometricMixtureRows_zero`,
  `Skeleton.supportMask_geometricMixtureRows` — `Q_1 = P` (as above); `Q_0 = Q` at strictly
  positive `P`; `Q_α` uses exactly the productions `P` uses.
* `Skeleton.geometricMixtureRows_lawShares`,
  `Skeleton.existsUnique_cutGraph_chart_eq_geometricMixtureRows` — at two priced laws on a
  productive skeleton and `α ∈ [0, 1]`: at every positive charge exactly one share
  vector, `lawShares γ Q_α`, prices to `Q_α`; at every positive charge of the cut skeleton exactly
  one share vector of the cut prices to it. At `α = 1` and `α = 0` the rows are `P` and `Q`.
* `Skeleton.geometricMixtureRows_support_lawShares` — at proper subcritical `P` (zeros
  allowed), drawn `Q`, `α ∈ [0, 1]`: on the preconditioned support of `P` from `s`, at every
  positive charge of that skeleton exactly one share vector prices to the restricted `Q_α`.
* `Skeleton.sizeTransform_geometricMixtureWeights_mix_le` — at nonnegative `P`, strictly positive
  `Q`, any two orders `α` and `β`, `θ ∈ [0, 1]` and values `x, y ≥ 0` of the size variable: the size
  transform of `ω_{θα+(1−θ)β}` at `x^θ y^{1−θ}` is at most `θ` times that of `ω_α` at `x` plus
  `1 − θ` times that of `ω_β` at `y`; `Skeleton.sizeTotal_geometricMixtureWeights_ne_top_of_mix` —
  the margin: with `θ < 1`, `y > 1`, `Z^{(α')}(R)` finite and the transform of `ω_β` at `y` finite
  from `R`, the size-weighted total of `ω_{θα'+(1−θ)β}` from `R` is finite.
* `Skeleton.mem_interior_of_treeTotal_mul_ne_top` — at nonnegative `P` and strictly positive
  `Q`: a finite tree total of `x·ω_α` from `s` at some `x > 1` puts `α` in the interior of the
  set of orders with a finite powered sum.
* `Skeleton.prob_geometricMixtureRows_of_ne_top` — at proper subcritical `P` (zeros
  allowed), strictly positive `Q`: from a rule with `Z^{(α)}` finite, the product of the
  rows along a derivation is `ω_α(τ)/Z^{(α)}(R)`.

## Modeling decisions

* **Row assignments.** As in `PricedGrammars.Pricing.GeometricMixture`, `P` and `Q` are
  production functions. The first law needs only properness and subcriticality, so the outputs
  of a pricing of a mask (zeros on the masked productions) are covered; the second is strictly
  positive. The drawn statements take `Skeleton.IsDrawnRows` (a priced grammar's output or
  a cut pricing's drawn rows), which supplies properness, positivity and subcriticality.
* **What is installed.** The rows `Q_α` are a reading of the two inputs; nothing here edits a row of
  `P` or `Q`. At two priced laws what may be installed is the share vector `lawShares γ Q_α`, whose
  pricing output at the charge `γ` is `Q_α`.
* **Real normalisers.** `Z^{(α)}` is `[0, ∞]`-valued and enters through `ENNReal.toReal`; every
  statement here at an order in `[0, 1]` holds where `0 < Z^{(α)} ≤ 1` at every rule
  (`Skeleton.twoLawPoweredSum_pos`, `Skeleton.twoLawPoweredSum_le_one`), so the junk value of the
  definitions is never reached.
* **The generated law** of rows from a start is read as the product of the rows along a
  derivation (`Derivation.prob`); "a law" is `HasSum … 1`; "subcritical" is
  `IsSubcriticalLaw` (spectral radius of the mean matrix below one).
* **The preconditioned support** of `P` is `(G.maskSub (G.supportMask P)).precondition s`; a
  row assignment on `G` is read on it through `supportRestrict` and `restrictProdFun`.

## Scope

* Properness, positivity, subcriticality and the share vectors of the rows are stated at orders in
  `[0, 1]` only; outside it `Z^{(α)}` may be infinite.
* For these the second law must be strictly positive, proper and subcritical; the first proper and
  subcritical. A first law that is not subcritical is not covered.
* The statements of the chart on the whole skeleton need a strictly positive first law (the rows
  must be strictly positive to be a pricing output there); a first law with zeros is read only on
  its preconditioned support.

## Tags

geometric mixture, two-law powered sum, named rows, subcritical, share vector
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The likelihood under the mixture weights** is the numerator of the geometric mixture, at
nonnegative `P` and `Q`. -/
theorem Derivation.prob_geometricMixtureWeights {P Q : G.ProdFun}
    (hP : ∀ R (p : G.Production R), 0 ≤ P R p) (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (α : ℝ) {R
        : V}
    (τ : G.Derivation R) :
    τ.prob (G.geometricMixtureWeights P Q α)
      = if 0 < τ.prob P then τ.prob P ^ α * τ.prob Q ^ (1 - α) else 0 := by
  by_cases h : ∀ q ∈ τ.uses, 0 < P q.1 q.2
  · have hpos : 0 < τ.prob P := by
      rw [Derivation.prob_eq]
      exact Multiset.prod_pos fun x hx => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
        exact h q hq
    rw [if_pos hpos, ← Derivation.prob_rpow hP, ← Derivation.prob_rpow hQ,
      ← Derivation.prob_mul, Derivation.prob_eq, Derivation.prob_eq]
    congr 1
    refine Multiset.map_congr rfl fun q hq => ?_
    rw [geometricMixtureWeights_apply, if_pos (h q hq)]
  · obtain ⟨q, hq, hq0⟩ := not_forall₂.mp h
    replace hq0 := not_lt.mp hq0
    have hz : τ.prob P = 0 := by
      rw [Derivation.prob_eq]
      exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨q, hq, hq0.antisymm (hP q.1 q.2)⟩)
    rw [hz, if_neg (lt_irrefl 0), Derivation.prob_eq]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨q, hq,
      geometricMixtureWeights_of_not_pos Q α (not_lt.2 hq0)⟩)

/-- **The weighted series of the mixture weights is the two-law powered sum**, at nonnegative `P`
and strictly positive `Q`, at every order. -/
theorem sizeTransform_geometricMixtureWeights {P Q : G.ProdFun}
    (hP : ∀ R (p : G.Production R), 0 ≤ P R p) (hQ : ∀ R (p : G.Production R), 0 < Q R p) (α : ℝ) (R
        : V) :
    BranchingGap.sizeTransform G (G.geometricMixtureWeights P Q α) 1 R
      = G.twoLawPoweredSum P Q α R := by
  rw [BranchingGap.sizeTransform_one, twoLawPoweredSum_eq]
  refine tsum_congr fun τ => ?_
  rw [Derivation.prob_geometricMixtureWeights hP (fun R p => (hQ R p).le)]
  split_ifs with h
  · rw [ENNReal.ofReal_mul (Real.rpow_nonneg h.le α), ENNReal.ofReal_rpow_of_pos h,
      ENNReal.ofReal_rpow_of_pos (RootConditioning.prob_pos hQ τ)]
  · exact ENNReal.ofReal_zero

/-- **The rows of the geometric mixture are the named rows of the mixture weights**, at
nonnegative `P` and strictly positive `Q`, at every order. -/
theorem namedRows_geometricMixtureWeights {P Q : G.ProdFun}
    (hP : ∀ R (p : G.Production R), 0 ≤ P R p) (hQ : ∀ R (p : G.Production R), 0 < Q R p) (α : ℝ) :
    G.namedRows (G.geometricMixtureWeights P Q α) = G.geometricMixtureRows P Q α := by
  funext R p
  simp only [namedRows_apply, geometricMixtureRows_apply,
    sizeTransform_geometricMixtureWeights hP hQ]

variable [DecidableEq V]

open PricedGrammars.DerivationLaw PricedGrammars.BranchingGap in
open scoped Topology in
/-- **The geometric mixture is a law wherever its normaliser is finite**: at nonnegative `P` and
strictly positive `Q`, at every order with `0 < Z^{(α)}(s) < ∞`, the masses `μ_α(τ)` of the
derivations from `s` sum to one. -/
theorem hasSum_geometricMixtureLaw {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p)
    (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) < Q R p) {α : ℝ} {s : V}
    (h0 : G.twoLawPoweredSum P Q α s ≠ (0 : ENNReal)) (htop : G.twoLawPoweredSum P Q α s ≠ ⊤) :
    HasSum (G.geometricMixtureLaw P Q α s) (1 : ℝ) := by
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQ R p).le
  have hω0 : ∀ τ : G.Derivation s, 0 ≤ τ.prob (G.geometricMixtureWeights P Q α) := fun τ =>
    Derivation.prob_nonneg (fun R p => geometricMixtureWeights_nonneg P α (hQ0 R p)) τ
  have hZ : ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob (G.geometricMixtureWeights P Q α))
      = G.twoLawPoweredSum P Q α s := by
    rw [← sizeTransform_one, sizeTransform_geometricMixtureWeights hP hQ]
  have hsum := ENNReal.hasSum_toReal (hZ ▸ htop)
  rw [← ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, hZ] at hsum
  simp only [ENNReal.toReal_ofReal (hω0 _)] at hsum
  have hpos : (G.twoLawPoweredSum P Q α s).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0, htop⟩
  have h := hsum.div_const (G.twoLawPoweredSum P Q α s).toReal
  rw [div_self hpos] at h
  have heq : G.geometricMixtureLaw P Q α s = fun τ =>
      τ.prob (G.geometricMixtureWeights P Q α) / (G.twoLawPoweredSum P Q α s).toReal := by
    funext τ
    rw [geometricMixtureLaw_apply, Derivation.prob_geometricMixtureWeights hP hQ0]
  rw [heq]
  exact h

open PricedGrammars.DerivationLaw PricedGrammars.BranchingGap in
open PricedGrammars.NamedLaw in
open scoped Topology in
/-- **The rows of the geometric mixture generate it below a finite normaliser.** At proper
subcritical `P` (zeros allowed) and strictly positive `Q`, on a skeleton, at every
order: from a rule `R` with `Z^{(α)}(R) < ∞`, the product of the rows `Q_α` along a derivation is
`ω_α(τ)/Z^{(α)}(R)`, whatever the sums below the productions `P` does not use. -/
theorem prob_geometricMixtureRows_of_ne_top {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQ : ∀ R (p : G.Production R), 0 < Q R p)
    (α : ℝ) : ∀ {R : V} (τ : G.Derivation R), G.twoLawPoweredSum P Q α R ≠ ⊤ →
      τ.prob (G.geometricMixtureRows P Q α)
        = τ.prob (G.geometricMixtureWeights P Q α) / (G.twoLawPoweredSum P Q α R).toReal
  | R, .node p ch, hR => by
      have hZpos : ∀ S, 0 < G.twoLawPoweredSum P Q α S := twoLawPoweredSum_pos hPp hPs hQ α
      by_cases hp : 0 < P R p
      · have hω : 0 < G.geometricMixtureWeights P Q α R p := by
          rw [geometricMixtureWeights_apply, if_pos hp]
          exact mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (hQ R p) _)
        have hfac : G.twoLawFactor P Q α R p ≠ 0 := fun h0 => by
          have := toReal_twoLawFactor_eq_geometricMixtureWeights P α (hQ R p).le
          rw [h0, ENNReal.toReal_zero] at this
          exact hω.ne this
        have hch : ∀ c : Σ S : V, Fin (G.mult R p S), G.twoLawPoweredSum P Q α c.1 ≠ ⊤ :=
          fun c => twoLawPoweredSum_ne_top_of_mult hPp hPs hQ hR hfac
            (Nat.pos_iff_ne_zero.1 (Fin.pos c.2))
        have hchild : ∀ c : Σ S : V, Fin (G.mult R p S),
            (ch c.1 c.2).prob (G.geometricMixtureRows P Q α)
              = (ch c.1 c.2).prob (G.geometricMixtureWeights P Q α)
                / (G.twoLawPoweredSum P Q α c.1).toReal :=
          fun c => prob_geometricMixtureRows_of_ne_top hPp hPs hQ α (ch c.1 c.2) (hch c)
        have hne : ∀ c : Σ S : V, Fin (G.mult R p S),
            (G.twoLawPoweredSum P Q α c.1).toReal ≠ 0 := fun c =>
          ENNReal.toReal_ne_zero.2 ⟨(hZpos c.1).ne', hch c⟩
        have hprod : (∏ c : Σ S : V, Fin (G.mult R p S),
            (G.twoLawPoweredSum P Q α c.1).toReal) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun c _ => hne c
        have hRne : (G.twoLawPoweredSum P Q α R).toReal ≠ 0 :=
          ENNReal.toReal_ne_zero.2 ⟨(hZpos R).ne', hR⟩
        rw [Derivation.prob_node, Derivation.prob_node,
          Finset.prod_congr rfl fun c _ => hchild c, geometricMixtureRows_apply,
          OffspringProduct.prod_pow_mult, Finset.prod_div_distrib]
        field_simp
      · rw [Derivation.prob_node, Derivation.prob_node, geometricMixtureRows_apply,
          geometricMixtureWeights_of_not_pos Q α hp]
        simp

/-- **The rows of the geometric mixture are proper.** On a skeleton, at proper subcritical rows `P`
(zeros allowed), proper, subcritical and strictly positive rows `Q` and an order `α ∈ [0, 1]`, the
rows `Q_α` are a proper law. -/
theorem isProperLaw_geometricMixtureRows {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQs : G.IsSubcriticalLaw Q) (hQ : G.IsPositiveLaw Q) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    G.IsProperLaw (G.geometricMixtureRows P Q α) := by
  have hST := sizeTransform_geometricMixtureWeights hPp.1 hQ α
  have hfin : ∀ R, BranchingGap.sizeTransform G (G.geometricMixtureWeights P Q α) 1 R ≠ ⊤ :=
    fun R => by
      rw [hST]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top
        (twoLawPoweredSum_le_one hPp hPs hQp hQs hQ hα.1 hα.2 R)
  have hne : ∀ R, BranchingGap.sizeTransform G (G.geometricMixtureWeights P Q α) 1 R ≠ 0 :=
    fun R => by rw [hST]; exact (twoLawPoweredSum_pos hPp hPs hQ α R).ne'
  rw [← namedRows_geometricMixtureWeights hPp.1 hQ α]
  exact isProperLaw_sizeTiltRows
    (fun R p => geometricMixtureWeights_nonneg P α (hQ R p).le) zero_le_one hfin hne

/-- **The rows of the geometric mixture are positive where the first law is.** At proper
subcritical rows `P` (zeros allowed), proper, subcritical and strictly positive rows `Q` and an
order `α ∈ [0, 1]`, `Q_α(p|R) > 0` at every production with `P(p|R) > 0`. -/
theorem geometricMixtureRows_pos_of_pos {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q)
    (hQ : G.IsPositiveLaw Q) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (R : V) (p : G.Production R)
    (hp : 0 < P R p) : 0 < G.geometricMixtureRows P Q α R p := by
  have hZpos : ∀ R, 0 < (G.twoLawPoweredSum P Q α R).toReal := fun R =>
    ENNReal.toReal_pos (twoLawPoweredSum_pos hPp hPs hQ α R).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        (twoLawPoweredSum_le_one hPp hPs hQp hQs hQ hα.1 hα.2 R))
  rw [geometricMixtureRows_apply, geometricMixtureWeights_apply, if_pos hp]
  exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hp _)
    (Real.rpow_pos_of_pos (hQ R p) _)) (Finset.prod_pos fun S _ => pow_pos (hZpos S) _))
    (hZpos R)

/-- **The rows of the geometric mixture generate it.** On a skeleton, at proper subcritical rows `P`
(zeros allowed), proper, subcritical and strictly positive rows `Q` and an order `α ∈ [0, 1]`: from
every start `s`, the product of the rows `Q_α` along a derivation is the geometric mixture `μ_α(τ) =
P(τ)^α·Q(τ)^{1−α}/Z^{(α)}(s)`. -/
theorem prob_geometricMixtureRows {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q)
    (hQ : G.IsPositiveLaw Q) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : V) (τ : G.Derivation s) :
    τ.prob (G.geometricMixtureRows P Q α) = G.geometricMixtureLaw P Q α s τ := by
  rw [prob_geometricMixtureRows_of_ne_top hPp hPs hQ α τ
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      (twoLawPoweredSum_le_one hPp hPs hQp hQs hQ hα.1 hα.2 s)),
    geometricMixtureLaw_apply, Derivation.prob_geometricMixtureWeights hPp.1 (fun R p => (hQ R
        p).le)]

/-- **The size of the geometric mixture is bounded by the sizes of its two laws.** At proper
subcritical `P` (zeros allowed), proper subcritical strictly positive `Q` and `α ∈ [0, 1]`, from
every start: `P(τ)^α·Q(τ)^{1−α} ≤ α·P(τ) + (1−α)·Q(τ)` at every derivation (the weighted mean
inequality); the expected sizes under `P`, `Q` and the geometric mixture `μ_α` are finite; and
`𝔼_{μ_α}|τ| ≤ (α·𝔼_P|τ| + (1−α)·𝔼_Q|τ|)/Z^{(α)}(s)`. -/
theorem geometricMixtureLaw_size_bound {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQs : G.IsSubcriticalLaw Q) (hQ : G.IsPositiveLaw Q) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (s : V) :
    (∀ τ : G.Derivation s,
      τ.prob P ^ α * τ.prob Q ^ (1 - α) ≤ α * τ.prob P + (1 - α) * τ.prob Q) ∧
    Summable (fun τ : G.Derivation s => τ.prob P * (DerivationLaw.nodeCount τ : ℝ)) ∧
    Summable (fun τ : G.Derivation s => τ.prob Q * (DerivationLaw.nodeCount τ : ℝ)) ∧
    Summable (fun τ : G.Derivation s =>
      G.geometricMixtureLaw P Q α s τ * (DerivationLaw.nodeCount τ : ℝ)) ∧
    ∑' τ : G.Derivation s,
        G.geometricMixtureLaw P Q α s τ * (DerivationLaw.nodeCount τ : ℝ) ≤
      (α * ∑' τ : G.Derivation s, τ.prob P * (DerivationLaw.nodeCount τ : ℝ) +
        (1 - α) * ∑' τ : G.Derivation s, τ.prob Q * (DerivationLaw.nodeCount τ : ℝ)) /
        (G.twoLawPoweredSum P Q α s).toReal := by
  have hc : 0 < (G.twoLawPoweredSum P Q α s).toReal :=
    ENNReal.toReal_pos (twoLawPoweredSum_pos hPp hPs hQ α s).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        (twoLawPoweredSum_le_one hPp hPs hQp hQs hQ hα.1 hα.2 s))
  have hamgm : ∀ τ : G.Derivation s,
      τ.prob P ^ α * τ.prob Q ^ (1 - α) ≤ α * τ.prob P + (1 - α) * τ.prob Q := fun τ =>
    Real.geom_mean_le_arith_mean2_weighted hα.1 (sub_nonneg.2 hα.2)
      (Derivation.prob_nonneg hPp.1 τ) (Derivation.prob_nonneg hQp.1 τ) (by ring)
  have hsP := summable_prob_mul_nodeCount hPp hPs s
  have hsQ := summable_prob_mul_nodeCount hQp hQs s
  set g : G.Derivation s → ℝ := fun τ =>
    (α * (τ.prob P * (DerivationLaw.nodeCount τ : ℝ)) +
      (1 - α) * (τ.prob Q * (DerivationLaw.nodeCount τ : ℝ))) /
      (G.twoLawPoweredSum P Q α s).toReal with hg
  have hsg : Summable g := ((hsP.mul_left α).add (hsQ.mul_left (1 - α))).div_const _
  have hle : ∀ τ : G.Derivation s,
      G.geometricMixtureLaw P Q α s τ * (DerivationLaw.nodeCount τ : ℝ) ≤ g τ := by
    intro τ
    have hnum : (if 0 < τ.prob P then τ.prob P ^ α * τ.prob Q ^ (1 - α) else 0)
        ≤ α * τ.prob P + (1 - α) * τ.prob Q := by
      split_ifs
      · exact hamgm τ
      · exact add_nonneg (mul_nonneg hα.1 (Derivation.prob_nonneg hPp.1 τ))
          (mul_nonneg (sub_nonneg.2 hα.2) (Derivation.prob_nonneg hQp.1 τ))
    rw [geometricMixtureLaw_apply, hg, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    calc _ ≤ (α * τ.prob P + (1 - α) * τ.prob Q) * (DerivationLaw.nodeCount τ : ℝ) :=
          mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg _)
      _ = _ := by ring
  have hnn : ∀ τ : G.Derivation s,
      0 ≤ G.geometricMixtureLaw P Q α s τ * (DerivationLaw.nodeCount τ : ℝ) := fun τ =>
    mul_nonneg (geometricMixtureLaw_nonneg P (fun R p => (hQ R p).le) α s τ) (Nat.cast_nonneg _)
  have hsμ := Summable.of_nonneg_of_le hnn hle hsg
  refine ⟨hamgm, hsP, hsQ, hsμ, ?_⟩
  refine (hsμ.tsum_le_tsum hle hsg).trans_eq ?_
  rw [hg, tsum_div_const, (hsP.mul_left α).tsum_add (hsQ.mul_left (1 - α)), tsum_mul_left,
    tsum_mul_left]

/-- **The rows of the geometric mixture are subcritical**, on the whole skeleton: at proper
subcritical `P` (zeros allowed), proper subcritical strictly positive `Q` and `α ∈ [0, 1]`, on a
skeleton. The derivation masses of the rows sum to one from every rule and their expected size is
finite from every rule by `geometricMixtureLaw_size_bound`. -/
theorem isSubcriticalLaw_geometricMixtureRows {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQs : G.IsSubcriticalLaw Q) (hQ : G.IsPositiveLaw Q) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    G.IsSubcriticalLaw (G.geometricMixtureRows P Q α) := by
  have hprop := isProperLaw_geometricMixtureRows hPp hPs hQp hQs hQ hα
  have hprob := prob_geometricMixtureRows hPp hPs hQp hQs hQ hα
  have hsum : ∀ s, HasSum (G.geometricMixtureLaw P Q α s) 1 := fun s =>
    hasSum_geometricMixtureLaw hPp.1 hQ (twoLawPoweredSum_pos hPp hPs hQ α s).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        (twoLawPoweredSum_le_one hPp hPs hQp hQs hQ hα.1 hα.2 s))
  have hnn : ∀ T (τ : G.Derivation T), 0 ≤ G.geometricMixtureLaw P Q α T τ :=
    fun T => geometricMixtureLaw_nonneg P (fun R p => (hQ R p).le) α T
  refine isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top hprop (fun T => ?_) (fun T => ?_)
  · simp_rw [hprob T]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hnn T) (hsum T).summable, (hsum T).tsum_eq,
      ENNReal.ofReal_one]
  · have hs := (geometricMixtureLaw_size_bound hPp hPs hQp hQs hQ hα T).2.2.2.1
    have heq : ∀ τ : G.Derivation T, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
        ENNReal.ofReal (τ.prob (G.geometricMixtureRows P Q α)) = ENNReal.ofReal
          (G.geometricMixtureLaw P Q α T τ * (DerivationLaw.nodeCount τ : ℝ)) := fun τ => by
      rw [hprob T, ENNReal.ofReal_mul (hnn T τ), ENNReal.ofReal_natCast, mul_comm]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun τ => mul_nonneg (hnn T τ) (Nat.cast_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top

/-- **At order one the rows of the geometric mixture are `P`**, at proper subcritical `P` (zeros
allowed) and any second rows `Q`. -/
theorem geometricMixtureRows_one {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (Q : G.ProdFun) :
    G.geometricMixtureRows P Q 1 = P := by
  funext R p
  have h1 := twoLawPoweredSum_one hPp hPs Q
  simp [geometricMixtureRows_apply, geometricMixtureWeights_one hPp.1, h1]

/-- **At order zero the rows of the geometric mixture are `Q`**, at strictly positive `P` and
proper subcritical strictly positive `Q`. -/
theorem geometricMixtureRows_zero {P Q : G.ProdFun} (hP : G.IsPositiveLaw P)
    (hQp : G.IsProperLaw Q) (hQs : G.IsSubcriticalLaw Q) (hQ : G.IsPositiveLaw Q) :
    G.geometricMixtureRows P Q 0 = Q := by
  have hω : G.geometricMixtureWeights P Q 0 = Q := by
    rw [geometricMixtureWeights_zero]
    funext R p
    rw [if_pos (hP R p)]
  have hZ : ∀ R, G.twoLawPoweredSum P Q 0 R = 1 := fun R => by
    rw [← sizeTransform_geometricMixtureWeights (fun R p => (hP R p).le) hQ, hω,
      BranchingGap.sizeTransform_one, tsum_ofReal_prob_eq_one hQp hQs R]
  funext R p
  simp [geometricMixtureRows_apply, hω, hZ]

/-- **At two priced laws, every order in `[0, 1]` is read by exactly one share vector.** At drawn
rows `P`, `Q`, on a productive skeleton, at every `α ∈ [0, 1]` and every positive charge `γ`,
`lawShares γ Q_α` is a share vector pricing to `Q_α`, and it is the only one. -/
theorem geometricMixtureRows_lawShares (hprod : G.Productive)
    {P Q : G.ProdFun} (hP : Skeleton.IsDrawnRows G P)
    (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    G.IsShareVector (G.lawShares γ (G.geometricMixtureRows P Q α)) ∧
      G.chart γ (G.lawShares γ (G.geometricMixtureRows P Q α)) = G.geometricMixtureRows P Q α ∧
      ∀ m : G.ProdFun, G.IsShareVector m → G.chart γ m = G.geometricMixtureRows P Q α →
        m = G.lawShares γ (G.geometricMixtureRows P Q α) := by
  have hPp := Skeleton.isProperLaw_of_isDrawnRows hP
  have hPs := Skeleton.isSubcriticalLaw_of_isDrawnRows hP
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hMp := isProperLaw_geometricMixtureRows hPp hPs hQp hQs hQpos hα
  have hMpos : G.IsPositiveLaw (G.geometricMixtureRows P Q α) := fun R p =>
    geometricMixtureRows_pos_of_pos hPp hPs hQp hQs hQpos hα R p (hPpos R p)
  have hMs := isSubcriticalLaw_geometricMixtureRows hPp hPs hQp hQs hQpos hα
  exact ⟨isShareVector_lawShares hprod hγ hMp hMpos hMs,
    chart_lawShares hprod hγ hMp hMpos hMs,
    fun _ hm hc => ImportedLaw.eq_chartInv_of_chart_eq hprod hγ hm hc⟩

/-- **At two priced laws, every order in `[0, 1]` is read on the cut skeleton.** At drawn rows `P`,
`Q`, on a productive skeleton, at every `α ∈ [0, 1]` and every positive charge of the cut skeleton,
exactly one share vector of the cut skeleton prices to `Q_α`. -/
theorem existsUnique_cutGraph_chart_eq_geometricMixtureRows
    (hprod : G.Productive) {P Q : G.ProdFun} (hP : Skeleton.IsDrawnRows G P)
    (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {γcut : (Condensation.cutGraph G).ProdFun}
    (hγcut : (Condensation.cutGraph G).IsPositiveCharge γcut) :
    ∃! m : (Condensation.cutGraph G).ProdFun, (Condensation.cutGraph G).IsShareVector m ∧
      (Condensation.cutGraph G).chart γcut m = G.geometricMixtureRows P Q α := by
  have hPp := Skeleton.isProperLaw_of_isDrawnRows hP
  have hPs := Skeleton.isSubcriticalLaw_of_isDrawnRows hP
  have hPpos := Skeleton.isPositiveLaw_of_isDrawnRows hP
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hbij := bijOn_chart_cutGraph G hprod hγcut
  obtain ⟨m, hm, heq⟩ := hbij.surjOn
    (⟨isProperLaw_geometricMixtureRows hPp hPs hQp hQs hQpos hα,
      fun R p => geometricMixtureRows_pos_of_pos hPp hPs hQp hQs hQpos hα R p (hPpos R p),
      isSubcriticalLaw_geometricMixtureRows hPp hPs hQp hQs hQpos hα⟩ :
      G.IsProperLaw (G.geometricMixtureRows P Q α) ∧
        G.IsPositiveLaw (G.geometricMixtureRows P Q α) ∧
        G.IsSubcriticalLaw (G.geometricMixtureRows P Q α))
  exact ⟨m, ⟨hm, heq⟩, fun m' ⟨hm', heq'⟩ => hbij.injOn hm' hm (heq'.trans heq.symm)⟩

/-- **The rows of the geometric mixture use exactly the productions `P` uses**, at proper
subcritical `P` (zeros allowed), proper subcritical strictly positive `Q` and `α ∈ [0, 1]`. -/
theorem supportMask_geometricMixtureRows {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQp : G.IsProperLaw Q)
    (hQs : G.IsSubcriticalLaw Q) (hQ : G.IsPositiveLaw Q) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    G.supportMask (G.geometricMixtureRows P Q α) = G.supportMask P := by
  funext R
  ext p
  rw [mem_supportMask, mem_supportMask]
  refine ⟨fun h => ?_, geometricMixtureRows_pos_of_pos hPp hPs hQp hQs hQ hα R p⟩
  by_contra hp
  rw [geometricMixtureRows_apply, geometricMixtureWeights_of_not_pos Q α hp, zero_mul,
    zero_div] at h
  exact lt_irrefl 0 h

/-- **The geometric mixture on the preconditioned support of a proper subcritical first law.** At
proper subcritical rows `P` (zeros allowed, for instance the pricing of a mask) and drawn rows `Q`,
on a skeleton, from a start `s` and at every `α ∈ [0, 1]`: read on the preconditioned support of `P`
(the productions `P` uses, restricted to what `s` reaches through them), the rows `Q_α` are, at
every positive charge `γ` of that skeleton, the pricing of exactly one share vector, `lawShares γ`
of the restricted rows. -/
theorem geometricMixtureRows_support_lawShares (s : V) {P Q : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (hQ : Skeleton.IsDrawnRows G Q)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {γ : ((G.maskSub hPp.support).precondition s).ProdFun}
    (hγ : ((G.maskSub hPp.support).precondition s).IsPositiveCharge γ) :
    ((G.maskSub hPp.support).precondition s).IsShareVector
        (((G.maskSub hPp.support).precondition s).lawShares γ
          ((G.maskSub hPp.support).restrictProdFun s
            (G.supportRestrict P (G.geometricMixtureRows P Q α) hPp.isKeptSet_supportMask))) ∧
      ((G.maskSub hPp.support).precondition s).chart γ
          (((G.maskSub hPp.support).precondition s).lawShares γ
            ((G.maskSub hPp.support).restrictProdFun s
              (G.supportRestrict P (G.geometricMixtureRows P Q α) hPp.isKeptSet_supportMask))) =
        (G.maskSub hPp.support).restrictProdFun s
          (G.supportRestrict P (G.geometricMixtureRows P Q α) hPp.isKeptSet_supportMask) ∧
      ∀ m : ((G.maskSub hPp.support).precondition s).ProdFun,
        ((G.maskSub hPp.support).precondition s).IsShareVector m →
        ((G.maskSub hPp.support).precondition s).chart γ m =
          (G.maskSub hPp.support).restrictProdFun s
            (G.supportRestrict P (G.geometricMixtureRows P Q α) hPp.isKeptSet_supportMask) →
        m = ((G.maskSub hPp.support).precondition s).lawShares γ
          ((G.maskSub hPp.support).restrictProdFun s
            (G.supportRestrict P (G.geometricMixtureRows P Q α) hPp.isKeptSet_supportMask)) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQs := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hQpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  set X := G.geometricMixtureRows P Q α with hX
  have hXp : G.IsProperLaw X := isProperLaw_geometricMixtureRows hPp hPs hQp hQs hQpos hα
  have hXs : G.IsSubcriticalLaw X :=
    isSubcriticalLaw_geometricMixtureRows hPp hPs hQp hQs hQpos hα
  have key : ∀ A : G.KeptSet, hXp.support = A →
      ((G.maskSub A).precondition s).IsProperLaw
        ((G.maskSub A).restrictProdFun s fun R (p : (G.maskSub A).Production R) => X R p.1) ∧
      ((G.maskSub A).precondition s).IsPositiveLaw
        ((G.maskSub A).restrictProdFun s fun R (p : (G.maskSub A).Production R) => X R p.1) ∧
      ((G.maskSub A).precondition s).IsSubcriticalLaw
        ((G.maskSub A).restrictProdFun s fun R (p : (G.maskSub A).Production R) => X R p.1) := by
    rintro A rfl
    exact ⟨ImportedLaw.isProperLaw_restrict hXp s,
      ImportedLaw.isPositiveLaw_restrict_keptSet hXp.isKeptSet_supportMask s,
      ImportedLaw.isSubcriticalLaw_restrict hXp s hXs⟩
  obtain ⟨h2, h3, h4⟩ := key hPp.support (Skeleton.KeptSet.ext fun R =>
    congrFun (supportMask_geometricMixtureRows hPp hPs hQp hQs hQpos hα) R)
  have hprodK := ImportedLaw.productive_of_importable hγ h2 h3 h4
  exact ⟨isShareVector_lawShares hprodK hγ h2 h3 h4,
    chart_lawShares hprodK hγ h2 h3 h4,
    fun _ hm hc => ImportedLaw.eq_chartInv_of_chart_eq hprodK hγ hm hc⟩

open PricedGrammars.DerivationLaw PricedGrammars.BranchingGap in
open PricedGrammars.NamedLaw in
open scoped Topology in
/-- **A margin puts the order inside.** At nonnegative `P` and strictly positive `Q`, if the scaled
mixture weights `x·ω_α` at some `x > 1` have a finite tree total from `s`, then `α` is an interior
point of the set of orders at which `Z^{(·)}(s)` is finite: at every nearby order `α'` the weights
`ω_{α'}` stay at most `x·ω_α` production by production. -/
theorem mem_interior_of_treeTotal_mul_ne_top {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p)
    (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) < Q R p) {α x : ℝ} (hx : (1 : ℝ) < x) {s : V}
    (h : PricedGrammars.NamedLaw.treeTotal
      (fun T p ↦ x * G.geometricMixtureWeights P Q α T p) s ≠ ⊤) :
    α ∈ interior {a | G.twoLawPoweredSum P Q a s ≠ ⊤} := by
  rw [mem_interior_iff_mem_nhds]
  have hev : ∀ᶠ a in 𝓝 α, ∀ T (p : G.Production T),
      G.geometricMixtureWeights P Q a T p ≤ x * G.geometricMixtureWeights P Q α T p := by
    rw [Filter.eventually_all]
    intro T
    rw [Filter.eventually_all]
    intro p
    by_cases hp : 0 < P T p
    · have hcont : ContinuousAt (fun a : ℝ => P T p ^ a * Q T p ^ (1 - a)) α :=
        (Real.continuousAt_const_rpow hp.ne').mul
          ((Real.continuousAt_const_rpow (hQ T p).ne').comp
            (continuousAt_const.sub continuousAt_id))
      have hpos : 0 < P T p ^ α * Q T p ^ (1 - α) :=
        mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (hQ T p) _)
      filter_upwards [hcont.eventually_lt continuousAt_const
        (lt_mul_of_one_lt_left hpos hx)] with a ha
      simp only [geometricMixtureWeights_apply, if_pos hp]
      exact ha.le
    · refine Filter.Eventually.of_forall fun a => ?_
      simp only [geometricMixtureWeights_apply, if_neg hp, mul_zero, le_refl]
  filter_upwards [hev] with a ha
  have hω0 : ∀ T (p : G.Production T), 0 ≤ G.geometricMixtureWeights P Q a T p := fun T p =>
    geometricMixtureWeights_nonneg P a (hQ T p).le
  change G.twoLawPoweredSum P Q a s ≠ ⊤
  rw [← sizeTransform_geometricMixtureWeights hP hQ a s, ← treeTotal_eq_sizeTransform _ hω0]
  exact ne_top_of_le_ne_top h
    (TreeSystem.treeTotal_mono (fun T p => ENNReal.ofReal_le_ofReal (ha T p)) s)

open PricedGrammars.DerivationLaw PricedGrammars.BranchingGap in
open PricedGrammars.NamedLaw in
open scoped Topology in
/-- **A weighted mean bound for the size transforms of the mixture weights.** At nonnegative `P`,
strictly positive `Q`, any two orders `α` and `β`, `θ ∈ [0, 1]` and values `x, y ≥ 0` of the size
variable, the size transform of the mixture weights at the order `θα + (1 − θ)β` and value
`x^θ y^{1−θ}` of the size variable is at most `θ` times the transform at `(α, x)` plus `1 − θ` times
the transform at `(β, y)`. -/
theorem sizeTransform_geometricMixtureWeights_mix_le {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p)
    (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) < Q R p) {θ x y : ℝ} (hθ0 : (0 : ℝ) ≤ θ)
    (hθ1 : θ ≤ (1 : ℝ)) (hx : (0 : ℝ) ≤ x) (hy : (0 : ℝ) ≤ y) (α β : ℝ) (R : V) :
    PricedGrammars.BranchingGap.sizeTransform G (G.geometricMixtureWeights P Q (θ * α + ((1
    : ℝ) - θ) * β)) (x ^ θ * y ^ ((1 : ℝ) - θ)) R ≤ ENNReal.ofReal θ *
    PricedGrammars.BranchingGap.sizeTransform G (G.geometricMixtureWeights P Q α) x R +
    ENNReal.ofReal ((1 : ℝ) - θ) * PricedGrammars.BranchingGap.sizeTransform G
    (G.geometricMixtureWeights P Q β) y R := by
  have hθ1' : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQ R p).le
  simp only [sizeTransform]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [Derivation.prob_geometricMixtureWeights hP hQ0, Derivation.prob_geometricMixtureWeights
    hP hQ0, Derivation.prob_geometricMixtureWeights hP hQ0]
  split_ifs with h
  · have hq := RootConditioning.prob_pos hQ τ
    set a := τ.prob P
    set b := τ.prob Q
    set n := nodeCount τ
    have hA : 0 ≤ a ^ α * b ^ (1 - α) :=
      mul_nonneg (Real.rpow_nonneg h.le _) (Real.rpow_nonneg hq.le _)
    have hB : 0 ≤ a ^ β * b ^ (1 - β) :=
      mul_nonneg (Real.rpow_nonneg h.le _) (Real.rpow_nonneg hq.le _)
    have hxn : 0 ≤ x ^ n := pow_nonneg hx n
    have hyn : 0 ≤ y ^ n := pow_nonneg hy n
    have hreal : (x ^ θ * y ^ (1 - θ)) ^ n *
        (a ^ (θ * α + (1 - θ) * β) * b ^ (1 - (θ * α + (1 - θ) * β))) ≤
        θ * (x ^ n * (a ^ α * b ^ (1 - α))) + (1 - θ) * (y ^ n * (a ^ β * b ^ (1 - β))) := by
      rw [rpow_mul_rpow_mix h hq α β (by ring), mul_pow, Real.rpow_pow_comm hx,
        Real.rpow_pow_comm hy]
      calc (x ^ n) ^ θ * (y ^ n) ^ (1 - θ) *
            ((a ^ α * b ^ (1 - α)) ^ θ * (a ^ β * b ^ (1 - β)) ^ (1 - θ))
          = (x ^ n * (a ^ α * b ^ (1 - α))) ^ θ * (y ^ n * (a ^ β * b ^ (1 - β))) ^ (1 - θ) := by
            rw [Real.mul_rpow hxn hA, Real.mul_rpow hyn hB]; ring
        _ ≤ _ := Real.geom_mean_le_arith_mean2_weighted hθ0 hθ1' (mul_nonneg hxn hA)
            (mul_nonneg hyn hB) (by ring)
    have hxy : 0 ≤ x ^ θ * y ^ (1 - θ) :=
      mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
    rw [← ENNReal.ofReal_pow hxy, ← ENNReal.ofReal_mul (pow_nonneg hxy n),
      ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_mul hxn, ← ENNReal.ofReal_mul hθ0,
      ← ENNReal.ofReal_pow hy, ← ENNReal.ofReal_mul hyn, ← ENNReal.ofReal_mul hθ1',
      ← ENNReal.ofReal_add (mul_nonneg hθ0 (mul_nonneg hxn hA))
        (mul_nonneg hθ1' (mul_nonneg hyn hB))]
    exact ENNReal.ofReal_le_ofReal hreal
  · simp

open PricedGrammars.DerivationLaw PricedGrammars.BranchingGap in
open PricedGrammars.NamedLaw in
open scoped Topology in
/-- **A finite size-weighted total by mixing.** At nonnegative `P` and strictly positive `Q`, at
`θ ∈ [0, 1)`, `y > 1` and any two orders `α'` and `β`: if `Z^{(α')}(R)` is finite and the size
transform of `ω_β` at `y` is finite from `R`, the size-weighted total of `ω_{θα' + (1−θ)β}` from `R`
is finite. -/
theorem sizeTotal_geometricMixtureWeights_ne_top_of_mix {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {P Q : G.ProdFun}
    (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p)
    (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) < Q R p) {α' β θ y : ℝ} (hθ0 : (0 : ℝ) ≤ θ)
    (hθ1 : θ < (1 : ℝ)) (hy : (1 : ℝ) < y) {R : V} (hα' : G.twoLawPoweredSum P Q α' R ≠ ⊤)
    (hβ : PricedGrammars.BranchingGap.sizeTransform G
      (G.geometricMixtureWeights P Q β) y R ≠ ⊤) :
    PricedGrammars.NamedLaw.sizeTotal (G.geometricMixtureWeights P Q (θ * α' + ((1 : ℝ) -
    θ) * β)) R ≠ ⊤ := by
  have hx : 1 < y ^ (1 - θ) := Real.one_lt_rpow hy (sub_pos.2 hθ1)
  refine ne_top_of_le_ne_top ?_ (sizeTotal_le_sizeTransform _ hx R)
  have h := sizeTransform_geometricMixtureWeights_mix_le hP hQ hθ0 hθ1.le zero_le_one
    (zero_le_one.trans hy.le) α' β R
  rw [Real.one_rpow, one_mul] at h
  have hfin : ENNReal.ofReal θ * sizeTransform G (G.geometricMixtureWeights P Q α') 1 R +
      ENNReal.ofReal (1 - θ) * sizeTransform G (G.geometricMixtureWeights P Q β) y R ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by rw [sizeTransform_geometricMixtureWeights hP hQ]; exact hα'),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hβ⟩
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hfin h)

end Skeleton

end PricedGrammars
