/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CountShareDifferentiability
public import PricedGrammars.Estimation.ShareEstimators
import PricedGrammars.Estimation.ShareAtCountsClosed
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# A prior read as counts: pseudo-counts, augmented counts, the MAP estimate

A base share vector `m⁰` at a charge `γ` held fixed is turned into data: the expected number of
uses `t^0_s(p) = v⁰_s(R)·P⁰(p|R)` of every production in a derivation from `s`, under the pricing
output `P⁰` of `(γ, m⁰)` and its tree-law visitation `v⁰_s`. A prior strength `ω₀` scales these into
pseudo-counts `ω₀·t^0_s` — `ω₀` derivations' worth of the base's expected uses, spread over the
rules by the base's visitation. Added to the counts of a weighted corpus they give the augmented
counts `cnt^pr = cnt + ω₀·t^0_s`. The MAP estimate is the count-system shares
`m̂^pr = 𝔪_{Γ̂^pr}[cnt^pr]` of the augmented counts, and the augmented likelihood of shares `m` is
`ℓ^pr(m) = Σ_R Σ_{p∈R} cnt^pr(p)·ln P_{γ,m}(p|R)`. Every object is read on the full skeleton or on
the cut skeleton, by one flag.

## Main definitions

* `Skeleton.drawnUses` — the expected uses `t^m_s(p) = v_s(R)·P_{γ,m}(p|R)` of the pricing
  output at shares `m`.
* `Skeleton.priorCounts` — the prior pseudo-counts `ω₀·t^0_s`.
* `Skeleton.countLogLik` — the log-likelihood `Σ_R Σ_{p∈R} N(p)·ln Q(p|R)` of a count
  vector `N` under rows `Q`.
* `Skeleton.Corpus.augmentedCount` — the augmented counts `cnt^pr = cnt + ω₀·t^0_s`.
* `Skeleton.Corpus.mapEstimate` — the MAP estimate `m̂^pr = 𝔪_{Γ̂^pr}[cnt^pr]`.
* `Skeleton.Corpus.augmentedLogLik` — the augmented likelihood `ℓ^pr(m)`.

## Main results

Definitional lemmas and short consequences:

* unfolding equations for every definition, and the full-skeleton readings of the expected uses
  and of the MAP estimate;
* `Skeleton.meanPerTreeStats_inl_eq_drawnUses` — at an admissible grammar and a share vector, on
  either arm, the expected uses are the mean production counts under the law at `(γ, m)`;
* `Skeleton.drawnUses_pos`, `Skeleton.priorCounts_pos`,
  `Skeleton.Corpus.augmentedCount_pos` — at an admissible grammar, a share vector `m⁰` and a
  strength `ω₀ > 0`, on either arm, the expected uses, the pseudo-counts and the augmented counts
  are strictly positive at every production;
* `Skeleton.ruleMass_drawnUses` — at an admissible grammar and a share vector, on either arm,
  the rule mass of the expected uses is the tree-law visitation;
* `Skeleton.Corpus.augmentedCount_of_size_eq_zero` — the empty corpus has the pseudo-counts
  as augmented counts;

## Modeling decisions

* **The base enters as counts, through its pricing output.** `drawnUses cut γ m s` is the sibling
  `drawnTreeLawVisitation` times the sibling `drawnChart`: the tree-law visitation of the drawn rows
  (the Neumann solve of their mean matrix on `G`, every reference of `G` counted) times the row. On
  the cut arm (`cut = true`) the rows are those the cut pricing draws on `G`. No row is smoothed
  toward the base and no share row is mixed; the base contributes whole derivations' worth of uses.
* **One flag for both arms.** `cut : Bool` selects the priced skeleton through the sibling
  `cutIf`; the productions, hence the production functions, are those of `G`. The MAP
  estimate is the sibling `countSystemShares` of the priced skeleton, the convention of the
  count-system objects on either arm (as in the sibling `countShareMap`).
* **One base, two roles.** The base shares `m⁰` give the pseudo-counts and, inside the share map
  at counts, the shares kept at rules without count mass (none when the augmented counts are
  positive, which is where the statements are made).
* **The strength is a real argument.** `ω₀ > 0` is a hypothesis of the statements that need it,
  not a field. The charge `γ` is a production function; the cost field is never read.
* **The likelihood is a sum over productions.** `countLogLik N Q` uses `Real.log` (`log 0 = 0`,
  `log x = log |x|`); at strictly positive rows it is the log-probability of `N` as counts.
  `augmentedLogLik` reads it at the drawn rows at `(γ, m)`.
* **Junk values are inherited.** `drawnTreeLawVisitation` is `0` where its series does not converge;
  `drawnChart`, `countSystemSolution` and `shareAtCounts` keep their own junk values.

## Scope

Objects, definitional lemmas and the results listed above only. Nothing here proves that the
expected uses or the augmented counts conserve flow or are anchored, that the MAP estimate is a
strictly positive share vector, that its pricing output is the ratio of augmented counts, that the
empty corpus gives back the base shares, that the MAP estimate maximises the augmented likelihood
over share vectors or over proper assignments of rows, or any continuity or limit in the strength.
The positivity lemmas need an admissible grammar and a share vector; without them the expected uses
may vanish.

## Tags

prior, pseudo-counts, expected uses, augmented counts, MAP estimate, count system, likelihood
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The likelihood of a count vector -/

/-- **The log-likelihood of a count vector** `N` under rows `Q`: `Σ_R Σ_{p∈R} N(p)·ln Q(p|R)`
(`Real.log`, so a production with `Q(p|R) = 0` contributes `0`). -/
noncomputable def countLogLik (N Q : G.ProdFun) : ℝ :=
  ∑ R : V, ∑ p : G.Production R, N R p * Real.log (Q R p)

variable [DecidableEq V]

/-! ### Expected uses and prior pseudo-counts -/

/-- **The expected uses of the pricing output at shares** `t^m_s(p) = v_s(R)·P_{γ,m}(p|R)`: the
tree-law visitation from `s` of the drawn rows at `(γ, m)` at the rule of `p`, times the drawn row
at `p`, on the full skeleton or (`cut = true`) the cut skeleton. Inherits the junk value of
`Skeleton.drawnTreeLawVisitation`. -/
noncomputable def drawnUses (cut : Bool) (γ m : G.ProdFun) (s : V) : G.ProdFun :=
  fun R p => G.drawnTreeLawVisitation cut γ m s R * G.drawnChart cut γ m R p

/-- Unfolding the expected uses. -/
lemma drawnUses_apply (cut : Bool) (γ m : G.ProdFun) (s : V) (R : V) (p : G.Production R) :
    G.drawnUses cut γ m s R p = G.drawnTreeLawVisitation cut γ m s R * G.drawnChart cut γ m R p
        := rfl

/-- **The prior pseudo-counts** `ω₀·t^0_s` of a base share vector `m⁰` at a charge `γ` and strength
`ω₀`: `ω₀` derivations' worth of the base's expected uses from `s`. -/
noncomputable def priorCounts (cut : Bool) (γ m0 : G.ProdFun) (s : V) (ω₀ : ℝ) : G.ProdFun :=
  fun R p => ω₀ * G.drawnUses cut γ m0 s R p

/-- Unfolding the prior pseudo-counts. -/
lemma priorCounts_apply (cut : Bool) (γ m0 : G.ProdFun) (s : V) (ω₀ : ℝ) (R : V)
    (p : G.Production R) : G.priorCounts cut γ m0 s ω₀ R p = ω₀ * G.drawnUses cut γ m0 s R p := rfl

variable {G}

/-- **The expected uses are the mean production counts** of the law at `(γ, m)`: at an admissible
grammar and a share vector, on either arm. -/
lemma meanPerTreeStats_inl_eq_drawnUses {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    meanPerTreeStats cut γ m s (Sum.inl ⟨R, p⟩) = G.drawnUses cut γ m s R p :=
  meanPerTreeStats_inl_eq hadm cut hm ⟨R, p⟩

/-- At an admissible grammar and a share vector, on either arm, every production has positive
expected uses. -/
lemma drawnUses_pos {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    0 < G.drawnUses cut γ m s R p :=
  mul_pos (drawnTreeLawVisitation_pos hadm cut hm R) ((drawnChart_safe hadm cut hm).2.1 R p)

/-- At an admissible grammar, a share vector `m⁰` and a strength `ω₀ > 0`, on either arm, the prior
pseudo-counts are positive at every production. -/
lemma priorCounts_pos {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {ω₀ : ℝ} (hω₀ : 0 < ω₀) (R : V)
    (p : G.Production R) : 0 < G.priorCounts cut γ m0 s ω₀ R p :=
  mul_pos hω₀ (drawnUses_pos hadm cut hm0 R p)

variable (G)

namespace Corpus

variable {G} {s : V}

/-! ### Augmented counts, the MAP estimate, the augmented likelihood -/

/-- **The augmented counts** `cnt^pr = cnt + ω₀·t^0_s` of a corpus: its production counts plus the
prior pseudo-counts of the base `m⁰` at the charge `γ` and strength `ω₀`, read from the corpus's
start. -/
noncomputable def augmentedCount (c : G.Corpus s) (cut : Bool) (γ m0 : G.ProdFun) (ω₀ : ℝ) :
    G.ProdFun :=
  fun R p => c.count R p + G.priorCounts cut γ m0 s ω₀ R p

/-- Unfolding the augmented counts. -/
lemma augmentedCount_apply (c : G.Corpus s) (cut : Bool) (γ m0 : G.ProdFun) (ω₀ : ℝ) (R : V)
    (p : G.Production R) :
    c.augmentedCount cut γ m0 ω₀ R p = c.count R p + G.priorCounts cut γ m0 s ω₀ R p := rfl

/-- **The augmented counts of the empty corpus** are the prior pseudo-counts. -/
lemma augmentedCount_of_size_eq_zero (c : G.Corpus s) (hc : c.size = 0) (cut : Bool)
    (γ m0 : G.ProdFun) (ω₀ : ℝ) :
    c.augmentedCount cut γ m0 ω₀ = G.priorCounts cut γ m0 s ω₀ := by
  have : IsEmpty (Fin c.size) := by rw [hc]; infer_instance
  funext R p
  simp [augmentedCount_apply]

/-- At an admissible grammar, a share vector `m⁰` and a strength `ω₀ > 0`, on either arm, the
augmented counts of every corpus are positive at every production. -/
lemma augmentedCount_pos (c : G.Corpus s) {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {ω₀ : ℝ} (hω₀ : 0 < ω₀) (R : V)
    (p : G.Production R) : 0 < c.augmentedCount cut γ m0 ω₀ R p :=
  add_pos_of_nonneg_of_pos (c.count_nonneg R p) (priorCounts_pos hadm cut hm0 hω₀ R p)

/-- **The MAP estimate** `m̂^pr = 𝔪_{Γ̂^pr}[cnt^pr]` of a corpus at a charge `γ`, base shares `m⁰`
and strength `ω₀`: the shares of the augmented counts, computed by the count system and the share
map at counts of the priced skeleton (the cut skeleton when `cut` holds). -/
noncomputable def mapEstimate (c : G.Corpus s) (cut : Bool) (γ m0 : G.ProdFun) (ω₀ : ℝ) :
    G.ProdFun :=
  (G.cutIf cut).countSystemShares γ m0 (c.augmentedCount cut γ m0 ω₀)

/-- Unfolding the MAP estimate. -/
lemma mapEstimate_eq (c : G.Corpus s) (cut : Bool) (γ m0 : G.ProdFun) (ω₀ : ℝ) :
    c.mapEstimate cut γ m0 ω₀ =
      (G.cutIf cut).shareAtCounts γ m0
        ((G.cutIf cut).countSystemSolution γ (c.augmentedCount cut γ m0 ω₀))
        (c.augmentedCount cut γ m0 ω₀) := rfl

/-- **The augmented likelihood** `ℓ^pr(m) = Σ_R Σ_{p∈R} cnt^pr(p)·ln P_{γ,m}(p|R)` of shares `m`:
the log-likelihood of the augmented counts under the drawn rows at `(γ, m)`. -/
noncomputable def augmentedLogLik (c : G.Corpus s) (cut : Bool) (γ m0 : G.ProdFun) (ω₀ : ℝ)
    (m : G.ProdFun) : ℝ :=
  G.countLogLik (c.augmentedCount cut γ m0 ω₀) (G.drawnChart cut γ m)

/-- Unfolding the augmented likelihood. -/
lemma augmentedLogLik_eq (c : G.Corpus s) (cut : Bool) (γ m0 : G.ProdFun) (ω₀ : ℝ)
    (m : G.ProdFun) :
    c.augmentedLogLik cut γ m0 ω₀ m =
      ∑ R : V, ∑ p : G.Production R,
        c.augmentedCount cut γ m0 ω₀ R p * Real.log (G.drawnChart cut γ m R p) := rfl

end Corpus

end Skeleton

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- At an admissible grammar and a share vector, on either arm, the rule mass of the expected uses
is the tree-law visitation. -/
theorem ruleMass_drawnUses {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) :
    G.ruleMass (G.drawnUses cut γ m s) R = G.drawnTreeLawVisitation cut γ m s R := by
  simp only [ruleMass_apply, drawnUses_apply, ← Finset.mul_sum,
    (drawnChart_safe hadm cut hm).1.2 R, mul_one]

end Skeleton

end PricedGrammars
