/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.StructureChange.GrammarProduct

/-!
# The thinned skeleton and the thinned law

A production `p` of a rule `R` has `Σ_S c_p(S)` references (`Skeleton.ChildRef`). The *thinned
skeleton* `G^thin` has the rules of `G` and, at `R`, one production `(p, A)` for every production
`p` of `R` and every set `A` of references of `p` (the empty set included), referencing the rules
that the references in `A` name and carrying the production data of `p`; it has
`n^thin_R = Σ_p 2^{Σ_S c_p(S)}` productions at `R`. *Forgetting the thinning* sends `(p, A)` to
`p`. For a law `Q` on `G` and a share scale `𝔰`, the *thinned law at retention `1/𝔰`* is
`Q^thin_𝔰((p, A) | R) = Q(p|R)·𝔰^{−|A|}·(1 − 1/𝔰)^{Σ_S c_p(S) − |A|}`: each reference kept
independently with probability `1/𝔰`.

## Main definitions

* `Skeleton.thinned` — the thinned skeleton `G^thin`.
* `Skeleton.forgetThinning` — `(p, A) ↦ p`.
* `Skeleton.thinnedProdFun` — a production function of `G` read on `G^thin` through forgetting
  the thinning (the charge of `G^thin` is `G.thinnedProdFun γ`).
* `Skeleton.thinnedLaw` — the thinned law `Q^thin_𝔰` at retention `1/𝔰`.

## Main results

* `Skeleton.thinned_mult`, `Skeleton.thinned_mult_univ`, `Skeleton.thinned_mult_empty` — `(p, A)`
  references each rule once per reference to it in `A`; keeping every reference gives those of
  `p`, keeping none gives a terminal production.
* `Skeleton.card_childRef` — a production has `Σ_S c_p(S)` references.
* `Skeleton.thinned_n` — `n^thin_R = Σ_p 2^{Σ_S c_p(S)}`.
* `Skeleton.sum_thinnedLaw` — summed over the kept sets of `p`, the thinned law is `Q(p|R)`, at
  every share scale and every `Q`.
* `Skeleton.isProperLaw_thinnedLaw` — at a proper law `Q` and a share scale `𝔰 ≥ 1` the thinned
  law is a proper law on `G^thin`.

## Modeling decisions

* **References are `Skeleton.ChildRef`**, the pairs of a rule `S` and an index below `c_p(S)`;
  a kept set is a `Finset` of them, so `(p, A)` is a dependent pair and every subset of them,
  the empty one included, gives one production.
* **The rule type lives in `Type`.** The productions of a skeleton live in `Type`, and a set of
  references mentions the rules, so the thinned skeleton is built for a rule type `V : Type` (as
  `Skeleton.ChildRef` is). Any finite rule type has a copy in `Type`, so no grammar is lost.
* **Production data.** `(p, A)` carries the surcharge `cost` of `p`; a charge `γ` of `G` is read
  on `G^thin` as `G.thinnedProdFun γ`, the charge of `p` at every `(p, A)`.
* **The thinned law is a reading of `Q`.** `thinnedLaw Q s` is a function of the law `Q` and the
  share scale; it is written with `s⁻¹ ^ |A|` for `𝔰^{−|A|}` and the natural-number exponent
  `Σ_S c_p(S) − |A|` (never truncated, since `|A| ≤ Σ_S c_p(S)`). It is defined at every `s`; it is
  a proper law for `s ≥ 1` when `Q` is proper. Nothing here installs it on `G` or on `G^thin`.

## Scope

* Properness of the thinned law is proved for `𝔰 ≥ 1` only; below one the retention `1/𝔰`
  exceeds one and the formula can take negative values.
* No statement about the mean matrix, the spectral radius, the solved charges, the productivity
  or the chart of `G^thin` is made here.

## Tags

thinning, references, retention, thinned law, Galton–Watson thinning
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The thinned skeleton -/

/-- **The thinned skeleton** `G^thin`: the rules of `G`; at a rule `R`, one production `(p, A)`
for every production `p` of `R` and every set `A` of references of `p` (the empty set
included), referencing the rules that the references in `A` name, with the surcharge of `p`. -/
abbrev thinned : Skeleton V where
  Production R := Σ p : G.Production R, Finset (G.ChildRef p)
  eFin _ := inferInstance
  nonempty _ := ⟨⟨Classical.arbitrary _, ∅⟩⟩
  mult _ q S := (q.2.filter fun i => i.1 = S).card
  cost R q := G.cost R q.1
  cost_nonneg R q := G.cost_nonneg R q.1

/-- The reference multiplicities of a thinned production: `(p, A)` references `S` once per
reference to `S` in `A`. -/
lemma thinned_mult (R : V) (q : G.thinned.Production R) (S : V) :
    G.thinned.mult R q S = (q.2.filter fun i => i.1 = S).card := rfl

/-- **Forgetting the thinning** sends `(p, A)` to `p`. -/
def forgetThinning {R : V} (q : G.thinned.Production R) : G.Production R := q.1

/-- **A production function read on the thinned skeleton** through forgetting the thinning:
`(p, A) ↦ f(p)`. The charge of `G^thin` is `G.thinnedProdFun γ`: each thinned production carries
the production data of the production it thins. -/
def thinnedProdFun (f : G.ProdFun) : G.thinned.ProdFun := fun R q => f R (G.forgetThinning q)

/-- Unfolding a production function read on the thinned skeleton. -/
@[simp]
lemma thinnedProdFun_apply (f : G.ProdFun) (R : V) (p : G.Production R)
    (A : Finset (G.ChildRef p)) : G.thinnedProdFun f R ⟨p, A⟩ = f R p := rfl

omit [DecidableEq V] in
/-- A production has `Σ_S c_p(S)` references. -/
lemma card_childRef {R : V} (p : G.Production R) :
    Fintype.card (G.ChildRef p) = ∑ S, G.mult R p S := by
  simp [ChildRef, Fintype.card_sigma]

/-- **Keeping every reference recovers the production's multiplicities**: `(p, all references)`
names each rule as often as `p` does. -/
theorem thinned_mult_univ {R : V} (p : G.Production R) (S : V) :
    G.thinned.mult R ⟨p, Finset.univ⟩ S = G.mult R p S := by
  rw [thinned_mult]
  change (Finset.univ.filter fun i : G.ChildRef p => i.1 = S).card = G.mult R p S
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr ((Equiv.sigmaSubtype S))).trans (Fintype.card_fin _)

/-- **Keeping no reference gives a terminal production**: `(p, ∅)` references nothing. -/
theorem thinned_mult_empty {R : V} (p : G.Production R) (S : V) :
    G.thinned.mult R ⟨p, ∅⟩ S = 0 := rfl

/-- **The production count of the thinned skeleton** `n^thin_R = Σ_p 2^{Σ_S c_p(S)}`. -/
theorem thinned_n (R : V) : G.thinned.n R = ∑ p : G.Production R, 2 ^ (∑ S, G.mult R p S) := by
  change Fintype.card (Σ p : G.Production R, Finset (G.ChildRef p)) = _
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun p _ => by rw [Fintype.card_finset, card_childRef]

/-! ### The thinned law -/

/-- **The thinned law at retention `1/𝔰`**:
`Q^thin_𝔰((p, A) | R) = Q(p|R)·𝔰^{−|A|}·(1 − 1/𝔰)^{Σ_S c_p(S) − |A|}`, each reference of `p`
kept independently with probability `1/𝔰`. It is a reading of the law `Q`: a function of `Q` and
`𝔰`, proper when `Q` is proper and `𝔰 ≥ 1` (`isProperLaw_thinnedLaw`). -/
noncomputable def thinnedLaw (Q : G.ProdFun) (s : ℝ) : G.thinned.ProdFun :=
  fun R q => Q R q.1 * s⁻¹ ^ q.2.card * (1 - s⁻¹) ^ ((∑ S, G.mult R q.1 S) - q.2.card)

/-- Unfolding the thinned law. -/
lemma thinnedLaw_apply (Q : G.ProdFun) (s : ℝ) (R : V) (p : G.Production R)
    (A : Finset (G.ChildRef p)) :
    G.thinnedLaw Q s R ⟨p, A⟩
      = Q R p * s⁻¹ ^ A.card * (1 - s⁻¹) ^ ((∑ S, G.mult R p S) - A.card) := rfl

/-- **Forgetting the thinning recovers the law**: the thinned law summed over the kept sets of a
production `p` is `Q(p|R)`, at every share scale. -/
theorem sum_thinnedLaw (Q : G.ProdFun) (s : ℝ) {R : V} (p : G.Production R) :
    ∑ A : Finset (G.ChildRef p), G.thinnedLaw Q s R ⟨p, A⟩ = Q R p := by
  simp only [thinnedLaw_apply, mul_assoc, ← Finset.mul_sum]
  rw [← card_childRef, ← Finset.card_univ, ← Finset.powerset_univ,
    Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, mul_one]

variable {G}

/-- **The thinned law is proper** on the thinned skeleton at a proper law and a share scale
`𝔰 ≥ 1`. -/
theorem isProperLaw_thinnedLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : ℝ} (hs : 1 ≤ s) :
    G.thinned.IsProperLaw (G.thinnedLaw Q s) := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hr : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  refine ⟨fun R q => ?_, fun R => ?_⟩
  · exact mul_nonneg (mul_nonneg (hQ.1 R q.1) (pow_nonneg (inv_nonneg.mpr hs0.le) _))
      (pow_nonneg (sub_nonneg.mpr hr) _)
  · change ∑ q : (Σ p : G.Production R, Finset (G.ChildRef p)), G.thinnedLaw Q s R q = 1
    rw [Fintype.sum_sigma]
    simp only [sum_thinnedLaw]
    exact hQ.2 R

end Skeleton

end PricedGrammars
