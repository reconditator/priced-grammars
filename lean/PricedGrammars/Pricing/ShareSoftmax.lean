/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Pricing.ShareSlice
public import PricedGrammars.Skeleton.GrammarSkeleton

/-!
# The share-softmax parametrization of the open share simplex

The *share*-softmax parametrization maps **every** logit vector `θ ∈ ℝ^{prods}` onto the open share
simplex (strictly positive share vectors summing to `n_R` at every rule), its
image is exactly that simplex, and its fibres are exactly the per-rule logit shifts. The statements
are specific to the **share** parametrization; the probability softmax is not treated here.

## Main definitions

* `softmaxShare` — the parametrization, per rule `R` with logits `θ_R : Production R → ℝ`:
  `softmaxShare θ R p = n_R · exp(θ_R p) / Σ_q exp(θ_R q)` (a share vector).

## Main results

* `softmaxShare_pos` — the parametrization's values are strictly positive;
* `softmaxShare_isShareNormalized` — `Σ_{p∈R} m_p = n_R` at every rule, so every
  `θ` lands on the open share simplex of `ShareSlice`;
* `Skeleton.isShareVector_softmaxShare`, `Skeleton.continuous_softmaxShare` — the shares of any
  logits are a share vector, continuous in the logits;
* `softmaxShare_gauge`, `softmaxShare_eq_sub` — shifting every logit of a rule by a per-rule
  constant leaves the shares unchanged;
* `Skeleton.shareLogits` — the logits `log m` of a share vector (`Real.log` entry by entry, `0` at a
  vanishing share), the bridge back from shares to logits;
* `softmaxShare_log` — the logit `log m` realises a strictly positive share-normalized `m` at
  every production of a rule;
* `softmaxShare_log_eq` — the same as an equality of share vectors, at the logit `log m_p`;
* `exists_softmaxShare_eq_iff` — **the image is exactly the open share simplex**: a function `m` on
  the productions is in the range of the parametrization iff it is strictly positive and
  share-normalized;
* `exp_sub_eq_sum_exp_div_sum_exp`, `softmaxShare_eq_iff_exists_const` — **the fibres are exactly
  the per-rule logit shifts**: two logit vectors induce the same shares iff their difference is
  constant on each rule (the converse of the gauge).

## Modeling decisions

* Logits are an arbitrary real function on productions, `θ : ∀ R, G.Production R → ℝ`; no
  normalisation of `θ` is imposed, so the parametrization is many-to-one, with fibres the per-rule
  shifts.
* The parametrization produces a share vector (summing to `n_R`), not a probability row: the induced
  probabilities are the output of the pricing at the shares `m_θ` (for instance through the
  step-charge least fixed point `stepChargedLfpAtShares`).

## Scope

* No statement about the system the parametrization's shares induce is made here: no subcriticality,
  no spectral radius and no fixed point.
* No Fisher metric or information-geometry layer is formalised: the identification of the
  `⊕_R span(𝟙_R)` summand with the null space of the Fisher metric is **not** proved here; only the
  parametrization's shift-invariance and its converse (`softmaxShare_gauge`,
  `softmaxShare_eq_iff_exists_const`) are.
* The probability softmax is not defined or studied in this file.
* The identification of the induced law with a distribution on derivation trees lives in
  `PricedGrammars.DerivationLaw.BranchingProcess.Extinction` (`mass_eq_one`, `derivPMF`)
  and is not restated
  here.

## Tags

skeleton, softmax, share simplex, gauge invariance
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The share-softmax parametrization** — per rule `R` with `n_R` productions,
`m_p = n_R·softmax(θ_R)_p` (`= n_R·exp(θ_R p)/Σ_q exp(θ_R q)`). -/
noncomputable def softmaxShare (θ : ∀ R, G.Production R → ℝ) : ∀ R, G.Production R → ℝ :=
  fun R p => (G.n R : ℝ) * (Real.exp (θ R p) / ∑ q : G.Production R, Real.exp (θ R q))

/-- The share-softmax shares are strictly positive (a rule has `n_R > 0` productions; `exp > 0` and
the log-sum-exp denominator is positive). -/
lemma softmaxShare_pos (θ : ∀ R, G.Production R → ℝ) (R : V) (p : G.Production R) :
    0 < G.softmaxShare θ R p := by
  have : Nonempty (G.Production R) := ⟨p⟩
  have hn : (0 : ℝ) < (G.n R : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : (0 : ℝ) < ∑ q : G.Production R, Real.exp (θ R q) :=
    Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
  rw [softmaxShare]
  exact mul_pos hn (div_pos (Real.exp_pos _) hsum)

/-- **The parametrization lands on the open share simplex** — `Σ_{p∈R} m_p = n_R` at every rule
(softmax sums to one). Here `n_R` is the number of productions of `R` and `m` the softmax shares of
any logit vector `θ ∈ ℝ^{prods}`. -/
lemma softmaxShare_isShareNormalized (θ : ∀ R, G.Production R → ℝ) :
    G.IsShareNormalized (G.softmaxShare θ) := by
  intro R
  have : Nonempty (G.Production R) := Fintype.card_pos_iff.mp Fintype.card_pos
  have hsum : (0 : ℝ) < ∑ q : G.Production R, Real.exp (θ R q) :=
    Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [softmaxShare]
  rw [← Finset.mul_sum, ← Finset.sum_div, div_self hsum.ne', mul_one]

/-- The softmax shares of any logits are a share vector. -/
lemma isShareVector_softmaxShare {G : Skeleton V} (η : G.ProdFun) :
    G.IsShareVector (G.softmaxShare η) :=
  ⟨fun R p => softmaxShare_pos G η R p, softmaxShare_isShareNormalized G η⟩

/-- The softmax shares are continuous in the logits. -/
lemma continuous_softmaxShare {G : Skeleton V} : Continuous (G.softmaxShare) := by
  refine continuous_pi fun R => continuous_pi fun p => ?_
  unfold softmaxShare
  refine continuous_const.mul (Continuous.div ?_ ?_ fun η => ?_)
  · fun_prop
  · fun_prop
  · exact (Finset.sum_pos (fun q _ => Real.exp_pos _)
      (Finset.univ_nonempty_iff.2 (G.nonempty R))).ne'

/-- **The softmax gauge.** Shifting every logit of a rule `R` by a per-rule constant `c R` leaves
the induced shares unchanged: `softmaxShare (θ + c) = softmaxShare θ`. This is the
`⊕_R span(𝟙_R)` direction read directly on the parametrization; no Fisher metric is involved. -/
lemma softmaxShare_gauge (θ : ∀ R, G.Production R → ℝ) (c : V → ℝ) :
    G.softmaxShare (fun R q => θ R q + c R) = G.softmaxShare θ := by
  funext R p
  have : Nonempty (G.Production R) := ⟨p⟩
  have hsum : (0 : ℝ) < ∑ q : G.Production R, Real.exp (θ R q) :=
    Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
  have hsne : (∑ q : G.Production R, Real.exp (θ R q)) ≠ 0 := hsum.ne'
  have hcne : Real.exp (c R) ≠ 0 := (Real.exp_pos (c R)).ne'
  have hden : ∑ q : G.Production R, Real.exp (θ R q + c R)
      = (∑ q : G.Production R, Real.exp (θ R q)) * Real.exp (c R) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => Real.exp_add (θ R q) (c R)
  simp only [softmaxShare]
  rw [hden, Real.exp_add]
  field_simp

/-! ### The parametrization reaches every strictly positive share vector -/

/-- **The logit vector `θ = log m` realises the share vector `m`.** The parametrization is
onto the open share simplex, so a witness stated at a share vector is a witness
at a point of the parametrization. -/
theorem softmaxShare_log (G : Skeleton V) {m : ∀ R, G.Production R → ℝ}
    (hm : ∀ R p, 0 < m R p) (hs : G.IsShareNormalized m) {R : V}
    (p : G.Production R) :
    G.softmaxShare (fun R p => Real.log (m R p)) R p = m R p := by
  have hexp : ∀ q : G.Production R, Real.exp (Real.log (m R q)) = m R q :=
    fun q => Real.exp_log (hm R q)
  have hsum : ∑ q : G.Production R, Real.exp (Real.log (m R q)) = (G.n R : ℝ) := by
    rw [Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => hexp q]
    exact hs R
  have hn : ((G.n R : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R) |>.ne'
  rw [Skeleton.softmaxShare, hsum, hexp p]
  field_simp

/-! ### The image of the parametrization is the open share simplex -/

/-- **The logarithm inverts the parametrization.** For a strictly positive share-normalized `m`, the
logit vector `log m` induces exactly `m` — an equality of share vectors. -/
theorem softmaxShare_log_eq (G : Skeleton V) {m : ∀ R, G.Production R → ℝ}
    (hm : ∀ R p, 0 < m R p) (hs : G.IsShareNormalized m) :
    G.softmaxShare (fun R p => Real.log (m R p)) = m := by
  funext R p
  exact softmaxShare_log G hm hs
    p

/-- **The parametrization's image is exactly the open share simplex.** A share vector is induced by
some logit vector precisely when it is strictly positive and sums to the out-degree at
every rule. -/
theorem exists_softmaxShare_eq_iff (G : Skeleton V) (m : ∀ R, G.Production R → ℝ) :
    (∃ θ : ∀ R, G.Production R → ℝ, G.softmaxShare θ = m)
      ↔ (∀ R (p : G.Production R), 0 < m R p) ∧ G.IsShareNormalized m := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨G.softmaxShare_pos θ, G.softmaxShare_isShareNormalized θ⟩
  · rintro ⟨hm, hs⟩
    exact ⟨_, softmaxShare_log_eq G hm hs⟩

/-! ### The fibres of the parametrization are the per-rule logit shifts -/

/-- **The fiber identity, production by production.** If two logit vectors induce the same
shares then the ratio `exp(θ′_p − θ_p)` is the ratio of the two log-sum-exp denominators of
the rule — the same value for every production of that rule. -/
theorem exp_sub_eq_sum_exp_div_sum_exp (G : Skeleton V) {θ θ' : ∀ R, G.Production R → ℝ}
    (h : G.softmaxShare θ' = G.softmaxShare θ) {R : V} (p : G.Production R) :
    Real.exp (θ' R p - θ R p)
      = (∑ q : G.Production R, Real.exp (θ' R q)) / ∑ q : G.Production R, Real.exp (θ R q) := by
  have : Nonempty (G.Production R) := ⟨p⟩
  have hS : (0 : ℝ) < ∑ q : G.Production R, Real.exp (θ R q) :=
    Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
  have hS' : (0 : ℝ) < ∑ q : G.Production R, Real.exp (θ' R q) :=
    Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
  have hn : (G.n R : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos (α := G.Production R)).ne'
  have hpt := congrFun (congrFun h R) p
  simp only [Skeleton.softmaxShare] at hpt
  have h2 : Real.exp (θ' R p) / (∑ q : G.Production R, Real.exp (θ' R q))
      = Real.exp (θ R p) / ∑ q : G.Production R, Real.exp (θ R q) :=
    mul_left_cancel₀ hn hpt
  rw [div_eq_div_iff hS'.ne' hS.ne'] at h2
  rw [Real.exp_sub, div_eq_div_iff (Real.exp_pos _).ne' hS.ne', h2]
  exact mul_comm _ _

/-- **The fibres of the parametrization are exactly the per-rule logit shifts.** Two logit vectors
induce the same share vector if and only if their difference is, on each rule, a constant
across that rule's productions. So the flat directions of the parametrization are precisely the
per-rule shifts, and no others. -/
theorem softmaxShare_eq_iff_exists_const (G : Skeleton V) (θ θ' : ∀ R, G.Production R → ℝ) :
    G.softmaxShare θ' = G.softmaxShare θ
      ↔ ∃ c : V → ℝ, ∀ (R : V) (p : G.Production R), θ' R p = θ R p + c R := by
  constructor
  · intro h
    refine ⟨fun R => Real.log (∑ q : G.Production R, Real.exp (θ' R q))
      - Real.log (∑ q : G.Production R, Real.exp (θ R q)), fun R p => ?_⟩
    have : Nonempty (G.Production R) := ⟨p⟩
    have hS : (0 : ℝ) < ∑ q : G.Production R, Real.exp (θ R q) :=
      Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
    have hS' : (0 : ℝ) < ∑ q : G.Production R, Real.exp (θ' R q) :=
      Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
    have hlog := congrArg Real.log (exp_sub_eq_sum_exp_div_sum_exp G h p)
    rw [Real.log_exp, Real.log_div hS'.ne' hS.ne'] at hlog
    linarith
  · rintro ⟨c, hc⟩
    have hθ' : θ' = fun R q => θ R q + c R := by
      funext R q
      exact hc R q
    rw [hθ']
    exact G.softmaxShare_gauge θ c

open Topology in
/-- The softmax is unchanged when every logit of the rule is shifted by the same constant `k`,
read coordinatewise. -/
lemma softmaxShare_eq_sub {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    (θ : G.ProdFun) (R : V) (p : G.Production R) (k : ℝ) : G.softmaxShare θ R p = (↑(G.n R) : ℝ) *
    (Real.exp (θ R p - k) / ∑ q, Real.exp (θ R q - k)) := by
  simp only [softmaxShare, Real.exp_sub, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ (Real.exp_pos k).ne']

/-- **The logits of a share vector** `log m` (Lean's `Real.log`: `0` at a vanishing share). -/
noncomputable def shareLogits {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    (m : G.ProdFun) : G.ProdFun :=
  fun R p => Real.log (m R p)

/-- The entries of the logits of a share vector. -/
@[simp]
lemma shareLogits_apply {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V) (m : G.ProdFun)
    (R : V) (p : G.Production R) : G.shareLogits m R p = Real.log (m R p) := rfl

end Skeleton

end PricedGrammars
