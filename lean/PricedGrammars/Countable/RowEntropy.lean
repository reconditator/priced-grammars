/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.SupportSkeleton
import PricedGrammars.Classical.InformationTheory.EntropyPowerSum
import PricedGrammars.Countable.FamilyOfALaw

/-!
# Rules with infinitely many productions: entropy, the row exponent, counting series, share scale,
and laws on a face

On a countable skeleton a rule may have infinitely many productions. This module names the row
entropy and the row exponent of a row function and reads four facts that a rule with infinitely many
productions changes. The row entropy is bounded by a constant times every power sum of order below
one, so a law's row of infinite entropy has row exponent one. A counting series
`Z(s) = Σ_τ x^{Γ(τ)}` at a bounded charge is infinite at every finite positive argument `x` once
infinitely many productions of `s` have referenced totals bounded below by a positive number (in
particular, infinitely many terminal productions); without that hypothesis it can be finite
(`CountableSkeleton.DescendingProductionsWitness.counterexample`). The share scale of a law's family
is infinite wherever the charge per node or the mean is, at a vector finite at the rule. A law with
zero entries is read on its support skeleton, which carries the law's tree system, mean matrix and
expected charge.

## Main definitions

* `CountableSkeleton.rowEntropy` — `H(P(·|R)) = Σ_p −P(p|R) ln P(p|R) ∈ [0, ∞]`.
* `CountableSkeleton.rowExponent` — `inf {β ≥ 0 : Σ_p P(p|R)^β < ∞}`.

## Main results

* `CountableSkeleton.rowEntropy_le_tsum_rpow` — every row function, every `β < 1`:
  `H(P(·|R)) ≤ Σ_p P(p|R)^β/(e(1 − β))`.
* `CountableSkeleton.rowExponent_eq_one_of_rowEntropy_eq_top` — a law's row of infinite entropy
  has row exponent one.
* `CountableSkeleton.chargeTransform_eq_top_of_infinite` — at a charge bounded on the productions of
  `s`, `x ∈ (0, ∞)`, and infinitely many productions of totals at least `c > 0`: the counting series
  is `⊤`; `CountableSkeleton.chargeTransform_eq_top_of_infinite_terminal` — the case of infinitely
  many terminal productions.
* `CountableSkeleton.shareScale_lawFamily_eq_top_of_eq_top` — `d^γ_Q(R) = ∞` or `(M_Q y)(R) = ∞`
  and `y(R) < ∞`: `ms_R(m^y) = ∞`.
* `CountableSkeleton.ProperLaw.supportLaw_readings` — the support law is strictly positive, with
  the law's tree system, finishing probabilities, mean matrix, charge per node and expected charge;
  its skeleton is productive where every rule can finish.

## Modeling decisions

* The row entropy and the row exponent are defined on a row function (a law's rows, a pricing
  output or a share vector), so they apply to every row of `[0, ∞]` values; the statements about
  exponent one ask a law. The exponent's infimum runs over nonnegative orders, as for
  `ProbabilityTheory.Occupancy.lawExponent`.
* The counting series at charge `γ` and parameter `θ` is the charge transform of the all-ones rows
  at `x = e^{−θ}`, `CountableSkeleton.chargeTransform γ (fun _ _ => 1) x`, the sum over finite
  derivations of `x^{Γ(τ)}`; the referenced totals of a production are the products of the
  counting series at its references.
* The share-scale statement is the one-way reading of `CountableSkeleton.shareScale_lawFamily`,
  which holds with no hypothesis; it needs only `y(R) < ∞` (at `y(R) = ∞` the quotient is `0`).
* On the support skeleton a charge is read through the inclusion of the support.

## Scope

* The converse of "infinite entropy forces row exponent one" fails:
  `CountableSkeleton.FiniteEntropyRowWitness.finiteEntropy_rowExponent_one`.
* The counting-series statement needs infinitely many productions of totals bounded below; it is
  not claimed for every rule with infinitely many productions.
* The support statement does not precondition the support at a start; that is
  `CountableSkeleton.precondition`.

## Tags

countable skeleton, rule with infinitely many productions, entropy, row exponent, counting series,
share scale, support
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The row entropy** `H(P(·|R)) = Σ_p −P(p|R) ln P(p|R)` of a row function at a rule, in
`[0, ∞]`: for a law, the entropy of its row; it may be `⊤` on a rule with infinitely many
productions. An entry above one, or `⊤`, contributes zero. -/
def rowEntropy (P : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p, ENNReal.ofReal (Real.negMulLog (P R p).toReal)

/-- **The row exponent** `inf {β ≥ 0 : Σ_p P(p|R)^β < ∞}` of a row function at a rule: the infimum
of the orders at which the power sum of the row is finite. JUNK VALUE `0` when no order has a finite
power sum. -/
def rowExponent (P : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∑' p, P R p ^ β ≠ ⊤}

variable {G}

/-- **The row entropy is bounded by a power sum of the row.** For every row function, rule and
`β < 1`, `H(P(·|R)) ≤ Σ_p P(p|R)^β/(e(1 − β))`. -/
theorem rowEntropy_le_tsum_rpow (P : ∀ R, G.Production R → ℝ≥0∞) (R : V) {β : ℝ} (hβ : β < 1) :
    G.rowEntropy P R ≤ ENNReal.ofReal (1 / (Real.exp 1 * (1 - β))) * ∑' p, P R p ^ β :=
  InformationTheory.tsum_negMulLog_le_tsum_rpow (P R) hβ

/-- **A row of infinite entropy has a divergent power sum at every order below one.** -/
theorem tsum_rpow_eq_top_of_rowEntropy_eq_top {P : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (h : G.rowEntropy P R = ⊤) {β : ℝ} (hβ : β < 1) : ∑' p, P R p ^ β = ⊤ :=
  InformationTheory.tsum_rpow_eq_top_of_tsum_negMulLog_eq_top h hβ

/-- The row exponent is at most every nonnegative order of finite power sum. -/
theorem rowExponent_le (P : ∀ R, G.Production R → ℝ≥0∞) {R : V} {β : ℝ} (hβ : 0 ≤ β)
    (h : ∑' p, P R p ^ β ≠ ⊤) : G.rowExponent P R ≤ β :=
  csInf_le ⟨0, fun _ hγ => hγ.1⟩ ⟨hβ, h⟩

theorem rowExponent_nonneg (P : ∀ R, G.Production R → ℝ≥0∞) (R : V) : 0 ≤ G.rowExponent P R :=
  Real.sInf_nonneg fun _ hβ => hβ.1

/-- The row exponent of a law is at most one: its row sums to one. -/
theorem rowExponent_le_one (Q : G.ProperLaw) (R : V) : G.rowExponent Q.rows R ≤ 1 :=
  rowExponent_le _ zero_le_one (by simp)

/-- The row exponent of a law is at least every `β` below which every nonnegative order has an
infinite power sum. -/
theorem le_rowExponent (Q : G.ProperLaw) {R : V} {β : ℝ}
    (h : ∀ γ, 0 ≤ γ → γ < β → ∑' p, Q.rows R p ^ γ = ⊤) : β ≤ G.rowExponent Q.rows R := by
  refine le_csInf ⟨1, zero_le_one, by simp⟩ fun γ hγ => ?_
  by_contra hlt
  exact hγ.2 (h γ hγ.1 (not_le.mp hlt))

/-- **Infinite entropy forces row exponent one**: a row of a law with infinite entropy has row
exponent `1`. -/
theorem rowExponent_eq_one_of_rowEntropy_eq_top (Q : G.ProperLaw) {R : V}
    (h : G.rowEntropy Q.rows R = ⊤) : G.rowExponent Q.rows R = 1 :=
  le_antisymm (rowExponent_le_one Q R)
    (le_rowExponent Q fun _ _ hγ => tsum_rpow_eq_top_of_rowEntropy_eq_top h hγ)

/-! ### Counting series on a rule with infinitely many productions -/

/-- **A counting series is infinite on a rule with infinitely many productions of totals bounded
below.** At a charge bounded by `γ_max` on the productions of `s` and a finite positive argument `x`
(`x = e^{−θ}` at any real `θ`), if infinitely many productions of `s` have referenced totals
`Π_S Z(S)^{c_p(S)}` at least a positive `c`, the counting series
`Z(s) = Σ_{τ from s} x^{Γ(τ)}` (the charge transform of the all-ones rows) is `⊤`. -/
theorem chargeTransform_eq_top_of_infinite {γ : ∀ R, G.Production R → ℝ≥0} {s : V} {γmax : ℝ≥0}
    (hγ : ∀ p, γ s p ≤ γmax) {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hinf : {p : G.Production s | c ≤
      (G.mult s p).prod fun S k => G.chargeTransform γ (fun _ _ => 1) x S ^ k}.Infinite) :
    G.chargeTransform γ (fun _ _ => 1) x s = ⊤ := by
  set b : ℝ≥0∞ := min 1 (x ^ (γmax : ℝ)) with hb
  have hb0 : b ≠ 0 := by
    rw [hb]
    exact (lt_min one_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 hx0) hxt)).ne'
  have hxb : ∀ p, b ≤ x ^ (γ s p : ℝ) := by
    intro p
    rcases le_total x 1 with hx1 | hx1
    · exact (min_le_right _ _).trans
        (ENNReal.rpow_le_rpow_of_exponent_ge hx1 (by exact_mod_cast hγ p))
    · refine (min_le_left _ _).trans ?_
      simpa using ENNReal.rpow_le_rpow_of_exponent_le hx1 (NNReal.coe_nonneg (γ s p))
  have hfix := congrFun (G.generatingMap_extinctionVector
    (fun R p => (fun _ _ => (1 : ℝ≥0∞)) R p * x ^ (γ R p : ℝ))) s
  rw [← chargeTransform_eq_extinctionVector, generatingMap_apply] at hfix
  rw [← hfix]
  have : Infinite {p : G.Production s | c ≤
      (G.mult s p).prod fun S k => G.chargeTransform γ (fun _ _ => 1) x S ^ k} := hinf.to_subtype
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : {p : G.Production s | c ≤
        (G.mult s p).prod fun S k => G.chargeTransform γ (fun _ _ => 1) x S ^ k}, b * c :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (mul_ne_zero hb0 hc)).symm
    _ ≤ ∑' p : {p : G.Production s | c ≤
        (G.mult s p).prod fun S k => G.chargeTransform γ (fun _ _ => 1) x S ^ k},
          1 * x ^ (γ s p.1 : ℝ) *
            (G.mult s p.1).prod fun S k => G.chargeTransform γ (fun _ _ => 1) x S ^ k :=
        ENNReal.tsum_le_tsum fun p => by rw [one_mul]; exact mul_le_mul' (hxb p.1) p.2
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun p => 1 * x ^ (γ s p : ℝ) *
          (G.mult s p).prod fun S k => G.chargeTransform γ (fun _ _ => 1) x S ^ k)

/-- **A rule with infinitely many terminal productions** at a bounded charge has an infinite
counting series at every finite positive argument `x = e^{−θ}`. -/
theorem chargeTransform_eq_top_of_infinite_terminal {γ : ∀ R, G.Production R → ℝ≥0} {s : V}
    {γmax : ℝ≥0} (hγ : ∀ p, γ s p ≤ γmax) (hterm : {p : G.Production s | G.mult s p = 0}.Infinite)
    {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) :
    G.chargeTransform γ (fun _ _ => 1) x s = ⊤ :=
  chargeTransform_eq_top_of_infinite hγ hx0 hxt one_ne_zero
    (hterm.mono fun p (hp : G.mult s p = 0) => by simp [hp])

/-! ### Infinite share scale -/

/-- **An infinite mean or charge per node gives an infinite share scale along the family.** At a
rule where `d^γ_Q(R) = ∞` or `(M_Q y)(R) = ∞`, the share scale `ms_R(m^y)` is `∞` at every `y`
finite at `R`. -/
theorem shareScale_lawFamily_eq_top_of_eq_top (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    {y : V → ℝ≥0∞} {R : V} (hy : y R ≠ ⊤)
    (h : G.chargePerNode γ Q.rows R = ⊤ ∨ (G.meanMatrix Q.rows • y) R = ⊤) :
    G.shareScale (G.lawFamily γ Q y) R = ⊤ := by
  rw [shareScale_lawFamily, ENNReal.div_eq_top, Pi.add_apply, ENNReal.add_eq_top]
  exact Or.inr ⟨h, hy⟩

/-! ### Laws on a face -/

namespace ProperLaw

/-- The charge per node of the support law, at the charge read on the support, is the charge per
node of the law. -/
theorem chargePerNode_supportLaw (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0) :
    Q.supportSkeleton.chargePerNode (fun R p => γ R p.1) Q.supportLaw.rows =
      G.chargePerNode γ Q.rows := by
  funext R
  change ∑' p : Q.supportSkeleton.Production R, Q.supportLaw.rows R p * γ R p.1 = _
  simp_rw [supportLaw_rows]
  exact Q.tsum_supportSkeleton (fun p => Q.rows R p * γ R p) fun p hp => by rw [hp, zero_mul]

/-- The expected charge of the support law, at the charge read on the support, is the expected
charge of the law. -/
theorem expectedCharge_supportLaw (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0) :
    Q.supportSkeleton.expectedCharge (fun R p => γ R p.1) Q.supportLaw.rows =
      G.expectedCharge γ Q.rows := by
  rw [expectedCharge, expectedCharge, meanMatrix_supportLaw, chargePerNode_supportLaw]

/-- **A law with zero entries is read on its support.** The support law is strictly positive on the
support skeleton and has the tree system, the finishing probabilities, the mean matrix, the charge
per node and the expected charge of the law; where every rule can finish, the support skeleton is
productive. -/
theorem supportLaw_readings (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0) :
    IsPositiveLaw Q.supportLaw ∧
      Q.supportSkeleton.generatingMap Q.supportLaw.rows = G.generatingMap Q.rows ∧
      Q.supportSkeleton.extinctionVector Q.supportLaw.rows = G.extinctionVector Q.rows ∧
      Q.supportSkeleton.meanMatrix Q.supportLaw.rows = G.meanMatrix Q.rows ∧
      Q.supportSkeleton.chargePerNode (fun R p => γ R p.1) Q.supportLaw.rows =
        G.chargePerNode γ Q.rows ∧
      Q.supportSkeleton.expectedCharge (fun R p => γ R p.1) Q.supportLaw.rows =
        G.expectedCharge γ Q.rows ∧
      ((∀ R, 0 < G.extinctionVector Q.rows R) → Q.supportSkeleton.Productive) :=
  ⟨Q.isPositiveLaw_supportLaw, Q.generatingMap_supportLaw, Q.extinctionVector_supportLaw,
    Q.meanMatrix_supportLaw, Q.chargePerNode_supportLaw γ, Q.expectedCharge_supportLaw γ,
    Q.productive_supportSkeleton⟩

end ProperLaw

end CountableSkeleton

end PricedGrammars
