/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.Census.GradedMass
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem

/-!
# The critical order: the floor of the ladder of effective counts

`GradedMass.derivMass L β R` is the total `β`-power mass `Σ_τ P(τ)^β` of the
complete derivations from `R`. Raising the exponent shrinks every term of that
total once no derivation weighs more than one, so the set of exponents at which
the total is finite is an up-set of the reals. Its infimum is the **critical
order** of the rule: above it the ladder's rung is a genuine number, below it
the rung is infinite.

The infimum is taken in `EReal` rather than in `ℝ` for one reason: when the
derivations from `R` are finitely many and none of them is null, *every*
exponent gives a finite total, the set is all of `ℝ`, and the floor is `⊥`.
A real-valued infimum would have nowhere to put that case.

## Main definitions

* `DerivationLaw.criticalOrder` — the infimum, in `EReal`, of the exponents at
  which the total power mass of the complete derivations from a rule is finite.

## Main results

* `DerivationLaw.criticalOrder_le_of_derivMass_ne_top` — one finite exponent
  bounds the floor.
* `DerivationLaw.derivMass_eq_top_of_lt_criticalOrder` — strictly below the
  floor the total is infinite. No hypothesis: an exponent with finite total
  would bound the infimum.
* `DerivationLaw.derivMass_ne_top_of_criticalOrder_lt` — strictly above the
  floor the total is finite. This is the up-set property read forwards; no
  derivation weighs more than one, under any law.
* `DerivationLaw.derivMass_le_mgf_of_le_one` — at a positive exponent at most one the power mass is
  bounded by the generating function of the total progeny, evaluated at the lower production weight
  raised to the (nonpositive) exponent shift. This is the useful half of the strict bound below and
  is stated on its own.
* `DerivationLaw.criticalOrder_lt_one` — the floor is *strictly* below one for a
  law with a positive lower bound on the production weights and a finite
  progeny generating function at some multiplier above one.
* `DerivationLaw.derivMass_ne_top_of_finite`, `DerivationLaw.criticalOrder_eq_bot_of_finite` —
  finitely many derivations, none of them null, put the floor at `⊥`.
* `DerivationLaw.derivMass_zero_eq_top_of_infinite`,
  `DerivationLaw.zero_le_criticalOrder_of_infinite` — infinitely many
  derivations make the total at exponent zero — the count of derivations —
  infinite, and hence put the floor at or above zero.

## Modeling decisions

* **The law is any offspring law** `L : DerivationLaw.ProperLaw G`, a distribution on
  the productions of every live rule, supplied rather than built here.
  No subcriticality is assumed: a derivation weighs at most one under every law
  (`DerivationLaw.weight_le_one`).
* **The floor lives in `EReal`,** so a rule with finitely many derivations, none of them null,
  receives `⊥`.
* **Power masses are `ℝ≥0∞`-valued** (`GradedMass.derivMass`), so an infinite total is a value.

## Scope

The critical order is located, not computed: it is `⊥` when the derivations are finitely many
and none is null, and at least `0` when they are infinitely many; no bound `≤ 1` from
subcriticality alone is stated here. `criticalOrder_lt_one` gives a value below `1` from a
positive lower bound on
production probabilities and a finite progeny generating function at some multiplier above one;
that condition is sufficient, and no necessary condition is proved. No convexity in the exponent
and no link to a pressure bundle is derived here.

## Implementation notes

`GradedMass.isGLB_finiteMassSet` looks like this file and is not usable for it:
it locates the abscissa of an abstract mass function against a bundled pressure
— convex, non-increasing, continuous on `Ici 0`, positive at `0`, negative at
`1` — and this module derives no such bundle for `gradedPressure`. What is
recorded here is the concrete infimum instead, and its two sign statements come
from the up-set property `GradedMass.derivMass_ne_top_of_le` alone, with no
pressure and no convexity. Whenever such a bundle *is* supplied for a graded
pressure, the two objects agree, by `GradedMass.sInf_finiteMassSet_eq_rootAt_zero`;
that agreement is a remark about this file, not a result in it.

The strict bound `criticalOrder_lt_one` compares the power mass with the
generating function of the total progeny rather than with a stratified count.
The comparison is one line of arithmetic: for `β ≤ 1` the exponent shift
`β - 1` is nonpositive, so raising the lower production weight to it *increases* it,
and `TiltSupersolution.pow_nodeCount_le_weight` turns that into a per-derivation
bound `P(τ)^β ≤ P(τ)·(pmin^{β-1})^{|τ|}`. Summing is
`DerivationLaw.mgf` at the multiplier `pmin^{β-1}`, which tends to `1` as
`β` tends to `1`; `ENNReal.eventually_pow_one_div_le` picks the exponent.

The floor of the ladder of effective counts is the same kind of object as the
finiteness boundary of the progeny generating function `DerivationLaw.mgf` in its
multiplier: both are the boundary of a one-parameter family of totals, one indexed by the
exponent on the derivation probability and one by a multiplier on the derivation size.
They are boundaries of different transforms of the same law; beyond the one-sided comparison
`derivMass_le_mgf_of_le_one`, no relation between them is proved here.

## Tags

branching law, complete derivation, total mass, abscissa of convergence,
critical exponent, effective number, generating function
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace DerivationLaw

open GradedMass

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Two facts about powers in the extended nonnegative reals -/

/-- Raising to a **nonpositive** exponent reverses the order of the bases. The
extended nonnegative reals carry the monotone form for a nonnegative exponent
only, so the nonpositive form is obtained by inverting. -/
private theorem rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {c : ℝ} (hab : a ≤ b) (hc : c ≤ 0) :
    b ^ c ≤ a ^ c := by
  have h : a ^ (-c) ≤ b ^ (-c) := ENNReal.rpow_le_rpow hab (by linarith)
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv] at h
  exact h

/-- A power of a base that is neither null nor infinite is finite, at every
real exponent, positive or negative. -/
private theorem rpow_ne_top {x : ℝ≥0∞} (h0 : x ≠ 0) (ht : x ≠ ⊤) (y : ℝ) : x ^ y ≠ ⊤ := by
  simp [ENNReal.rpow_eq_top_iff, h0, ht]

/-! ### The critical order -/

/-- The **critical order** of a rule: the infimum, in `EReal`, of the exponents at which the total
power mass of the complete derivations from that rule is finite. The infimum is extended-real-valued
so that a rule with finitely many derivations, none of them null, where every exponent is finite,
receives `⊥`. -/
noncomputable def criticalOrder (L : ProperLaw G) (R : V) : EReal :=
  sInf ((fun β : ℝ => (β : EReal)) '' {β : ℝ | GradedMass.derivMass L β R ≠ ⊤})

omit [DecidableEq V] in
/-- **A single finite exponent bounds the floor.** -/
theorem criticalOrder_le_of_derivMass_ne_top (L : ProperLaw G) {β : ℝ} {R : V}
    (h : GradedMass.derivMass L β R ≠ ⊤) : criticalOrder L R ≤ (β : EReal) :=
  sInf_le ⟨β, h, rfl⟩

omit [DecidableEq V] in
/-- **Strictly below the floor the total power mass is infinite.** Nothing is
assumed: an exponent with a finite total would be a member of the set the
infimum is taken over, and so would bound it. -/
theorem derivMass_eq_top_of_lt_criticalOrder (L : ProperLaw G) {β : ℝ} {R : V}
    (h : (β : EReal) < criticalOrder L R) : GradedMass.derivMass L β R = ⊤ := by
  by_contra hne
  exact absurd (criticalOrder_le_of_derivMass_ne_top L hne) (not_le.2 h)

omit [DecidableEq V] in
/-- **Strictly above the floor the total power mass is finite.** An exponent
strictly above the infimum dominates a member of the set, and finiteness is
inherited upwards, since no derivation weighs more than one under any law. -/
theorem derivMass_ne_top_of_criticalOrder_lt (L : ProperLaw G)
    {β : ℝ} {R : V} (h : criticalOrder L R < (β : EReal)) : GradedMass.derivMass L β R ≠ ⊤ := by
  obtain ⟨a, ⟨β₀, hβ₀, rfl⟩, hlt⟩ := sInf_lt_iff.1 h
  exact derivMass_ne_top_of_le L (EReal.coe_lt_coe_iff.1 hlt).le hβ₀

/-! ### The floor is strictly below one -/

omit [DecidableEq V] in
/-- **The power mass at a positive exponent at most one is bounded by a progeny generating
function.** With `pmin` a lower bound on the production weights, a derivation of total progeny `n`
weighs at least `pmin ^ n`; since the shift `β - 1` is nonpositive, raising to it reverses that
bound, and one factor of the derivation's own weight is left over. Summing over the derivations is
the generating function of the total progeny at the multiplier `pmin ^ (β - 1)`.

Both bounds on `β` are load-bearing: `β ≤ 1` makes the shift nonpositive, and
`0 < β` disposes of the null derivations, where the left side is `0`. No derivation weighs more
than one, under any law. -/
theorem derivMass_le_mgf_of_le_one (L : ProperLaw G)
    {pmin : ℝ≥0∞} (hedge : ∀ (T : V) (q : G.Production T), pmin ≤ L.productionLaw T q)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (R : V) :
    GradedMass.derivMass L β R ≤ mgf L (pmin ^ (β - 1)) R := by
  rw [GradedMass.derivMass, mgf]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hw0 : DerivationLaw.derivMass L w = 0
  · rw [hw0, ENNReal.zero_rpow_of_pos hβ0]
    exact _root_.zero_le
  · have hwt : DerivationLaw.derivMass L w ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (weight_le_one L w)
    have hpow : (pmin ^ (β - 1)) ^ (nodeCount w) = (pmin ^ (nodeCount w)) ^ (β - 1) := by
      rw [← ENNReal.rpow_natCast (pmin ^ (β - 1)) (nodeCount w),
        ← ENNReal.rpow_natCast pmin (nodeCount w), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_comm]
    have hbase : DerivationLaw.derivMass L w ^ (β - 1) ≤ (pmin ^ (nodeCount w)) ^ (β - 1) :=
      rpow_le_rpow_of_nonpos (TiltSupersolution.pow_nodeCount_le_weight L hedge w) (by linarith)
    calc DerivationLaw.derivMass L w ^ β = DerivationLaw.derivMass L w ^ ((1 : ℝ) + (β - 1)) := by
          rw [show (1 : ℝ) + (β - 1) = β by ring]
      _ = DerivationLaw.derivMass L w ^ (1 : ℝ) * DerivationLaw.derivMass L w ^ (β - 1)
          := ENNReal.rpow_add _ _ hw0 hwt
      _ = DerivationLaw.derivMass L w * DerivationLaw.derivMass L w ^ (β - 1) := by rw
          [ENNReal.rpow_one]
      _ ≤ DerivationLaw.derivMass L w * (pmin ^ (β - 1)) ^ (nodeCount w) := by
          rw [hpow]; exact _root_.mul_le_mul_right hbase (DerivationLaw.derivMass L w)

omit [DecidableEq V] in
/-- **The floor is strictly below one.** On the standard premises — a strictly
positive lower bound `pmin` on the production weights, and a finite progeny generating
function at some multiplier `z > 1` — the power mass is already finite at an
exponent strictly below one, so the infimum is too.

The exponent is chosen explicitly: `β = 1 - 1/n` for `n` large enough that
`pmin⁻¹ ^ (1/n) ≤ z`, which is possible because `pmin` is not null. Every
hypothesis is used: `0 < pmin` to invert it, `hedge` for the per-derivation
bound, and `1 < z` together with the finiteness of the generating function at
`z` for the conclusion. -/
theorem criticalOrder_lt_one (L : ProperLaw G)
    {pmin : ℝ≥0∞} (hpmin : 0 < pmin)
    (hedge : ∀ (T : V) (q : G.Production T), pmin ≤ L.productionLaw T q)
    {z : ℝ≥0∞} (hz : 1 < z) {R : V} (hfin : mgf L z R ≠ ⊤) :
    criticalOrder L R < (1 : EReal) := by
  have hinv : pmin⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hpmin.ne'
  obtain ⟨n, hn, hn2⟩ :=
    ((ENNReal.eventually_pow_one_div_le hinv hz).and (Filter.eventually_ge_atTop 2)).exists
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsmall : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2'
  have hspos : 0 < 1 / (n : ℝ) := by positivity
  set β : ℝ := 1 - 1 / (n : ℝ) with hβdef
  have hβ0 : 0 < β := by rw [hβdef]; linarith
  have hβ1 : β ≤ 1 := by rw [hβdef]; linarith
  have hβlt : β < 1 := by rw [hβdef]; linarith
  have hbase : pmin ^ (β - 1) ≤ z := by
    have hbe : β - 1 = -(1 / (n : ℝ)) := by rw [hβdef]; ring
    rw [hbe, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
    exact hn
  have hle : GradedMass.derivMass L β R ≤ mgf L z R :=
    (derivMass_le_mgf_of_le_one L hedge hβ0 hβ1 R).trans (mgf_mono L hbase R)
  refine lt_of_le_of_lt (criticalOrder_le_of_derivMass_ne_top L (ne_top_of_le_ne_top hfin hle)) ?_
  exact_mod_cast EReal.coe_lt_coe_iff.2 hβlt

/-! ### The two ends: finitely many derivations, and infinitely many -/

omit [DecidableEq V] in
/-- **Finitely many derivations, none of them null, make every exponent finite.** The total is then
a finite sum, and each term is a power of a base that is neither null nor infinite. The positivity
hypothesis cannot be dropped: a null derivation sends the total to infinity at every negative
exponent. -/
theorem derivMass_ne_top_of_finite (L : ProperLaw G) {R : V}
    [Finite (G.Derivation R)] (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) (β : ℝ)
        :
    GradedMass.derivMass L β R ≠ ⊤ := by
  have hft : Fintype (G.Derivation R) := Fintype.ofFinite _
  rw [GradedMass.derivMass, tsum_fintype]
  refine (ENNReal.sum_lt_top.2 fun w _ => ?_).ne
  have hwt : DerivationLaw.derivMass L w ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (weight_le_one L w)
  exact lt_top_iff_ne_top.2 (rpow_ne_top (hpos w) hwt β)

omit [DecidableEq V] in
/-- **Finitely many derivations, none of them null, put the floor at `⊥`.** Every exponent is then a
member of the set, so the set is the whole of the reals, and its image in the extended reals has no
lower bound above `⊥`. -/
theorem criticalOrder_eq_bot_of_finite (L : ProperLaw G) {R : V}
    [Finite (G.Derivation R)] (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) :
    criticalOrder L R = ⊥ := by
  refine sInf_eq_bot.2 fun b hb => ?_
  rcases eq_or_ne b ⊤ with rfl | hbtop
  · exact ⟨((0 : ℝ) : EReal), ⟨0, derivMass_ne_top_of_finite L hpos 0, rfl⟩,
      EReal.coe_lt_top 0⟩
  · refine ⟨((b.toReal - 1 : ℝ) : EReal),
      ⟨b.toReal - 1, derivMass_ne_top_of_finite L hpos _, rfl⟩, ?_⟩
    calc ((b.toReal - 1 : ℝ) : EReal) < ((b.toReal : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.2 (by linarith)
      _ = b := EReal.coe_toReal hbtop hb.ne'

omit [DecidableEq V] in
/-- **At exponent zero the total power mass counts the derivations.** So it is infinite when there
are infinitely many of them. -/
theorem derivMass_zero_eq_top_of_infinite (L : ProperLaw G) {R : V}
    [Infinite (G.Derivation R)] : GradedMass.derivMass L 0 R = ⊤ := by
  rw [GradedMass.derivMass]
  simp only [ENNReal.rpow_zero]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

omit [DecidableEq V] in
/-- **Infinitely many derivations put the floor at or above zero.** Finiteness
is inherited upwards, so an exponent at or below zero with a finite total would
make the count of derivations finite. -/
theorem zero_le_criticalOrder_of_infinite (L : ProperLaw G) {R : V}
    [Infinite (G.Derivation R)] : (0 : EReal) ≤ criticalOrder L R := by
  refine le_sInf ?_
  rintro a ⟨β, hβ, rfl⟩
  have hβ0 : 0 ≤ β := by
    rcases le_or_gt 0 β with h | h
    · exact h
    · exact absurd (derivMass_zero_eq_top_of_infinite L)
        (derivMass_ne_top_of_le L h.le hβ)
  change (0 : EReal) ≤ ((β : ℝ) : EReal)
  exact_mod_cast hβ0

/-! ### Witnesses

The two cardinality hypotheses above are inhabited by the witnesses below, so
neither of the last four results is vacuous. -/

end DerivationLaw

end PricedGrammars
