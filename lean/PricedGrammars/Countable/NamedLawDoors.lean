/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.NamedLaw
import PricedGrammars.Classical.Analysis.ENNRealElementary
import PricedGrammars.Countable.ConditionedLawChart
import PricedGrammars.Countable.DrawLaw
import PricedGrammars.Countable.Finishing

/-!
# Doors at countably many states: the named law of a weight table, the size-weighted bound

A weight table `ω` on a countable skeleton (a positive value at every production) whose tree totals
`Z_ω` are finite and nonzero names a law, the named law (`CountableSkeleton.namedLaw`): proper,
strictly positive and finishing. Its expected charge from `R` is `Σ_τ ω(τ)·Γ(τ)/Z_ω(R)`; so where
the charge-weighted totals `Σ_τ ω(τ)·Γ(τ)` are finite the named law is in `Lfc_γ`, and under a
charge floor exactly one exact profile has it as its pricing output (the chart's bijection on the
exact profiles). Under a charge ceiling `γ ≤ C` the accumulated charge is at most `C` times the
size, so finite size-weighted totals suffice: this is the door at countably many states (rules that
may have countably many productions, as the state tuples of a synchronised grammar).

The charge tilt at `0 < x < 1` is the named law of the table `Q·x^γ`
(`CountableSkeleton.chargeTiltRows_eq_extinctionDualRows`). Under a charge floor `c` the
accumulated charge is at least `c` times the size, so its size-weighted total from `R` is
`Σ_τ |τ|·Q(τ)·x^{Γ(τ)} ≤ 1/(e·c·(−ln x))`.

## Main results

* `CountableSkeleton.Derivation.accumulatedCharge_le_mul_nodeCount`,
  `CountableSkeleton.Derivation.mul_nodeCount_le_accumulatedCharge` — a charge ceiling `C` and a
  charge floor `c` bound the accumulated charge by `C·|τ|` and from below by `c·|τ|`.
* `CountableSkeleton.namedLaw_mem_lawsOfFiniteExpectedCharge` — a positive weight table with
  finite nonzero tree totals and finite charge-weighted totals names a law in `Lfc_γ`.
* `CountableSkeleton.namedLaw_mem_lawsOfFiniteExpectedCharge_of_le` — the same under a charge
  ceiling from finite size-weighted totals.
* `CountableSkeleton.existsUnique_chart_eq_namedLaw` — under a charge floor, finite
  charge-weighted totals: exactly one exact profile prices the named law.
* `CountableSkeleton.tsum_nodeCount_mul_derivMass_mul_rpow_le` — under a floor `c`, at a law and
  `0 < x < 1`, `Σ_τ |τ|·Q(τ)·x^{Γ(τ)} ≤ 1/(e·c·(−ln x))`.

## Modeling decisions

* **Tables and laws.** A weight table is a row function in `[0, ∞]`; the named law is read where its
  tree totals are finite and nonzero at every rule. No law is formed by editing a row: the named
  law of the table `Q·x^γ` is the charge tilt as an identity between given objects.
* **The size** of a derivation is its node count; the size-weighted total of a table from `R` is
  `Σ_τ ω(τ)·|τ|`.

## Scope

* The synchronised grammars themselves (synchronisers, runs, kept sets) are not built on countable
  skeletons; the statements here hold on every countable skeleton, a synchronised grammar with
  rules that have countably many productions being one. The run-mass size bound of a synchroniser is
  not stated.
* The uniqueness of the exact profile uses a charge floor; the membership in `Lfc_γ` does not.
  Neither asks a productive skeleton.

## Tags

named law, weight table, door, charge tilt, size-weighted total, exact profile, charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A charge ceiling bounds the accumulated charge by the size**: if `γ ≤ C` on every
production, `Γ(τ) ≤ C·|τ|`. -/
theorem Derivation.accumulatedCharge_le_mul_nodeCount {γ : ∀ R, G.Production R → ℝ≥0}
    {C : ℝ≥0} (hC : ∀ R p, γ R p ≤ C) {R : V} (τ : G.Derivation R) :
    τ.accumulatedCharge γ ≤ C * τ.nodeCount := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.accumulatedCharge_node_eq_sum_ref, Derivation.nodeCount_node_eq_sum_ref]
    push_cast
    rw [mul_add, mul_one, Finset.mul_sum]
    exact add_le_add (by exact_mod_cast hC R p) (Finset.sum_le_sum fun z _ => ih z.1.1 z.2)

/-- **A charge floor bounds the accumulated charge from below by the size**: if `c ≤ γ` on every
production, `c·|τ| ≤ Γ(τ)`. -/
theorem Derivation.mul_nodeCount_le_accumulatedCharge {γ : ∀ R, G.Production R → ℝ≥0}
    {c : ℝ≥0} (hc : ∀ R p, c ≤ γ R p) {R : V} (τ : G.Derivation R) :
    (c : ℝ≥0∞) * τ.nodeCount ≤ τ.accumulatedCharge γ := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.accumulatedCharge_node_eq_sum_ref, Derivation.nodeCount_node_eq_sum_ref]
    push_cast
    rw [mul_add, mul_one, Finset.mul_sum]
    exact add_le_add (by exact_mod_cast hc R p) (Finset.sum_le_sum fun z _ => ih z.1.1 z.2)

/-- **The named law is in `Lfc_γ` where the charge-weighted totals are finite**: for a weight
table positive on every production, with finite nonzero tree totals and
`Σ_τ ω(τ)·Γ(τ) < ∞` from every rule, the named law is strictly positive and of finite expected
charge. -/
theorem namedLaw_mem_lawsOfFiniteExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (ω : ∀ R, G.Production R → ℝ≥0∞) (h0 : ∀ R, G.extinctionVector ω R ≠ 0)
    (htop : ∀ R, G.extinctionVector ω R ≠ ⊤) (hω : ∀ R p, ω R p ≠ 0)
    (hC : ∀ R, ∑' τ : G.Derivation R, G.derivMass ω τ * τ.accumulatedCharge γ ≠ ⊤) :
    G.namedLaw ω h0 htop ∈ G.lawsOfFiniteExpectedCharge γ := by
  refine ⟨isPositiveLaw_namedLaw ω h0 htop hω, fun R => ?_⟩
  rw [namedLaw_rows, expectedCharge_extinctionDualRows γ ω h0 htop]
  exact ENNReal.div_ne_top (hC R) (h0 R)

/-- **Under a charge ceiling finite size-weighted totals suffice**: for a weight table positive on
every production, with finite nonzero tree totals and `Σ_τ ω(τ)·|τ| < ∞` from every rule, and a
charge `γ ≤ C`, the named law is in `Lfc_γ`. -/
theorem namedLaw_mem_lawsOfFiniteExpectedCharge_of_le {γ : ∀ R, G.Production R → ℝ≥0}
    {C : ℝ≥0} (hγC : ∀ R p, γ R p ≤ C)
    (ω : ∀ R, G.Production R → ℝ≥0∞) (h0 : ∀ R, G.extinctionVector ω R ≠ 0)
    (htop : ∀ R, G.extinctionVector ω R ≠ ⊤) (hω : ∀ R p, ω R p ≠ 0)
    (hsize : ∀ R, ∑' τ : G.Derivation R, G.derivMass ω τ * τ.nodeCount ≠ ⊤) :
    G.namedLaw ω h0 htop ∈ G.lawsOfFiniteExpectedCharge γ := by
  refine namedLaw_mem_lawsOfFiniteExpectedCharge γ ω h0 htop hω fun R => ?_
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C)) (hsize R)) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (τ.accumulatedCharge_le_mul_nodeCount hγC) _

/-- **Exactly one exact profile prices the named law**: on a countable skeleton with a charge
floor, a weight table positive on every production with finite nonzero tree totals and finite
charge-weighted totals has a named law that is the pricing output of exactly one exact share
profile. -/
theorem existsUnique_chart_eq_namedLaw {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (ω : ∀ R, G.Production R → ℝ≥0∞)
    (h0 : ∀ R, G.extinctionVector ω R ≠ 0) (htop : ∀ R, G.extinctionVector ω R ≠ ⊤)
    (hω : ∀ R p, ω R p ≠ 0)
    (hC : ∀ R, ∑' τ : G.Derivation R, G.derivMass ω τ * τ.accumulatedCharge γ ≠ ⊤) :
    ∃! m, (G.IsShareProfile m ∧ G.IsExactProfile γ m) ∧
      G.chart γ m = (G.namedLaw ω h0 htop).rows := by
  have hG : G.Productive := fun R => isProductive_of_extinctionVector_ne_zero (h0 R)
  have hbij := bijOn_chart hG hfl
  obtain ⟨m, hm, hmQ⟩ :=
    hbij.surjOn ⟨_, namedLaw_mem_lawsOfFiniteExpectedCharge γ ω h0 htop hω hC, rfl⟩
  exact ⟨m, ⟨hm, hmQ⟩, fun m' hm' => hbij.injOn hm'.1 hm (hm'.2.trans hmQ.symm)⟩

/-- **The size-weighted total of the charge tilt's table under a floor**: for a law, a charge
floor `c > 0` and `0 < x < 1`, `Σ_τ |τ|·Q(τ)·x^{Γ(τ)} ≤ 1/(e·c·(−ln x))` over the derivations from
every rule. -/
theorem tsum_nodeCount_mul_derivMass_mul_rpow_le (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {c : ℝ≥0} (hc : 0 < c) (hcγ : ∀ R p, c ≤ γ R p) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hx1 : x < 1) (R : V) :
    ∑' τ : G.Derivation R,
        (τ.nodeCount : ℝ≥0∞) * (G.derivMass Q.rows τ * x ^ (τ.accumulatedCharge γ).toReal) ≤
      (c : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 / (Real.exp 1 * -Real.log x.toReal)) := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hsize : ∀ τ : G.Derivation R,
      (τ.nodeCount : ℝ≥0∞) ≤ (c : ℝ≥0∞)⁻¹ * τ.accumulatedCharge γ := fun τ =>
    calc (τ.nodeCount : ℝ≥0∞) = (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * τ.nodeCount) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_right (τ.mul_nodeCount_le_accumulatedCharge hcγ) _
  calc ∑' τ : G.Derivation R,
        (τ.nodeCount : ℝ≥0∞) * (G.derivMass Q.rows τ * x ^ (τ.accumulatedCharge γ).toReal)
      ≤ ∑' τ : G.Derivation R, (c : ℝ≥0∞)⁻¹ *
          (G.derivMass Q.rows τ * (x ^ (τ.accumulatedCharge γ).toReal *
            τ.accumulatedCharge γ)) :=
        ENNReal.tsum_le_tsum fun τ => by
          calc (τ.nodeCount : ℝ≥0∞) * (G.derivMass Q.rows τ * x ^ (τ.accumulatedCharge γ).toReal)
              ≤ (c : ℝ≥0∞)⁻¹ * τ.accumulatedCharge γ *
                  (G.derivMass Q.rows τ * x ^ (τ.accumulatedCharge γ).toReal) :=
                mul_le_mul_left (hsize τ) _
            _ = _ := by ring
    _ ≤ ∑' τ : G.Derivation R, (c : ℝ≥0∞)⁻¹ *
          (G.derivMass Q.rows τ * ENNReal.ofReal (1 / (Real.exp 1 * -Real.log x.toReal))) :=
        ENNReal.tsum_le_tsum fun τ => mul_le_mul_right (mul_le_mul_right
          (ENNReal.rpow_toReal_mul_le_of_lt_one hx0 hx1 (τ.accumulatedCharge_ne_top γ)) _) _
    _ ≤ (c : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 / (Real.exp 1 * -Real.log x.toReal)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        exact mul_le_mul_right (mul_le_of_le_one_left' (tsum_derivMass_le_one Q R)) _

end CountableSkeleton

end PricedGrammars

end
