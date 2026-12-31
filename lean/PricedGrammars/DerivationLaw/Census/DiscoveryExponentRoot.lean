/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.FlowPolytopePressure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Census.FlowPolytopeReadings
import PricedGrammars.DerivationLaw.Census.PressureWeightForm

/-!
# The discovery exponent as the root of the census pressure at a strictly positive proper law

At the hypotheses of `Skeleton.pressure_root` (productive skeleton, strictly positive proper rows
`Q`, infinitely many derivations from `s`) the unique root `β*` of the pressure `𝒫_s` is the
discovery exponent `β* = inf {β ≥ 0 : Y_β(s) < ∞}`.

## Main results

* `Skeleton.poweredSum_ne_top_of_pressure_lt_zero` — at an order with `𝒫_s(β) < 0` and finite
  strata the powered sum is finite.
* `Skeleton.discoveryExponent_eq_root` — with the pressure negative above and positive below a
  point `β* ≥ 0` and finite strata, the discovery exponent is `β*`.
* `Skeleton.pressure_root_eq_discoveryExponent` — the statement of `Skeleton.pressure_root` with the
  clause `β* = Skeleton.discoveryExponent Q s` added.

## Modeling decisions

* The identification is proved through the powered sum by strata
  (`CensusPressure.poweredSum_eq_tsum_strataSum`).
* Finiteness of each stratum comes from strict positivity (`strataSum_ne_top_of_isPositiveLaw`).

## Scope

* Only the discovery exponent at strictly positive proper rows with infinitely many derivations;
  the junk value `0` of `discoveryExponent` is not met there: every `β > β*` has finite powered
  sum (`poweredSum_ne_top_of_pressure_lt_zero`).
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- At an order with negative pressure and finite strata the powered sum is finite. -/
lemma poweredSum_ne_top_of_pressure_lt_zero {Q : G.ProdFun} {s : V} {β : ℝ}
    (hfin : ∀ n, G.strataSum Q s n β ≠ ⊤) (hneg : G.pressure Q s β < 0) :
    G.poweredSum Q β s ≠ ⊤ := by
  obtain ⟨a, ha1, ha2⟩ := EReal.lt_iff_exists_real_btwn.1 hneg
  have hev := ExpGrowth.eventually_le_exp (u := fun n => G.strataSum Q s n β) ha1
  have ha0 : a < 0 := by exact_mod_cast ha2
  have hexp : ∀ n : ℕ, ((a : EReal) * (n : EReal)).exp = ENNReal.ofReal (Real.exp (a * n)) := by
    intro n
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
  set u : ℕ → ℝ := fun n => (G.strataSum Q s n β).toReal with hu
  have hsum : Summable u := by
    have hg : Summable fun n : ℕ => Real.exp a ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos a).le (Real.exp_lt_one_iff.2 ha0)
    refine Summable.of_norm_bounded_eventually hg ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hev] with n hn
    have h1 : u n ≤ Real.exp (a * n) := by
      rw [hexp] at hn
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
      simpa [hu, ENNReal.toReal_ofReal (Real.exp_pos _).le] using this
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    calc u n ≤ Real.exp (a * n) := h1
      _ = Real.exp a ^ n := by rw [← Real.exp_nat_mul]; ring_nf
  rw [CensusPressure.poweredSum_eq_tsum_strataSum]
  have : ∑' n, G.strataSum Q s n β = ∑' n, ENNReal.ofReal (u n) :=
    tsum_congr fun n => by simp [hu, ENNReal.ofReal_toReal (hfin n)]
  rw [this, ← ENNReal.ofReal_tsum_of_nonneg (fun n => ENNReal.toReal_nonneg) hsum]
  exact ENNReal.ofReal_ne_top

/-- If the pressure is negative above `βs`, positive below it, with finite strata, and `0 ≤ βs`,
the discovery exponent is `βs`. -/
theorem discoveryExponent_eq_root {Q : G.ProdFun} {s : V} {βs : ℝ} (h0 : 0 ≤ βs)
    (hfin : ∀ n β, G.strataSum Q s n β ≠ ⊤)
    (hup : ∀ β, βs < β → G.pressure Q s β < 0) (hdown : ∀ β, β < βs → 0 < G.pressure Q s β) :
    G.discoveryExponent Q s = βs := by
  rw [discoveryExponent_eq]
  set S := {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} with hS
  have hmem : ∀ β, βs < β → β ∈ S := fun β hβ =>
    ⟨h0.trans hβ.le, poweredSum_ne_top_of_pressure_lt_zero (fun n => hfin n β) (hup β hβ)⟩
  have hne : S.Nonempty := ⟨βs + 1, hmem _ (by linarith)⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact (csInf_le ⟨0, fun x hx => hx.1⟩ (hmem (βs + ε) (by linarith))).trans le_rfl
  · refine le_csInf hne fun β hβ => ?_
    by_contra hlt
    exact hβ.2 (poweredSum_eq_top_of_zero_lt_pressure (hdown β (not_le.1 hlt)))

/-- **Reading (c) with the discovery exponent**: the root of the pressure is `β* = h/(h+D)` at a
flow table, at least that at every table, and equals `Skeleton.discoveryExponent Q s`. Here `G` is
productive, `Q` is proper and strictly positive, and the start `s` has infinitely many derivations.
-/
theorem pressure_root_eq_discoveryExponent (hprod : G.Productive) {Q : G.ProdFun} {s : V}
    (hQ : G.IsPositiveLaw Q) (hP : G.IsProperLaw Q) (hinf : Infinite (G.Derivation s)) :
    ∃ βs : ℝ, 0 ≤ βs ∧ βs ≤ 1 ∧ (∀ β, G.pressure Q s β = 0 ↔ β = βs) ∧
      G.discoveryExponent Q s = βs ∧
      (∃ μ, IsFlowTable G s μ ∧
        βs = flowEntropy μ / (flowEntropy μ + flowDivergence Q μ)) ∧
      ∀ ν, IsFlowTable G s ν → flowEntropy ν / (flowEntropy ν + flowDivergence Q ν) ≤ βs := by
  obtain ⟨_, hcoe, _, _, hanti, βs, hb0, hb1, hiff, hmax, hle⟩ :=
    pressure_root hprod hQ hP hinf
  have hroot : G.realPressure Q s βs = 0 := by
    have := (hiff βs).2 rfl
    rw [hcoe] at this
    exact_mod_cast this
  refine ⟨βs, hb0, hb1, hiff, ?_, hmax, hle⟩
  refine discoveryExponent_eq_root hb0
    (fun n β => strataSum_ne_top_of_isPositiveLaw hQ s n β) (fun β hβ => ?_) (fun β hβ => ?_)
  · rw [hcoe]
    have := hanti hβ
    rw [hroot] at this
    exact_mod_cast this
  · rw [hcoe]
    have := hanti hβ
    rw [hroot] at this
    exact_mod_cast this

end Skeleton

end PricedGrammars
