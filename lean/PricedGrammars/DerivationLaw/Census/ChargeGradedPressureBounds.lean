/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.ChargedCensus
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Order.SInfBetween
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# The charge-graded pressure against the node-graded pressure

Drawn rows `Q` (a priced grammar's output, or the drawn rows of a cut pricing) have, from a start
`s` and at an order `β`, the node-graded pressure `𝒫(β)`: the exponential growth rate of the stratum
sums `S_n(β) = Σ_{|τ| = n} P(τ)^β` (the `pressure`). A positive charge `B` grades the same
derivations by their accumulated charge `Γ_B(τ)` instead of their size `|τ|`, and the charge-graded
pressure `𝒫_B(β)` is the infimum of the rates `z` at which `Z^B_{β,z}(s) = Σ_τ P(τ)^β·e^{−z·Γ_B(τ)}`
is finite (the `chargeGradedPressure`).

Every production a derivation from `s` applies belongs to a rule the start reaches, so with `c_B`
and `C_B` the least and the largest charge on those productions, `c_B·|τ| ≤ Γ_B(τ) ≤ C_B·|τ|`.
The charged powered sum is then squeezed between two stratum series at geometric ratios, whose
finiteness is read off `𝒫` (Cauchy–Hadamard). This file proves what that gives:

* **the sandwich.** `𝒫_B(β)` lies between `𝒫(β)/C_B` and `𝒫(β)/c_B` (between the smaller and the
  larger of the two, whose order flips with the sign of `𝒫(β)`);
* **the sign.** `𝒫_B(β)` has the sign of `𝒫(β)`;
* **a constant charge.** At `B ≡ b > 0`, `𝒫_B = 𝒫/b`;
* **the discovery exponent does not see the grading.** The discovery exponent (the abscissa of
  finiteness of the powered sum) is the infimum of the nonnegative orders at which `𝒫`, or
  equivalently `𝒫_B` for any positive charge `B`, is negative.

## Main results

* `Skeleton.chargeGradedPressure_between` — the sandwich for every pair of bounds
  `c·|τ| ≤ Γ_B(τ) ≤ C·|τ|`.
* `Skeleton.chargeGradedPressure_mem_between`,
  `Skeleton.chargeGradedPressure_pos_iff_and_neg_iff`,
  `Skeleton.chargeGradedPressure_const` — the sandwich at the least and largest reachable
  charge, the sign, and the constant charge.
* `Skeleton.discoveryExponent_eq_sInf_chargeGradedPressure_neg` — the discovery exponent
  read off the charge-graded pressure (off the node-graded one:
  `Skeleton.discoveryExponent_eq_sInf_pressure_neg`).

## Modeling decisions

* **Pricing coordinates only.** The rows are read, never edited; the rate `z` and the geometric
  ratio `e^{−y}` of the stratum series are variables of the statements, not reweightings of any
  row.
* **`EReal` throughout.** Both pressures are `EReal`-valued; division by a positive real is
  multiplication by its inverse read in `EReal`, so `⊥` stays `⊥` and `⊤` stays `⊤`.
* **The reachable productions.** `c_B` and `C_B` are the real infimum and supremum of `B` over the
  productions of the rules of `Condensation.downClosure G s` — a finite nonempty family, since the
  start has a production.

## Scope

The sandwich is not claimed tight: no statement here says `𝒫_B` equals `𝒫` divided by any mean
charge except at a constant charge (`Skeleton.chargeGradedPressure_const`), and no convexity or
differentiability of `𝒫_B` is proved. The discovery law itself (ceiling, limit, counting function)
reads no charge and is not restated; only the exponent is shown to be read off the graded pressure.

## Tags

charge-graded pressure, pressure, stratum series, Cauchy–Hadamard, discovery exponent
-/

@[expose] public section

open Set
open scoped BigOperators ENNReal

namespace PricedGrammars

/-! ### An infimum held between two affine thresholds -/

namespace GradedRateBounds

/-- A positive real multiple of an extended real is positive exactly when it is. -/
theorem coe_mul_pos_iff {a : ℝ} (ha : 0 < a) {x : EReal} : 0 < (a : EReal) * x ↔ 0 < x := by
  rw [EReal.mul_pos_iff]
  have ha' : (0 : EReal) < a := EReal.coe_pos.2 ha
  constructor
  · rintro (h | h)
    · exact h.2
    · exact absurd h.1 (not_lt.2 ha'.le)
  · exact fun h => Or.inl ⟨ha', h⟩

/-- A positive real multiple of an extended real is negative exactly when it is. -/
theorem coe_mul_neg_iff {a : ℝ} (ha : 0 < a) {x : EReal} : (a : EReal) * x < 0 ↔ x < 0 := by
  rw [EReal.mul_neg_iff]
  have ha' : (0 : EReal) < a := EReal.coe_pos.2 ha
  constructor
  · rintro (h | h)
    · exact h.2
    · exact absurd h.1 (not_lt.2 ha'.le)
  · exact fun h => Or.inl ⟨ha', h⟩

/-- **Between two positive multiples, the sign is kept.** If `y` lies between `C⁻¹·x` and `c⁻¹·x`
(`c, C > 0`), then `y` is positive exactly when `x` is, and negative exactly when `x` is. -/
theorem sign_of_mem_between {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {x y : EReal}
    (hlo : min (((C⁻¹ : ℝ) : EReal) * x) (((c⁻¹ : ℝ) : EReal) * x) ≤ y)
    (hhi : y ≤ max (((C⁻¹ : ℝ) : EReal) * x) (((c⁻¹ : ℝ) : EReal) * x)) :
    (0 < y ↔ 0 < x) ∧ (y < 0 ↔ x < 0) := by
  have hC' : 0 < C⁻¹ := inv_pos.2 hC
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  refine ⟨⟨fun hy => ?_, fun hx => ?_⟩, ⟨fun hy => ?_, fun hx => ?_⟩⟩
  · by_contra hx
    have h1 : ((C⁻¹ : ℝ) : EReal) * x ≤ 0 := not_lt.1 fun h => hx ((coe_mul_pos_iff hC').1 h)
    have h2 : ((c⁻¹ : ℝ) : EReal) * x ≤ 0 := not_lt.1 fun h => hx ((coe_mul_pos_iff hc').1 h)
    exact absurd (hhi.trans (max_le h1 h2)) (not_le.2 hy)
  · exact lt_of_lt_of_le (lt_min ((coe_mul_pos_iff hC').2 hx) ((coe_mul_pos_iff hc').2 hx)) hlo
  · by_contra hx
    have h1 : 0 ≤ ((C⁻¹ : ℝ) : EReal) * x := not_lt.1 fun h => hx ((coe_mul_neg_iff hC').1 h)
    have h2 : 0 ≤ ((c⁻¹ : ℝ) : EReal) * x := not_lt.1 fun h => hx ((coe_mul_neg_iff hc').1 h)
    exact absurd ((le_min h1 h2).trans hlo) (not_le.2 hy)
  · exact lt_of_le_of_lt hhi (max_lt ((coe_mul_neg_iff hC').2 hx) ((coe_mul_neg_iff hc').2 hx))

end GradedRateBounds

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The stratum series as a sum over derivations -/

/-- The geometric ratio `e^{−y}` raised to a size `n` is `e^{−y·n}`. -/
theorem ofReal_exp_neg_pow (y : ℝ) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-y)) ^ n = ENNReal.ofReal (Real.exp (-(y * n))) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  ring

/-- **The charged powered sum below a stratum series**: if `y·|τ| ≤ z·Γ_B(τ)` on every derivation
from `s`, then `Z^B_{β,z}(s) ≤ Σ_n S_n(β)·e^{−y·n}`. -/
theorem chargedPoweredSum_le_tsum_strataSum (Q B : G.ProdFun) (s : V) (β z y : ℝ)
    (h : ∀ τ : G.Derivation s,
      y * (DerivationLaw.nodeCount τ : ℝ) ≤ z * τ.pathStat B) :
    G.chargedPoweredSum Q B β z s
      ≤ ∑' n : ℕ, G.strataSum Q s n β * ENNReal.ofReal (Real.exp (-y)) ^ n := by
  rw [tsum_strataSum_mul_pow, chargedPoweredSum_eq]
  refine ENNReal.tsum_le_tsum fun τ => mul_le_mul_right ?_ _
  rw [ofReal_exp_neg_pow]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (h τ)))

/-- **A stratum series below the charged powered sum**: if `z·Γ_B(τ) ≤ y·|τ|` on every derivation
from `s`, then `Σ_n S_n(β)·e^{−y·n} ≤ Z^B_{β,z}(s)`. -/
theorem tsum_strataSum_le_chargedPoweredSum (Q B : G.ProdFun) (s : V) (β z y : ℝ)
    (h : ∀ τ : G.Derivation s,
      z * τ.pathStat B ≤ y * (DerivationLaw.nodeCount τ : ℝ)) :
    ∑' n : ℕ, G.strataSum Q s n β * ENNReal.ofReal (Real.exp (-y)) ^ n
      ≤ G.chargedPoweredSum Q B β z s := by
  rw [tsum_strataSum_mul_pow, chargedPoweredSum_eq]
  refine ENNReal.tsum_le_tsum fun τ => mul_le_mul_right ?_ _
  rw [ofReal_exp_neg_pow]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (h τ)))

/-- **The rate times the accumulated charge lies between the rate times the two size bounds.**
From `c·n ≤ Γ ≤ C·n` with `n ≥ 0`: `min(c·z, C·z)·n ≤ z·Γ ≤ max(c·z, C·z)·n`, at every real `z`. -/
theorem min_mul_le_mul_and_mul_le_max_mul {c C n Γ : ℝ} (hn : 0 ≤ n) (hlo : c * n ≤ Γ)
    (hhi : Γ ≤ C * n) (z : ℝ) :
    min (c * z) (C * z) * n ≤ z * Γ ∧ z * Γ ≤ max (c * z) (C * z) * n := by
  rcases le_total 0 z with hz | hz
  · refine ⟨?_, ?_⟩
    · calc min (c * z) (C * z) * n ≤ c * z * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn
        _ = z * (c * n) := by ring
        _ ≤ z * Γ := mul_le_mul_of_nonneg_left hlo hz
    · calc z * Γ ≤ z * (C * n) := mul_le_mul_of_nonneg_left hhi hz
        _ = C * z * n := by ring
        _ ≤ max (c * z) (C * z) * n := mul_le_mul_of_nonneg_right (le_max_right _ _) hn
  · refine ⟨?_, ?_⟩
    · calc min (c * z) (C * z) * n ≤ C * z * n :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hn
        _ = z * (C * n) := by ring
        _ ≤ z * Γ := mul_le_mul_of_nonpos_left hhi hz
    · calc z * Γ ≤ z * (c * n) := mul_le_mul_of_nonpos_left hlo hz
        _ = c * z * n := by ring
        _ ≤ max (c * z) (C * z) * n := mul_le_mul_of_nonneg_right (le_max_left _ _) hn

/-! ### The sandwich -/

variable [DecidableEq V]

/-- **The charge-graded pressure between two quotients of the pressure.** On a skeleton, at priced
rows, from a start `s`: if the accumulated charge of every derivation from `s` lies between `c·|τ|`
and `C·|τ|` (`c, C > 0`), then at every order `β`, `𝒫_B(β)` lies between `𝒫(β)/C` and `𝒫(β)/c`. -/
theorem chargeGradedPressure_between {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) {B : G.ProdFun} {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C)
    (hlo : ∀ τ : G.Derivation s, c * (DerivationLaw.nodeCount τ : ℝ) ≤ τ.pathStat B)
    (hhi : ∀ τ : G.Derivation s, τ.pathStat B ≤ C * (DerivationLaw.nodeCount τ : ℝ))
    (β : ℝ) :
    min (((C⁻¹ : ℝ) : EReal) * G.pressure Q s β) (((c⁻¹ : ℝ) : EReal) * G.pressure Q s β)
        ≤ G.chargeGradedPressure Q B s β ∧
      G.chargeGradedPressure Q B s β
        ≤ max (((C⁻¹ : ℝ) : EReal) * G.pressure Q s β)
            (((c⁻¹ : ℝ) : EReal) * G.pressure Q s β) := by
  have := CensusPressure.nonempty_sigma_production (G := G) s
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hbetween : ∀ (z : ℝ) (τ : G.Derivation s),
      min (c * z) (C * z) * (DerivationLaw.nodeCount τ : ℝ) ≤ z * τ.pathStat B ∧
        z * τ.pathStat B ≤ max (c * z) (C * z) * (DerivationLaw.nodeCount τ : ℝ) :=
    fun z τ => min_mul_le_mul_and_mul_le_max_mul (Nat.cast_nonneg _) (hlo τ) (hhi τ) z
  rw [chargeGradedPressure_eq]
  refine EReal.sInf_mem_between hc hC (fun z hz => ?_) (fun z hz => ?_)
  · refine ne_top_of_le_ne_top ?_ (chargedPoweredSum_le_tsum_strataSum Q B s β z _
      fun τ => (hbetween z τ).1)
    refine tsum_strataSum_mul_pow_ne_top hQ s β (Real.exp_pos _) ?_
    rw [Real.log_exp, EReal.coe_neg, EReal.neg_lt_neg_iff]
    exact hz
  · refine fun hfin => hfin (top_le_iff.1 ?_)
    rw [← tsum_strataSum_mul_pow_eq_top Q s β (Real.exp_pos (-max (c * z) (C * z))) ?_]
    · exact tsum_strataSum_le_chargedPoweredSum Q B s β z _ fun τ => (hbetween z τ).2
    · rw [Real.log_exp, EReal.coe_neg, EReal.neg_lt_neg_iff]
      exact hz

/-- **The charge-graded pressure between the node-graded bounds.** On a skeleton, at priced rows,
from a start `s`, at a positive charge `B`, with `c_B` and `C_B` the least and the largest charge on
the productions of the rules the start reaches: at every order `β`, `𝒫_B(β)` lies between `𝒫(β)/C_B`
and `𝒫(β)/c_B`. -/
theorem chargeGradedPressure_mem_between {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) {B : G.ProdFun} (hB : G.IsPositiveCharge B) :
    ∀ cB CB : ℝ,
      cB = (⨅ q : {q : (Σ R : V, G.Production R) // q.1 ∈ Condensation.downClosure G s},
        B q.1.1 q.1.2) →
      CB = (⨆ q : {q : (Σ R : V, G.Production R) // q.1 ∈ Condensation.downClosure G s},
        B q.1.1 q.1.2) →
      ∀ β : ℝ,
        min (((CB⁻¹ : ℝ) : EReal) * G.pressure Q s β) (((cB⁻¹ : ℝ) : EReal) * G.pressure Q s β) ≤
          G.chargeGradedPressure Q B s β ∧
        G.chargeGradedPressure Q B s β ≤
          max (((CB⁻¹ : ℝ) : EReal) * G.pressure Q s β)
            (((cB⁻¹ : ℝ) : EReal) * G.pressure Q s β) := by
  -- the reachable productions: a finite nonempty family
  have hne : Nonempty {q : (Σ R : V, G.Production R) // q.1 ∈ Condensation.downClosure G s} :=
    ⟨⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩,
      (Condensation.mem_downClosure G s s).2 (Or.inl rfl)⟩⟩
  set f : {q : (Σ R : V, G.Production R) // q.1 ∈ Condensation.downClosure G s} → ℝ :=
    fun q => B q.1.1 q.1.2 with hf
  have hclosed : ∀ T ∈ (Condensation.downClosure G s : Set V), ∀ (p : G.Production T) (S : V),
      G.mult T p S ≠ 0 → S ∈ (Condensation.downClosure G s : Set V) :=
    fun _ hT _ _ hp => PoweredDivergence.mem_downClosure_of_mult hT hp
  have huses : ∀ (τ : G.Derivation s), ∀ u ∈ τ.uses, u.1 ∈ Condensation.downClosure G s :=
    fun τ => Derivation.fst_mem_of_mem_uses hclosed τ
      ((Condensation.mem_downClosure G s s).2 (Or.inl rfl))
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := f)
  have hcpos : 0 < ⨅ q, f q := hi₀ ▸ hB i₀.1.1 i₀.1.2
  have hCpos : 0 < ⨆ q, f q :=
    lt_of_lt_of_le (hB i₀.1.1 i₀.1.2) (le_ciSup (Set.finite_range f).bddAbove i₀)
  have hlo : ∀ τ : G.Derivation s,
      (⨅ q, f q) * (DerivationLaw.nodeCount τ : ℝ) ≤ τ.pathStat B := fun τ =>
    Derivation.mul_nodeCount_le_pathStat τ fun u hu =>
      ciInf_le (Set.finite_range f).bddBelow ⟨u, huses τ u hu⟩
  have hhi : ∀ τ : G.Derivation s,
      τ.pathStat B ≤ (⨆ q, f q) * (DerivationLaw.nodeCount τ : ℝ) := fun τ =>
    Derivation.pathStat_le_mul_nodeCount τ fun u hu =>
      le_ciSup (Set.finite_range f).bddAbove ⟨u, huses τ u hu⟩
  intro cB CB hcB hCB β
  subst hcB hCB
  exact chargeGradedPressure_between hQ s hcpos hCpos hlo hhi β

/-- **The charge-graded pressure has the sign of the node-graded pressure.** On a skeleton, at
priced rows, from a start `s`, at a positive charge `B`: at every order `β`, `𝒫_B(β) > 0` exactly
when `𝒫(β) > 0`, and `𝒫_B(β) < 0` exactly when `𝒫(β) < 0`. -/
theorem chargeGradedPressure_pos_iff_and_neg_iff {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) {B : G.ProdFun} (hB : G.IsPositiveCharge B) :
    ∀ β : ℝ,
      (0 < G.chargeGradedPressure Q B s β ↔ 0 < G.pressure Q s β) ∧
      (G.chargeGradedPressure Q B s β < 0 ↔ G.pressure Q s β < 0) := by
  have hne : Nonempty {q : (Σ R : V, G.Production R) // q.1 ∈ Condensation.downClosure G s} :=
    ⟨⟨⟨s, (Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))).some⟩,
      (Condensation.mem_downClosure G s s).2 (Or.inl rfl)⟩⟩
  set f : {q : (Σ R : V, G.Production R) // q.1 ∈ Condensation.downClosure G s} → ℝ :=
    fun q => B q.1.1 q.1.2 with hf
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := f)
  have hcpos : 0 < ⨅ q, f q := hi₀ ▸ hB i₀.1.1 i₀.1.2
  have hCpos : 0 < ⨆ q, f q :=
    lt_of_lt_of_le (hB i₀.1.1 i₀.1.2) (le_ciSup (Set.finite_range f).bddAbove i₀)
  intro β
  have hsand := chargeGradedPressure_mem_between hQ s hB _ _ rfl rfl β
  exact GradedRateBounds.sign_of_mem_between hcpos hCpos hsand.1 hsand.2

/-- **The charge-graded pressure at a constant charge.** On a skeleton, at priced rows, from a start
`s`, at a constant charge `b > 0`, `𝒫_B = 𝒫/b`. -/
theorem chargeGradedPressure_const {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    ∀ b : ℝ, 0 < b → ∀ β : ℝ,
      G.chargeGradedPressure Q (fun _ _ => b) s β = ((b⁻¹ : ℝ) : EReal) * G.pressure Q s β := by
  intro b hb β
  have hconst : ∀ τ : G.Derivation s,
      τ.pathStat (fun _ _ => b) = b * (DerivationLaw.nodeCount τ : ℝ) := fun τ =>
    le_antisymm (Derivation.pathStat_le_mul_nodeCount τ fun _ _ => le_rfl)
      (Derivation.mul_nodeCount_le_pathStat τ fun _ _ => le_rfl)
  have h := chargeGradedPressure_between hQ s (B := fun _ _ => b) hb hb
    (fun τ => (hconst τ).ge) (fun τ => (hconst τ).le) β
  rw [min_self] at h
  rw [max_self] at h
  exact le_antisymm h.2 h.1

/-! ### The discovery exponent read off the pressure -/

/-- **The discovery exponent does not see the grading.** On a skeleton, at priced rows, from a start
`s`, at every positive charge `B`: the discovery exponent is the infimum of the nonnegative orders
at which the charge-graded pressure is negative. -/
theorem discoveryExponent_eq_sInf_chargeGradedPressure_neg {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    ∀ B : G.ProdFun, G.IsPositiveCharge B →
      G.discoveryExponent Q s = sInf {β : ℝ | 0 ≤ β ∧ G.chargeGradedPressure Q B s β < 0} := by
  intro B hB
  rw [discoveryExponent_eq_sInf_pressure_neg hQ s]
  congr 1
  ext β
  exact and_congr_right fun _ =>
    (chargeGradedPressure_pos_iff_and_neg_iff hQ s hB β).2.symm

end Skeleton

end PricedGrammars
