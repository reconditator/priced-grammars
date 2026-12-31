/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Classical.Analysis.ENNRealCoordinateSums
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.Finishing

/-!
# The root choice of the spine at a fixed point of a countable skeleton

The charge-pointed derivations from a rule `R` under a law `Q` carry mass
`Q(τ)·Σ_{u ∈ τ} γ(p_u)`; the part whose root applies `p` has mass `Q(p|R)·Γ̄^γ_Q(p)` where the law
finishes from `R`, so their normalised root choice is the exact read-off of `Q`. At a share profile
`sp`, a charge positive on every production and a solved charge `x`, with `P = P_x`,
`y = Γ̄^γ_P` and `𝔥` the harmonic part, the spine at `x` splits its root choice by its fate: from
`R` it applies `p` and then stops with probability `P(p|R)·Γ̄^γ_P(p)/x(R)`, and applies `p` and
then escapes with probability `P(p|R)·Σ_S c_p(S)𝔥(S)/x(R)`. Given that it stops its root choice is
the exact read-off of `P`; given that it escapes it is the size-biased row
`P(p|R)·Σ_S c_p(S)𝔥(S)/𝔥(R)`; and `sp` is their mixture with the stop and escape probabilities as
coefficients. The read-off equals `sp` exactly when `𝔥 = 0`, on a productive skeleton.

## Main results

* `CountableSkeleton.tsum_derivMass_node_mul_accumulatedCharge_le` — for every row function whose
  tree total is at most one, the charge-pointed mass of the finite derivations from `R`
  whose root applies `p` is at most `Q(p|R)·Γ̄^γ_Q(p)`.
* `CountableSkeleton.tsum_derivMass_node_mul_accumulatedCharge_eq` — for a law finishing from `R`,
  that mass is `Q(p|R)·Γ̄^γ_Q(p)`.
* `CountableSkeleton.tsum_derivMass_node_mul_accumulatedCharge_div_eq_chartInv` — for a law
  finishing from `R`, the normalised root choice of the charge-pointed derivations is the exact
  read-off `CountableSkeleton.chartInv`.
* `CountableSkeleton.IsSolvedCharge.readOffPricedLaw_eq_of_isExactAt` — at a closed share
  profile, a positive charge and a solved charge where `𝔥 = 0`, the read-off of the priced law is
  the profile.
* `CountableSkeleton.IsSolvedCharge.readOffPricedLaw_eq_iff_isExactAt` — on a productive skeleton,
  at a share profile, a positive charge and a solved charge: the read-off of the priced law is the
  profile iff `𝔥 = 0`.
* `CountableSkeleton.spine_applies_then_stops`, `CountableSkeleton.spine_applies_then_escapes`,
  `CountableSkeleton.spine_applies_then_stops_add_escapes` — at a solved charge (the first two at
  any shares and charge; the third at a closed share profile and a positive charge): the
  probabilities of applying `p` and then stopping or escaping, computed from the spine kernel's
  stopping mass and escape probability at the referenced rules, are `P(p|R)·Γ̄^γ_P(p)/x(R)` and
  `P(p|R)·Σ_S c_p(S)𝔥(S)/x(R)`, and they add up to `sp_p`.
* `CountableSkeleton.tsum_pricingOutput_mul_prodChargeAtExpected_div` (no hypothesis),
  `CountableSkeleton.tsum_pricingOutput_mul_sum_harmonicPart_div` (closed share profile and solved
  charge) — the two families sum over `p` to the probability `y(R)/x(R)` that the spine stops and to
  `esc(R)`.
* `CountableSkeleton.spine_stops_root_choice`, `CountableSkeleton.spine_escapes_root_choice` — at a
  solved charge, the root choice given the stop is the read-off of the priced law (at a closed share
  profile and a positive charge); given the escape (at a rule with `𝔥(R) > 0`) it is the size-biased
  row.

The split `sp_p = (1 − esc(R))·rtr_p + esc(R)·P(p|R)·Σ_S c_p(S)𝔥(S)/𝔥(R)` of the shares into
these two choices is `CountableSkeleton.IsSolvedCharge.eq_stop_add_escape_of_any_charge`.

## Modeling decisions

* **The charge-pointed derivations whose root applies `p`** are the finite derivations
  `Derivation.node p ch`, summed over the children `ch`; their mass is
  `Q(τ)·Σ_{u ∈ τ} γ(p_u)` with `Q(τ)` from `CountableSkeleton.derivMass`.
* **The spine's fate after the first step** is computed, with no path space, from the first step
  (`sp_p·γ(p)/γ_x(p)` to stop at once, `sp_p·c_p(S)·x(S)/γ_x(p)` to move to `S`) and, at the rule
  `S` it moves to, the stopping mass `Σ_T Σ_k 𝔎_x^k(S, T)·d_x(T)/x(T)` or the escape probability
  `esc(S)`.
* **The size-biased row** `P(p|R)·Σ_S c_p(S)𝔥(S)/𝔥(R)` is written out, not named, and read at
  rules with `𝔥(R) ≠ 0`.

## Scope

* The equality of the charge-pointed root mass needs the law to finish from `R`; elsewhere only the
  inequality holds.
* The direction "read-off = profile gives `𝔥 = 0`" is proved on productive skeletons only; it fails
  without productivity (the nonproductive chain `R_n → ⟨R_{n+1}⟩` with charges `2^{-n}` has a solved
  charge `2^{1-n} + c`, `c > 0`, whose read-off is the profile while `𝔥 ≡ c`:
  `CountableSkeleton.NonProductiveFixedPointWitness.readOffPricedLaw_fixedPoint`,
  `CountableSkeleton.NonProductiveFixedPointWitness.harmonicPart_fixedPoint`).
* The mixture is stated at rules with `𝔥(R) ≠ 0`; the size-biased row's own properties (a
  probability vector, its support) are not stated here.

## Tags

countable skeleton, spine, root choice, charge-pointed derivation, exact read-off, exact profile,
stop–escape decomposition, size-biased row
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The charge-pointed root mass -/

/-- **The charge-pointed mass of the derivations whose root applies `p`** is at most
`Q(p|R)·Γ̄^γ_Q(p)`, for every row function whose tree total is at most one (every law),
every charge and every production. -/
theorem tsum_derivMass_node_mul_accumulatedCharge_le (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : ∀ R, G.Production R → ℝ≥0∞} (hq : G.extinctionVector Q ≤ 1) {R : V}
    (p : G.Production R) :
    ∑' ch : (∀ S, Fin (G.mult R p S) → G.Derivation S),
        G.derivMass Q (.node p ch) * (Derivation.node p ch).accumulatedCharge γ ≤
      Q R p * G.prodChargeAtExpected γ Q R p := by
  have hw1 : ∀ S, ∑' τ : G.Derivation S, G.derivMass Q τ ≤ 1 := fun S => by
    rw [tsum_derivMass]
    exact hq S
  rw [← (G.childrenEquiv p).symm.tsum_eq (fun ch =>
    G.derivMass Q (.node p ch) * (Derivation.node p ch).accumulatedCharge γ)]
  simp only [derivMass_node_eq_prod_ref, Derivation.accumulatedCharge_node_eq_sum_ref,
    Equiv.apply_symm_apply, mul_assoc]
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  simp only [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prod_ref p fun S τ => G.derivMass Q τ,
    prodChargeAtExpected_apply, prodCharge, ← sum_ref p]
  refine add_le_add ?_ ?_
  · rw [Finsupp.prod]
    exact mul_le_of_le_one_left' (Finset.prod_le_one' fun S _ => pow_le_one₀ zero_le (hw1 S))
  · exact (ENNReal.tsum_pi_prod_mul_sum_le
      (β := fun x : Σ S : (G.mult R p).support, Fin (G.mult R p S) => G.Derivation x.1.1)
      (fun x τ => G.derivMass Q τ) (fun _ τ => τ.accumulatedCharge γ)
      fun x => hw1 x.1.1).trans (Finset.sum_le_sum fun x _ =>
        tsum_derivMass_mul_accumulatedCharge_le γ hq x.1.1)

/-- **Where the law finishes, the charge-pointed mass of the derivations whose root applies `p`**
is `Q(p|R)·Γ̄^γ_Q(p)`: for a law, a rule `R` with `q(R) = 1`, every charge and every production
of `R`. -/
theorem tsum_derivMass_node_mul_accumulatedCharge_eq (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) {R : V} (hR : G.extinctionVector Q.rows R = 1) (p : G.Production R) :
    ∑' ch : (∀ S, Fin (G.mult R p S) → G.Derivation S),
        G.derivMass Q.rows (.node p ch) * (Derivation.node p ch).accumulatedCharge γ =
      Q.rows R p * G.prodChargeAtExpected γ Q.rows R p := by
  by_cases hp : Q.rows R p = 0
  · rw [hp, zero_mul]
    refine ENNReal.tsum_eq_zero.mpr fun ch => ?_
    rw [derivMass_node, hp, zero_mul, zero_mul]
  have hfin : ∀ S ∈ (G.mult R p).support, G.extinctionVector Q.rows S = 1 := fun S hS =>
    extinctionVector_eq_one_of_mem_support Q hR hp hS
  have hone : ∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S),
      ∑' τ : G.Derivation x.1.1, G.derivMass Q.rows τ = 1 := fun x => by
    rw [tsum_derivMass]
    exact hfin x.1.1 x.1.2
  rw [← (G.childrenEquiv p).symm.tsum_eq (fun ch =>
    G.derivMass Q.rows (.node p ch) * (Derivation.node p ch).accumulatedCharge γ)]
  simp only [derivMass_node_eq_prod_ref, Derivation.accumulatedCharge_node_eq_sum_ref,
    Equiv.apply_symm_apply, mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  simp only [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prod_ref p fun U τ => G.derivMass Q.rows τ,
    ENNReal.tsum_pi_prod_mul_sum (fun x τ => G.derivMass Q.rows τ)
      (fun _ τ => τ.accumulatedCharge γ) hone, prodChargeAtExpected_apply, prodCharge,
    ← sum_ref p]
  congr 1
  · rw [Finsupp.prod, Finset.prod_eq_one fun U hU => ?_, one_mul]
    rw [tsum_derivMass, hfin U hU, one_pow]
  · exact Finset.sum_congr rfl fun x _ =>
      tsum_derivMass_mul_accumulatedCharge_eq γ Q (hfin x.1.1 x.1.2)

/-- **The normalised root choice of the charge-pointed derivations is the exact read-off**: for a
law finishing from `R` (`q(R) = 1`), every charge and every production `p` of `R`, the
charge-pointed mass of the derivations whose root applies `p`, divided by the total
charge-pointed mass, is `Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)`. -/
theorem tsum_derivMass_node_mul_accumulatedCharge_div_eq_chartInv
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) {R : V}
    (hR : G.extinctionVector Q.rows R = 1) (p : G.Production R) :
    (∑' ch : (∀ S, Fin (G.mult R p S) → G.Derivation S),
        G.derivMass Q.rows (.node p ch) * (Derivation.node p ch).accumulatedCharge γ) /
      (∑' τ : G.Derivation R, G.derivMass Q.rows τ * τ.accumulatedCharge γ) =
      G.chartInv γ Q R p := by
  rw [tsum_derivMass_node_mul_accumulatedCharge_eq γ Q hR p,
    tsum_derivMass_mul_accumulatedCharge_eq γ Q hR, chartInv_apply]
  rfl

/-! ### The read-off and exactness -/

/-- The expected charge of the pricing output at a solved charge is finite and positive, at a closed
share profile and a charge positive on every production. -/
theorem IsSolvedCharge.expectedCharge_pos_ne_top {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) (R : V) :
    0 < G.expectedCharge γ (G.pricingOutput γ m x) R ∧
      G.expectedCharge γ (G.pricingOutput γ m x) R ≠ ⊤ := by
  refine ⟨expectedCharge_pos hγ hx.pricedLaw R, ne_top_of_le_ne_top (hx.ne_top R) ?_⟩
  have h := congrFun (hx.expectedCharge_add_harmonicPart hm) R
  rw [Pi.add_apply] at h
  exact h ▸ le_self_add

/-- **On an exact profile the read-off of the priced law is the profile**: at a closed share
profile, a charge positive on every production and a solved charge `x` with `𝔥 = 0`,
`rtr = sp`. -/
theorem IsSolvedCharge.readOffPricedLaw_eq_of_isExactAt {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hex : G.IsExactAt γ m x) : hx.readOffPricedLaw = m := by
  have hy : G.expectedCharge γ (G.pricingOutput γ m x) = x := by
    have h := hx.expectedCharge_add_harmonicPart hm
    rwa [hex, add_zero] at h
  funext R p
  rw [readOffPricedLaw_apply, prodChargeAtExpected_apply, hy, pricingOutput_apply]
  have hg : G.prodCharge γ x p * (G.prodCharge γ x p)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (prodCharge_pos x (hγ R p)).ne' (prodCharge_ne_top γ hx.ne_top p)
  have hxR : x R * (x R)⁻¹ = 1 := ENNReal.mul_inv_cancel (hx.pos R).ne' (hx.ne_top R)
  simp only [div_eq_mul_inv]
  calc m R p * x R * (G.prodCharge γ x p)⁻¹ * G.prodCharge γ x p * (x R)⁻¹
      = m R p * (G.prodCharge γ x p * (G.prodCharge γ x p)⁻¹) * (x R * (x R)⁻¹) := by ring
    _ = m R p := by rw [hg, hxR, mul_one, mul_one]

/-- **The read-off of the priced law is the profile exactly on exact profiles**: on a productive
skeleton, at a share profile, a charge positive on every production and a solved charge `x`,
`rtr = sp` iff `𝔥 = 0`. -/
theorem IsSolvedCharge.readOffPricedLaw_eq_iff_isExactAt (hG : G.Productive)
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareProfile m) (hx : G.IsSolvedCharge γ m x) :
    hx.readOffPricedLaw = m ↔ G.IsExactAt γ m x := by
  refine ⟨fun h => ?_, hx.readOffPricedLaw_eq_of_isExactAt hγ hm.2⟩
  set y := G.expectedCharge γ (G.pricingOutput γ m x) with hydef
  set 𝔥 := G.harmonicPart γ m x with h𝔥def
  have hsplit : ∀ S, y S + 𝔥 S = x S := fun S => by
    have h := congrFun (hx.expectedCharge_add_harmonicPart hm.2) S
    rwa [Pi.add_apply] at h
  have hyR := hx.expectedCharge_pos_ne_top hγ hm.2
  have key : ∀ R, G.IsProductive R → 𝔥 R = 0 := by
    intro R hR
    induction hR with
    | @step R p _ ih =>
      have hgeq : G.prodCharge γ y p = G.prodCharge γ x p := by
        unfold prodCharge
        refine congrArg _ (Finset.sum_congr rfl fun S hS => ?_)
        rw [← hsplit S, ih S (Finsupp.mem_support_iff.mp hS), add_zero]
      have hpR := congrFun (congrFun h R) p
      rw [readOffPricedLaw_apply, prodChargeAtExpected_apply, ← hydef, hgeq,
        pricingOutput_apply] at hpR
      have hg : G.prodCharge γ x p * (G.prodCharge γ x p)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (prodCharge_pos x (hγ R p)).ne' (prodCharge_ne_top γ hx.ne_top p)
      have hyy : y R * (y R)⁻¹ = 1 := ENNReal.mul_inv_cancel (hyR R).1.ne' (hyR R).2
      have hxy : m R p * x R = m R p * y R := by
        calc m R p * x R
            = m R p * x R * (G.prodCharge γ x p)⁻¹ * G.prodCharge γ x p * (y R)⁻¹ * y R := by
              simp only [mul_assoc, mul_comm (y R)⁻¹ (y R), hyy, mul_one,
                mul_comm (G.prodCharge γ x p)⁻¹ (G.prodCharge γ x p), hg]
          _ = m R p * y R := by
              simp only [div_eq_mul_inv] at hpR
              rw [hpR]
      have hxyR : x R = y R :=
        (ENNReal.mul_right_inj (hm.1 R p).1.ne' (hm.1 R p).2).mp hxy
      have h' := hsplit R
      rw [hxyR] at h'
      exact (ENNReal.add_right_inj (hyR R).2).mp (h'.trans (add_zero (y R)).symm)
  funext R
  exact key R (hG R)

/-! ### The root choice split by the spine's fate -/

/-- **The spine applies `p` and then stops** with probability `P(p|R)·Γ̄^γ_P(p)/x(R)`: at a solved
charge `x` (any shares, any charge), the probability of
choosing `p` and stopping at once, plus that of choosing `p`, moving to a reference `S` and
stopping later from `S` (the stopping mass of the spine from `S`), is
`P(p|R)·Γ̄^γ_P(p)/x(R)`. -/
theorem spine_applies_then_stops {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) {R : V}
    (p : G.Production R) :
    m R p * ((γ R p : ℝ≥0∞) / G.prodCharge γ x p) +
        ∑ S ∈ (G.mult R p).support, m R p * ((G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p) *
          ∑' T, (G.spineKernel γ m x).green S T * G.spineKilling γ m x T =
      G.pricingOutput γ m x R p * G.prodChargeAtExpected γ (G.pricingOutput γ m x) R p /
        x R := by
  have hpos : ∀ S, x S ≠ 0 := fun S => (hx.pos S).ne'
  simp only [hx.tsum_green_spineKernel_mul_spineKilling]
  set y := G.expectedCharge γ (G.pricingOutput γ m x)
  have hS : ∀ S, m R p * ((G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p) * (y S / x S) =
      m R p * (G.prodCharge γ x p)⁻¹ * ((G.mult R p S : ℝ≥0∞) * y S) := fun S => by
    have h : x S * (x S)⁻¹ = 1 := ENNReal.mul_inv_cancel (hpos S) (hx.ne_top S)
    simp only [div_eq_mul_inv]
    calc m R p * ((G.mult R p S : ℝ≥0∞) * x S * (G.prodCharge γ x p)⁻¹) * (y S * (x S)⁻¹)
        = m R p * (G.prodCharge γ x p)⁻¹ * ((G.mult R p S : ℝ≥0∞) * y S) *
            (x S * (x S)⁻¹) := by ring
      _ = _ := by rw [h, mul_one]
  have hxR : x R * (x R)⁻¹ = 1 := ENNReal.mul_inv_cancel (hpos R) (hx.ne_top R)
  rw [Finset.sum_congr rfl fun S _ => hS S, ← Finset.mul_sum]
  have hgy : G.prodChargeAtExpected γ (G.pricingOutput γ m x) R p =
      (γ R p : ℝ≥0∞) + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y S := rfl
  rw [hgy, pricingOutput_apply]
  simp only [div_eq_mul_inv]
  calc m R p * ((γ R p : ℝ≥0∞) * (G.prodCharge γ x p)⁻¹) +
        m R p * (G.prodCharge γ x p)⁻¹ *
          ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y S
      = m R p * (G.prodCharge γ x p)⁻¹ *
          ((γ R p : ℝ≥0∞) + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y S) *
          (x R * (x R)⁻¹) := by rw [hxR]; ring
    _ = _ := by ring

/-- **The spine applies `p` and then escapes** with probability `P(p|R)·Σ_S c_p(S)𝔥(S)/x(R)`:
at a solved charge `x` (any shares, any charge), the probability of choosing `p`, moving to a
reference `S` and escaping from `S` is `P(p|R)·Σ_S c_p(S)𝔥(S)/x(R)`. -/
theorem spine_applies_then_escapes {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) {R : V}
    (p : G.Production R) :
    ∑ S ∈ (G.mult R p).support, m R p * ((G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p) *
          G.escapeProbability γ m x S =
      G.pricingOutput γ m x R p *
          (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ m x S) /
        x R := by
  have hpos : ∀ S, x S ≠ 0 := fun S => (hx.pos S).ne'
  set 𝔥 := G.harmonicPart γ m x
  have hS : ∀ S, m R p * ((G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p) *
      G.escapeProbability γ m x S =
      m R p * (G.prodCharge γ x p)⁻¹ * ((G.mult R p S : ℝ≥0∞) * 𝔥 S) := fun S => by
    have h : x S * (x S)⁻¹ = 1 := ENNReal.mul_inv_cancel (hpos S) (hx.ne_top S)
    rw [escapeProbability_apply]
    simp only [div_eq_mul_inv]
    calc m R p * ((G.mult R p S : ℝ≥0∞) * x S * (G.prodCharge γ x p)⁻¹) * (𝔥 S * (x S)⁻¹)
        = m R p * (G.prodCharge γ x p)⁻¹ * ((G.mult R p S : ℝ≥0∞) * 𝔥 S) *
            (x S * (x S)⁻¹) := by ring
      _ = _ := by rw [h, mul_one]
  have hxR : x R * (x R)⁻¹ = 1 := ENNReal.mul_inv_cancel (hpos R) (hx.ne_top R)
  rw [Finset.sum_congr rfl fun S _ => hS S, ← Finset.mul_sum]
  simp only [pricingOutput_apply, div_eq_mul_inv]
  calc m R p * (G.prodCharge γ x p)⁻¹ * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S
      = m R p * (G.prodCharge γ x p)⁻¹ *
          (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * 𝔥 S) * (x R * (x R)⁻¹) := by
        rw [hxR, mul_one]
    _ = _ := by ring

/-- **Stopping and escaping after `p` exhaust the share of `p`**: at a closed share profile, a
charge positive on every production and a solved charge `x`,
`P(p|R)·Γ̄^γ_P(p)/x(R) + P(p|R)·Σ_S c_p(S)𝔥(S)/x(R) = sp_p`, the two being the probabilities
that the spine applies `p` and then stops (`spine_applies_then_stops`) or escapes
(`spine_applies_then_escapes`). -/
theorem spine_applies_then_stops_add_escapes {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) {R : V}
    (p : G.Production R) :
    G.pricingOutput γ m x R p * G.prodChargeAtExpected γ (G.pricingOutput γ m x) R p / x R +
        G.pricingOutput γ m x R p *
          (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ m x S) / x R =
      m R p := by
  have hsplit := hx.expectedCharge_add_harmonicPart hm
  have hsum : G.prodChargeAtExpected γ (G.pricingOutput γ m x) R p +
      ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ m x S =
      G.prodCharge γ x p := by
    rw [prodChargeAtExpected_apply, prodCharge, prodCharge, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
    rw [← mul_add, ← Pi.add_apply (G.expectedCharge γ _), hsplit]
  rw [ENNReal.div_add_div_same, ← mul_add, hsum, pricingOutput_apply]
  have hg : G.prodCharge γ x p * (G.prodCharge γ x p)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (prodCharge_pos x (hγ R p)).ne' (prodCharge_ne_top γ hx.ne_top p)
  have hxR : x R * (x R)⁻¹ = 1 := ENNReal.mul_inv_cancel (hx.pos R).ne' (hx.ne_top R)
  simp only [div_eq_mul_inv]
  calc m R p * x R * (G.prodCharge γ x p)⁻¹ * G.prodCharge γ x p * (x R)⁻¹
      = m R p * (G.prodCharge γ x p * (G.prodCharge γ x p)⁻¹) * (x R * (x R)⁻¹) := by ring
    _ = m R p := by rw [hg, hxR, mul_one, mul_one]

/-- **The probabilities of stopping after each production sum to the probability of stopping**:
`Σ_p P(p|R)·Γ̄^γ_P(p)/x(R) = y(R)/x(R)`, `y = Γ̄^γ_P`, `P` the pricing output at `x`; at all
shares, every charge and every vector (at a solved charge the left side sums the probabilities of
`spine_applies_then_stops`). -/
theorem tsum_pricingOutput_mul_prodChargeAtExpected_div {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (R : V) :
    ∑' p, G.pricingOutput γ m x R p * G.prodChargeAtExpected γ (G.pricingOutput γ m x) R p /
        x R =
      G.expectedCharge γ (G.pricingOutput γ m x) R / x R := by
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  congr 1
  rw [expectedCharge_eq_tsum_rows_mul_prodCharge γ (G.pricingOutput γ m x) R]
  rfl

/-- **The escape probabilities after each production sum to the escape probability**: at a
closed share profile and a solved charge `x` (any charge),
`Σ_p P(p|R)·Σ_S c_p(S)𝔥(S)/x(R) = esc(R)` (the harmonic part is harmonic; the harmonic equation
in production form, for any row and any harmonic vector, is
`CountableSkeleton.tsum_mul_sum_mult_eq_of_isHarmonic`). -/
theorem tsum_pricingOutput_mul_sum_harmonicPart_div {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hm : G.IsClosedShareProfile m)
    (hx : G.IsSolvedCharge γ m x) (R : V) :
    ∑' p, G.pricingOutput γ m x R p *
          (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ m x S) / x R =
      G.escapeProbability γ m x R := by
  have hharm : G.meanMatrix (G.pricingOutput γ m x) • G.harmonicPart γ m x =
      G.harmonicPart γ m x := hx.isHarmonic_harmonicPart hm
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, escapeProbability_apply, div_eq_mul_inv, ← meanMatrix_smul_apply,
    hharm]

/-- **Given that it stops, the spine's root choice is the read-off of the priced law**: at a
closed share profile, a charge positive on every production and a solved charge `x`, the
probability that the spine applies `p` and then stops, divided by its stopping mass from `R`, is
`rtr_p = P(p|R)·Γ̄^γ_P(p)/Γ̄^γ_P(R)`. -/
theorem spine_stops_root_choice {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) {R : V}
    (p : G.Production R) :
    (m R p * ((γ R p : ℝ≥0∞) / G.prodCharge γ x p) +
        ∑ S ∈ (G.mult R p).support, m R p * ((G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p) *
          ∑' T, (G.spineKernel γ m x).green S T * G.spineKilling γ m x T) /
      (∑' T, (G.spineKernel γ m x).green R T * G.spineKilling γ m x T) =
      hx.readOffPricedLaw R p := by
  rw [spine_applies_then_stops hx p,
    hx.tsum_green_spineKernel_mul_spineKilling,
    IsSolvedCharge.readOffPricedLaw_apply]
  have hy := hx.expectedCharge_pos_ne_top hγ hm R
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hy.1.ne') (Or.inl hy.2), inv_inv]
  have hxR : (x R)⁻¹ * x R = 1 := ENNReal.inv_mul_cancel (hx.pos R).ne' (hx.ne_top R)
  calc G.pricingOutput γ m x R p * G.prodChargeAtExpected γ (G.pricingOutput γ m x) R p *
        (x R)⁻¹ * ((G.expectedCharge γ (G.pricingOutput γ m x) R)⁻¹ * x R)
      = G.pricingOutput γ m x R p * G.prodChargeAtExpected γ (G.pricingOutput γ m x) R p *
          (G.expectedCharge γ (G.pricingOutput γ m x) R)⁻¹ * ((x R)⁻¹ * x R) := by ring
    _ = _ := by rw [hxR, mul_one]

/-- **Given that it escapes, the spine's root choice is the size-biased row**: at a solved charge
`x` (any shares, any charge) and a rule with `𝔥(R) ≠ 0`,
the probability that the spine applies `p` and then escapes, divided by `esc(R)`, is
`P(p|R)·Σ_S c_p(S)𝔥(S)/𝔥(R)`. -/
theorem spine_escapes_root_choice {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) {R : V}
    (hR : G.harmonicPart γ m x R ≠ 0) (p : G.Production R) :
    (∑ S ∈ (G.mult R p).support, m R p * ((G.mult R p S : ℝ≥0∞) * x S / G.prodCharge γ x p) *
          G.escapeProbability γ m x S) / G.escapeProbability γ m x R =
      G.pricingOutput γ m x R p *
          (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ m x S) /
        G.harmonicPart γ m x R := by
  have h𝔥 : G.harmonicPart γ m x R ≠ ⊤ :=
    ne_top_of_le_ne_top (hx.ne_top R) (NonnegKernel.harmonicPart_le _ x R)
  rw [spine_applies_then_escapes hx p, escapeProbability_apply]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl hR) (Or.inl h𝔥), inv_inv]
  have hxR : (x R)⁻¹ * x R = 1 := ENNReal.inv_mul_cancel (hx.pos R).ne' (hx.ne_top R)
  calc G.pricingOutput γ m x R p *
        (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ m x S) *
        (x R)⁻¹ * ((G.harmonicPart γ m x R)⁻¹ * x R)
      = G.pricingOutput γ m x R p *
          (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.harmonicPart γ m x S) *
          (G.harmonicPart γ m x R)⁻¹ * ((x R)⁻¹ * x R) := by ring
    _ = _ := by rw [hxR, mul_one]

end CountableSkeleton

end PricedGrammars

end
