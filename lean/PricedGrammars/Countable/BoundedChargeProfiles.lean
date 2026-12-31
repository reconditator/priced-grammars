/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.ReadOff
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.PricingMap

/-!
# The bounded-charge profiles: exactness, the contraction rate and the uniform bound

A share profile `sp` is of bounded charge when its least fixed point `Γ̄_sp` is bounded over the
rules (`CountableSkeleton.boundedChargeProfiles`). Under a charge floor `γ_min > 0` such a profile
has a solved charge, and the mean matrix `M_sp` of its pricing output contracts `Γ̄_sp`:
`M_sp Γ̄_sp ≤ (1 − γ_min/sup Γ̄_sp)·Γ̄_sp`. This gives the finite theory's subcriticality
certificate with `sup` for `max` and the `ℓ∞` spectral radius for the spectral radius: the
harmonic part vanishes, the row sums of `M_sp^n` decay geometrically, the `ℓ∞` spectral radius is
at most `1 − γ_min/sup Γ̄_sp < 1`, and the spine is killed at rate at least `γ_min/sup Γ̄_sp`. The
module also gives the uniform bound on `Γ̄` under a relative lowering of the shares, through the
tangent margin, and checkable conditions for bounded charge.

## Main definitions

* `CountableSkeleton.tangentMargin` — the tangent margin `θ_x = inf_R Σ_p P_x(p|R)·γ(p)/γ_x(p)`.

## Main results

* `CountableSkeleton.isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles` — under a
  charge floor the least fixed point of a bounded-charge profile is a solved charge.
* `CountableSkeleton.meanMatrix_smul_le_of_isSolvedCharge` — at share scale at most one and a
  solved charge `x` bounded over the rules, `M_x x ≤ (1 − γ_min/sup x)·x`; any charge.
* `CountableSkeleton.harmonicPart_eq_zero_of_mem_boundedChargeProfiles` — under a charge floor a
  bounded-charge profile has zero harmonic part.
* `CountableSkeleton.tsum_meanMatrix_pow_le_of_mem_boundedChargeProfiles` — under a charge floor,
  `Σ_S M_sp^n(R,S) ≤ (1 − γ_min/sup Γ̄_sp)^n·sup Γ̄_sp/γ_min`.
* `CountableSkeleton.linftySpectralRadius_meanMatrix_le_of_mem_boundedChargeProfiles`,
  `CountableSkeleton.linftySpectralRadius_meanMatrix_lt_one_of_mem_boundedChargeProfiles` —
  under a charge floor, `ρ_∞(M_sp) ≤ 1 − γ_min/sup Γ̄_sp < 1`.
* `CountableSkeleton.leastCharge_div_le_leastSpineKilling_of_mem_boundedChargeProfiles` — under
  a charge floor the spine of a bounded-charge profile is killed at rate at least
  `γ_min/sup Γ̄_sp`.
* `CountableSkeleton.chargedLfp_le_div_of_isTerminal` — at a share profile,
  `Γ̄_sp(R) ≤ γ(e)/sp_e` for every terminal production `e` of `R`; no other hypothesis.
* `CountableSkeleton.chargedLfp_le_inv_of_le_tsum_isTerminal` — at any shares,
  `Σ_{p terminal} m_p/γ(p) ≥ tfl` at every rule gives `Γ̄_m ≤ 1/tfl`.
* `CountableSkeleton.mem_boundedChargeProfiles_of_witness` — at a share profile, witness
  productions of bounded size, bounded charge, shares at least `sf > 0` and witness derivations
  of height at most `n_w` give bounded charge.
* `CountableSkeleton.chargedPhiAtShares_le_mul_tsum_pricingOutput` — Thomson's bound at the pricing
  output: `Φ_m(y)(R) ≤ x(R)·Σ_p P_x(p|R)·γ_y(p)/γ_x(p)` at unnormalised shares, for `x` finite at
  every rule, positive and fixed at `R`, and every `y`.
* `CountableSkeleton.leastCharge_div_le_tangentMargin` — under a charge floor a bounded-charge
  profile has tangent margin at least `γ_min/sup Γ̄_sp`;
  `CountableSkeleton.leastCharge_div_add_le_tangentMargin` — with at most `bd` references per
  production, at least `γ_min/(γ_max + bd·sup Γ̄_sp)`.
* `CountableSkeleton.chargedLfp_le_smul_of_le_mul` — the uniform bound: under a charge
  floor, for a bounded-charge profile `sp` with tangent margin `θ` and a share profile `sp′` with
  `sp′ ≥ e^{−tol}·sp` and `e^tol < 1 + θ`, `Γ̄_{sp′} ≤ (θ/(1 + θ − e^tol))·Γ̄_sp`.
* `CountableSkeleton.exists_pos_forall_mem_boundedChargeProfiles_of_le_mul` — openness: under a
  charge floor, for a bounded-charge profile `sp` there is `tol > 0` such that every share profile
  `sp′` with `e^{−tol}·sp_p ≤ sp′_p` at every production is a bounded-charge profile.
* `CountableSkeleton.one_sub_heightMass_pricingOutput_le_of_mem_boundedChargeProfiles` — under a
  charge floor, a bounded-charge profile has
  `1 − Q(height ≤ n | R) ≤ (1 − γ_min/sup Γ̄)^n·sup Γ̄/γ_min` at its pricing output.

## Modeling decisions

* **The charge floor is the standing hypothesis.** It gives the positive rule floor (RF) at every
  share profile, hence positivity of the least fixed point; boundedness gives its finiteness. No
  productivity is assumed, and the upper charge bound `γ_max` is used only by
  `leastCharge_div_add_le_tangentMargin`.
* **Extremes in `[0, ∞]`.** `γ_min` is `CountableSkeleton.leastCharge`, `γ_max` is
  `CountableSkeleton.maxCharge`, and `sup Γ̄_sp` is the supremum `⨆ R, Γ̄_sp(R)` in `[0, ∞]`; the
  rate `1 − γ_min/sup Γ̄_sp` is a truncated difference in `[0, ∞]`.
* **The witness condition as a rank.** "The derivation along witness productions has height at
  most `n_w`" is stated as a rank `ht : V → ℕ` below `n_w` that decreases along every reference
  of a witness production; the two are equivalent (take the height minus one).
* **The tolerance.** The relative lowering `sp′ ≥ e^{−tol}·sp` and the threshold `e^tol` are read
  through `ENNReal.ofReal ∘ Real.exp`; at two share profiles `e^tol ≥ 1` follows.
* **The tangent margin** is defined by the pricing output; at a solved charge `x` it is
  `inf_R k(R)/x(R)` for the tangent constant `k` (`CountableSkeleton.tangentConst`), an
  identification not proved here.
* **Openness through one half of the log-ratio.** Membership needs only the lower half
  `sp′ ≥ e^{−tol}·sp` of `sup_p |ln(sp′_p/sp_p)| ≤ tol`, so that half alone is assumed; the ball
  of radius `tol` of the uniform metric lies inside the set it describes. The tolerance is
  `ln(1 + θ′/2)` with `θ′` the tangent margin capped at one; no upper charge bound and no bound on
  the number of references per production is used.

## Scope

* Exactness, the rates, the spine and the tangent-margin bounds assume a charge floor; the
  terminal bounds, the witness condition, Thomson's bound and the contraction lemma carry their
  own hypotheses and need no charge floor.
* The uniform bound is one-sided: it bounds `Γ̄_{sp′}` above. The sharper supersolution scale
  `e^tol·θ/(1 − e^tol·(1 − θ))` is not stated. Openness in the uniform metric is stated through
  the lower half of the log-ratio only; the metric is not built as an object, the tolerance is
  not claimed optimal, and interior in the product topology is not stated.
* That, under a charge floor and a bounded charge, the bounded-charge profiles are nonempty exactly
  when the least derivation size is bounded over the rules is in
  `PricedGrammars/Countable/LeastDerivationSize.lean`.
* The convexity of the bounded-charge profiles is in
  `PricedGrammars/Countable/BoundedChargeProfilesConvex.lean`; the convexity and per-rule assembly
  of the certified share sets are in `PricedGrammars/Countable/CertifiedShareSets.lean`.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981.

## Tags

countable skeleton, bounded-charge profile, harmonic part, spectral radius, spine, tangent
margin, Thomson's principle
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The solved charge of a bounded-charge profile -/

/-- **A bounded-charge profile has a solved charge** under a charge floor: its least fixed point
is finite and positive at every rule. -/
theorem isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m ∈ G.boundedChargeProfiles γ) :
    G.IsSolvedCharge γ m (G.chargedLfp γ m) where
  pos := chargedLfp_pos
    (hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile hm.1)
  ne_top R := ne_top_of_le_ne_top hm.2.ne (le_iSup (G.chargedLfp γ m) R)
  fixed := chargedPhiAtShares_chargedLfp γ m

/-- **The charge per node is at least the least charge** at a rule where the pricing output is a
probability row, `x` being finite, positive and fixed by the charged operator there:
`γ_min ≤ d_x(R)`; the fixed-point equation is needed at that rule only (for a proper law the bound
is `CountableSkeleton.ProperLaw.leastCharge_le_chargePerNode`). -/
theorem leastCharge_le_chargePerNode {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} {R : V} (hpos : 0 < x R) (hfin : x R ≠ ⊤)
    (hfix : G.chargedPhiAtShares γ m x R = x R) :
    G.leastCharge γ ≤ G.chargePerNode γ (G.pricingOutput γ m x) R := by
  calc G.leastCharge γ = ∑' p, G.pricingOutput γ m x R p * G.leastCharge γ := by
        rw [ENNReal.tsum_mul_right, tsum_pricingOutput hpos hfin hfix, one_mul]
    _ ≤ G.chargePerNode γ (G.pricingOutput γ m x) R := by
        rw [chargePerNode_apply]
        exact ENNReal.tsum_le_tsum fun p => mul_le_mul_right (leastCharge_le γ R p) _

/-- **The mean matrix contracts a bounded solved charge**: at share scale at most one at every
rule and a solved charge `x` bounded over the rules, at any charge,
`M_x x ≤ (1 − γ_min/sup x)·x` (the rate `1 − 𝔨_x` at share scale at most one is
`CountableSkeleton.IsSolvedCharge.meanMatrix_smul_le`). -/
theorem meanMatrix_smul_le_of_isSolvedCharge {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hX : ⨆ R, x R ≠ ⊤) :
    G.meanMatrix (G.pricingOutput γ m x) • x ≤ (1 - G.leastCharge γ / ⨆ R, x R) • x := by
  intro R
  have key := h.chargePerNode_add_meanMatrix_smul_apply_le (hms R)
  have hd := leastCharge_le_chargePerNode (h.pos R) (h.ne_top R) (congrFun h.fixed R)
  have hxX : x R ≤ ⨆ S, x S := le_iSup x R
  have hX0 : (⨆ S, x S) ≠ 0 := fun h0 => (h.pos R).ne' (le_antisymm (h0 ▸ hxX) zero_le)
  have h1 : (G.meanMatrix (G.pricingOutput γ m x) • x) R ≤ x R - G.leastCharge γ :=
    ENNReal.le_sub_of_add_le_left
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (leastCharge_le γ R (G.nonempty R).some))
      ((add_le_add_left hd _).trans key)
  have h2 : G.leastCharge γ / (⨆ S, x S) * x R ≤ G.leastCharge γ :=
    calc G.leastCharge γ / (⨆ S, x S) * x R ≤ G.leastCharge γ / (⨆ S, x S) * ⨆ S, x S :=
          mul_le_mul_right hxX _
      _ = G.leastCharge γ := ENNReal.div_mul_cancel hX0 hX
  calc (G.meanMatrix (G.pricingOutput γ m x) • x) R ≤ x R - G.leastCharge γ := h1
    _ ≤ x R - G.leastCharge γ / (⨆ S, x S) * x R := tsub_le_tsub_left h2 _
    _ = ((1 - G.leastCharge γ / ⨆ R, x R) • x) R := by
        rw [Pi.smul_apply, smul_eq_mul, ENNReal.sub_mul fun _ _ => h.ne_top R, one_mul]

/-- **The contraction rate is below one** under a charge floor: `1 − γ_min/X < 1` for every
finite `X`. -/
theorem one_sub_leastCharge_div_lt_one {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {X : ℝ≥0∞} (hX : X ≠ ⊤) : 1 - G.leastCharge γ / X < 1 :=
  ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (ENNReal.div_pos_iff.mpr ⟨((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne', hX⟩).ne'

/-- **A bounded-charge profile is exact** under a charge floor: its harmonic part vanishes.
Boundedness of the least fixed point on the productive rules suffices, at unnormalised shares of
share scale at most one: `CountableSkeleton.isExactProfile_of_iSup_ne_top`. -/
theorem harmonicPart_eq_zero_of_mem_boundedChargeProfiles {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.boundedChargeProfiles γ) :
    G.harmonicPart γ m (G.chargedLfp γ m) = 0 := by
  have h := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  have hc := meanMatrix_smul_le_of_isSolvedCharge h (fun R => (hm.1.2 R).le) hm.2.ne
  refine (NonnegKernel.harmonicPart_eq_zero_iff_tendsto
    (NonnegKernel.isExcessive_of_eq (eq_chargePerNode_add_meanMatrix_smul_pricingOutput hγ
      hm.1.isClosedShareProfile h.ne_top))).mpr fun R => ?_
  exact NonnegKernel.tendsto_pow_smul_zero_of_le_smul
    (one_sub_leastCharge_div_lt_one hfl hm.2.ne) hc h.ne_top R

/-- **Geometric decay of the row sums** of the powers of the mean matrix of a bounded-charge
profile under a charge floor:
`Σ_S M_sp^n(R, S) ≤ (1 − γ_min/sup Γ̄_sp)^n · sup Γ̄_sp/γ_min`. -/
theorem tsum_meanMatrix_pow_le_of_mem_boundedChargeProfiles {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.boundedChargeProfiles γ) (n : ℕ) (R : V) :
    ∑' S, (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ n) R S ≤
      (1 - G.leastCharge γ / ⨆ S, G.chargedLfp γ m S) ^ n *
        (⨆ S, G.chargedLfp γ m S) / G.leastCharge γ := by
  have h := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  have hc := meanMatrix_smul_le_of_isSolvedCharge h (fun R => (hm.1.2 R).le) hm.2.ne
  have hg0 : G.leastCharge γ ≠ 0 := ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne'
  obtain ⟨p⟩ := G.nonempty R
  have hgt : G.leastCharge γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (leastCharge_le γ R p)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hg0) (Or.inl hgt), mul_comm]
  exact NonnegKernel.mul_tsum_pow_le_of_smul_le hc
    (fun S => leastCharge_le_chargedPhiAtShares γ (hm.1.2 S).le _ |>.trans_eq
      (congrFun h.fixed S)) (le_iSup _) n R

/-- **The `ℓ∞` spectral radius of the mean matrix of a bounded-charge profile** under a charge
floor: `ρ_∞(M_sp) ≤ 1 − γ_min/sup Γ̄_sp`. -/
theorem linftySpectralRadius_meanMatrix_le_of_mem_boundedChargeProfiles
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m ∈ G.boundedChargeProfiles γ) :
    (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).linftySpectralRadius ≤
      1 - G.leastCharge γ / ⨆ S, G.chargedLfp γ m S := by
  have h := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  exact NonnegKernel.linftySpectralRadius_le_of_smul_le
    (meanMatrix_smul_le_of_isSolvedCharge h (fun R => (hm.1.2 R).le) hm.2.ne)
    (fun S => leastCharge_le_chargedPhiAtShares γ (hm.1.2 S).le _ |>.trans_eq (congrFun h.fixed S))
    (le_iSup _) ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne' hm.2.ne

/-- **The mean matrix of a bounded-charge profile has `ℓ∞` spectral radius below one** under a
charge floor. -/
theorem linftySpectralRadius_meanMatrix_lt_one_of_mem_boundedChargeProfiles
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m ∈ G.boundedChargeProfiles γ) :
    (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))).linftySpectralRadius < 1 :=
  (linftySpectralRadius_meanMatrix_le_of_mem_boundedChargeProfiles hfl hm).trans_lt
    (one_sub_leastCharge_div_lt_one hfl hm.2.ne)

/-- **The spine of a bounded-charge profile is killed at rate at least `γ_min/sup Γ̄_sp`** under a
charge floor; the bound at every solved charge is
`CountableSkeleton.IsSolvedCharge.leastCharge_div_iSup_le_leastSpineKilling`. -/
theorem leastCharge_div_le_leastSpineKilling_of_mem_boundedChargeProfiles
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : m ∈ G.boundedChargeProfiles γ) :
    G.leastCharge γ / (⨆ S, G.chargedLfp γ m S) ≤
      G.leastSpineKilling γ m (G.chargedLfp γ m) := by
  have h := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  refine le_iInf fun R => ?_
  rw [spineKilling_apply]
  exact ENNReal.div_le_div (leastCharge_le_chargePerNode (h.pos R) (h.ne_top R)
    (congrFun h.fixed R)) (le_iSup _ R)

/-! ### Checkable conditions -/

/-- The production charge of a terminal production is its charge. -/
theorem prodCharge_of_isTerminal (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) {R : V}
    {p : G.Production R} (hp : G.IsTerminal p) : G.prodCharge γ x p = γ R p := by
  rw [prodCharge, hp, Finsupp.support_zero, Finset.sum_empty, add_zero]

/-- **The terminal-production bound**: at a share profile, `Γ̄_sp(R) ≤ γ(e)/sp_e` for every
terminal production `e` of `R`. -/
theorem chargedLfp_le_div_of_isTerminal {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) {R : V} {e : G.Production R}
    (he : G.IsTerminal e) : G.chargedLfp γ m R ≤ γ R e / m R e := by
  rw [← chargedPhiAtShares_chargedLfp, ← prodCharge_of_isTerminal γ
    (G.chargedLfp γ m) he]
  exact chargedPhiAtShares_apply_le_prodCharge_div γ _ (hm.1 R e).1.ne' (hm.1 R e).2

/-- **The summed terminal bound**: if `Σ_{p terminal} m_p/γ(p) ≥ tfl` at every rule, then
`Γ̄_m ≤ 1/tfl` at every rule, at any shares. -/
theorem chargedLfp_le_inv_of_le_tsum_isTerminal {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {tfl : ℝ≥0∞}
    (htfl : ∀ R, tfl ≤ ∑' p : {p : G.Production R // G.IsTerminal p}, m R p / γ R p) (R : V) :
    G.chargedLfp γ m R ≤ tfl⁻¹ := by
  refine chargedLfp_le_of_isSupersolution (y := fun _ => tfl⁻¹) (fun S => ?_) R
  rw [chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr ((htfl S).trans ?_)
  calc ∑' p : {p : G.Production S // G.IsTerminal p}, m S p / (γ S p : ℝ≥0∞)
        = ∑' p : {p : G.Production S // G.IsTerminal p},
            m S p / G.prodCharge γ (fun _ => tfl⁻¹) p.1 :=
          tsum_congr fun p => by rw [prodCharge_of_isTerminal γ _ p.2]
    _ ≤ ∑' p, m S p / G.prodCharge γ (fun _ => tfl⁻¹) p :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun p => m S p / G.prodCharge γ (fun _ => tfl⁻¹) p)

/-- **The witness-production condition bounds the expected charge**: at a share profile, if every
rule `R` has a witness production `w R` with `|w R| ≤ bd`, `γ(w R) ≤ γ_max`, `sp_{w R} ≥ sf > 0`,
and a rank `ht` below `n_w` that decreases along every reference of a witness production (the
derivation along witness productions from every rule has height at most `n_w`), then
`sup_R Γ̄_sp(R) < ∞`. -/
theorem mem_boundedChargeProfiles_of_witness {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) (w : ∀ R, G.Production R)
    {ht : V → ℕ} {nw bd : ℕ} {γmax : ℝ≥0} {sf : ℝ≥0∞} (hht : ∀ R, ht R < nw)
    (hdec : ∀ R S, G.mult R (w R) S ≠ 0 → ht S < ht R) (hbd : ∀ R, G.refCount (w R) ≤ bd)
    (hγ : ∀ R, γ R (w R) ≤ γmax) (hsf0 : 0 < sf) (hsf : ∀ R, sf ≤ m R (w R)) :
    m ∈ G.boundedChargeProfiles γ := by
  set f : ℝ≥0∞ → ℝ≥0∞ := fun b => ((γmax : ℝ≥0∞) + bd * b) / sf
  have hfin : ∀ k, f^[k] 0 ≠ ⊤ := fun k => by
    induction k with
    | zero => exact ENNReal.zero_ne_top
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top bd) ih⟩) hsf0.ne'
  have key : ∀ k R, ht R < k → G.chargedLfp γ m R ≤ f^[k] 0 := fun k => by
    induction k with
    | zero => exact fun R hR => absurd hR (Nat.not_lt_zero _)
    | succ k ih =>
      intro R hR
      rw [Function.iterate_succ_apply', ← chargedPhiAtShares_chargedLfp]
      refine (chargedPhiAtShares_apply_le_prodCharge_div γ _ (hm.1 R (w R)).1.ne'
        (hm.1 R (w R)).2).trans (ENNReal.div_le_div ?_ (hsf R))
      rw [prodCharge]
      refine add_le_add (ENNReal.coe_le_coe.mpr (hγ R)) ?_
      calc ∑ S ∈ (G.mult R (w R)).support,
            (G.mult R (w R) S : ℝ≥0∞) * G.chargedLfp γ m S
          ≤ ∑ S ∈ (G.mult R (w R)).support, (G.mult R (w R) S : ℝ≥0∞) * f^[k] 0 :=
            Finset.sum_le_sum fun S hS => mul_le_mul_right (ih S (Nat.lt_of_lt_of_le
              (hdec R S (Finsupp.mem_support_iff.mp hS)) (Nat.lt_succ_iff.mp hR))) _
        _ = (G.refCount (w R) : ℝ≥0∞) * f^[k] 0 := by
            rw [← Finset.sum_mul, refCount, Finsupp.degree_apply, Nat.cast_sum]
        _ ≤ bd * f^[k] 0 := mul_le_mul_left (by exact_mod_cast hbd R) _
  exact ⟨hm, (iSup_le fun R => key nw R (hht R)).trans_lt (lt_top_iff_ne_top.mpr (hfin nw))⟩

/-! ### The uniform bound -/

variable (G) in
/-- **The tangent margin** `θ_x = inf_R Σ_{p ∈ out(R)} P_x(p|R)·γ(p)/γ_x(p)` at a vector `x`, with
`P_x` the pricing output at `x`; at a solved charge `x` this is `inf_R k(R)/x(R)` for the tangent
constant `k` of the charged operator at `x`, an identification not proved here. -/
def tangentMargin (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ R, ∑' p, G.pricingOutput γ m x R p * γ R p / G.prodCharge γ x p

/-- **Thomson's bound at the pricing output**: at unnormalised shares and `x` finite at every
rule, positive and fixed at `R`, for every vector `y`,
`Φ_m(y)(R) ≤ x(R)·Σ_p P_x(p|R)·γ_y(p)/γ_x(p)` (the envelope bound in the coordinates of the
tangent linearisation is `CountableSkeleton.chargedPhiAtShares_le_tangentAffine`). -/
theorem chargedPhiAtShares_le_mul_tsum_pricingOutput {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hx : ∀ S, x S ≠ ⊤) {R : V} (hpos : 0 < x R)
    (hfix : G.chargedPhiAtShares γ m x R = x R) (y : V → ℝ≥0∞) :
    G.chargedPhiAtShares γ m y R ≤
      x R * ∑' p, G.pricingOutput γ m x R p * G.prodCharge γ y p / G.prodCharge γ x p := by
  rw [chargedPhiAtShares_apply_eq_weightedHarmonicMean]
  refine (ENNReal.weightedHarmonicMean_le_tsum_sq_mul_div (fun p h0 => absurd h0 (hm R p).1.ne')
    (fun p ht => absurd ht (hm R p).2) (tsum_pricingOutput hpos (hx R) hfix)).trans_eq ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  have e : m R p * (m R p)⁻¹ = 1 := ENNReal.mul_inv_cancel (hm R p).1.ne' (hm R p).2
  simp only [pricingOutput_apply, div_eq_mul_inv]
  calc (m R p * x R * (G.prodCharge γ x p)⁻¹) ^ 2 * G.prodCharge γ y p * (m R p)⁻¹
      = x R * (m R p * x R * (G.prodCharge γ x p)⁻¹ * G.prodCharge γ y p *
          (G.prodCharge γ x p)⁻¹) * (m R p * (m R p)⁻¹) := by ring
    _ = _ := by rw [e, mul_one]

/-- At a solved charge, the tangent margin's term at a rule is at most one. -/
theorem tsum_pricingOutput_mul_div_prodCharge_le_one {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m x) (R : V) :
    ∑' p, G.pricingOutput γ m x R p * γ R p / G.prodCharge γ x p ≤ 1 := by
  rw [← tsum_pricingOutput (h.pos R) (h.ne_top R) (congrFun h.fixed R)]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right zero_le (ENNReal.div_le_of_le_mul (by
    rw [one_mul]; exact le_prodCharge γ x p))

/-- **The tangent margin of a bounded-charge profile is at least `γ_min/sup Γ̄_sp`** under a
charge floor. -/
theorem leastCharge_div_le_tangentMargin {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.boundedChargeProfiles γ) :
    G.leastCharge γ / (⨆ S, G.chargedLfp γ m S) ≤
      G.tangentMargin γ m (G.chargedLfp γ m) := by
  have h := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  refine le_iInf fun R => ?_
  have key := chargedPhiAtShares_le_mul_tsum_pricingOutput hm.1.1 h.ne_top (h.pos R)
    (congrFun h.fixed R) 0
  simp only [prodCharge_zero] at key
  have hg := (leastCharge_le_chargedPhiAtShares γ (hm.1.2 R).le 0).trans key
  calc G.leastCharge γ / (⨆ S, G.chargedLfp γ m S)
      ≤ G.leastCharge γ / G.chargedLfp γ m R := ENNReal.div_le_div_left (le_iSup _ R) _
    _ ≤ _ := ENNReal.div_le_of_le_mul' hg

/-- **The tangent margin under boundedly many references per production**: with at most `bd`
references per production and `γ_max` the supremum of the charges, in `[0, ∞]`, under a charge
floor, a bounded-charge profile has tangent margin at least `γ_min/(γ_max + bd·sup Γ̄_sp)`. -/
theorem leastCharge_div_add_le_tangentMargin {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.boundedChargeProfiles γ) :
    G.leastCharge γ / (G.maxCharge γ + bd * ⨆ S, G.chargedLfp γ m S) ≤
      G.tangentMargin γ m (G.chargedLfp γ m) := by
  have h := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  set x := G.chargedLfp γ m
  refine le_iInf fun R => ?_
  calc G.leastCharge γ / (G.maxCharge γ + bd * ⨆ S, x S)
      = ∑' p, G.pricingOutput γ m x R p *
          (G.leastCharge γ / (G.maxCharge γ + bd * ⨆ S, x S)) := by
        rw [ENNReal.tsum_mul_right, tsum_pricingOutput (h.pos R) (h.ne_top R) (congrFun h.fixed R),
          one_mul]
    _ ≤ ∑' p, G.pricingOutput γ m x R p * γ R p / G.prodCharge γ x p := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        rw [mul_div_assoc]
        refine mul_le_mul_right (ENNReal.div_le_div (leastCharge_le γ R p) ?_) _
        rw [prodCharge]
        refine add_le_add (le_maxCharge γ R p) ?_
        calc ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x S
            ≤ ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * ⨆ S, x S :=
              Finset.sum_le_sum fun S _ => mul_le_mul_right (le_iSup x S) _
          _ = (G.refCount p : ℝ≥0∞) * ⨆ S, x S := by
              rw [← Finset.sum_mul, refCount, Finsupp.degree_apply, Nat.cast_sum]
          _ ≤ bd * ⨆ S, x S := mul_le_mul_left (by exact_mod_cast hbd R p) _

/-- **The uniform bound**: under a charge floor, for a bounded-charge profile `sp` with tangent
margin `θ` and a share profile `sp′` with `sp′_p ≥ e^{−tol}·sp_p` at every production and
`e^tol < 1 + θ`, `Γ̄_{sp′} ≤ (θ/(1 + θ − e^tol))·Γ̄_sp`. -/
theorem chargedLfp_le_smul_of_le_mul {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m m' : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.boundedChargeProfiles γ) (hm' : G.IsShareProfile m') {tol : ℝ}
    (hlow : ∀ R p, ENNReal.ofReal (Real.exp (-tol)) * m R p ≤ m' R p)
    (htol : ENNReal.ofReal (Real.exp tol) < 1 + G.tangentMargin γ m (G.chargedLfp γ m)) :
    G.chargedLfp γ m' ≤
      (G.tangentMargin γ m (G.chargedLfp γ m) /
          (1 + G.tangentMargin γ m (G.chargedLfp γ m) - ENNReal.ofReal (Real.exp tol))) •
        G.chargedLfp γ m := by
  have h := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  set x := G.chargedLfp γ m with hx
  set θ := G.tangentMargin γ m x with hθ
  set E := ENNReal.ofReal (Real.exp tol) with hE
  set s := θ / (1 + θ - E) with hs
  refine chargedLfp_le_of_isSupersolution fun R => ?_
  have hE0 : E ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hEt : E ≠ ⊤ := ENNReal.ofReal_ne_top
  have hEinv : ENNReal.ofReal (Real.exp (-tol)) = E⁻¹ := by
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  set θR := ∑' p, G.pricingOutput γ m x R p * γ R p / G.prodCharge γ x p with hθR
  have hθθR : θ ≤ θR := iInf_le (fun R => ∑' p, G.pricingOutput γ m x R p * γ R p /
    G.prodCharge γ x p) R
  have hθR1 : θR ≤ 1 := tsum_pricingOutput_mul_div_prodCharge_le_one h R
  have hθt : θ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hθθR.trans hθR1)
  have hE1 : 1 ≤ E := by
    have h1 : E⁻¹ * ∑' p, m R p ≤ ∑' p, m' R p := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun p => hEinv ▸ hlow R p
    rw [← shareScale_apply, ← shareScale_apply, hm.1.2 R, hm'.2 R, mul_one] at h1
    exact ENNReal.inv_le_one.mp h1
  have hD0 : 0 < 1 + θ - E := tsub_pos_of_lt htol
  have hDt : 1 + θ - E ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hθt⟩) tsub_le_self
  have hst : s ≠ ⊤ := ENNReal.div_ne_top hθt hD0.ne'
  have hDθ : 1 + θ - E ≤ θ := tsub_le_iff_right.mpr (by rw [add_comm]; gcongr)
  have hs1 : 1 ≤ s := (ENNReal.le_div_iff_mul_le (Or.inl hD0.ne') (Or.inl hDt)).mpr
    (by rw [one_mul]; exact hDθ)
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  -- the shares `m′` lie above `E⁻¹ • m`
  have step1 : G.chargedPhiAtShares γ m' (s • x) R ≤ E * G.chargedPhiAtShares γ m (s • x) R := by
    rw [chargedPhiAtShares_apply_eq_weightedHarmonicMean,
      chargedPhiAtShares_apply_eq_weightedHarmonicMean]
    calc ENNReal.weightedHarmonicMean (m' R) (fun p => G.prodCharge γ (s • x) p)
        ≤ ENNReal.weightedHarmonicMean (E⁻¹ • m R) (fun p => G.prodCharge γ (s • x) p) :=
          ENNReal.weightedHarmonicMean_mono (fun p => hEinv ▸ hlow R p) le_rfl
      _ = E * ENNReal.weightedHarmonicMean (m R) (fun p => G.prodCharge γ (s • x) p) := by
          rw [ENNReal.weightedHarmonicMean_smul_left (ENNReal.inv_ne_zero.mpr hEt)
            (ENNReal.inv_ne_top.mpr hE0), inv_inv]
  set A := ∑' p, G.pricingOutput γ m x R p * G.prodCharge γ (s • x) p / G.prodCharge γ x p
    with hA
  have step2 : G.chargedPhiAtShares γ m (s • x) R ≤ x R * A :=
    chargedPhiAtShares_le_mul_tsum_pricingOutput hm.1.1 h.ne_top (h.pos R) (congrFun h.fixed R) _
  have step3 : A + (s - 1) * θR = s := by
    rw [hA, hθR, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    calc ∑' p, (G.pricingOutput γ m x R p * G.prodCharge γ (s • x) p / G.prodCharge γ x p +
          (s - 1) * (G.pricingOutput γ m x R p * γ R p / G.prodCharge γ x p))
        = ∑' p, s * G.pricingOutput γ m x R p := by
          refine tsum_congr fun p => ?_
          have hc0 : G.prodCharge γ x p ≠ 0 := (prodCharge_pos x (hγ R p)).ne'
          have hct : G.prodCharge γ x p ≠ ⊤ := prodCharge_ne_top γ h.ne_top p
          have hpc : G.prodCharge γ (s • x) p + (s - 1) * γ R p = s * G.prodCharge γ x p := by
            simp only [prodCharge, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
            calc (γ R p : ℝ≥0∞) + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * (s * x S) +
                  (s - 1) * γ R p
                = (1 + (s - 1)) * γ R p +
                    ∑ S ∈ (G.mult R p).support, s * ((G.mult R p S : ℝ≥0∞) * x S) := by
                  rw [add_mul, one_mul, add_right_comm]
                  congr 2
                  exact funext fun S => by ring
              _ = _ := by rw [add_tsub_cancel_of_le hs1]
          simp only [div_eq_mul_inv]
          calc G.pricingOutput γ m x R p * G.prodCharge γ (s • x) p * (G.prodCharge γ x p)⁻¹ +
                (s - 1) * (G.pricingOutput γ m x R p * γ R p * (G.prodCharge γ x p)⁻¹)
              = G.pricingOutput γ m x R p * (G.prodCharge γ (s • x) p + (s - 1) * γ R p) *
                  (G.prodCharge γ x p)⁻¹ := by ring
            _ = s * G.pricingOutput γ m x R p *
                  (G.prodCharge γ x p * (G.prodCharge γ x p)⁻¹) := by rw [hpc]; ring
            _ = _ := by rw [ENNReal.mul_inv_cancel hc0 hct, mul_one]
      _ = s := by
          rw [ENNReal.tsum_mul_left, tsum_pricingOutput (h.pos R) (h.ne_top R)
            (congrFun h.fixed R), mul_one]
  have hsD : s * (1 + θ - E) = θ := ENNReal.div_mul_cancel hD0.ne' hDt
  have hDE : 1 + θ - E + E = 1 + θ := tsub_add_cancel_of_le htol.le
  have hAt : A ≠ ⊤ := ne_top_of_le_ne_top hst (step3 ▸ le_self_add)
  have hθRt : θR ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hθR1
  have key : E * A ≤ s := by
    have h3 := congrArg ENNReal.toReal step3
    have h4 := congrArg ENNReal.toReal hsD
    have h5 := congrArg ENNReal.toReal hDE
    rw [ENNReal.toReal_add hAt (ENNReal.mul_ne_top (ENNReal.sub_ne_top hst) hθRt),
      ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hs1 hst, ENNReal.toReal_one] at h3
    rw [ENNReal.toReal_mul] at h4
    rw [ENNReal.toReal_add hDt hEt, ENNReal.toReal_add ENNReal.one_ne_top hθt,
      ENNReal.toReal_one] at h5
    have h6 := (ENNReal.toReal_le_toReal hθt hθRt).mpr hθθR
    have h7 : 1 ≤ E.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hEt).mpr hE1
    have h8 : 1 ≤ s.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hst).mpr hs1
    have h9 : 0 < (1 + θ - E).toReal := ENNReal.toReal_pos hD0.ne' hDt
    rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hEt hAt) hst, ENNReal.toReal_mul]
    have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
    have hθ0 : 0 ≤ θ.toReal := ENNReal.toReal_nonneg
    set a := A.toReal
    set e := E.toReal
    set σ := s.toReal
    set d := (1 + θ - E).toReal
    set t := θ.toReal
    set r := θR.toReal
    -- `e·a·d ≤ e·(t − (e − 1)·t) = t − t·(e − 1)² ≤ t = σ·d`
    have hσd1 : (σ - 1) * d = e - 1 := by linarith
    have hle : e * a * d ≤ σ * d := by
      have ha : a ≤ σ - (σ - 1) * t := by nlinarith
      calc e * a * d ≤ e * (σ - (σ - 1) * t) * d := by
            have : 0 ≤ e * d := by positivity
            nlinarith
        _ = e * (t - (e - 1) * t) := by
            rw [show e * (σ - (σ - 1) * t) * d = e * (σ * d - (σ - 1) * d * t) by ring, h4,
              hσd1]
        _ ≤ t := by nlinarith [mul_nonneg hθ0 (sq_nonneg (e - 1))]
        _ = σ * d := h4.symm
    exact le_of_mul_le_mul_right hle h9
  calc G.chargedPhiAtShares γ m' (s • x) R ≤ E * (x R * A) := step1.trans (by gcongr)
    _ = x R * (E * A) := by ring
    _ ≤ x R * s := by gcongr
    _ = (s • x) R := by rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **The bounded-charge profiles are open in the uniform metric** under a charge floor: a
bounded-charge profile `sp` has a tolerance `tol > 0` such that every share profile `sp′` with
`sp′_p ≥ e^{−tol}·sp_p` at every production is a bounded-charge profile. -/
theorem exists_pos_forall_mem_boundedChargeProfiles_of_le_mul {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.boundedChargeProfiles γ) :
    ∃ tol : ℝ, 0 < tol ∧ ∀ m' : ∀ R, G.Production R → ℝ≥0∞, G.IsShareProfile m' →
      (∀ R p, ENNReal.ofReal (Real.exp (-tol)) * m R p ≤ m' R p) →
      m' ∈ G.boundedChargeProfiles γ := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨R₀⟩⟩
  · refine ⟨1, one_pos, fun m' hm' _ => ⟨hm', ?_⟩⟩
    rw [iSup_of_empty]
    exact ENNReal.zero_lt_top
  have h := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  set θ := G.tangentMargin γ m (G.chargedLfp γ m) with hθ
  set B := ⨆ S, G.chargedLfp γ m S with hB
  have hθ1 : θ ≤ 1 := (iInf_le _ R₀).trans (tsum_pricingOutput_mul_div_prodCharge_le_one h R₀)
  have hθt : θ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hθ1
  have hg0 : G.leastCharge γ ≠ 0 := ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne'
  have hθ0 : 0 < θ := (ENNReal.div_pos_iff.mpr ⟨hg0, hm.2.ne⟩).trans_le
    (leastCharge_div_le_tangentMargin hfl hm)
  have hθr : 0 < θ.toReal := ENNReal.toReal_pos hθ0.ne' hθt
  refine ⟨Real.log (1 + θ.toReal / 2), Real.log_pos (by linarith), fun m' hm' hlow => ?_⟩
  have hE : ENNReal.ofReal (Real.exp (Real.log (1 + θ.toReal / 2))) =
      ENNReal.ofReal (1 + θ.toReal / 2) := by
    rw [Real.exp_log (by linarith)]
  have htol : ENNReal.ofReal (Real.exp (Real.log (1 + θ.toReal / 2))) < 1 + θ := by
    rw [hE, ENNReal.ofReal_lt_iff_lt_toReal (by linarith)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hθt⟩),
      ENNReal.toReal_add ENNReal.one_ne_top hθt, ENNReal.toReal_one]
    linarith
  have hD : 0 < 1 + θ - ENNReal.ofReal (Real.exp (Real.log (1 + θ.toReal / 2))) :=
    tsub_pos_of_lt htol
  set s := θ / (1 + θ - ENNReal.ofReal (Real.exp (Real.log (1 + θ.toReal / 2)))) with hs
  have hst : s ≠ ⊤ := ENNReal.div_ne_top hθt hD.ne'
  have hle := chargedLfp_le_smul_of_le_mul hfl hm hm' hlow htol
  refine ⟨hm', (iSup_le fun R => (hle R).trans ?_).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hst) hm.2)⟩
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_right (le_iSup (G.chargedLfp γ m) R) s

/-- **Geometric depth tails of a bounded-charge profile**: under a charge floor, the pricing
output at the least fixed point leaves mass at most `(1 − γ_min/sup Γ̄)^n·sup Γ̄/γ_min` on the
derivations of height above `n`. -/
theorem one_sub_heightMass_pricingOutput_le_of_mem_boundedChargeProfiles
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.boundedChargeProfiles γ) (n : ℕ) (R : V) :
    1 - G.heightMass (G.pricingOutput γ m (G.chargedLfp γ m)) n R ≤
      (1 - G.leastCharge γ / ⨆ S, G.chargedLfp γ m S) ^ n *
        (⨆ S, G.chargedLfp γ m S) / G.leastCharge γ := by
  have h := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  have hrows : h.pricedLaw.rows = G.pricingOutput γ m (G.chargedLfp γ m) := by
    funext R p
    simp [ProperLaw.rows_apply]
  rw [heightMass_eq_iterate, ← hrows]
  refine (one_sub_generatingMap_iterate_zero_le h.pricedLaw n R).trans ?_
  rw [NonnegKernel.smul_apply]
  simp only [mul_one]
  rw [hrows]
  exact tsum_meanMatrix_pow_le_of_mem_boundedChargeProfiles hfl hm n R

end CountableSkeleton

end PricedGrammars

end
