/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BoundedChargeProfiles
public import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# Self-compensation of the solved charge on a countable skeleton

At a charge `γ` and unnormalised shares `m` on a countable skeleton, the solved charge
`Γ̄_γ = CountableSkeleton.chargedLfp γ m` is the least fixed point of the charged operator. This
module reads it as a function of the charge, with the shares held: it rises with the charge and is
homogeneous of degree one in it; two pricing outputs over the same shares are tied at every
production by a row identity, and the growth of a rule is the harmonic mean of the growths of its
productions. Then it lowers the charge of one production `p` of a rule `R` and shows that the
pricing compensates: the proportional fall of the solved charge is largest at `R`, with a uniform
gap through the tangent margin `θ`; every rival of positive charge is drawn less, and `p` more often
when there is one. The tangent margin is positive on finitely many rules, at a solved charge where
every rule has a production of positive charge, and at every bounded-charge profile under a charge
floor.

## Main results

* `CountableSkeleton.chargedLfp_mono_charge` — `γ ≤ γ'` gives `Γ̄_γ ≤ Γ̄_{γ'}`; any
  countable skeleton, any shares, no floor.
* `CountableSkeleton.chargedLfp_smul` — `Γ̄_{a·γ} = a·Γ̄_γ` for `a > 0`; any countable
  skeleton, any shares, no floor.
* `CountableSkeleton.pricingOutput_mul_prodCharge_mul` — the row identity
  `P′(q|R)·γ′_{x′}(q)·x(R) = P(q|R)·γ_x(q)·x′(R)` at any two vectors, where both production charges
  of `q` are finite and nonzero.
* `CountableSkeleton.chargeGrowth_harmonicMean` — the harmonic-mean identity
  `Σ_q P(q|R)·(x′(R)/x(R))/(γ′_{x′}(q)/γ_x(q)) = 1` at unnormalised shares, for vectors finite at
  every rule, positive and fixed at `R`; no finiteness of the row and no exactness is used.
* `CountableSkeleton.chargedLfp_lt_of_charge_lt` — `γ' ≤ γ`, strictly at a production of `R`, lowers
  `Γ̄(R)` strictly at unnormalised shares, where `Γ̄_γ` is finite at every rule and positive at `R`.
* `CountableSkeleton.div_lt_div_of_fixed_of_ne` — the comparison behind the next results: a
  vector `x′` with `r·x ≤ x′ ≤ x` (`r > 0`), `x′(R) < x(R)` and fixed off `R`, against a solved
  charge `x` with `θ > 0`, has its least growth at `R` with a uniform gap.
* `CountableSkeleton.chargedLfp_div_lt_of_charge_lt` — OWN CHARGE: with `γ'` equal to `γ`
  off `p`, `0 < γ'(p) < γ(p)`, `Γ̄_γ` a solved charge with `θ > 0`, and `c = Γ̄_{γ'}(R)/Γ̄_γ(R)`:
  `c < c/(1 − (1 − c)·θ) ≤ Γ̄_{γ'}(T)/Γ̄_γ(T)` at every rule `T ≠ R`.
* `CountableSkeleton.pricingOutput_lt_of_charge_lt` — under the same hypotheses, `p` is drawn
  more often when `R` has another production of positive charge;
  `CountableSkeleton.pricingOutput_lt_of_charge_lt_of_ne` — every other production of `R` with
  positive charge is drawn less.
* `CountableSkeleton.tangentMargin_pos_of_finite` — on finitely many rules, at a solved charge,
  `θ > 0` when every rule has a production of positive charge;
  `CountableSkeleton.tangentMargin_pos_of_mem_boundedChargeProfiles` — under a charge floor, at a
  bounded-charge profile, `θ > 0`.
* `CountableSkeleton.selfCompensation_of_finite` — the three clauses on finitely many rules (each
  possibly with infinitely many productions), at a positive charge and a solved charge;
  `CountableSkeleton.selfCompensation_of_mem_boundedChargeProfiles` — the three clauses on any
  countable skeleton under a charge floor at a bounded-charge profile.

## Modeling decisions

* **The shares are held.** Every comparison is between two charges at the same unnormalised
  shares `m`; the laws compared are the pricing outputs of the two charges, and nothing is computed
  from a probability row.
* **Values in `[0, ∞]`.** Solved charges, production charges and pricing outputs
  are read in `ℝ≥0∞`; the growths are quotients there, and the hypotheses of finiteness and
  positivity are those under which the quotients are the real ones.
* **Charges scale in `ℝ≥0`.** The scaled charge `a • γ` is pointwise multiplication by `a : ℝ≥0`;
  the solved charge scales by the same `a` read in `ℝ≥0∞`.
* **Lowering one charge** is stated by two equalities (`γ'` equals `γ` at every other rule and at
  every other production of `R`) and `0 < γ'(p) < γ(p)`; no structure is introduced.
* **The uniform gap.** The growth of every rule other than `R` is at least
  `c/(1 − (1 − c)·θ)`, which exceeds `c` because `0 < c < 1` and `θ > 0`; the gap shows that
  the infimum of the growths over the rules is attained at `R`.
* **The growths are compared through the infimum** of `Γ̄_{γ'}(S)/Γ̄_γ(S)` over all rules; its
  positivity comes from homogeneity (`Γ̄_{γ'} ≥ (γ'(p)/γ(p))·Γ̄_γ`).

## Scope

* Monotonicity and homogeneity are about the least fixed point only; nothing is said about other
  fixed points, and neither statement asserts that the solved charge is finite or positive.
* The row identity is algebraic: it assumes neither vector is a fixed point. The harmonic-mean
  identity assumes the fixed-point property at the rule read and finiteness at every rule.
* The self-compensation clauses assume a positive tangent margin. At a solved charge with tangent
  margin zero the growth at `R` is still strictly below that at every rule `T ≠ R` with a production
  of positive charge, and the productions of `R` move as before
  (`PricedGrammars.Countable.OneRuleChange`).
* A rival with zero in place of the charge is not covered by the rival clause, and the
  own-production clause assumes a second production of positive charge at `R`.
* One production is re-charged and only lowered; raising it, or re-charging several productions,
  is not treated here.

## Tags

countable skeleton, solved charge, self-compensation, harmonic mean, pricing output, tangent
margin
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The solved charge in the charge: monotone and homogeneous -/

/-- **The solved charge rises with the charge**: `γ ≤ γ'` at every production gives
`Γ̄_γ ≤ Γ̄_{γ'}` at every rule, at any shares. -/
theorem chargedLfp_mono_charge {γ γ' : ∀ R, G.Production R → ℝ≥0}
    (hγ : ∀ R p, γ R p ≤ γ' R p) (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.chargedLfp γ m ≤ G.chargedLfp γ' m :=
  chargedLfp_le_of_isSupersolution <|
    (chargedPhiAtShares_mono_charge hγ m _).trans_eq (chargedPhiAtShares_chargedLfp γ' m)

/-- **The solved charge is homogeneous of degree one in the charge**: `Γ̄_{a·γ} = a·Γ̄_γ` for
`a > 0`, at any shares. -/
theorem chargedLfp_smul (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {a : ℝ≥0} (ha : 0 < a) :
    G.chargedLfp (a • γ) m = (a : ℝ≥0∞) • G.chargedLfp γ m := by
  refine le_antisymm (chargedLfp_le_of_isSupersolution ?_) ?_
  · rw [IsSupersolution, chargedPhiAtShares_smul γ m ha, chargedPhiAtShares_chargedLfp]
  · have hinv : (a⁻¹ : ℝ≥0) • (a • γ) = γ := inv_smul_smul₀ ha.ne' γ
    have hsup : G.IsSupersolution γ m ((a⁻¹ : ℝ≥0) • G.chargedLfp (a • γ) m) := by
      have h := chargedPhiAtShares_smul (a • γ) m (inv_pos.mpr ha)
        (G.chargedLfp (a • γ) m)
      rw [hinv, chargedPhiAtShares_chargedLfp] at h
      rw [IsSupersolution, ENNReal.smul_def, h]
    intro R
    have h := chargedLfp_le_of_isSupersolution hsup R
    simp only [Pi.smul_apply, smul_eq_mul, ENNReal.smul_def] at h ⊢
    rw [ENNReal.coe_inv ha.ne', ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (by simp [ha.ne']) (by simp)] at h
    rwa [mul_comm]

/-! ### Two pricing outputs: the row identity and the harmonic-mean identity -/

/-- At a vector positive and fixed by the charged operator at a rule, the production charge of
each production of positive share is nonzero. -/
theorem prodCharge_ne_zero_of_fixed {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} {R : V} {q : G.Production R}
    (hm : m R q ≠ 0) (hpos : 0 < x R) (hfix : G.chargedPhiAtShares γ m x R = x R) :
    G.prodCharge γ x q ≠ 0 := by
  intro h0
  have htop : ∑' p, m R p / G.prodCharge γ x p = ⊤ :=
    ENNReal.tsum_eq_top_of_eq_top ⟨q, by rw [h0]; exact ENNReal.div_zero hm⟩
  rw [← hfix, chargedPhiAtShares_apply, htop, ENNReal.inv_top] at hpos
  exact lt_irrefl 0 hpos

/-- **The row identity of two pricing outputs** at the same shares `m`, two charges `γ`, `γ'` and
two vectors `x`, `x'`: `P′(q|R)·γ′_{x′}(q)·x(R) = P(q|R)·γ_x(q)·x′(R)` wherever both production
charges of `q` are finite and nonzero. -/
theorem pricingOutput_mul_prodCharge_mul (γ γ' : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x x' : V → ℝ≥0∞) {R : V} (q : G.Production R)
    (h0 : G.prodCharge γ x q ≠ 0) (ht : G.prodCharge γ x q ≠ ⊤)
    (h0' : G.prodCharge γ' x' q ≠ 0) (ht' : G.prodCharge γ' x' q ≠ ⊤) :
    G.pricingOutput γ' m x' R q * G.prodCharge γ' x' q * x R =
      G.pricingOutput γ m x R q * G.prodCharge γ x q * x' R := by
  simp only [pricingOutput_apply, ENNReal.div_mul_cancel h0 ht, ENNReal.div_mul_cancel h0' ht']
  ring

/-- **The harmonic-mean identity**: at two charges `γ`, `γ'`, the same unnormalised shares `m`, and
vectors `x`, `x'` finite at every rule, positive and fixed by the respective charged operators at
`R`, `Σ_q P(q|R)·(x′(R)/x(R))/(γ′_{x′}(q)/γ_x(q)) = 1`: the growth `x′(R)/x(R)` of the rule is the
`P(·|R)`-weighted harmonic mean of the growths `γ′_{x′}(q)/γ_x(q)` of its productions. -/
theorem chargeGrowth_harmonicMean {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞}
    {R : V} (hx : ∀ S, x S ≠ ⊤) (hpos : 0 < x R) (hfix : G.chargedPhiAtShares γ m x R = x R)
    (hx' : ∀ S, x' S ≠ ⊤) (hpos' : 0 < x' R) (hfix' : G.chargedPhiAtShares γ' m x' R = x' R) :
    ∑' q, G.pricingOutput γ m x R q * (x' R / x R) /
      (G.prodCharge γ' x' q / G.prodCharge γ x q) = 1 := by
  rw [← tsum_pricingOutput hpos' (hx' R) hfix']
  refine tsum_congr fun q => ?_
  have h0 := prodCharge_ne_zero_of_fixed (hm R q).1.ne' hpos hfix
  have ht := prodCharge_ne_top γ hx q
  have h0' := prodCharge_ne_zero_of_fixed (hm R q).1.ne' hpos' hfix'
  have ht' := prodCharge_ne_top γ' hx' q
  simp only [pricingOutput_apply, div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl h0') (Or.inl ht'), inv_inv]
  calc m R q * x R * (G.prodCharge γ x q)⁻¹ * (x' R * (x R)⁻¹) *
        ((G.prodCharge γ' x' q)⁻¹ * G.prodCharge γ x q)
      = m R q * x' R * (G.prodCharge γ' x' q)⁻¹ * (x R * (x R)⁻¹) *
          (G.prodCharge γ x q * (G.prodCharge γ x q)⁻¹) := by ring
    _ = m R q * x' R * (G.prodCharge γ' x' q)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hpos.ne' (hx R), ENNReal.mul_inv_cancel h0 ht, mul_one,
          mul_one]

/-! ### Lowering the charge of one production -/

/-- **A cheaper production lowers the solved charge of its rule strictly**: if `γ' ≤ γ` at every
production and `γ'(p) < γ(p)` at a production `p` of `R`, at unnormalised shares, and `Γ̄_γ` is
finite at every rule and positive at `R`, then `Γ̄_{γ'}(R) < Γ̄_γ(R)`. -/
theorem chargedLfp_lt_of_charge_lt {γ γ' : ∀ R, G.Production R → ℝ≥0}
    (hle : ∀ T q, γ' T q ≤ γ T q) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) {R : V} {p : G.Production R} (hlt : γ' R p < γ R p)
    (hx : ∀ S, G.chargedLfp γ m S ≠ ⊤) (hpos : 0 < G.chargedLfp γ m R) :
    G.chargedLfp γ' m R < G.chargedLfp γ m R := by
  set x := G.chargedLfp γ m
  have hfix : G.chargedPhiAtShares γ m x R = x R :=
    congrFun (chargedPhiAtShares_chargedLfp γ m) R
  have hsum : ∑' q, m R q / G.prodCharge γ x q ≠ ⊤ := by
    intro htop
    rw [← hfix, chargedPhiAtShares_apply, htop, ENNReal.inv_top] at hpos
    exact lt_irrefl 0 hpos
  have hB : ∀ q : G.Production R,
      ∑ S ∈ (G.mult R q).support, (G.mult R q S : ℝ≥0∞) * x S ≠ ⊤ := fun q =>
    ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx S)
  calc G.chargedLfp γ' m R
      = G.chargedPhiAtShares γ' m (G.chargedLfp γ' m) R :=
        (congrFun (chargedPhiAtShares_chargedLfp γ' m) R).symm
    _ ≤ G.chargedPhiAtShares γ' m x R :=
        (G.chargedPhiAtShares γ' m).monotone (chargedLfp_mono_charge hle m) R
    _ < G.chargedPhiAtShares γ m x R := by
        rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply, ENNReal.inv_lt_inv]
        refine ENNReal.tsum_lt_tsum (i := p) hsum (fun q => ?_) ?_
        · exact ENNReal.div_le_div_left (add_le_add (ENNReal.coe_le_coe.mpr (hle R q)) le_rfl) _
        · simp only [div_eq_mul_inv]
          refine ENNReal.mul_lt_mul_right (hm R p).1.ne' (hm R p).2 (ENNReal.inv_lt_inv.mpr ?_)
          exact ENNReal.add_lt_add_right (hB p) (ENNReal.coe_lt_coe.mpr hlt)
    _ = x R := hfix

/-- At a production whose charge is held, a vector `x′ ≥ c·x` prices the production at least at
`γ(q) + c·Σ_S c_q(S)·x(S)`. -/
theorem prodCharge_smul_le {γ γ' : ∀ R, G.Production R → ℝ≥0} {x x' : V → ℝ≥0∞} {c : ℝ≥0∞}
    (hcx : ∀ S, c * x S ≤ x' S) {T : V} {q : G.Production T} (hq : γ' T q = γ T q) :
    (γ T q : ℝ≥0∞) + c * ∑ S ∈ (G.mult T q).support, (G.mult T q S : ℝ≥0∞) * x S ≤
      G.prodCharge γ' x' q := by
  rw [prodCharge, hq, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun S _ => ?_)
  calc c * ((G.mult T q S : ℝ≥0∞) * x S) = (G.mult T q S : ℝ≥0∞) * (c * x S) := by ring
    _ ≤ _ := mul_le_mul_right (hcx S) _

/-- **The tangent bound at one production**: at a production `q` of `T` whose charge is held, for
`0 < c ≤ 1` and `x′ ≥ c·x`, with `P = P_x(q|T)`,
`c·m_q·x(T)/γ′_{x′}(q) + (1 − c)·P·γ(q)/γ_x(q) ≤ P`. Here `x` is finite at every rule, the share
`m_q` is finite and `γ_x(q)` is nonzero. -/
theorem mul_div_add_mul_le_pricingOutput {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x x' : V → ℝ≥0∞} {c : ℝ≥0∞} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hcx : ∀ S, c * x S ≤ x' S) (hx : ∀ S, x S ≠ ⊤) {T : V} {q : G.Production T}
    (hq : γ' T q = γ T q) (hmq : m T q ≠ ⊤) (h0 : G.prodCharge γ x q ≠ 0) :
    c * (m T q * x T / G.prodCharge γ' x' q) +
        (1 - c) * (G.pricingOutput γ m x T q * γ T q / G.prodCharge γ x q) ≤
      G.pricingOutput γ m x T q := by
  set B := ∑ S ∈ (G.mult T q).support, (G.mult T q S : ℝ≥0∞) * x S
  set a : ℝ≥0∞ := (γ T q : ℝ≥0∞)
  set M := m T q * x T
  have hg : G.prodCharge γ x q = a + B := rfl
  have hBt : B ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx S)
  have hMt : M ≠ ⊤ := ENNReal.mul_ne_top hmq (hx T)
  have hat : a ≠ ⊤ := ENNReal.coe_ne_top
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  have hd0 : a + c * B ≠ 0 := by
    intro h
    rw [add_eq_zero, mul_eq_zero] at h
    rw [hg, h.1, zero_add] at h0
    exact h.2.elim (fun h' => hc0.ne' h') h0
  have hdt : a + c * B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hat, ENNReal.mul_ne_top hct hBt⟩
  have hgt : a + B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hat, hBt⟩
  rw [hg] at h0
  rw [pricingOutput_apply, hg]
  calc c * (M / G.prodCharge γ' x' q) + (1 - c) * (M / (a + B) * a / (a + B))
      ≤ c * (M / (a + c * B)) + (1 - c) * (M / (a + B) * a / (a + B)) := by
        gcongr
        exact prodCharge_smul_le hcx hq
    _ ≤ M / (a + B) := by
        have h1t : c * (M / (a + c * B)) + (1 - c) * (M / (a + B) * a / (a + B)) ≠ ⊤ := by
          refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hct (ENNReal.div_ne_top hMt hd0),
            ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) ?_⟩
          exact ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.div_ne_top hMt h0) hat) h0
        rw [← ENNReal.toReal_le_toReal h1t (ENNReal.div_ne_top hMt h0)]
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top hct (ENNReal.div_ne_top hMt hd0))
          (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
            (ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.div_ne_top hMt h0) hat) h0))]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_add hat hBt,
          ENNReal.toReal_add hat (ENNReal.mul_ne_top hct hBt), ENNReal.toReal_sub_of_le hc1
            ENNReal.one_ne_top, ENNReal.toReal_one]
        have hc0' : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hct
        have hc1' : c.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using hc1)
        have ha' : 0 ≤ a.toReal := ENNReal.toReal_nonneg
        have hB' : 0 ≤ B.toReal := ENNReal.toReal_nonneg
        have hM' : 0 ≤ M.toReal := ENNReal.toReal_nonneg
        have hg' : 0 < a.toReal + B.toReal := by
          rw [← ENNReal.toReal_add hat hBt]
          exact ENNReal.toReal_pos h0 hgt
        have hd' : 0 < a.toReal + c.toReal * B.toReal := by
          rw [← ENNReal.toReal_mul, ← ENNReal.toReal_add hat (ENNReal.mul_ne_top hct hBt)]
          exact ENNReal.toReal_pos hd0 hdt
        have key : M.toReal / (a.toReal + B.toReal) -
            (c.toReal * (M.toReal / (a.toReal + c.toReal * B.toReal)) +
              (1 - c.toReal) * (M.toReal / (a.toReal + B.toReal) * a.toReal /
                (a.toReal + B.toReal))) =
            M.toReal * a.toReal * B.toReal * (1 - c.toReal) ^ 2 /
              ((a.toReal + c.toReal * B.toReal) * (a.toReal + B.toReal) ^ 2) := by
          have h1 : a.toReal + B.toReal * c.toReal ≠ 0 := by rw [mul_comm]; exact hd'.ne'
          have := hg'.ne'
          field_simp
          ring
        have : 0 ≤ M.toReal * a.toReal * B.toReal * (1 - c.toReal) ^ 2 /
            ((a.toReal + c.toReal * B.toReal) * (a.toReal + B.toReal) ^ 2) := by positivity
        linarith

/-- **The tangent bound at a rule**: at a rule `T` whose charges are held, at unnormalised shares,
for `x` finite at every rule, positive and fixed at `T`, `x′` fixed at `T` by the charged operator
at `γ'`, and `0 < c ≤ 1` with `x′ ≥ c·x`,
`c·x(T)/x′(T) + (1 − c)·Σ_q P_x(q|T)·γ(q)/γ_x(q) ≤ 1`. -/
theorem mul_div_add_mul_tsum_le_one {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞}
    {c : ℝ≥0∞} (hc0 : 0 < c) (hc1 : c ≤ 1) (hcx : ∀ S, c * x S ≤ x' S) (hx : ∀ S, x S ≠ ⊤)
    {T : V} (hpos : 0 < x T) (hfix : G.chargedPhiAtShares γ m x T = x T)
    (hfix' : G.chargedPhiAtShares γ' m x' T = x' T) (hq : ∀ q, γ' T q = γ T q) :
    c * (x T / x' T) +
        (1 - c) * ∑' q, G.pricingOutput γ m x T q * γ T q / G.prodCharge γ x q ≤ 1 := by
  have hsum : ∑' q, m T q / G.prodCharge γ' x' q = (x' T)⁻¹ := by
    rw [← hfix', chargedPhiAtShares_apply, inv_inv]
  have e : x T / x' T = ∑' q, m T q * x T / G.prodCharge γ' x' q := by
    rw [div_eq_mul_inv, ← hsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [mul_comm (m T q), mul_div_assoc]
  refine le_of_le_of_eq ?_ (tsum_pricingOutput hpos (hx T) hfix)
  rw [e, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun q => mul_div_add_mul_le_pricingOutput hc0 hc1 hcx hx (hq q)
    (hm T q).2 (prodCharge_ne_zero_of_fixed (hm T q).1.ne' hpos hfix)

/-- **Lowering one charge keeps the solved charge within a factor**: if `γ'` equals `γ` off a
production `p` of `R` and `0 < γ'(p) ≤ γ(p)`, then `r·Γ̄_γ ≤ Γ̄_{γ'} ≤ Γ̄_γ` at every rule, with
`r = γ'(p)/γ(p)`; any shares. -/
theorem smul_chargedLfp_le_of_charge_le {γ γ' : ∀ R, G.Production R → ℝ≥0}
    (m : ∀ R, G.Production R → ℝ≥0∞) {R : V} {p : G.Production R}
    (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q) (hR : ∀ q, q ≠ p → γ' R q = γ R q)
    (hle : γ' R p ≤ γ R p) (hpos' : 0 < γ' R p) :
    ((γ' R p / γ R p : ℝ≥0) : ℝ≥0∞) • G.chargedLfp γ m ≤ G.chargedLfp γ' m ∧
      G.chargedLfp γ' m ≤ G.chargedLfp γ m := by
  have hγp : 0 < γ R p := hpos'.trans_le hle
  have hr1 : γ' R p / γ R p ≤ 1 := (div_le_one hγp).mpr hle
  have hle' : ∀ T q, γ' T q ≤ γ T q := by
    intro T q
    by_cases hTR : T = R
    · subst hTR
      by_cases hq : q = p
      · subst hq; exact hle
      · exact (hR q hq).le
    · exact (hT T hTR q).le
  refine ⟨?_, chargedLfp_mono_charge hle' m⟩
  rw [← chargedLfp_smul γ m (div_pos hpos' hγp)]
  refine chargedLfp_mono_charge (fun T q => ?_) m
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hTR : T = R
  · subst hTR
    by_cases hq : q = p
    · subst hq; rw [div_mul_cancel₀ _ hγp.ne']
    · rw [hR q hq]; exact mul_le_of_le_one_left zero_le hr1
  · rw [hT T hTR q]; exact mul_le_of_le_one_left zero_le hr1

/-- **The least growth with a uniform gap**: at unnormalised shares, let `x` be a solved charge
with positive tangent margin `θ`, and `x′` a vector with `r·x ≤ x′ ≤ x` for some `r > 0`,
`x′(R) < x(R)`, fixed by the charged operator at every rule other than `R`. Then the growth
`c = x′(R)/x(R)` is the least, with a uniform gap: `c < c/(1 − (1 − c)·θ) ≤ x′(T)/x(T)` at every
rule `T ≠ R`. -/
theorem div_lt_div_of_fixed_of_ne {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hθ : 0 < G.tangentMargin γ m x) {r : ℝ≥0∞} (hr0 : 0 < r)
    (hrx : ∀ S, r * x S ≤ x' S) (hx'x : ∀ S, x' S ≤ x S) {R : V} (hstrict : x' R < x R)
    (hfix' : ∀ T, T ≠ R → G.chargedPhiAtShares γ m x' T = x' T) :
    x' R / x R < x' R / x R / (1 - (1 - x' R / x R) * G.tangentMargin γ m x) ∧
      ∀ T, T ≠ R → x' R / x R / (1 - (1 - x' R / x R) * G.tangentMargin γ m x) ≤ x' T / x T := by
  set θ := G.tangentMargin γ m x
  have hxt := hx.ne_top
  have hx0 : ∀ S, x S ≠ 0 := fun S => (hx.pos S).ne'
  have hx't : ∀ S, x' S ≠ ⊤ := fun S => ne_top_of_le_ne_top (hxt S) (hx'x S)
  have hx'pos : ∀ S, 0 < x' S := fun S =>
    (ENNReal.mul_pos hr0.ne' (hx0 S)).trans_le (hrx S)
  have hfix : ∀ S, G.chargedPhiAtShares γ m x S = x S := congrFun hx.fixed
  have hθ1 : θ ≤ 1 := (iInf_le _ R).trans (tsum_pricingOutput_mul_div_prodCharge_le_one hx R)
  -- the factor `1 - (1 - c)·θ` lies in `(0, 1)` for `0 < c < 1`
  have hD : ∀ c : ℝ≥0∞, 0 < c → c < 1 →
      1 - (1 - c) * θ ≠ 0 ∧ 1 - (1 - c) * θ < 1 ∧ (1 - c) * θ ≠ ⊤ := by
    intro c hc0 hc1
    refine ⟨(tsub_pos_of_lt ?_).ne', ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (mul_ne_zero (tsub_pos_of_lt hc1).ne' hθ.ne'), ENNReal.mul_ne_top
        (ENNReal.sub_ne_top ENNReal.one_ne_top) (ne_top_of_le_ne_top ENNReal.one_ne_top hθ1)⟩
    calc (1 - c) * θ ≤ (1 - c) * 1 := mul_le_mul_right hθ1 _
      _ = 1 - c := mul_one _
      _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc0.ne'
  have gap : ∀ c : ℝ≥0∞, 0 < c → c < 1 → c < c / (1 - (1 - c) * θ) := by
    intro c hc0 hc1
    obtain ⟨hD0, hD1, -⟩ := hD c hc0 hc1
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hD0) (Or.inl (ENNReal.sub_ne_top ENNReal.one_ne_top))]
    calc c * (1 - (1 - c) * θ) < c * 1 :=
          ENNReal.mul_lt_mul_right hc0.ne' (ne_top_of_lt hc1) hD1
      _ = c := mul_one c
  -- the bound at a rule other than `R`, for every admissible factor
  have bound : ∀ c : ℝ≥0∞, 0 < c → c < 1 → (∀ S, c * x S ≤ x' S) → ∀ T, T ≠ R →
      c / (1 - (1 - c) * θ) ≤ x' T / x T := by
    intro c hc0 hc1 hcx T hTR
    obtain ⟨-, -, hsθ⟩ := hD c hc0 hc1
    have key := mul_div_add_mul_tsum_le_one (γ' := γ) hm hc0 hc1.le hcx hxt (hx.pos T)
      (hfix T) (hfix' T hTR) fun _ => rfl
    have key' : c * (x T / x' T) + (1 - c) * θ ≤ 1 :=
      le_trans (add_le_add le_rfl (mul_le_mul_right (iInf_le _ T) _)) key
    have h1 := ENNReal.le_sub_of_add_le_right hsθ key'
    rw [← ENNReal.inv_div (a := x' T) (b := x T) (Or.inl (hxt T)) (Or.inl (hx0 T)),
      ← div_eq_mul_inv,
      ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.div_pos (hx'pos T).ne' (hxt T)).ne')
        (Or.inl (ENNReal.div_ne_top (hx't T) (hx0 T)))] at h1
    exact ENNReal.div_le_of_le_mul' h1
  -- the infimum of the growths
  set c := ⨅ S, x' S / x S
  have hcle : ∀ S, c ≤ x' S / x S := fun S => iInf_le _ S
  have hcx : ∀ S, c * x S ≤ x' S := fun S =>
    (ENNReal.le_div_iff_mul_le (Or.inl (hx0 S)) (Or.inl (hxt S))).mp (hcle S)
  have hc0 : 0 < c := hr0.trans_le (le_iInf fun S =>
    (ENNReal.le_div_iff_mul_le (Or.inl (hx0 S)) (Or.inl (hxt S))).mpr (hrx S))
  have hcR1 : x' R / x R < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (hx0 R)) (Or.inl (hxt R)), one_mul]
    exact hstrict
  have hc1 : c < 1 := (hcle R).trans_lt hcR1
  have hceq : c = x' R / x R := by
    refine le_antisymm (hcle R) (not_lt.mp fun hlt' => ?_)
    have : min (x' R / x R) (c / (1 - (1 - c) * θ)) ≤ c := le_iInf fun S => by
      by_cases hS : S = R
      · subst hS; exact min_le_left _ _
      · exact (min_le_right _ _).trans (bound c hc0 hc1 hcx S hS)
    exact (lt_min hlt' (gap c hc0 hc1)).not_ge this
  rw [← hceq]
  exact ⟨gap c hc0 hc1, bound c hc0 hc1 hcx⟩


/-- **The least growth bounds every growth**: at unnormalised shares, let `x` be a solved charge
with positive tangent margin, and `x′` a vector with `r·x ≤ x′ ≤ x` for some `r > 0`,
`x′(R) < x(R)`, fixed by the charged operator at every rule other than `R`. Then `c = x′(R)/x(R)`
lies in `(0, 1)` and `x′ ≥ c·x` at every rule. -/
theorem div_mul_le_of_fixed_of_ne {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hθ : 0 < G.tangentMargin γ m x) {r : ℝ≥0∞} (hr0 : 0 < r)
    (hrx : ∀ S, r * x S ≤ x' S) (hx'x : ∀ S, x' S ≤ x S) {R : V} (hstrict : x' R < x R)
    (hfix' : ∀ T, T ≠ R → G.chargedPhiAtShares γ m x' T = x' T) :
    0 < x' R / x R ∧ x' R / x R < 1 ∧ ∀ S, x' R / x R * x S ≤ x' S := by
  obtain ⟨hgap, hbound⟩ := div_lt_div_of_fixed_of_ne hm hx hθ hr0 hrx hx'x hstrict hfix'
  refine ⟨ENNReal.div_pos ((ENNReal.mul_pos hr0.ne' (hx.pos R).ne').trans_le (hrx R)).ne'
    (hx.ne_top R), ?_, fun S => ?_⟩
  · rw [ENNReal.div_lt_iff (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R)), one_mul]
    exact hstrict
  · refine (ENNReal.le_div_iff_mul_le (Or.inl (hx.pos S).ne') (Or.inl (hx.ne_top S))).mp ?_
    by_cases hS : S = R
    · subst hS; exact le_rfl
    · exact hgap.le.trans (hbound S hS)

/-- **Self-compensation of the solved charge**: lower the charge of one production `p` of `R`
(`γ'` equal to `γ` off `p`, `0 < γ'(p) < γ(p)`), at unnormalised shares, where `Γ̄_γ` is a solved
charge with positive tangent margin `θ`. Then the growth `c = Γ̄_{γ'}(R)/Γ̄_γ(R)` of `R` is the
smallest growth with a uniform gap: every other rule `T` has
`c < c/(1 − (1 − c)·θ) ≤ Γ̄_{γ'}(T)/Γ̄_γ(T)`. -/
theorem chargedLfp_div_lt_of_charge_lt {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {R : V}
    {p : G.Production R} (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q)
    (hR : ∀ q, q ≠ p → γ' R q = γ R q) (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m)) :
    G.chargedLfp γ' m R / G.chargedLfp γ m R <
        G.chargedLfp γ' m R / G.chargedLfp γ m R /
          (1 - (1 - G.chargedLfp γ' m R / G.chargedLfp γ m R) *
            G.tangentMargin γ m (G.chargedLfp γ m)) ∧
      ∀ T, T ≠ R →
        G.chargedLfp γ' m R / G.chargedLfp γ m R /
            (1 - (1 - G.chargedLfp γ' m R / G.chargedLfp γ m R) *
              G.tangentMargin γ m (G.chargedLfp γ m)) ≤
          G.chargedLfp γ' m T / G.chargedLfp γ m T := by
  obtain ⟨hrx, hx'x⟩ := smul_chargedLfp_le_of_charge_le m hT hR hlt.le hpos'
  have hle' : ∀ T q, γ' T q ≤ γ T q := by
    intro T q
    by_cases hTR : T = R
    · subst hTR
      by_cases hq : q = p
      · subst hq; exact hlt.le
      · exact (hR q hq).le
    · exact (hT T hTR q).le
  refine div_lt_div_of_fixed_of_ne hm hx hθ
    (ENNReal.coe_pos.mpr (div_pos hpos' (hpos'.trans hlt))) (fun S => hrx S) hx'x
    (chargedLfp_lt_of_charge_lt hle' hm hlt hx.ne_top (hx.pos R)) fun T hTR => ?_
  have hpc : ∀ q : G.Production T, G.prodCharge γ (G.chargedLfp γ' m) q =
      G.prodCharge γ' (G.chargedLfp γ' m) q := fun q => by
    rw [prodCharge, prodCharge, hT T hTR q]
  rw [chargedPhiAtShares_apply]
  simp_rw [hpc]
  exact congrFun (chargedPhiAtShares_chargedLfp γ' m) T

/-- **A production whose charge is held loses probability when its rule grows least**: at a
production `q` of `R` with `γ'(q) = γ(q)`, if `x′ ≥ c·x` at every rule and `x′(R) = c·x(R)` with
`0 < c ≤ 1`, then `P_{x′}(q|R) ≤ P_x(q|R)` (pricing outputs at `γ'` and at `γ`, the same shares).
Here `x` is finite at every rule and `γ_x(q)` is nonzero. -/
theorem pricingOutput_le_of_mul_le {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x x' : V → ℝ≥0∞} {c : ℝ≥0∞} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hcx : ∀ S, c * x S ≤ x' S) (hx : ∀ S, x S ≠ ⊤) {R : V} (hcR : x' R = c * x R)
    {q : G.Production R} (hq : γ' R q = γ R q)
    (h0 : G.prodCharge γ x q ≠ 0) :
    G.pricingOutput γ' m x' R q ≤ G.pricingOutput γ m x R q := by
  set B := ∑ S ∈ (G.mult R q).support, (G.mult R q S : ℝ≥0∞) * x S
  set a : ℝ≥0∞ := (γ R q : ℝ≥0∞)
  have hg : G.prodCharge γ x q = a + B := rfl
  have hBt : B ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx S)
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  have hat : a ≠ ⊤ := ENNReal.coe_ne_top
  have hd0 : a + c * B ≠ 0 := by
    intro h
    rw [add_eq_zero, mul_eq_zero] at h
    rw [hg, h.1, zero_add] at h0
    exact h.2.elim (fun h' => hc0.ne' h') h0
  rw [hg] at h0
  rw [pricingOutput_apply, pricingOutput_apply, hg, hcR]
  calc m R q * (c * x R) / G.prodCharge γ' x' q ≤ m R q * (c * x R) / (a + c * B) :=
        ENNReal.div_le_div_left (prodCharge_smul_le hcx hq) _
    _ = c * (m R q * x R) / (a + c * B) := by ring_nf
    _ ≤ m R q * x R / (a + B) := by
        rw [ENNReal.div_le_iff hd0 (ENNReal.add_ne_top.mpr ⟨hat, ENNReal.mul_ne_top hct hBt⟩),
          div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl h0)
            (Or.inl (ENNReal.add_ne_top.mpr ⟨hat, hBt⟩))]
        calc c * (m R q * x R) * (a + B) = m R q * x R * (c * a + c * B) := by ring
          _ ≤ m R q * x R * (a + c * B) := by
              gcongr
              exact mul_le_of_le_one_left zero_le hc1

/-- **Strictly, at a positive charge**: at a production `q` of `R` with `γ'(q) = γ(q) > 0` and
`0 < m_q < ∞`, if `x′ ≥ c·x` at every rule, `x′(R) = c·x(R)` with `c < 1`, and `x` is finite at
every rule and positive at `R`, then `P_{x′}(q|R) < P_x(q|R)`. -/
theorem pricingOutput_lt_of_mul_le {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x x' : V → ℝ≥0∞} {c : ℝ≥0∞} (hc1 : c < 1)
    (hcx : ∀ S, c * x S ≤ x' S) (hx : ∀ S, x S ≠ ⊤) {R : V} (hpos : 0 < x R)
    (hcR : x' R = c * x R) {q : G.Production R} (hq : γ' R q = γ R q) (hγq : 0 < γ R q)
    (hm : 0 < m R q) (hmq : m R q ≠ ⊤) :
    G.pricingOutput γ' m x' R q < G.pricingOutput γ m x R q := by
  set B := ∑ S ∈ (G.mult R q).support, (G.mult R q S : ℝ≥0∞) * x S
  set a : ℝ≥0∞ := (γ R q : ℝ≥0∞)
  have hg : G.prodCharge γ x q = a + B := rfl
  have ha0 : a ≠ 0 := ENNReal.coe_ne_zero.mpr hγq.ne'
  have hBt : B ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx S)
  have hct : c ≠ ⊤ := ne_top_of_lt hc1
  have hat : a ≠ ⊤ := ENNReal.coe_ne_top
  have hM0 : m R q * x R ≠ 0 := mul_ne_zero hm.ne' hpos.ne'
  have hMt : m R q * x R ≠ ⊤ := ENNReal.mul_ne_top hmq (hx R)
  have hd0 : a + c * B ≠ 0 := fun h => ha0 (add_eq_zero.mp h).1
  have h0 : a + B ≠ 0 := fun h => ha0 (add_eq_zero.mp h).1
  rw [pricingOutput_apply, pricingOutput_apply, hg, hcR]
  calc m R q * (c * x R) / G.prodCharge γ' x' q ≤ m R q * (c * x R) / (a + c * B) :=
        ENNReal.div_le_div_left (prodCharge_smul_le hcx hq) _
    _ = c * (m R q * x R) / (a + c * B) := by ring_nf
    _ < m R q * x R / (a + B) := by
        rw [ENNReal.div_lt_iff (Or.inl hd0) (Or.inl (ENNReal.add_ne_top.mpr
          ⟨hat, ENNReal.mul_ne_top hct hBt⟩)), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
          ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl (ENNReal.add_ne_top.mpr ⟨hat, hBt⟩))]
        calc c * (m R q * x R) * (a + B) = m R q * x R * (c * a + c * B) := by ring
          _ < m R q * x R * (a + c * B) := by
              refine ENNReal.mul_lt_mul_right hM0 hMt ?_
              refine ENNReal.add_lt_add_right (ENNReal.mul_ne_top hct hBt) ?_
              calc c * a < 1 * a := ENNReal.mul_lt_mul_left ha0 hat hc1
                _ = a := one_mul a

/-- **The growth of the rule of a cheaper production is the least growth**: lower the charge of one
production `p` of `R` (`γ'` equal to `γ` off `p`, `0 < γ'(p) < γ(p)`) at unnormalised shares, where
`Γ̄_γ` is a solved charge with positive tangent margin; then `c = Γ̄_{γ'}(R)/Γ̄_γ(R)` lies in
`(0, 1)` and `Γ̄_{γ'} ≥ c·Γ̄_γ` at every rule. -/
theorem mul_chargedLfp_le_of_charge_lt {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {R : V}
    {p : G.Production R} (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q)
    (hR : ∀ q, q ≠ p → γ' R q = γ R q) (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m)) :
    0 < G.chargedLfp γ' m R / G.chargedLfp γ m R ∧
      G.chargedLfp γ' m R / G.chargedLfp γ m R < 1 ∧
      ∀ S, G.chargedLfp γ' m R / G.chargedLfp γ m R *
        G.chargedLfp γ m S ≤ G.chargedLfp γ' m S := by
  obtain ⟨hgap, hbound⟩ := chargedLfp_div_lt_of_charge_lt hm hT hR hlt hpos' hx hθ
  obtain ⟨hrx, -⟩ := smul_chargedLfp_le_of_charge_le m hT hR hlt.le hpos'
  have hle' : ∀ T q, γ' T q ≤ γ T q := fun T q => by
    by_cases hTR : T = R
    · subst hTR
      by_cases hq : q = p
      · subst hq; exact hlt.le
      · exact (hR q hq).le
    · exact (hT T hTR q).le
  have hr0 : (0 : ℝ≥0∞) < ((γ' R p / γ R p : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (div_pos hpos' (hpos'.trans hlt))
  refine ⟨ENNReal.div_pos ((ENNReal.mul_pos hr0.ne' (hx.pos R).ne').trans_le (hrx R)).ne'
    (hx.ne_top R), ?_, fun S => ?_⟩
  · rw [ENNReal.div_lt_iff (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R)), one_mul]
    exact chargedLfp_lt_of_charge_lt hle' hm hlt hx.ne_top (hx.pos R)
  · refine (ENNReal.le_div_iff_mul_le (Or.inl (hx.pos S).ne') (Or.inl (hx.ne_top S))).mp ?_
    by_cases hS : S = R
    · subst hS; exact le_rfl
    · exact hgap.le.trans (hbound S hS)

/-- **Every rival of a cheaper production is drawn less**: lower the charge of one production
`p` of `R` (`γ'` equal to `γ` off `p`, `0 < γ'(p) < γ(p)`) at unnormalised shares, where `Γ̄_γ` is a
solved charge with positive tangent margin; then every other production `q` of `R` with
`γ(q) > 0` has a smaller pricing output, `P_{Γ̄_{γ'}}(q|R) < P_{Γ̄_γ}(q|R)`. -/
theorem pricingOutput_lt_of_charge_lt_of_ne {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {R : V}
    {p : G.Production R} (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q)
    (hR : ∀ q, q ≠ p → γ' R q = γ R q) (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m)) {q : G.Production R}
    (hqp : q ≠ p) (hγq : 0 < γ R q) :
    G.pricingOutput γ' m (G.chargedLfp γ' m) R q <
      G.pricingOutput γ m (G.chargedLfp γ m) R q := by
  obtain ⟨-, hc1, hcx⟩ := mul_chargedLfp_le_of_charge_lt hm hT hR hlt hpos' hx hθ
  refine pricingOutput_lt_of_mul_le hc1 hcx hx.ne_top (hx.pos R) ?_ (hR q hqp) hγq (hm R q).1
    (hm R q).2
  rw [ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]

/-- **A cheaper production is drawn more often**: lower the charge of one production `p` of `R`
(`γ'` equal to `γ` off `p`, `0 < γ'(p) < γ(p)`) at unnormalised shares, where `Γ̄_γ` is a solved
charge with positive tangent margin; if `R` has another production of positive charge, then
`P_{Γ̄_γ}(p|R) < P_{Γ̄_{γ'}}(p|R)`. -/
theorem pricingOutput_lt_of_charge_lt {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {R : V}
    {p : G.Production R} (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q)
    (hR : ∀ q, q ≠ p → γ' R q = γ R q) (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p)
    (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    (hθ : 0 < G.tangentMargin γ m (G.chargedLfp γ m)) {q₀ : G.Production R}
    (hq₀ : q₀ ≠ p) (hγq₀ : 0 < γ R q₀) :
    G.pricingOutput γ m (G.chargedLfp γ m) R p <
      G.pricingOutput γ' m (G.chargedLfp γ' m) R p := by
  obtain ⟨hc0, hc1, hcx⟩ := mul_chargedLfp_le_of_charge_lt hm hT hR hlt hpos' hx hθ
  set x := G.chargedLfp γ m
  set x' := G.chargedLfp γ' m
  have hcR : x' R = x' R / x R * x R := by
    rw [ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]
  have hx'pos : 0 < x' R := by
    rw [hcR]; exact ENNReal.mul_pos hc0.ne' (hx.pos R).ne'
  have hx't : x' R ≠ ⊤ := by
    rw [hcR]; exact ENNReal.mul_ne_top (ne_top_of_lt hc1) (hx.ne_top R)
  by_contra hcon
  have hle : ∀ q, G.pricingOutput γ' m x' R q ≤ G.pricingOutput γ m x R q := fun q => by
    by_cases hq : q = p
    · subst hq; exact not_lt.mp hcon
    · exact pricingOutput_le_of_mul_le hc0 hc1.le hcx hx.ne_top hcR (hR q hq)
        (prodCharge_ne_zero_of_fixed (hm R q).1.ne' (hx.pos R) (congrFun hx.fixed R))
  have hlt' := ENNReal.tsum_lt_tsum (i := q₀) (by
      rw [tsum_pricingOutput hx'pos hx't
        (congrFun (chargedPhiAtShares_chargedLfp γ' m) R)]
      exact ENNReal.one_ne_top) hle
    (pricingOutput_lt_of_mul_le hc1 hcx hx.ne_top (hx.pos R) hcR (hR q₀ hq₀) hγq₀ (hm R q₀).1
      (hm R q₀).2)
  rw [tsum_pricingOutput hx'pos hx't (congrFun (chargedPhiAtShares_chargedLfp γ' m) R),
    tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)] at hlt'
  exact lt_irrefl 1 hlt'

/-! ### Where the tangent margin is positive -/

/-- **On finitely many rules the tangent margin is positive**: at unnormalised shares and a solved
charge `x`, if every rule has a production of positive charge, then `θ_x > 0` (it is a minimum of
finitely many positive row sums). Positive charges give the hypothesis; so does the positive rule
floor (RF). -/
theorem tangentMargin_pos_of_finite [Finite V] {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hγ : ∀ T, ∃ q : G.Production T, 0 < γ T q) :
    0 < G.tangentMargin γ m x := by
  have hrow : ∀ T, 0 < ∑' q, G.pricingOutput γ m x T q * γ T q / G.prodCharge γ x q := by
    intro T
    obtain ⟨q, hq⟩ := hγ T
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum q)
    exact ENNReal.div_pos (mul_ne_zero (pricingOutput_pos (hm T q).1 (hx.pos T) hx.ne_top).ne'
      (ENNReal.coe_ne_zero.mpr hq.ne')) (prodCharge_ne_top γ hx.ne_top q)
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [tangentMargin, iInf_of_empty]
  · obtain ⟨T, hT⟩ := exists_eq_ciInf_of_finite (f := fun T =>
      ∑' q, G.pricingOutput γ m x T q * γ T q / G.prodCharge γ x q)
    rw [tangentMargin, ← hT]
    exact hrow T

/-- **Under a charge floor a bounded-charge profile has positive tangent margin**: `θ > 0` at
its least fixed point, from `θ ≥ γ_min/sup Γ̄_sp`. -/
theorem tangentMargin_pos_of_mem_boundedChargeProfiles {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.boundedChargeProfiles γ) :
    0 < G.tangentMargin γ m (G.chargedLfp γ m) :=
  (ENNReal.div_pos ((hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne' hm.2.ne).trans_le
    (leastCharge_div_le_tangentMargin hfl hm)

/-- **Self-compensation on finitely many rules**: on a skeleton with finitely many rules (each
possibly with infinitely many productions), at a positive charge `γ` and unnormalised shares with a
solved charge `Γ̄_γ`, lower the charge of one production `p` of `R` (`γ'` equal to `γ` off `p`,
`0 < γ'(p) < γ(p)`). Then with `c = Γ̄_{γ'}(R)/Γ̄_γ(R)` and `θ` the tangent margin,
`c < c/(1 − (1 − c)·θ) ≤ Γ̄_{γ'}(T)/Γ̄_γ(T)` at every rule `T ≠ R`, every other production of `R`
is drawn less, and `p` is drawn more when `R` has another production. -/
theorem selfCompensation_of_finite [Finite V] {γ γ' : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hγ : G.IsPositiveCharge γ) (hx : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {R : V}
    {p : G.Production R} (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q)
    (hR : ∀ q, q ≠ p → γ' R q = γ R q) (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p) :
    (G.chargedLfp γ' m R / G.chargedLfp γ m R <
        G.chargedLfp γ' m R / G.chargedLfp γ m R /
          (1 - (1 - G.chargedLfp γ' m R / G.chargedLfp γ m R) *
            G.tangentMargin γ m (G.chargedLfp γ m)) ∧
      ∀ T, T ≠ R →
        G.chargedLfp γ' m R / G.chargedLfp γ m R /
            (1 - (1 - G.chargedLfp γ' m R / G.chargedLfp γ m R) *
              G.tangentMargin γ m (G.chargedLfp γ m)) ≤
          G.chargedLfp γ' m T / G.chargedLfp γ m T) ∧
      (∀ q, q ≠ p → G.pricingOutput γ' m (G.chargedLfp γ' m) R q <
        G.pricingOutput γ m (G.chargedLfp γ m) R q) ∧
      ((∃ q₀, q₀ ≠ p) → G.pricingOutput γ m (G.chargedLfp γ m) R p <
        G.pricingOutput γ' m (G.chargedLfp γ' m) R p) := by
  have hθ := tangentMargin_pos_of_finite hm hx fun T => ⟨(G.nonempty T).some, hγ T _⟩
  exact ⟨chargedLfp_div_lt_of_charge_lt hm hT hR hlt hpos' hx hθ,
    fun q hq => pricingOutput_lt_of_charge_lt_of_ne hm hT hR hlt hpos' hx hθ hq (hγ R q),
    fun ⟨q₀, hq₀⟩ => pricingOutput_lt_of_charge_lt hm hT hR hlt hpos' hx hθ hq₀ (hγ R q₀)⟩

/-- **Self-compensation at a bounded-charge profile**: on any countable skeleton under a charge
floor, at a share profile of bounded solved charge, lower the charge of one production `p` of `R`
(`γ'` equal to `γ` off `p`, `0 < γ'(p) < γ(p)`). Then with `c = Γ̄_{γ'}(R)/Γ̄_γ(R)` and `θ` the
tangent margin, `c < c/(1 − (1 − c)·θ) ≤ Γ̄_{γ'}(T)/Γ̄_γ(T)` at every rule `T ≠ R`, every other
production of `R` is drawn less, and `p` is drawn more when `R` has another production. -/
theorem selfCompensation_of_mem_boundedChargeProfiles {γ γ' : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : m ∈ G.boundedChargeProfiles γ) {R : V} {p : G.Production R}
    (hT : ∀ T, T ≠ R → ∀ q, γ' T q = γ T q)
    (hR : ∀ q, q ≠ p → γ' R q = γ R q) (hlt : γ' R p < γ R p) (hpos' : 0 < γ' R p) :
    (G.chargedLfp γ' m R / G.chargedLfp γ m R <
        G.chargedLfp γ' m R / G.chargedLfp γ m R /
          (1 - (1 - G.chargedLfp γ' m R / G.chargedLfp γ m R) *
            G.tangentMargin γ m (G.chargedLfp γ m)) ∧
      ∀ T, T ≠ R →
        G.chargedLfp γ' m R / G.chargedLfp γ m R /
            (1 - (1 - G.chargedLfp γ' m R / G.chargedLfp γ m R) *
              G.tangentMargin γ m (G.chargedLfp γ m)) ≤
          G.chargedLfp γ' m T / G.chargedLfp γ m T) ∧
      (∀ q, q ≠ p → G.pricingOutput γ' m (G.chargedLfp γ' m) R q <
        G.pricingOutput γ m (G.chargedLfp γ m) R q) ∧
      ((∃ q₀, q₀ ≠ p) → G.pricingOutput γ m (G.chargedLfp γ m) R p <
        G.pricingOutput γ' m (G.chargedLfp γ' m) R p) := by
  have hθ := tangentMargin_pos_of_mem_boundedChargeProfiles hfl hm
  have hx := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  have hmu := hm.1.1
  obtain ⟨c, hc, hcle⟩ := hfl
  exact ⟨chargedLfp_div_lt_of_charge_lt hmu hT hR hlt hpos' hx hθ,
    fun q hq => pricingOutput_lt_of_charge_lt_of_ne hmu hT hR hlt hpos' hx hθ hq
      (hc.trans_le (hcle R q)),
    fun ⟨q₀, hq₀⟩ => pricingOutput_lt_of_charge_lt hmu hT hR hlt hpos' hx hθ hq₀
      (hc.trans_le (hcle R q₀))⟩

end CountableSkeleton

end PricedGrammars
