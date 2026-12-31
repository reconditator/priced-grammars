/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# Share without probability: phantom productions and the phantoms' share

At a fixed point `x ∈ [0, ∞]^V` of the charged operator, a production whose production charge
`γ_x(p)` is `∞` — it references a rule where `x` is infinite — is a *phantom*: at a rule where `x`
is finite it keeps its share but is priced at probability `0`. The *phantoms' share* `dft(R)` is the
total share of the phantoms at `R`. This module proves the identity `d_x + M_x x + dft ⊙ x = ms ⊙ x`
at every rule where `x` is fixed and positive, its reading as the three fates of the spine (stop,
phantom, move), the decomposition of `x` on the finite rules into the law's expected charge, the
potential of the phantoms and the harmonic part, and the two faces of a phantom's term (`0` in the
value at `x`, `m_p Γ̄_m(R)` along the iterates from `0`).

## Main definitions

* `CountableSkeleton.IsPhantom` — `γ_x(p) = ∞`.
* `CountableSkeleton.phantomShare` — `dft(R) = Σ_{p phantom} m_p`.

## Main results

* `CountableSkeleton.isPhantom_iff` — a production is a phantom at `x` iff it references a rule
  where `x = ∞`; no hypothesis.
* `CountableSkeleton.pricingOutput_eq_zero_of_isPhantom` — a phantom is priced at probability
  `0`; no hypothesis.
* `CountableSkeleton.pow_meanMatrix_pricingOutput_eq_zero` — from a rule where `x` is finite the
  powers of the mean matrix at `x` never reach a rule where `x` is infinite.
* `CountableSkeleton.chargePerNode_add_meanMatrix_smul_add_phantomShare` — the identity
  `d_x(R) + (M_x x)(R) + dft(R)·x(R) = ms_R(m)·x(R)` at a rule where `x` is fixed and positive,
  at unnormalised shares; `..._of_isClosedShareProfile` is the form
  `d_x + M_x x + dft ⊙ x = x` at share scale one.
* `CountableSkeleton.spineKilling_add_tsum_spineKernel_add_phantomShare` — at unnormalised shares of
  share scale one, at a rule where `x` is fixed, positive and finite: the spine stops with
  probability `d_x(R)/x(R)`, picks a phantom with probability `dft(R)`, and moves with the rest.
* `CountableSkeleton.eq_potential_add_potential_add_harmonicPart` — at a profile and a fixed point
  positive at every rule, on the rules where it is finite,
  `x = Σ_k M_x^k d_x + Σ_k M_x^k(dft ⊙ x) + lim_n M_x^n x`.
* `CountableSkeleton.phantomShare_chargedLfp` — on a productive skeleton at
  unnormalised shares the least fixed point has no phantom.
* `CountableSkeleton.tendsto_pricingOutput_iterate_mul_prodCharge` — under the positive rule floor
  (RF), at a positive charge and unnormalised shares, along the iterates `x_n = Φ_m^n(0)` the term
  `P_{x_n}(p|R)·γ_{x_n}(p)` of every production tends to `m_p Γ̄_m(R)`, phantoms included.

## Modeling decisions

* **A phantom is read at the vector.** `IsPhantom γ x p` is `γ_x(p) = ⊤` at any vector `x`; with
  `ENNReal`'s `0 · ⊤ = 0` the phantom's reference contributes nothing to `M_x x`, the convention of
  the charged operator.
* **The phantoms' share at unnormalised shares** is the series of their shares in `[0, ∞]`; at a
  profile it lies in `[0, 1]`.
* **Rules of infinite value.** The identity is stated at every rule where `x` is fixed and
  positive, infinite values included, where both sides are then read in `[0, ∞]`; the
  decomposition and the spine are asserted at the rules where `x` is finite, from which the mean
  matrix never reaches an infinite one.

## Scope

The two instances of the identity (a mask read with the production count kept; the inlining onto a
finite core rule set) and its form at the wall are not treated here. The phantom witness is in
`PricedGrammars/Witness/CountablePhantomShareWitness.lean`.

## Tags

countable skeleton, phantom production, phantoms' share, spine, harmonic part, potential
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- A production is a **phantom** at a vector `x` when its production charge `γ_x(p)` is `∞`. -/
def IsPhantom (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞) {R : V} (p : G.Production R) :
    Prop :=
  G.prodCharge γ x p = ⊤

open Classical in
/-- **The phantoms' share** `dft(R) = Σ_{p phantom} m_p` at a vector `x`: the total share of
the phantom productions of `R`. -/
def phantomShare (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p, if G.IsPhantom γ x p then m R p else 0

variable {G} {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **A phantom references a rule of infinite value**: `γ_x(p) = ∞` iff `x(S) = ∞` at some rule
`S` that `p` references. -/
theorem isPhantom_iff (x : V → ℝ≥0∞) {R : V} (p : G.Production R) :
    G.IsPhantom γ x p ↔ ∃ S, G.mult R p S ≠ 0 ∧ x S = ⊤ := by
  simp only [IsPhantom, prodCharge, ENNReal.add_eq_top, ENNReal.coe_ne_top, false_or,
    ENNReal.sum_eq_top, ENNReal.mul_eq_top, Finsupp.mem_support_iff, ne_eq,
    ENNReal.natCast_ne_top, false_and, Nat.cast_eq_zero, or_false, and_self_left]

/-- **A phantom is priced at probability zero.** -/
theorem pricingOutput_eq_zero_of_isPhantom {x : V → ℝ≥0∞} {R : V} {p : G.Production R}
    (hp : G.IsPhantom γ x p) :
    G.pricingOutput γ m x R p = 0 := by
  rw [pricingOutput_apply, show G.prodCharge γ x p = ⊤ from hp, ENNReal.div_top]

/-- At a rule where `x` is fixed and positive, at unnormalised shares, each production's
term `P_x(p|R)·γ_x(p)` plus its phantom share times `x(R)` is `m_p·x(R)`. -/
theorem pricingOutput_mul_prodCharge_add_ite (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    {R : V} (hfix : G.chargedPhiAtShares γ m x R = x R) (hpos : 0 < x R)
    (p : G.Production R) [Decidable (G.IsPhantom γ x p)] :
    G.pricingOutput γ m x R p * G.prodCharge γ x p +
        (if G.IsPhantom γ x p then m R p else 0) * x R = m R p * x R := by
  by_cases hp : G.IsPhantom γ x p
  · rw [pricingOutput_eq_zero_of_isPhantom hp, zero_mul, zero_add, if_pos hp]
  · rw [if_neg hp, zero_mul, add_zero, pricingOutput_apply]
    have hne : G.prodCharge γ x p ≠ 0 := by
      intro h0
      have hsum : ∑' q, m R q / G.prodCharge γ x q = ⊤ := top_le_iff.mp
        ((ENNReal.div_zero (hm R p).1.ne').symm.trans_le (h0 ▸ ENNReal.le_tsum p))
      rw [chargedPhiAtShares_apply, hsum, ENNReal.inv_top] at hfix
      exact hpos.ne' hfix.symm
    exact ENNReal.div_mul_cancel hne hp

/-- **The phantoms' share identity**: at a rule where `x` is fixed and positive, at
unnormalised shares, `d_x(R) + (M_x x)(R) + dft(R)·x(R) = ms_R(m)·x(R)`. -/
theorem chargePerNode_add_meanMatrix_smul_add_phantomShare (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} {R : V} (hfix : G.chargedPhiAtShares γ m x R = x R) (hpos : 0 < x R) :
    G.chargePerNode γ (G.pricingOutput γ m x) R + (G.meanMatrix (G.pricingOutput γ m x) • x) R +
        G.phantomShare γ m x R * x R = G.shareScale m R * x R := by
  classical
  rw [← Pi.add_apply, chargePerNode_add_meanMatrix_smul_apply, phantomShare,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add, shareScale_apply, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun p => by
    convert pricingOutput_mul_prodCharge_add_ite hm hfix hpos p

/-- **The phantoms' share identity at share scale one**: `d_x(R) + (M_x x)(R) + dft(R)·x(R) = x(R)`
at a rule where `x` is fixed and positive. Here `m` is a vector of unnormalised shares. -/
theorem chargePerNode_add_meanMatrix_smul_add_phantomShare_of_isClosedShareProfile
    (hm : G.IsUnnormalizedShares m) (hs : G.IsClosedShareProfile m) {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ m x R = x R) (hpos : 0 < x R) :
    G.chargePerNode γ (G.pricingOutput γ m x) R + (G.meanMatrix (G.pricingOutput γ m x) • x) R +
        G.phantomShare γ m x R * x R = x R := by
  rw [chargePerNode_add_meanMatrix_smul_add_phantomShare hm hfix hpos, hs R, one_mul]

/-- **The spine's three fates**: at unnormalised shares of share scale one, at a rule where `x` is
fixed, positive and finite, the spine at `x` stops with probability `d_x(R)/x(R)`, moves to `S` with
probability `𝔎_x(R,S)`, and picks a phantom with probability `dft(R)`; the three add up to one. -/
theorem spineKilling_add_tsum_spineKernel_add_phantomShare (hm : G.IsUnnormalizedShares m)
    (hs : G.IsClosedShareProfile m) {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ m x R = x R) (hpos : 0 < x R) (hxt : x R ≠ ⊤) :
    G.spineKilling γ m x R + ∑' S, G.spineKernel γ m x R S + G.phantomShare γ m x R = 1 := by
  have h := chargePerNode_add_meanMatrix_smul_add_phantomShare_of_isClosedShareProfile hm hs
    hfix hpos
  rw [spineKilling, spineKernel, NonnegKernel.tsum_doobTransform]
  rw [← ENNReal.mul_div_cancel_right (a := G.phantomShare γ m x R) hpos.ne' hxt,
    ENNReal.div_add_div_same, ENNReal.div_add_div_same, h, ENNReal.div_self hpos.ne' hxt]

/-! ### The decomposition on the finite rules -/

/-- The mean matrix at `x` does not reach a rule where `x` is infinite: `M_x(R,S) = 0` when
`x(S) = ∞` (every production referencing `S` is a phantom). -/
theorem meanMatrix_pricingOutput_eq_zero {x : V → ℝ≥0∞} (R : V) {S : V} (hS : x S = ⊤) :
    G.meanMatrix (G.pricingOutput γ m x) R S = 0 := by
  rw [meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.mpr fun p => ?_
  by_cases hp : G.mult R p S = 0
  · rw [hp, Nat.cast_zero, mul_zero]
  · rw [pricingOutput_eq_zero_of_isPhantom ((isPhantom_iff x p).mpr ⟨S, hp, hS⟩), zero_mul]

/-- The powers of the mean matrix at `x` do not reach a rule where `x` is infinite from a rule
where it is finite. -/
theorem pow_meanMatrix_pricingOutput_eq_zero {x : V → ℝ≥0∞} (n : ℕ)
    {R S : V} (hR : x R ≠ ⊤) (hS : x S = ⊤) :
    (G.meanMatrix (G.pricingOutput γ m x) ^ n) R S = 0 := by
  induction n generalizing S with
  | zero =>
    rw [pow_zero]
    exact NonnegKernel.one_apply_of_ne fun h => hR (h ▸ hS)
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply]
    refine ENNReal.tsum_eq_zero.mpr fun T => ?_
    by_cases hT : x T = ⊤
    · rw [ih hT, zero_mul]
    · rw [meanMatrix_pricingOutput_eq_zero T hS, mul_zero]

/-- The potential of the mean matrix at `x`, read at a rule where `x` is finite, depends only on
the values at the rules where `x` is finite. -/
theorem potential_meanMatrix_pricingOutput_congr {x e e' : V → ℝ≥0∞}
    (he : ∀ S, x S ≠ ⊤ → e S = e' S) {R : V} (hR : x R ≠ ⊤) :
    (G.meanMatrix (G.pricingOutput γ m x)).potential e R =
      (G.meanMatrix (G.pricingOutput γ m x)).potential e' R := by
  simp only [NonnegKernel.potential_apply, NonnegKernel.smul_apply]
  refine tsum_congr fun n => tsum_congr fun S => ?_
  by_cases hS : x S = ⊤
  · rw [pow_meanMatrix_pricingOutput_eq_zero n hR hS, zero_mul, zero_mul]
  · rw [he S hS]

/-- **The decomposition on the finite rules**: at unnormalised shares of share scale one and a
fixed point `x` positive at every rule, at every rule where `x` is finite,
`x = Σ_k M_x^k d_x + Σ_k M_x^k(dft ⊙ x) + 𝔥`, with `𝔥 = lim_n M_x^n x` the harmonic part: the
law's expected charge, the potential of the phantoms and the harmonic part. -/
theorem eq_potential_add_potential_add_harmonicPart (hm : G.IsUnnormalizedShares m)
    (hs : G.IsClosedShareProfile m) {x : V → ℝ≥0∞} (hfix : G.chargedPhiAtShares γ m x = x)
    (hpos : ∀ R, 0 < x R) {R : V} (hR : x R ≠ ⊤) :
    x R = G.expectedCharge γ (G.pricingOutput γ m x) R +
      (G.meanMatrix (G.pricingOutput γ m x)).potential
        (fun S => G.phantomShare γ m x S * x S) R + G.harmonicPart γ m x R := by
  classical
  set K := G.meanMatrix (G.pricingOutput γ m x)
  set d := G.chargePerNode γ (G.pricingOutput γ m x)
  set e : V → ℝ≥0∞ := fun S => if x S = ⊤ then ⊤ else d S + G.phantomShare γ m x S * x S
  have hx : x = e + K • x := by
    funext S
    simp only [Pi.add_apply, e]
    split_ifs with hS
    · rw [hS, top_add]
    · have h := chargePerNode_add_meanMatrix_smul_add_phantomShare_of_isClosedShareProfile
        (γ := γ) hm hs (congrFun hfix S) (hpos S)
      rw [add_right_comm] at h
      exact h.symm
  have hdec := congrFun (NonnegKernel.potential_add_harmonicPart hx) R
  rw [Pi.add_apply] at hdec
  have hcongr : K.potential e R =
      K.potential (d + fun S => G.phantomShare γ m x S * x S) R :=
    potential_meanMatrix_pricingOutput_congr
      (fun S hS => by simp only [e, if_neg hS, Pi.add_apply]) hR
  have hadd : K.potential (d + fun S => G.phantomShare γ m x S * x S) R =
      K.potential d R + K.potential (fun S => G.phantomShare γ m x S * x S) R := by
    simp only [NonnegKernel.potential_apply, smul_add, Pi.add_apply]
    exact ENNReal.tsum_add
  rw [hcongr, hadd] at hdec
  rw [expectedCharge, harmonicPart]
  exact hdec.symm

/-! ### The least fixed point; the iterates -/

/-- **On a productive skeleton the least fixed point has no phantom**: at unnormalised shares,
`dft = 0` at `Γ̄_m`. -/
theorem phantomShare_chargedLfp (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) (R : V) :
    G.phantomShare γ m (G.chargedLfp γ m) R = 0 := by
  classical
  refine ENNReal.tsum_eq_zero.mpr fun p => if_neg ?_
  exact prodCharge_ne_top γ (fun S => ((chargedLfp_le_structuralBound_of_isProductive
    γ hm (hG S)).1.trans_lt (structuralBound_lt_top γ hm (hG S))).ne) p

/-- The iterates of the charged operator from `0` are finite at every rule, at unnormalised shares
(positive and finite). -/
theorem iterate_zero_ne_top (hm : G.IsUnnormalizedShares m) (n : ℕ) (R : V) :
    (G.chargedPhiAtShares γ m)^[n] 0 R ≠ ⊤ := by
  induction n generalizing R with
  | zero => exact ENNReal.zero_ne_top
  | succ n ih =>
    obtain ⟨p⟩ := G.nonempty R
    rw [Function.iterate_succ_apply']
    exact ne_top_of_le_ne_top (ENNReal.div_ne_top (prodCharge_ne_top γ ih p) (hm R p).1.ne')
      (chargedPhiAtShares_apply_le_prodCharge_div γ _ (hm R p).1.ne' (hm R p).2)

/-- **A phantom's term along the iterates from `0`**: under the positive rule floor (RF), at a
positive charge and unnormalised shares, `P_{x_n}(p|R)·γ_{x_n}(p) → m_p Γ̄_m(R)` for `x_n =
Φ_m^n(0)`, for every production — at a phantom of `Γ̄_m` too, whose term at `Γ̄_m` itself is `0·∞`.
-/
theorem tendsto_pricingOutput_iterate_mul_prodCharge (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) {R : V}
    (p : G.Production R) :
    Tendsto (fun n => G.pricingOutput γ m ((G.chargedPhiAtShares γ m)^[n] 0) R p *
      G.prodCharge γ ((G.chargedPhiAtShares γ m)^[n] 0) p) atTop
      (𝓝 (m R p * G.chargedLfp γ m R)) := by
  have h : ∀ n, G.pricingOutput γ m ((G.chargedPhiAtShares γ m)^[n] 0) R p *
      G.prodCharge γ ((G.chargedPhiAtShares γ m)^[n] 0) p =
      m R p * (G.chargedPhiAtShares γ m)^[n] 0 R := fun n => by
    rw [pricingOutput_apply]
    exact ENNReal.div_mul_cancel (prodCharge_pos _ (hγ R p)).ne'
      (prodCharge_ne_top γ (iterate_zero_ne_top hm n) p)
  simp_rw [h]
  exact ENNReal.Tendsto.const_mul (tendsto_iterate_zero_chargedLfp hRF R)
    (Or.inr (hm R p).2)

end CountableSkeleton

end PricedGrammars

end
