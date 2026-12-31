/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.TangentCalculus
import PricedGrammars.Countable.MeanMatrixCauchySchwarz

/-!
# The secant map of a pair of solved charges

On a countable skeleton (any number of references in a production, a rule referred to several
times, rules that return, any number of productions at a rule), at a positive charge `γ` and
unnormalised shares `m`, take two vectors `x`, `x'`. The *secant row* of the pair is
`q(p|R) = m_p·(x(R)/γ_x(p))·(x'(R)/γ_{x'}(p))`, symmetric in `x` and `x'`; the *secant map* of the
pair is its mean matrix `M(R,S) = Σ_p q(p|R)·c_p(S)` and the *secant constant* its charge per node
`τ(R) = Σ_p q(p|R)·γ(p)`. At `x' = x` a fixed point of the charged operator the secant map and
constant are the tangent map and constant at `x`.

When `x` and `x'` are both solved charges, both solve the one affine equation `y = τ + M y`. When
`x` is the least fixed point `Γ̄` of the charged operator and `Γ̄` is a solved charge, the powers of
the secant map dissipate `Γ̄`, so `Γ̄` is the potential `Σ_k M^k τ` and every solved charge `x'` is
`Γ̄` plus its harmonic part under the secant map of the pair `(Γ̄, x')`: `x'` agrees with `Γ̄` at a
rule exactly when that harmonic part vanishes there. Between two arbitrary solved charges, both
are the common potential `Σ_k M^k τ` plus their own harmonic part under the secant map of the pair.

## Main definitions

* `PricedGrammars.CountableSkeleton.secantRow` — the secant row of a pair of vectors.
* `PricedGrammars.CountableSkeleton.secantMap` — the secant map of the pair (its mean matrix).
* `PricedGrammars.CountableSkeleton.secantConst` — the secant constant (its charge per node).

## Main results

* `PricedGrammars.CountableSkeleton.secantRow_comm`, `secantMap_comm`, `secantConst_comm` — the
  three objects are symmetric in the pair; `secantMap_self_eq_tangentMap`,
  `secantConst_self_eq_tangentConst` — at `x' = x` a fixed point of the charged operator they are
  the tangent map and the tangent constant at `x`.
* `PricedGrammars.CountableSkeleton.secantConst_add_secantMap_smul` — the secant identity: for two
  solved charges `x`, `x'` (no order) `τ + M x' = x'`; with the symmetry also `τ + M x = x`.
* `PricedGrammars.CountableSkeleton.tendsto_secantMap_pow_smul_chargedLfp` — for unnormalised
  shares, the least fixed point a solved charge and `x'` any solved charge, the powers of the
  secant map of `(Γ̄, x')` applied to `Γ̄` tend to zero at every rule.
* `PricedGrammars.CountableSkeleton.chargedLfp_add_harmonicPart_secantMap` — under the same
  hypotheses, `Γ̄ = Σ_k M^k τ` and `Γ̄ + (harmonic part of x' under M) = x'`.
* `PricedGrammars.CountableSkeleton.eq_chargedLfp_iff_harmonicPart_secantMap_eq_zero` — `x'(R)`
  equals `Γ̄(R)` exactly when the harmonic part of `x'` under the secant map vanishes at `R`.
* `PricedGrammars.CountableSkeleton.le_chargedLfp_add_secantMap_pow_smul` — the inequality half:
  `x'(R) ≤ Γ̄(R) + (M^n x')(R)` at every power `n`.
* `PricedGrammars.CountableSkeleton.potential_add_harmonicPart_secantMap_pair` — for ANY two
  solved charges, each is `Σ_k M^k τ` plus its own harmonic part under the secant map of the pair.

## Modeling decisions

* Vectors and rows are in `[0, ∞]`; a solved charge is `CountableSkeleton.IsSolvedCharge` (finite,
  positive and fixed at every rule). The least fixed point is the order-theoretic one,
  `CountableSkeleton.chargedLfp`; no use is made of the iterates from zero reaching it.
* The secant objects are defined at every pair of vectors; the theorems carry their hypotheses.
* The harmonic part and the potential are those of `NonnegKernel` (`NonnegKernel.harmonicPart`,
  the decreasing limit of `M^n x'`; `NonnegKernel.potential`, the series `Σ_k M^k τ`).

## Scope

* The decomposition with harmonic part zero for the lower vector needs the lower vector to be the
  least fixed point and the least fixed point to be a solved charge; nothing is said where the
  least fixed point is infinite or zero at some rule.
* Between two solved charges neither of which is the least, the harmonic part of the lower one
  is not treated here; this module does not say when it vanishes.
* Which solved charges exist (for instance the greatest fixed point under a floor) is not treated
  here; the statements hold for every solved charge `x'` there is.

## Tags

secant map, secant identity, least fixed point, harmonic part, potential, Riesz decomposition,
uniqueness of the solved charge, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-- **The secant row** of a pair of vectors `(x, x')`: at a production `p` of a rule `R`,
`m_p·(x(R)/γ_x(p))·(x'(R)/γ_{x'}(p))`. The quotients are those of `[0, ∞]`, where `0/0 = 0`,
`∞/∞ = 0` and `a/0 = ∞` at `a ≠ 0`. -/
def secantRow (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x x' : V → ℝ≥0∞) : ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => m R p * (x R / G.prodCharge γ x p) * (x' R / G.prodCharge γ x' p)

/-- **The secant map of the pair** `(x, x')`: the mean matrix of the secant row,
`M(R,S) = Σ_p q(p|R)·c_p(S)`. At `x' = x` a fixed point it is the tangent map at `x`
(`secantMap_self_eq_tangentMap`). -/
def secantMap (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x x' : V → ℝ≥0∞) : NonnegKernel V :=
  G.meanMatrix (G.secantRow γ m x x')

/-- **The secant constant of the pair** `(x, x')`: the charge per node of the secant row,
`τ(R) = Σ_p q(p|R)·γ(p)`. -/
def secantConst (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x x' : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  G.chargePerNode γ (G.secantRow γ m x x')

variable {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- The secant row does not depend on the order of the pair. -/
theorem secantRow_comm (x x' : V → ℝ≥0∞) : G.secantRow γ m x x' = G.secantRow γ m x' x := by
  funext R p
  simp only [secantRow]
  ring

/-- The secant map does not depend on the order of the pair. -/
theorem secantMap_comm (x x' : V → ℝ≥0∞) : G.secantMap γ m x x' = G.secantMap γ m x' x := by
  rw [secantMap, secantMap, secantRow_comm]

/-- The constant of the secant map does not depend on the order of the pair. -/
theorem secantConst_comm (x x' : V → ℝ≥0∞) :
    G.secantConst γ m x x' = G.secantConst γ m x' x := by
  rw [secantConst, secantConst, secantRow_comm]

/-- At `x' = x` the secant row is `m_p·(x(R)/γ_x(p))²`. -/
theorem secantRow_self (x : V → ℝ≥0∞) (R : V) (p : G.Production R) :
    G.secantRow γ m x x R p = m R p * (x R / G.prodCharge γ x p) ^ 2 := by
  simp only [secantRow]
  ring

/-- At a fixed point `x` of the charged operator the secant map of `(x, x)` is the tangent map at
`x`. -/
theorem secantMap_self_eq_tangentMap {x : V → ℝ≥0∞} (hfix : G.chargedPhiAtShares γ m x = x) :
    G.secantMap γ m x x = G.tangentMap γ m x := by
  rw [secantMap, tangentMap, hfix]
  congr 1
  funext R p
  simp only [secantRow, div_eq_mul_inv, ENNReal.inv_pow]
  ring

/-- At a fixed point `x` of the charged operator the secant constant of `(x, x)` is the tangent
constant at `x`. -/
theorem secantConst_self_eq_tangentConst {x : V → ℝ≥0∞}
    (hfix : G.chargedPhiAtShares γ m x = x) :
    G.secantConst γ m x x = G.tangentConst γ m x := by
  rw [secantConst, tangentConst, hfix]
  congr 1
  funext R p
  simp only [secantRow, div_eq_mul_inv, ENNReal.inv_pow]
  ring

/-- **The secant identity**: for two solved charges `x`, `x'` (no order assumed), `τ + M x' = x'`
with `M`, `τ` the secant map and constant of the pair. Here `γ` is a positive charge. -/
theorem secantConst_add_secantMap_smul (hγ : G.IsPositiveCharge γ) {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') :
    G.secantConst γ m x x' + G.secantMap γ m x x' • x' = x' := by
  funext R
  have hg0 : ∀ p : G.Production R, G.prodCharge γ x' p ≠ 0 := fun p =>
    (prodCharge_pos x' (hγ R p)).ne'
  have hgt : ∀ p : G.Production R, G.prodCharge γ x' p ≠ ⊤ := fun p =>
    prodCharge_ne_top γ hx'.ne_top p
  have hrow : ∀ p : G.Production R,
      G.secantRow γ m x x' R p * G.prodCharge γ x' p = G.pricingOutput γ m x R p * x' R := by
    intro p
    simp only [secantRow, pricingOutput_apply, div_eq_mul_inv]
    calc m R p * (x R * (G.prodCharge γ x p)⁻¹) * (x' R * (G.prodCharge γ x' p)⁻¹) *
          G.prodCharge γ x' p
        = m R p * x R * (G.prodCharge γ x p)⁻¹ * x' R *
          ((G.prodCharge γ x' p)⁻¹ * G.prodCharge γ x' p) := by ring
      _ = m R p * x R * (G.prodCharge γ x p)⁻¹ * x' R := by
          rw [ENNReal.inv_mul_cancel (hg0 p) (hgt p), mul_one]
  calc (G.secantConst γ m x x' + G.secantMap γ m x x' • x') R
      = ∑' p, G.secantRow γ m x x' R p * γ R p +
          ∑' S, (∑' p, G.secantRow γ m x x' R p * G.mult R p S) * x' S := rfl
    _ = ∑' p, G.secantRow γ m x x' R p * γ R p +
          ∑' p, G.secantRow γ m x x' R p * ∑' S, (G.mult R p S : ℝ≥0∞) * x' S := by
        congr 1
        simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun p => tsum_congr fun S => ?_
        ring
    _ = ∑' p, G.secantRow γ m x x' R p * G.prodCharge γ x' p := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun p => ?_
        rw [prodCharge_eq_tsum, mul_add]
    _ = ∑' p, G.pricingOutput γ m x R p * x' R := tsum_congr hrow
    _ = x' R := by
        rw [ENNReal.tsum_mul_right, tsum_pricingOutput (hx.pos R) (hx.ne_top R)
          (congrFun hx.fixed R), one_mul]

/-- **The powers of the secant map of `(Γ̄, x')` dissipate the least fixed point**: if the least
fixed point `Γ̄` is a solved charge and `x'` is any solved charge, `(M^n Γ̄)(R) → 0` at every rule,
by a Cauchy–Schwarz comparison with the tangent maps at `Γ̄` and at `x'`. Here `γ` is a positive
charge and `m` unnormalised shares. -/
theorem tendsto_secantMap_pow_smul_chargedLfp (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') (R : V) :
    Tendsto (fun n => (G.secantMap γ m (G.chargedLfp γ m) x' ^ n • G.chargedLfp γ m) R)
      atTop (𝓝 0) := by
  set Γ := G.chargedLfp γ m with hΓdef
  have hΓfix : G.chargedPhiAtShares γ m Γ = Γ := chargedPhiAtShares_chargedLfp γ m
  have hQ : ∀ R (p : G.Production R), ∃ ρ : ℝ≥0∞, ρ ≠ 0 ∧ ρ ≠ ⊤ ∧
      G.secantRow γ m Γ x' R p * ρ ≤
        G.chargedPhiAtShares γ m Γ R ^ 2 * (m R p / G.prodCharge γ Γ p ^ 2) ∧
      G.secantRow γ m Γ x' R p * ρ⁻¹ ≤
        G.chargedPhiAtShares γ m x' R ^ 2 * (m R p / G.prodCharge γ x' p ^ 2) := by
    intro R p
    have ga0 : G.prodCharge γ Γ p ≠ 0 := (prodCharge_pos Γ (hγ R p)).ne'
    have gat : G.prodCharge γ Γ p ≠ ⊤ := prodCharge_ne_top γ hΓ.ne_top p
    have gb0 : G.prodCharge γ x' p ≠ 0 := (prodCharge_pos x' (hγ R p)).ne'
    have gbt : G.prodCharge γ x' p ≠ ⊤ := prodCharge_ne_top γ hx'.ne_top p
    set a := Γ R / G.prodCharge γ Γ p with ha
    set b := x' R / G.prodCharge γ x' p with hb
    have a0 : a ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(hΓ.pos R).ne', gat⟩
    have at' : a ≠ ⊤ := ENNReal.div_ne_top (hΓ.ne_top R) ga0
    have b0 : b ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(hx'.pos R).ne', gbt⟩
    have bt : b ≠ ⊤ := ENNReal.div_ne_top (hx'.ne_top R) gb0
    refine ⟨a * b⁻¹, mul_ne_zero a0 (ENNReal.inv_ne_zero.mpr bt),
      ENNReal.mul_ne_top at' (ENNReal.inv_ne_top.mpr b0), le_of_eq ?_, le_of_eq ?_⟩
    · rw [congrFun hΓfix R]
      have e : Γ R ^ 2 * (m R p / G.prodCharge γ Γ p ^ 2) = m R p * a ^ 2 := by
        rw [ha]; simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
      rw [e]
      calc G.secantRow γ m Γ x' R p * (a * b⁻¹) = m R p * a ^ 2 * (b * b⁻¹) := by
            simp only [secantRow, ← ha, ← hb]; ring
        _ = m R p * a ^ 2 := by rw [ENNReal.mul_inv_cancel b0 bt, mul_one]
    · rw [congrFun hx'.fixed R]
      have e : x' R ^ 2 * (m R p / G.prodCharge γ x' p ^ 2) = m R p * b ^ 2 := by
        rw [hb]; simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]; ring
      rw [e, ENNReal.mul_inv (Or.inl a0) (Or.inl at'), inv_inv]
      calc G.secantRow γ m Γ x' R p * (a⁻¹ * b) = m R p * b ^ 2 * (a * a⁻¹) := by
            simp only [secantRow, ← ha, ← hb]; ring
        _ = m R p * b ^ 2 := by rw [ENNReal.mul_inv_cancel a0 at', mul_one]
  have hle : Γ ≤ x' := OrderHom.lfp_le_fixed _ hx'.fixed
  have hself : G.tangentConst γ m x' + G.tangentMap γ m x' • x' = x' := by
    have h := tangentAffine_self (γ := γ) hm (y := x')
      (fun R => by rw [congrFun hx'.fixed R]; exact hx'.ne_top R)
    rwa [hx'.fixed, tangentAffine_apply] at h
  have hexc : NonnegKernel.IsExcessive (G.tangentMap γ m x') x' :=
    NonnegKernel.isExcessive_of_eq hself.symm
  have hb : ∀ n, (G.tangentMap γ m x' ^ n • Γ) R ≤ x' R := fun n =>
    calc (G.tangentMap γ m x' ^ n • Γ) R ≤ (G.tangentMap γ m x' ^ n • x') R :=
          NonnegKernel.smul_mono_right _ hle R
      _ ≤ x' R := by
          have := hexc.antitone_pow_smul (Nat.zero_le n) R
          simpa using this
  have hJ := tendsto_solverJacobian_pow_smul_chargedLfp (γ := γ) hm hΓ.ne_top R
  rw [ENNReal.tendsto_nhds_zero] at hJ ⊢
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun n => hεt ▸ le_top
  have X0 : x' R ≠ 0 := (hx'.pos R).ne'
  have Xt : x' R ≠ ⊤ := hx'.ne_top R
  set t := x' R * ε⁻¹ with ht
  have t0 : t ≠ 0 := mul_ne_zero X0 (ENNReal.inv_ne_zero.mpr hεt)
  have tt : t ≠ ⊤ := ENNReal.mul_ne_top Xt (ENNReal.inv_ne_top.mpr hε.ne')
  have htX : t⁻¹ * x' R = ε := by
    rw [ht, ENNReal.mul_inv (Or.inl X0) (Or.inl Xt), inv_inv]
    calc (x' R)⁻¹ * ε * x' R = ε * ((x' R)⁻¹ * x' R) := by ring
      _ = ε := by rw [ENNReal.inv_mul_cancel X0 Xt, mul_one]
  have hε' : 0 < ε * t⁻¹ := ENNReal.mul_pos hε.ne' (ENNReal.inv_ne_zero.mpr tt)
  filter_upwards [hJ (ε * t⁻¹) hε'] with n hn
  have h2 := two_mul_meanMatrix_pow_smul_le _ _ (G.secantRow γ m Γ x') hQ Γ n t0 tt R
  have h3 : t * (G.solverJacobian γ m ^ n • Γ) R ≤ ε := by
    calc t * (G.solverJacobian γ m ^ n • Γ) R ≤ t * (ε * t⁻¹) := by gcongr
      _ = ε * (t * t⁻¹) := by ring
      _ = ε := by rw [ENNReal.mul_inv_cancel t0 tt, mul_one]
  have h4 : t⁻¹ * (G.tangentMap γ m x' ^ n • Γ) R ≤ ε := by
    calc t⁻¹ * (G.tangentMap γ m x' ^ n • Γ) R ≤ t⁻¹ * x' R := by gcongr; exact hb n
      _ = ε := htX
  have h5 : 2 * (G.secantMap γ m Γ x' ^ n • Γ) R ≤ 2 * ε := by
    calc 2 * (G.secantMap γ m Γ x' ^ n • Γ) R ≤ ε + ε := h2.trans (add_le_add h3 h4)
      _ = 2 * ε := (two_mul ε).symm
  have h6 : (2 : ℝ≥0∞)⁻¹ * (2 * (G.secantMap γ m Γ x' ^ n • Γ) R) ≤ 2⁻¹ * (2 * ε) := by
    gcongr
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
    one_mul] at h6

/-- **The gap is the harmonic part under the secant map**: if the least fixed point `Γ̄` is a solved
charge, then for EVERY solved charge `x'`, `Γ̄` is the potential `Σ_k M^k τ` of the secant constant
of `(Γ̄, x')` and `Γ̄ + (harmonic part of x' under the secant map of the pair) = x'`. Here `γ` is a
positive charge and `m` unnormalised shares. -/
theorem chargedLfp_add_harmonicPart_secantMap (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') :
    G.chargedLfp γ m =
        (G.secantMap γ m (G.chargedLfp γ m) x').potential
          (G.secantConst γ m (G.chargedLfp γ m) x') ∧
      G.chargedLfp γ m +
        (G.secantMap γ m (G.chargedLfp γ m) x').harmonicPart x' = x' := by
  set Γ := G.chargedLfp γ m
  have h1 : x' = G.secantConst γ m Γ x' + G.secantMap γ m Γ x' • x' :=
    (secantConst_add_secantMap_smul hγ hΓ hx').symm
  have h2 : Γ = G.secantConst γ m Γ x' + G.secantMap γ m Γ x' • Γ := by
    have h := secantConst_add_secantMap_smul hγ hx' hΓ
    rw [secantConst_comm, secantMap_comm] at h
    exact h.symm
  have hzero : (G.secantMap γ m Γ x').harmonicPart Γ = 0 :=
    (NonnegKernel.harmonicPart_eq_zero_iff_tendsto (NonnegKernel.isExcessive_of_eq h2)).mpr
      (tendsto_secantMap_pow_smul_chargedLfp hγ hm hΓ hx')
  have hpot : Γ = (G.secantMap γ m Γ x').potential (G.secantConst γ m Γ x') :=
    (NonnegKernel.harmonicPart_eq_zero_iff_eq_potential h2 hΓ.ne_top).mp hzero
  refine ⟨hpot, ?_⟩
  have h3 := NonnegKernel.potential_add_harmonicPart h1
  rwa [← hpot] at h3

/-- **Equality at a rule exactly when the harmonic part vanishes there**: if the least fixed point
`Γ̄` is a solved charge, then for every solved charge `x'`, `x'(R) = Γ̄(R)` iff the harmonic part of
`x'` under the secant map of `(Γ̄, x')` vanishes at `R`. Here `γ` is a positive charge and `m`
unnormalised shares. -/
theorem eq_chargedLfp_iff_harmonicPart_secantMap_eq_zero (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') (R : V) :
    x' R = G.chargedLfp γ m R ↔
      (G.secantMap γ m (G.chargedLfp γ m) x').harmonicPart x' R = 0 := by
  have h := congrFun (chargedLfp_add_harmonicPart_secantMap hγ hm hΓ hx').2 R
  rw [Pi.add_apply] at h
  constructor
  · intro he
    rw [he] at h
    have h' : G.chargedLfp γ m R +
        (G.secantMap γ m (G.chargedLfp γ m) x').harmonicPart x' R =
          G.chargedLfp γ m R + 0 := by rw [h, add_zero]
    exact (ENNReal.add_right_inj (hΓ.ne_top R)).mp h'
  · intro h0
    rw [h0, add_zero] at h
    exact h.symm

/-- **The inequality half**: if the least fixed point `Γ̄` is a solved charge, then for every solved
charge `x'`, every rule and every power `n`, `x'(R) ≤ Γ̄(R) + (M^n x')(R)` with `M` the secant map
of `(Γ̄, x')`. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem le_chargedLfp_add_secantMap_pow_smul (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m))
    {x' : V → ℝ≥0∞} (hx' : G.IsSolvedCharge γ m x') (n : ℕ) (R : V) :
    x' R ≤ G.chargedLfp γ m R + (G.secantMap γ m (G.chargedLfp γ m) x' ^ n • x') R := by
  have h := congrFun (chargedLfp_add_harmonicPart_secantMap hγ hm hΓ hx').2 R
  rw [Pi.add_apply] at h
  rw [← h]
  gcongr
  exact NonnegKernel.harmonicPart_le_pow_smul _ x' n R

/-- **Two solved charges, no order assumed: one potential under both.** With `M`, `τ` the secant map
and constant of `(x, x')`: `Σ_k M^k τ + (harmonic part of x) = x` and `Σ_k M^k τ + (harmonic part of
x') = x'`. Here `γ` is a positive charge. -/
theorem potential_add_harmonicPart_secantMap_pair (hγ : G.IsPositiveCharge γ)
    {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') :
    (G.secantMap γ m x x').potential (G.secantConst γ m x x') +
        (G.secantMap γ m x x').harmonicPart x = x ∧
      (G.secantMap γ m x x').potential (G.secantConst γ m x x') +
        (G.secantMap γ m x x').harmonicPart x' = x' := by
  have h1 : x' = G.secantConst γ m x x' + G.secantMap γ m x x' • x' :=
    (secantConst_add_secantMap_smul hγ hx hx').symm
  have h2 : x = G.secantConst γ m x x' + G.secantMap γ m x x' • x := by
    have h := secantConst_add_secantMap_smul hγ hx' hx
    rw [secantConst_comm, secantMap_comm] at h
    exact h.symm
  exact ⟨NonnegKernel.potential_add_harmonicPart h2, NonnegKernel.potential_add_harmonicPart h1⟩

end CountableSkeleton

end PricedGrammars
