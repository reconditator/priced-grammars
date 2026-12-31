/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.WalkSkeleton

/-!
# Scaled solved charges and walks with a geometric charge

Two general facts behind the walk witnesses.

* No proper multiple of a solved charge is a fixed point: at a charge positive on every
  production and unnormalised shares, if `x` is a solved charge and `c·x` is fixed for some
  `0 < c ≤ 1`, then `c = 1`: at `c·x` every production still carries its full charge, more than
  the fraction `c` of it that a fixed point `c·x` could pay.
* On a walk grammar whose productions, shifts and shares do not depend on the level, a charge that
  is geometric along the levels, `γ_n = a·γ_{n+1}`, makes the least fixed point geometric when
  `a ≠ 0`: `Γ̄(n) = a·Γ̄(n+1)`. The shifted and scaled vector `n ↦ a·x(n+1)` is priced like `x` one
  level up.

The least fixed point `min(1, b/a)` of the binary branching map `s ↦ b + a·s²` with `a + b = 1` and
`a > 0`, used by the witnesses beside these facts, is `ENNReal.lfp_add_mul_sq_eq_min`
(`PricedGrammars/Classical/Order/FixedPointCertificates.lean`).

## Main results

* `CountableSkeleton.IsSolvedCharge.eq_one_of_chargedPhiAtShares_smul_eq` — the scaling rigidity
  above; hypotheses: a nonempty rule type, a charge positive on every production, unnormalised
  shares.
* `CountableSkeleton.chargedPhiAtShares_apply_eq_of_tsum_pricingOutput_eq_one` — a pricing output
  summing to one over a row makes `x` fixed at that rule; no other hypothesis.
* `CountableSkeleton.walk_chargedPhiAtShares_shift` — on a level-independent walk, for a charge
  with `γ_n = a·γ_{n+k}` (`a ≠ 0`), `Φ(n ↦ a·x(n+k))(n) = a·Φ(x)(n+k)`; no other hypothesis.
* `CountableSkeleton.walk_chargedLfp_eq_mul_succ` — under `γ_n = a·γ_{n+1}` (`a ≠ 0`),
  `Γ̄(n) = a·Γ̄(n+1)` at every level; no other hypothesis.

## Modeling decisions

* **Level-independent walks** are `CountableSkeleton.walk (fun _ => ι) (fun _ => c)` with shares
  `fun _ => s`: one production type, one shift multiset per production and one share per production
  at every level; only the charge may vary with the level.
* **The least fixed point is compared, not computed.** The geometric relation is obtained from the
  fact that the shifted and scaled least fixed point is again a fixed point, in both directions.

## Scope

The scaling rigidity needs a nonempty rule type; it does not say that a solved charge is the least
fixed point. The walk statement needs the productions, shifts and shares to be the same at every
level; it does not compute `Γ̄(0)`. Nothing here is a statement about local rates or recurrence of
walks.

## Tags

countable skeleton, walk grammar, geometric charge, translation invariance, least fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### No proper multiple of a solved charge is fixed -/

section Scaling

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **No proper multiple of a solved charge is a fixed point**: at a charge positive on every
production and unnormalised shares, if `x` is a solved charge and `c·x` is a fixed point with
`0 < c ≤ 1`, then `c = 1`. -/
theorem IsSolvedCharge.eq_one_of_chargedPhiAtShares_smul_eq [Nonempty V]
    (hx : G.IsSolvedCharge γ m x) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c ≤ 1)
    (hfix : G.chargedPhiAtShares γ m (c • x) = c • x) : c = 1 := by
  by_contra hne
  have hlt : c < 1 := lt_of_le_of_ne hc1 hne
  have hctop : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  obtain R : V := Classical.arbitrary V
  obtain ⟨p⟩ := G.nonempty R
  have hsum : ∀ q : G.Production R, G.prodCharge γ (c • x) q =
      γ R q + c * ∑ S ∈ (G.mult R q).support, (G.mult R q S : ℝ≥0∞) * x S := fun q => by
    rw [prodCharge, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  have hsumtop : ∀ q : G.Production R,
      c * ∑ S ∈ (G.mult R q).support, (G.mult R q S : ℝ≥0∞) * x S ≠ ⊤ := fun q =>
    ENNReal.mul_ne_top hctop (ENNReal.sum_ne_top.mpr fun S _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx.ne_top S))
  have hle : ∀ q : G.Production R, c * G.prodCharge γ x q ≤ G.prodCharge γ (c • x) q :=
    fun q => by
      rw [hsum, prodCharge, mul_add]
      gcongr
      calc c * (γ R q : ℝ≥0∞) ≤ 1 * γ R q := by gcongr
        _ = γ R q := one_mul _
  have hlt' : c * G.prodCharge γ x p < G.prodCharge γ (c • x) p := by
    rw [hsum, prodCharge, mul_add]
    refine ENNReal.add_lt_add_right (hsumtop p) ?_
    calc c * (γ R p : ℝ≥0∞) < 1 * γ R p :=
          ENNReal.mul_lt_mul_left (ENNReal.coe_pos.mpr (hγ R p)).ne' ENNReal.coe_ne_top hlt
      _ = γ R p := one_mul _
  have hfinR : ∑' q, m R q / G.prodCharge γ x q = (x R)⁻¹ := by
    rw [← congrFun hx.fixed R, chargedPhiAtShares_apply, inv_inv]
  have hg : ∀ q : G.Production R,
      m R q / (c * G.prodCharge γ x q) = c⁻¹ * (m R q / G.prodCharge γ x q) := fun q => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
    ring
  have hgsum : ∑' q, m R q / (c * G.prodCharge γ x q) = c⁻¹ * (x R)⁻¹ := by
    simp_rw [hg]
    rw [ENNReal.tsum_mul_left, hfinR]
  have hgtop : c⁻¹ * (x R)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0) (ENNReal.inv_ne_top.mpr (hx.pos R).ne')
  have hstrict : ∑' q, m R q / G.prodCharge γ (c • x) q < c⁻¹ * (x R)⁻¹ := by
    rw [← hgsum]
    refine ENNReal.tsum_lt_tsum (i := p) ?_ (fun q => ENNReal.div_le_div_left (hle q) _) ?_
    · exact ne_top_of_le_ne_top (hgsum ▸ hgtop)
        (ENNReal.tsum_le_tsum fun q => ENNReal.div_le_div_left (hle q) _)
    · refine ENNReal.div_lt_div_left (hm R p).1.ne' (hm R p).2 ?_ |>.trans_le' le_rfl
      exact hlt'
  have hR := congrFun hfix R
  rw [chargedPhiAtShares_apply, Pi.smul_apply, smul_eq_mul] at hR
  have hinv := ENNReal.inv_lt_inv.mpr hstrict
  rw [hR, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hctop))
    (Or.inl (ENNReal.inv_ne_top.mpr hc0)), inv_inv, inv_inv] at hinv
  exact lt_irrefl _ hinv

/-- **A proper output makes a fixed point**: if the pricing output at `x` sums to one over the row
of `R`, then `Φ_m(x)(R) = x(R)` (if `x` is fixed at every rule and every row of the output sums to
one, then `x` is a solved charge, `CountableSkeleton.isSolvedCharge_of_tsum_pricingOutput_eq_one`).
-/
theorem chargedPhiAtShares_apply_eq_of_tsum_pricingOutput_eq_one {R : V}
    (h1 : ∑' p, G.pricingOutput γ m x R p = 1) :
    G.chargedPhiAtShares γ m x R = x R := by
  have hsum : (∑' p, m R p / G.prodCharge γ x p) * x R = 1 := by
    rw [← ENNReal.tsum_mul_right, ← h1]
    refine tsum_congr fun p => ?_
    rw [pricingOutput_apply, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [chargedPhiAtShares_apply, ENNReal.eq_inv_of_mul_eq_one_left hsum, inv_inv]

end Scaling

/-! ### Walks with a geometric charge -/

section Walk

variable {ι : Type*} [Countable ι] [Nonempty ι] {c : ι → ℤ →₀ ℕ}

/-- **The shifted and scaled vector is priced one level up**: on a walk whose productions, shifts
and shares do not depend on the level, at a charge with `γ_n = a·γ_{n+k}` for every level `n`, with
`a ≠ 0`, `Φ(n ↦ a·x(n+k))(n) = a·Φ(x)(n+k)`. -/
theorem walk_chargedPhiAtShares_shift (γ : ∀ _ : ℤ, ι → ℝ≥0) (s : ι → ℝ≥0∞) (x : ℤ → ℝ≥0∞)
    {k : ℤ} {a : ℝ≥0} (ha : a ≠ 0) (hγ : ∀ n p, γ n p = a * γ (n + k) p) (n : ℤ) :
    (walk (fun _ => ι) fun _ => c).chargedPhiAtShares γ (fun _ => s)
        (fun j => a * x (j + k)) n =
      a * (walk (fun _ => ι) fun _ => c).chargedPhiAtShares γ (fun _ => s) x (n + k) := by
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha
  have hat : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [walk_chargedPhiAtShares_apply, walk_chargedPhiAtShares_apply]
  have hden : ∀ p, ((γ n p : ℝ≥0∞) + ∑' j, (c p j : ℝ≥0∞) * (a * x (n + j + k))) =
      a * ((γ (n + k) p : ℝ≥0∞) + ∑' j, (c p j : ℝ≥0∞) * x (n + k + j)) := fun p => by
    rw [hγ n p, ENNReal.coe_mul, mul_add, ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun j => ?_
    rw [show n + j + k = n + k + j by ring]
    ring
  simp_rw [hden, div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  have hsw : ∀ p, s p * ((a : ℝ≥0∞)⁻¹ *
      ((γ (n + k) p : ℝ≥0∞) + ∑' j, (c p j : ℝ≥0∞) * x (n + k + j))⁻¹) =
      (a : ℝ≥0∞)⁻¹ * (s p * ((γ (n + k) p : ℝ≥0∞) + ∑' j, (c p j : ℝ≥0∞) * x (n + k + j))⁻¹) :=
    fun p => by ring
  simp_rw [hsw]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hat))
    (Or.inl (ENNReal.inv_ne_top.mpr ha0)), inv_inv]

/-- **A geometric charge makes the least fixed point geometric**: on a walk whose productions,
shifts and shares do not depend on the level, at a charge with `γ_n = a·γ_{n+1}` (`a ≠ 0`), the
least fixed point satisfies `Γ̄(n) = a·Γ̄(n+1)` at every level. -/
theorem walk_chargedLfp_eq_mul_succ (γ : ∀ _ : ℤ, ι → ℝ≥0) (s : ι → ℝ≥0∞) {a : ℝ≥0}
    (ha : a ≠ 0) (hγ : ∀ n p, γ n p = a * γ (n + 1) p) (n : ℤ) :
    (walk (fun _ => ι) fun _ => c).chargedLfp γ (fun _ => s) n =
      a * (walk (fun _ => ι) fun _ => c).chargedLfp γ (fun _ => s) (n + 1) := by
  set W := walk (fun _ => ι) fun _ => c
  set Γ := W.chargedLfp γ (fun _ => s) with hΓ
  have hfixΓ : W.chargedPhiAtShares γ (fun _ => s) Γ = Γ :=
    chargedPhiAtShares_chargedLfp _ _
  have hup : Γ ≤ fun j => a * Γ (j + 1) := by
    refine OrderHom.lfp_le_fixed _ (funext fun j => ?_)
    rw [walk_chargedPhiAtShares_shift γ s Γ ha hγ j, hfixΓ]
  have hγ' : ∀ n p, γ n p = a⁻¹ * γ (n + -1) p := fun n p => by
    rw [hγ (n + -1) p, show n + -1 + 1 = n by ring, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have hdown : Γ ≤ fun j => (a⁻¹ : ℝ≥0) * Γ (j + -1) := by
    refine OrderHom.lfp_le_fixed _ (funext fun j => ?_)
    rw [walk_chargedPhiAtShares_shift γ s Γ (inv_ne_zero ha) hγ' j, hfixΓ]
  refine le_antisymm (hup n) ?_
  have h2 := hdown (n + 1)
  simp only [show n + 1 + -1 = n by ring, ENNReal.coe_inv ha] at h2
  calc (a : ℝ≥0∞) * Γ (n + 1) ≤ a * ((a : ℝ≥0∞)⁻¹ * Γ n) := by gcongr
    _ = Γ n := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr ha) ENNReal.coe_ne_top,
        one_mul]

end Walk

end CountableSkeleton

end PricedGrammars
