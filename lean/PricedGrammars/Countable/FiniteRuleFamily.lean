/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LeastFixedPoint
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.FiniteRuleChart
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The family of a law with finitely many rules and countably many productions at each rule

On a productive countable skeleton with finitely many rules (each rule may have countably many
productions), at a charge positive on every production, this module reads the charged operator at
unnormalised shares `m` of any share scale in `(0, ∞]`. With finitely many rules the largest ratio
of two solved charges is attained, and the charged operator scales by strictly less than a factor
`t > 1`, so a solved charge is unique at any shares. It exists exactly when some finite `y` makes
`Σ_p m_p/γ_y(p)` finite at every rule: a small multiple of the structural bound is then a
subsolution below the structural bound, and the order-theoretic least fixed point above it is a
solved charge. Read through the family of a law `sp^y_p = Q(p|R)·γ_y(p)/y(R)`, this gives the family
at rules with countably many productions: a family point is the point of exactly one pair `(Q, y)`;
the shares that are a family point are exactly those with the finiteness above (shares with
`Σ_{p terminal} m_p/γ(p) = ∞` at a rule price nothing); the family meets the profiles exactly at
`y = Γ̄^γ_Q`, which exists iff `ρ(M_Q) < 1` when the charge per node and the mean matrix are finite;
and at a solved charge of shares of finite share scale the spectral radius of the output's mean
matrix lies between the least and the largest of `ms_R − d_x(R)/x(R)`.

## Main results

Throughout: finitely many rules (`[Finite V]`, or `[Fintype V]` with `[DecidableEq V]` where the
spectral radius is read) and, except where an item says otherwise, a charge positive on every
production.
* `CountableSkeleton.IsSolvedCharge.eq_of_finite_of_isUnnormalizedShares` — at positive finite
  shares of any share scale, at most one solved charge.
* `CountableSkeleton.IsSolvedCharge.eq_of_finite_of_hasPositiveRuleFloor` — at most one solved
  charge under a positive rule floor, at any charge and shares with values in `[0, ∞]`; here
  neither the charge nor the shares need be positive.
* `CountableSkeleton.exists_isSolvedCharge_iff_of_finite` — productive, positive finite shares of
  any share scale: a solved charge exists iff some finite `y` has `Σ_p m_p/γ_y(p) < ∞` at every
  rule.
* `CountableSkeleton.not_isSolvedCharge_of_tsum_terminal_eq_top` — on every countable skeleton,
  shares with `Σ_{p terminal} m_p/γ(p) = ∞` at a rule have no solved charge.
* `CountableSkeleton.exists_lawFamily_eq_iff_of_finite`,
  `CountableSkeleton.eq_of_lawFamily_eq_of_finite` — productive: the positive finite shares that are
  `sp^y` of a strictly positive law and `y ∈ (0, ∞)^V` are exactly those with a solved charge, and
  the pair is unique.
* `CountableSkeleton.shareScale_lawFamily_eq_one_iff_of_finite`,
  `CountableSkeleton.exists_shareScale_lawFamily_eq_one_iff_of_finite` — the family meets the
  profiles exactly at `y = Γ̄^γ_Q`, which exists iff `ρ(M_Q) < 1` (finite charge per node and mean
  matrix).
* `CountableSkeleton.IsSolvedCharge.ofReal_realRadius_le_of_forall_le`,
  `CountableSkeleton.IsSolvedCharge.le_ofReal_realRadius_of_forall_le` — at a solved charge of
  shares of finite share scale: `min_R (ms_R − d_x/x) ≤ ρ(M_x) ≤ max_R (ms_R − d_x/x)` in the
  form of bounds by a constant (the lower one with at least one rule).

## Modeling decisions

* **Shares of any share scale.** Unnormalised shares are positive and finite production by
  production (`CountableSkeleton.IsUnnormalizedShares`); their share scale `Σ_p m_p` may be infinite
  at a rule with countably many productions. Where a statement reads the spectral radius at a solved
  charge it assumes the share scale finite at every rule, so that the mean matrix at the solved
  charge has finite entries.
* **The family's pairs.** A pair is a strictly positive law and a vector finite and positive at
  every rule, as in `CountableSkeleton.lawFamily_bij`.
* **The constant forms.** The least and largest of `ms_R − d_x(R)/x(R)` over the rules are written
  as bounds by a constant `c`; the subtraction is truncated in `[0, ∞]`, harmlessly since
  `d_x(R)/x(R) ≤ ms_R` at a solved charge.

## Scope

* The chart at a share scale `𝔰` (profiles against the laws with `ρ(M_Q) < 𝔰`), its exhaustion,
  and the spectral radius of a component as the infimum, never attained, of the largest share scale
  over the component are not proved here.
* Uniqueness and existence of a solved charge are stated for finitely many rules only; with
  infinitely many a solved charge need not be unique
  (`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_ne_gfp`).

## Tags

countable skeleton, finitely many rules, countably many productions at each rule, unnormalised
shares, family of a law, solved charge, uniqueness, existence, Collatz–Wielandt, spectral radius
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x y : V → ℝ≥0∞}

/-- The production charge at a scaled vector. -/
theorem prodCharge_smul_eq (γ : ∀ R, G.Production R → ℝ≥0) (t : ℝ≥0∞) (x : V → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    G.prodCharge γ (t • x) p =
      γ R p + t * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x S := by
  simp only [prodCharge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun S _ => mul_left_comm _ _ _

/-- **Scaling a finite vector by a finite `t > 1` scales the production charge by strictly less**,
at a positive charge. -/
theorem prodCharge_smul_lt (hγ : G.IsPositiveCharge γ) {t : ℝ≥0∞} (ht : 1 < t) (htop : t ≠ ⊤)
    {x : V → ℝ≥0∞} (hx : ∀ S, x S ≠ ⊤) {R : V} (p : G.Production R) :
    G.prodCharge γ (t • x) p < t * G.prodCharge γ x p := by
  have hA : ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x S ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hx S)
  rw [prodCharge_smul_eq, prodCharge, mul_add]
  refine ENNReal.add_lt_add_right (ENNReal.mul_ne_top htop hA) ?_
  have hγR : (γ R p : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr (hγ R p)).ne'
  calc (γ R p : ℝ≥0∞) = 1 * γ R p := (one_mul _).symm
    _ < t * γ R p := ENNReal.mul_lt_mul_left hγR ENNReal.coe_ne_top ht

/-- **Two solved charges with finitely many rules compare**: at a positive charge and positive
finite shares of any share scale, a solved charge lies below every other. -/
theorem IsSolvedCharge.le_of_finite_of_isUnnormalizedShares [Finite V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) : y ≤ x := by
  by_contra hne
  obtain ⟨R₁, hR₁⟩ : ∃ R, x R < y R := by
    by_contra h
    exact hne fun R => not_lt.mp fun h' => h ⟨R, h'⟩
  have : Nonempty V := ⟨R₁⟩
  obtain ⟨R₀, hR₀⟩ := Finite.exists_max (fun R => y R / x R)
  set t := y R₀ / x R₀ with ht_def
  have hx0 : ∀ R, x R ≠ 0 := fun R => (hx.pos R).ne'
  have ht1 : 1 < t := by
    refine lt_of_lt_of_le ?_ (hR₀ R₁)
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hx0 R₁)) (Or.inl (hx.ne_top R₁)), one_mul]
    exact hR₁
  have htop : t ≠ ⊤ := ENNReal.div_ne_top (hy.ne_top R₀) (hx0 R₀)
  have hle : y ≤ t • x := fun R => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact (ENNReal.div_le_iff (hx0 R) (hx.ne_top R)).mp (hR₀ R)
  have hyR₀ : y R₀ = t * x R₀ := (ENNReal.div_mul_cancel (hx0 R₀) (hx.ne_top R₀)).symm
  have h1 : y R₀ ≤ G.chargedPhiAtShares γ m (t • x) R₀ := by
    conv_lhs => rw [← hy.fixed]
    exact (G.chargedPhiAtShares γ m).monotone hle R₀
  have h2 : G.chargedPhiAtShares γ m (t • x) R₀ < t * x R₀ := by
    rw [chargedPhiAtShares_apply, ENNReal.inv_lt_iff_inv_lt, ENNReal.mul_inv (Or.inr (hx.ne_top R₀))
      (Or.inr (hx0 R₀)), ← hx.tsum_div_prodCharge R₀, ← ENNReal.tsum_mul_left]
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
    have hrw : ∀ p : G.Production R₀,
        t⁻¹ * (m R₀ p / G.prodCharge γ x p) = m R₀ p / (t * G.prodCharge γ x p) := fun p => by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl ht0)
        (Or.inl htop)]
      ring
    have hlt : ∀ p : G.Production R₀,
        m R₀ p / (t * G.prodCharge γ x p) < m R₀ p / G.prodCharge γ (t • x) p := fun p =>
      (ENNReal.div_lt_div_iff_right (hm R₀ p).1.ne' (hm R₀ p).2).mpr
        (prodCharge_smul_lt hγ ht1 htop hx.ne_top p)
    obtain ⟨p₀⟩ := G.nonempty R₀
    simp_rw [hrw]
    refine ENNReal.tsum_lt_tsum ?_ (fun p => (hlt p).le) (hlt p₀)
    rw [← funext hrw, ENNReal.tsum_mul_left, hx.tsum_div_prodCharge R₀]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ht0) (ENNReal.inv_ne_top.mpr (hx0 R₀))
  exact absurd (h1.trans_lt h2) (by rw [hyR₀]; exact lt_irrefl _)

/-- **The reciprocal series moves with the vector**: if `Σ_p m_p/γ_y(p)` is finite at a rule and
`y ≤ c·u` with `c` finite, then `Σ_p m_p/γ_u(p)` is finite there. -/
theorem tsum_div_prodCharge_ne_top_of_le_smul {u : V → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hle : y ≤ c • u) {R : V} (hy : ∑' p, m R p / G.prodCharge γ y p ≠ ⊤) :
    ∑' p, m R p / G.prodCharge γ u p ≠ ⊤ := by
  set C := max 1 c
  have hC0 : C ≠ 0 := (zero_lt_one.trans_le (le_max_left 1 c)).ne'
  have hCt : C ≠ ⊤ := max_ne_top ENNReal.one_ne_top hc
  have hterm : ∀ p : G.Production R, m R p / G.prodCharge γ u p ≤ C * (m R p /
      G.prodCharge γ y p) := fun p => by
    have hγ : G.prodCharge γ y p ≤ C * G.prodCharge γ u p := by
      calc G.prodCharge γ y p ≤ G.prodCharge γ (c • u) p := prodCharge_mono γ hle p
        _ = γ R p + c * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * u S :=
          prodCharge_smul_eq γ c u p
        _ ≤ C * γ R p + C * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * u S := by
          gcongr
          · exact le_mul_of_one_le_left zero_le (le_max_left 1 c)
          · exact le_max_right 1 c
        _ = C * G.prodCharge γ u p := by rw [prodCharge, mul_add]
    calc m R p / G.prodCharge γ u p = C * (m R p / (C * G.prodCharge γ u p)) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt), ← mul_assoc, ← mul_assoc,
            ENNReal.mul_inv_cancel hC0 hCt, one_mul]
      _ ≤ C * (m R p / G.prodCharge γ y p) := by gcongr
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hCt hy)
    ((ENNReal.tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_left)

/-- The production charge at `t⁻¹·u`, for `t` neither zero nor infinite, is `t⁻¹` times the sum of
`t` times the production's charge and the values of `u` at its references. -/
theorem prodCharge_inv_smul_eq {t : ℝ≥0∞} (ht0 : t ≠ 0) (htop : t ≠ ⊤) (u : V → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    G.prodCharge γ (t⁻¹ • u) p =
      t⁻¹ * (t * γ R p + ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * u S) := by
  rw [prodCharge_smul_eq, mul_add, ← mul_assoc, ENNReal.inv_mul_cancel ht0 htop, one_mul]

/-- **A small multiple of a vector is a subsolution**, with finitely many rules, at a positive
charge: if `u` is finite, the shares `m_p` are finite and `Σ_p m_p/γ_u(p)` is finite at every rule,
then `t⁻¹·u ≤ Φ_m(t⁻¹·u)` for some finite `t ≥ 1`. -/
theorem exists_isSubsolution_inv_smul [Finite V] (hγ : G.IsPositiveCharge γ)
    (hm' : ∀ R p, m R p ≠ ⊤) {u : V → ℝ≥0∞} (hu : ∀ R, u R ≠ ⊤)
    (hsum : ∀ R, ∑' p, m R p / G.prodCharge γ u p ≠ ⊤) :
    ∃ t : ℝ≥0∞, 1 ≤ t ∧ t ≠ ⊤ ∧ G.IsSubsolution γ m (t⁻¹ • u) := by
  set A : ∀ R, G.Production R → ℝ≥0∞ := fun R p =>
    ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * u S
  have hlim : ∀ R, Tendsto (fun n : ℕ => ∑' p, m R p * u R / (2 ^ n * γ R p + A R p)) atTop
      (𝓝 0) := by
    intro R
    have h := ENNReal.tendsto_tsum_of_dominated_convergence (l := atTop)
      (f := fun (n : ℕ) p => m R p * u R / (2 ^ n * γ R p + A R p))
      (g := fun _ => 0) (b := fun p => m R p * u R / G.prodCharge γ u p) ?_ ?_ ?_
    · simpa using h
    · have : ∑' p, m R p * u R / G.prodCharge γ u p = u R * ∑' p, m R p / G.prodCharge γ u p := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun p => ?_
        rw [mul_comm (m R p), mul_div_assoc]
      rw [this]
      exact ENNReal.mul_ne_top (hu R) (hsum R)
    · refine Eventually.of_forall fun n p => ?_
      gcongr
      rw [prodCharge]
      gcongr
      exact le_mul_of_one_le_left zero_le (one_le_pow₀ one_le_two)
    · intro p
      have hγp : (γ R p : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr (hγ R p)).ne'
      have hup : Tendsto (fun n : ℕ => m R p * u R / γ R p * 2⁻¹ ^ n) atTop
          (𝓝 (m R p * u R / γ R p * 0)) :=
        ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num)) (Or.inr (ENNReal.div_ne_top (ENNReal.mul_ne_top (hm' R p) (hu R)) hγp))
      rw [mul_zero] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le)
        fun n => ?_
      calc m R p * u R / (2 ^ n * γ R p + A R p) ≤ m R p * u R / (2 ^ n * γ R p) :=
            ENNReal.div_le_div_left le_self_add _
        _ = m R p * u R / γ R p * 2⁻¹ ^ n := by
            rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by positivity))
              (Or.inl (by simp)), ENNReal.inv_pow]
            ring
  have hev : ∀ᶠ n : ℕ in atTop, ∀ R, ∑' p, m R p * u R / (2 ^ n * γ R p + A R p) < 1 :=
    eventually_all.mpr fun R => (tendsto_order.1 (hlim R)).2 1 one_pos
  obtain ⟨n, hn⟩ := hev.exists
  have ht0 : (2 : ℝ≥0∞) ^ n ≠ 0 := by positivity
  have htop : (2 : ℝ≥0∞) ^ n ≠ ⊤ := by simp
  refine ⟨2 ^ n, one_le_pow₀ one_le_two, htop, fun R => ?_⟩
  rw [chargedPhiAtShares_apply, ENNReal.le_inv_iff_mul_le, ← ENNReal.tsum_mul_left]
  refine le_of_eq_of_le ?_ (hn R).le
  refine tsum_congr fun p => ?_
  rw [prodCharge_inv_smul_eq ht0 htop, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc,
    mul_assoc, ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr htop)
      (ENNReal.inv_ne_top.mpr ht0), mul_comm (u R)]

/-- The structural bound is positive on a productive rule, at a positive charge and positive
finite shares. -/
theorem structuralBound_pos (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {R : V}
    (h : G.IsProductive R) : 0 < G.structuralBound γ m R := by
  rw [structuralBound_of_isProductive γ m h]
  exact ENNReal.div_pos_iff.mpr ⟨((ENNReal.coe_pos.mpr (hγ R _)).trans_le le_self_add).ne',
    (hm R _).2⟩

/-- **Existence of a solved charge with finitely many rules**: on a productive skeleton with
finitely many rules, at a positive charge and positive finite shares of any share scale, if some
finite `y` has `Σ_p m_p/γ_y(p) < ∞` at every rule, then the charged operator has a fixed point
finite and positive at every rule. -/
theorem exists_isSolvedCharge_of_finite [Finite V] (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hy : ∀ R, y R ≠ ⊤)
    (hsum : ∀ R, ∑' p, m R p / G.prodCharge γ y p ≠ ⊤) : ∃ x, G.IsSolvedCharge γ m x := by
  set b := G.structuralBound γ m
  have hb0 : ∀ R, 0 < b R := fun R => structuralBound_pos hγ hm (hG R)
  have hbt : ∀ R, b R ≠ ⊤ := fun R => (structuralBound_lt_top γ hm (hG R)).ne
  by_cases hV : IsEmpty V
  · exact ⟨b, ⟨fun R => hb0 R, hbt, funext fun R => (hV.false R).elim⟩⟩
  have : Nonempty V := not_isEmpty_iff.mp hV
  obtain ⟨R₀, hR₀⟩ := Finite.exists_max (fun R => y R / b R)
  have hc : y R₀ / b R₀ ≠ ⊤ := ENNReal.div_ne_top (hy R₀) (hb0 R₀).ne'
  have hle : y ≤ (y R₀ / b R₀) • b := fun R => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact (ENNReal.div_le_iff (hb0 R).ne' (hbt R)).mp (hR₀ R)
  obtain ⟨t, ht1, htop, hsub⟩ := exists_isSubsolution_inv_smul hγ (fun R p => (hm R p).2) hbt
    fun R => tsum_div_prodCharge_ne_top_of_le_smul hc hle (hsum R)
  have hzb : t⁻¹ • b ≤ b := fun R => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.mpr ht1)
  set g : (V → ℝ≥0∞) →o (V → ℝ≥0∞) := OrderHom.const _ (t⁻¹ • b) ⊔ G.chargedPhiAtShares γ m
  have hgx : ∀ v, g v = t⁻¹ • b ⊔ G.chargedPhiAtShares γ m v := fun _ => rfl
  have hx := OrderHom.map_lfp g
  rw [hgx] at hx
  have hzx : t⁻¹ • b ≤ OrderHom.lfp g := hx ▸ le_sup_left
  have hxb : OrderHom.lfp g ≤ b :=
    OrderHom.lfp_le g ((hgx b).trans_le (sup_le hzb (isSupersolution_structuralBound γ hm)))
  have hfix : G.chargedPhiAtShares γ m (OrderHom.lfp g) = OrderHom.lfp g := by
    refine le_antisymm (le_sup_right.trans_eq hx) ?_
    conv_lhs => rw [← hx]
    exact sup_le (hsub.trans ((G.chargedPhiAtShares γ m).monotone hzx)) le_rfl
  refine ⟨OrderHom.lfp g, fun R => ?_, fun R => ne_top_of_le_ne_top (hbt R) (hxb R), hfix⟩
  refine lt_of_lt_of_le ?_ (hzx R)
  rw [Pi.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr htop) (hb0 R).ne'

/-- **Which shares have a solved charge, with finitely many rules**: on a productive skeleton, at
a positive charge and positive finite shares of any share scale, a solved charge exists iff some
finite `y` has `Σ_p m_p/γ_y(p) < ∞` at every rule. -/
theorem exists_isSolvedCharge_iff_of_finite [Finite V] (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (∃ x, G.IsSolvedCharge γ m x) ↔
      ∃ y : V → ℝ≥0∞, (∀ R, y R ≠ ⊤) ∧ ∀ R, ∑' p, m R p / G.prodCharge γ y p ≠ ⊤ := by
  refine ⟨fun ⟨x, hx⟩ => ⟨x, hx.ne_top, fun R => ?_⟩, fun ⟨y, hy, hsum⟩ =>
    exists_isSolvedCharge_of_finite hG hγ hm hy hsum⟩
  rw [hx.tsum_div_prodCharge R]
  exact ENNReal.inv_ne_top.mpr (hx.pos R).ne'

/-- **At most one solved charge with finitely many rules**, at a positive charge and positive
finite shares of any share scale. -/
theorem IsSolvedCharge.eq_of_finite_of_isUnnormalizedShares [Finite V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) : x = y :=
  le_antisymm (hy.le_of_finite_of_isUnnormalizedShares hγ hm hx)
    (hx.le_of_finite_of_isUnnormalizedShares hγ hm hy)

/-- **Two solved charges with finitely many rules compare under a rule floor**: at any charge and
shares with a positive rule floor, a solved charge lies below every other. -/
theorem IsSolvedCharge.le_of_finite_of_hasPositiveRuleFloor [Finite V]
    (hRF : G.HasPositiveRuleFloor γ m) (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) : y ≤ x := by
  by_contra hne
  obtain ⟨R₁, hR₁⟩ : ∃ R, x R < y R := by
    by_contra h
    exact hne fun R => not_lt.mp fun h' => h ⟨R, h'⟩
  have : Nonempty V := ⟨R₁⟩
  obtain ⟨R₀, hR₀⟩ := Finite.exists_max (fun R => y R / x R)
  set t := y R₀ / x R₀
  have hx0 : ∀ R, x R ≠ 0 := fun R => (hx.pos R).ne'
  have ht1 : 1 < t := by
    refine lt_of_lt_of_le ?_ (hR₀ R₁)
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hx0 R₁)) (Or.inl (hx.ne_top R₁)), one_mul]
    exact hR₁
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
  have htop : t ≠ ⊤ := ENNReal.div_ne_top (hy.ne_top R₀) (hx0 R₀)
  have hle : y ≤ t • x := fun R => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact (ENNReal.div_le_iff (hx0 R) (hx.ne_top R)).mp (hR₀ R)
  have hyR₀ : y R₀ = t * x R₀ := (ENNReal.div_mul_cancel (hx0 R₀) (hx.ne_top R₀)).symm
  -- each production's charge at `y` is at most `t` times its charge at `x`
  have hsum : ∀ p : G.Production R₀, ∑ S ∈ (G.mult R₀ p).support, (G.mult R₀ p S : ℝ≥0∞) * y S ≤
      t * ∑ S ∈ (G.mult R₀ p).support, (G.mult R₀ p S : ℝ≥0∞) * x S := fun p => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun S _ => (mul_le_mul' le_rfl (hle S)).trans_eq (mul_left_comm _ _ _)
  have hcharge : ∀ p : G.Production R₀, G.prodCharge γ y p ≤ t * G.prodCharge γ x p := fun p => by
    rw [prodCharge, prodCharge, mul_add]
    exact add_le_add (le_mul_of_one_le_left' ht1.le) (hsum p)
  -- a production of positive share, whose charge is positive by the rule floor
  obtain ⟨p₀, hp₀⟩ : ∃ p, m R₀ p ≠ 0 := by
    by_contra h
    push Not at h
    have h0 := hx.tsum_div_prodCharge R₀
    simp only [h, ENNReal.zero_div, tsum_zero] at h0
    exact hx.ne_top R₀ (ENNReal.inv_eq_zero.1 h0.symm)
  have hterm : m R₀ p₀ / (γ R₀ p₀ : ℝ≥0∞) ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top (hRF R₀) p₀
  have hγ₀ : (γ R₀ p₀ : ℝ≥0∞) ≠ 0 := fun h => hterm (by rw [h, ENNReal.div_zero hp₀])
  have hm₀ : m R₀ p₀ ≠ ⊤ := fun h => hterm (by rw [h, ENNReal.top_div_coe])
  have hlt : G.prodCharge γ y p₀ < t * G.prodCharge γ x p₀ := by
    rw [prodCharge, prodCharge, mul_add]
    refine ENNReal.add_lt_add_of_lt_of_le (ENNReal.sum_ne_top.mpr fun S _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hy.ne_top S)) ?_ (hsum p₀)
    calc (γ R₀ p₀ : ℝ≥0∞) = 1 * γ R₀ p₀ := (one_mul _).symm
      _ < t * γ R₀ p₀ := ENNReal.mul_lt_mul_left hγ₀ ENNReal.coe_ne_top ht1
  have hscale : ∑' p, m R₀ p / (t * G.prodCharge γ x p) = (y R₀)⁻¹ := by
    rw [hyR₀, ENNReal.mul_inv (Or.inl ht0) (Or.inl htop), ← hx.tsum_div_prodCharge R₀,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl ht0)
      (Or.inl htop), mul_assoc]
  refine lt_irrefl (y R₀)⁻¹ ?_
  calc (y R₀)⁻¹ = ∑' p, m R₀ p / (t * G.prodCharge γ x p) := hscale.symm
    _ < ∑' p, m R₀ p / G.prodCharge γ y p :=
        ENNReal.tsum_lt_tsum (by rw [hscale]; exact ENNReal.inv_ne_top.mpr (hy.pos R₀).ne')
          (fun p => ENNReal.div_le_div_left (hcharge p) _) (ENNReal.div_lt_div_left hp₀ hm₀ hlt)
    _ = (y R₀)⁻¹ := hy.tsum_div_prodCharge R₀

/-- **At most one solved charge with finitely many rules under a positive rule floor**, at any
charge and shares. -/
theorem IsSolvedCharge.eq_of_finite_of_hasPositiveRuleFloor [Finite V]
    (hRF : G.HasPositiveRuleFloor γ m) (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) : x = y :=
  le_antisymm (hy.le_of_finite_of_hasPositiveRuleFloor hRF hx)
    (hx.le_of_finite_of_hasPositiveRuleFloor hRF hy)

/-- **Shares too heavy on the terminal productions price nothing**: on every countable skeleton, if
`Σ_{p terminal} m_p/γ(p) = ∞` at a rule, then no vector is a solved charge of `m`. -/
theorem not_isSolvedCharge_of_tsum_terminal_eq_top {R : V}
    (h : ∑' p : {p : G.Production R // G.IsTerminal p}, m R p / γ R p = ⊤) :
    ¬ G.IsSolvedCharge γ m x := by
  intro hx
  refine ENNReal.inv_ne_top.mpr (hx.pos R).ne' ?_
  rw [← hx.tsum_div_prodCharge R]
  refine top_le_iff.mp (h.symm.trans_le ?_)
  refine le_of_eq_of_le (tsum_congr fun p => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun p => m R p / G.prodCharge γ x p)
  have hp : G.mult R p.1 = 0 := p.2
  simp [prodCharge, hp]

/-! ### The family of a law -/

/-- **Shares are a family point of at most one pair**: with finitely many rules, at a positive
charge, two strictly positive laws and vectors in `(0, ∞)^V` with the same family point are equal.
-/
theorem eq_of_lawFamily_eq_of_finite [Finite V] (hγ : G.IsPositiveCharge γ)
    {Q Q' : G.ProperLaw} (hQ : IsPositiveLaw Q) (hQ' : IsPositiveLaw Q') {y y' : V → ℝ≥0∞}
    (hpos : ∀ R, 0 < y R) (hfin : ∀ R, y R ≠ ⊤) (hpos' : ∀ R, 0 < y' R)
    (hfin' : ∀ R, y' R ≠ ⊤) (h : G.lawFamily γ Q y = G.lawFamily γ Q' y') :
    Q = Q' ∧ y = y' := by
  obtain ⟨hs, hP⟩ := lawFamily_prices hγ hQ hpos hfin
  obtain ⟨hs', hP'⟩ := lawFamily_prices hγ hQ' hpos' hfin'
  rw [← h] at hs' hP'
  have hyy := hs.solved.eq_of_finite_of_isUnnormalizedShares hγ hs.shares hs'.solved
  subst hyy
  exact ⟨ProperLaw.rows_injective (hP.symm.trans hP'), rfl⟩

/-- **Which shares are a family point, with finitely many rules**: on a productive skeleton, at a
positive charge, positive finite shares `m` of any share scale are `sp^y` of a strictly positive
law and a vector `y ∈ (0, ∞)^V` iff some finite `y` has `Σ_p m_p/γ_y(p) < ∞` at every rule. -/
theorem exists_lawFamily_eq_iff_of_finite [Finite V] (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (∃ (Q : G.ProperLaw) (y : V → ℝ≥0∞), IsPositiveLaw Q ∧ (∀ R, 0 < y R) ∧ (∀ R, y R ≠ ⊤) ∧
        G.lawFamily γ Q y = m) ↔
      ∃ y : V → ℝ≥0∞, (∀ R, y R ≠ ⊤) ∧ ∀ R, ∑' p, m R p / G.prodCharge γ y p ≠ ⊤ := by
  rw [← exists_isSolvedCharge_iff_of_finite hG hγ hm]
  constructor
  · rintro ⟨Q, y, hQ, hpos, hfin, rfl⟩
    exact ⟨y, (lawFamily_prices hγ hQ hpos hfin).1.solved⟩
  · rintro ⟨x, hx⟩
    exact ⟨hx.pricedLaw, x, hx.isPositiveLaw_pricedLaw hm, hx.pos, hx.ne_top,
      hx.lawFamily_pricedLaw hγ⟩

/-- **The share scale along the family is finite** with finitely many rules where the charge per
node and the mean matrix are finite. -/
theorem shareScale_lawFamily_ne_top_of_finite [Finite V] {Q : G.ProperLaw}
    (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤)
    (hpos : ∀ R, 0 < y R) (hfin : ∀ R, y R ≠ ⊤) (R : V) :
    G.shareScale (G.lawFamily γ Q y) R ≠ ⊤ := by
  have := Fintype.ofFinite V
  rw [shareScale_lawFamily, Pi.add_apply, NonnegKernel.smul_apply, tsum_fintype]
  exact ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hd R, ENNReal.sum_ne_top.mpr fun S _ =>
    ENNReal.mul_ne_top (hM R S) (hfin S)⟩) (hpos R).ne'

/-- **The family meets the profiles exactly at the expected charge**, with finitely many rules, at
a positive charge: the family point at `y ∈ (0, ∞)^V` has share scale one at every rule iff the law
has finite expected charge and `y = Γ̄^γ_Q`. -/
theorem shareScale_lawFamily_eq_one_iff_of_finite [Finite V] (hγ : G.IsPositiveCharge γ)
    (Q : G.ProperLaw) (hpos : ∀ R, 0 < y R) (hfin : ∀ R, y R ≠ ⊤) :
    (∀ R, G.shareScale (G.lawFamily γ Q y) R = 1) ↔
      G.HasFiniteExpectedCharge γ Q.rows ∧ y = G.expectedCharge γ Q.rows := by
  rw [shareScale_lawFamily_eq_iff Q hpos hfin 1, one_smul]
  constructor
  · intro h
    have hle : G.expectedCharge γ Q.rows ≤ y := NonnegKernel.potential_le_of_le _ h.le
    have hΓ : G.HasFiniteExpectedCharge γ Q.rows := fun R => ne_top_of_le_ne_top (hfin R) (hle R)
    obtain ⟨hh, hhfin, hsplit⟩ := NonnegKernel.riesz_decomposition h.symm hfin
    have h0 := eq_zero_of_isHarmonic_meanMatrix_of_finite hγ hΓ hh hhfin
    rw [h0, add_zero] at hsplit
    exact ⟨hΓ, hsplit.symm⟩
  · rintro ⟨-, rfl⟩
    exact (expectedCharge_eq γ Q.rows).symm

/-- **The family meets the profiles iff `ρ(M_Q) < 1`**, with finitely many rules, at a positive
charge, for a law with finite charge per node and finite mean matrix. -/
theorem exists_shareScale_lawFamily_eq_one_iff_of_finite [Fintype V] [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) :
    (∃ y : V → ℝ≥0∞, (∀ R, 0 < y R) ∧ (∀ R, y R ≠ ⊤) ∧
        ∀ R, G.shareScale (G.lawFamily γ Q y) R = 1) ↔
      (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < 1 := by
  constructor
  · rintro ⟨y, hpos, hfin, h⟩
    exact ((hasFiniteExpectedCharge_iff_of_finite hγ Q).mp
      ((shareScale_lawFamily_eq_one_iff_of_finite hγ Q hpos hfin).mp h).1).2.1
  · intro hρ
    have hΓ := (hasFiniteExpectedCharge_iff_of_finite hγ Q).mpr ⟨hM, hρ, hd⟩
    exact ⟨_, expectedCharge_pos hγ Q, hΓ,
      (shareScale_lawFamily_eq_one_iff_of_finite hγ Q (expectedCharge_pos hγ Q) hΓ).mpr
        ⟨hΓ, rfl⟩⟩

/-! ### The growth rate read off any shares -/

/-- **The mean matrix moves a solved charge by the share scale less the stop rate**: at a solved
charge and a rule of finite share scale, `(M_x x)(R) = (ms_R − d_x(R)/x(R))·x(R)`. -/
theorem IsSolvedCharge.meanMatrix_smul_apply_eq (hx : G.IsSolvedCharge γ m x) {R : V}
    (hms : G.shareScale m R ≠ ⊤) :
    (G.meanMatrix (G.pricingOutput γ m x) • x) R =
      (G.shareScale m R - G.chargePerNode γ (G.pricingOutput γ m x) R / x R) * x R := by
  have h := hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul R
  rw [Pi.add_apply, add_comm] at h
  rw [ENNReal.sub_mul (fun _ _ => hx.ne_top R),
    ENNReal.div_mul_cancel (hx.pos R).ne' (hx.ne_top R)]
  exact ENNReal.eq_sub_of_add_eq (hx.chargePerNode_ne_top hms) h

/-- **The Collatz–Wielandt upper bound read off any shares**: with finitely many rules, at a solved
charge of shares of finite share scale, if `ms_R − d_x(R)/x(R) ≤ c` at every rule, then the spectral
radius of the output's mean matrix is at most `c`. -/
theorem IsSolvedCharge.ofReal_realRadius_le_of_forall_le [Fintype V] [DecidableEq V]
    (hx : G.IsSolvedCharge γ m x) (hms : ∀ R, G.shareScale m R ≠ ⊤) {c : ℝ≥0∞}
    (h : ∀ R, G.shareScale m R - G.chargePerNode γ (G.pricingOutput γ m x) R / x R ≤ c) :
    ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix (G.pricingOutput γ m x))).realRadius ≤
      c := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · exact le_top
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Matrix.realRadius_eq_zero_of_isEmpty, ENNReal.ofReal_zero]
    exact zero_le
  have hM : ∀ R S, G.meanMatrix (G.pricingOutput γ m x) R S ≠ ⊤ := fun R S =>
    hx.meanMatrix_apply_ne_top (hms R) S
  have hv := NonnegKernel.toReal_smul hM hx.ne_top
  refine ENNReal.ofReal_le_of_le_toReal (Matrix.realRadius_le_of_mulVec_le
    (NonnegKernel.toMatrix_nonneg _) (fun R => ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R))
    ENNReal.toReal_nonneg fun R => ?_)
  rw [← congrFun hv R, hx.meanMatrix_smul_apply_eq (hms R), ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hc (h R)) ENNReal.toReal_nonneg

/-- **The Collatz–Wielandt lower bound read off any shares**: with finitely many (and at least one)
rules, at a solved charge of shares of finite share scale, if `c ≤ ms_R − d_x(R)/x(R)` at every
rule then the spectral radius of the output's mean matrix is at least `c`. -/
theorem IsSolvedCharge.le_ofReal_realRadius_of_forall_le [Fintype V] [DecidableEq V]
    [Nonempty V] (hx : G.IsSolvedCharge γ m x) (hms : ∀ R, G.shareScale m R ≠ ⊤) {c : ℝ≥0∞}
    (h : ∀ R, c ≤ G.shareScale m R - G.chargePerNode γ (G.pricingOutput γ m x) R / x R) :
    c ≤ ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix (G.pricingOutput γ m x))).realRadius
    := by
  obtain ⟨R₀⟩ := ‹Nonempty V›
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top (ne_top_of_le_ne_top (hms R₀) tsub_le_self) (h R₀)
  have hM : ∀ R S, G.meanMatrix (G.pricingOutput γ m x) R S ≠ ⊤ := fun R S =>
    hx.meanMatrix_apply_ne_top (hms R) S
  have hv := NonnegKernel.toReal_smul hM hx.ne_top
  rw [← ENNReal.ofReal_toReal hc]
  refine ENNReal.ofReal_le_ofReal (Matrix.le_realRadius_of_le_mulVec
    (NonnegKernel.toMatrix_nonneg _) (fun R => ENNReal.toReal_pos (hx.pos R).ne' (hx.ne_top R))
    ENNReal.toReal_nonneg fun R => ?_)
  rw [← congrFun hv R, hx.meanMatrix_smul_apply_eq (hms R), ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono (ne_top_of_le_ne_top (hms R) tsub_le_self) (h R)) ENNReal.toReal_nonneg

end CountableSkeleton

end PricedGrammars

end
