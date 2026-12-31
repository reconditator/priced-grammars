/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.NonnegKernel.SubharmonicVanishing
import PricedGrammars.Classical.Order.LeastFixedPointIterates
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint

/-!
# Uniqueness of the solved charge at given shares on a countable skeleton

At a charge `γ` and unnormalised shares `m` the charged operator `Φ_m` may have several fixed points
finite and positive at every rule (solved charges). This module proves that the least fixed point
`Γ̄_m` is the only one in three situations, with no finiteness of the rule set or of the rows: under
a charge floor at share scale at most one; under path divergence (PD) at share scale at most one;
and at every share scale wherever `Γ̄_m` is finite and positive at every rule and the generations of
the pricing output at `Γ̄_m` vanish. It also proves that under (PD) at share scale at most one the
pricing output at every solved charge finishes.

The comparison of two solved charges `x`, `y` reads only the pricing output at `x`: the quantity
`1 − x/y` is at most its average over the references of that output, each reference `S` of a
production `p` weighted by `c_p(S)·y(S)/γ_y(p)` (`IsSolvedCharge.one_sub_div_le`). These weights are
at most the multiplicities, so `1 − x/y` is dominated by its image under the mean matrix; they
also sum to at most one over a production's references, which turns the comparison into a
single-line walk whose accumulated charge is controlled by `x`.

## Main results

* `IsSolvedCharge.le_of_tendsto_meanMatrix_pow_smul` — if `x` is a solved charge whose pricing
  output has `(M^N 𝟙)(R) → 0` at every rule, every solved charge lies below `x`; any charge, any
  shares.
* `IsSolvedCharge.le_of_isPathDivergent` — under (PD) and share scale at most one at every rule,
  every solved charge lies below every solved charge.
* `eq_chargedLfp_of_isPathDivergent`, `eq_chargedLfp_of_hasChargeFloor`,
  `eq_chargedLfp_of_isPathDivergent_of_isShareProfile` — under (PD), respectively a charge
  floor, at share scale at most one at every rule (in particular at a share profile), every solved
  charge is `Γ̄_m`; no productivity, no hypothesis on the shares beyond their share scale.
* `isSolvedCharge_iff_eq_chargedLfp_of_isPathDivergent`,
  `isSolvedCharge_iff_eq_chargedLfp_of_hasChargeFloor` — on a productive skeleton, at
  unnormalised shares of share scale at most one at every rule, under (PD), respectively a charge
  floor, the solved charges are exactly `Γ̄_m`.
* `isSolvedCharge_iff_eq_chargedLfp_of_tendsto`,
  `isSolvedCharge_iff_eq_chargedLfp_of_hasFiniteExpectedSize` — at every charge and all
  shares, if `Γ̄_m` is finite and positive at every rule and its pricing output has vanishing
  generations (respectively finite expected size), the solved charges are exactly `Γ̄_m`.
* `IsSolvedCharge.isFinishing_pricingOutput` — under (PD) and share scale at most one at every
  rule, the pricing output at every solved charge finishes (its finishing probabilities are `1`).

## Modeling decisions

* **Solved charges, not a chosen one.** Uniqueness is stated as "every solved charge equals
  `Γ̄_m`" (`IsSolvedCharge`, any fixed point finite and positive at every rule), and, where `Γ̄_m`
  is known to be one, as an equivalence. Existence of a solved charge on a productive skeleton is
  `isSolvedCharge_chargedLfp` of `PricedGrammars/Countable/GreatestFixedPoint.lean`.
* **Share scale at most one.** The clauses under a charge floor and under (PD) use only
  `ms_R(m) ≤ 1` at every rule; a share profile is the case `ms_R(m) = 1`. Positivity and finiteness
  of the shares are not assumed where every solved charge is shown to be `Γ̄_m` or to lie below
  another; the equivalences under (PD) or a charge floor assume them.
* **Vanishing generations** are `(M^N 𝟙)(R) → 0` for the mean matrix `M` of the pricing output at
  `Γ̄_m`, a `NonnegKernel`; finite expected size is the summability of these generations.
* **Path divergence by thresholds.** The proof under (PD) follows, for each charge budget `c`, the
  weight of the reference paths whose accumulated charge stays below `c`; its limit propagates along
  a reference of a production of charge at most `c`, and a path built by choice from it has bounded
  charge, which (PD) forbids (`eq_zero_of_ne_zero_imp_exists_reference`). The charge spent above
  `c` is bounded by `x/c`. No measure on derivations is built: finishing is read through the
  finishing probabilities of `PricedGrammars/Countable/TreeSystem.lean`.

## Scope

* Under a charge floor or (PD) the statements here read shares of share scale at most one at every
  rule. Under a charge floor uniqueness holds also where finitely many rules have a share scale
  above one and every share scale is finite
  (`CountableSkeleton.IsSolvedCharge.eq_chargedLfp_of_finite_one_lt_shareScale`); at infinitely many
  several solved charges can exist
  (`CountableSkeleton.SolvedChargeContinuumWitness.setOf_apply_zero_floor_eq_Icc`).
* Finishing is proved only under (PD) at share scale at most one. That uniqueness holds as soon as
  the pricing output at `Γ̄_m` finishes (without vanishing generations), and the bound of a solved
  charge by `Γ̄_m` divided by the finishing probabilities, are not proved.

## Tags

countable skeleton, solved charge, uniqueness, fixed point, path divergence, charge floor,
vanishing generations, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x y : V → ℝ≥0∞}

/-! ### Two solved charges compared through the pricing output of one of them -/

/-- At a solved charge `y` the series `Σ_p m_p/γ_y(p)` is `y(R)⁻¹`. -/
theorem IsSolvedCharge.tsum_div_prodCharge (hy : G.IsSolvedCharge γ m y) (R : V) :
    ∑' p, m R p / G.prodCharge γ y p = (y R)⁻¹ := by
  rw [← congrFun hy.fixed R, chargedPhiAtShares_apply, inv_inv]

/-- At a solved charge `y`, the solved charge through a production of nonzero share is nonzero. -/
theorem IsSolvedCharge.prodCharge_ne_zero (hy : G.IsSolvedCharge γ m y) {R : V}
    {p : G.Production R} (hm : m R p ≠ 0) : G.prodCharge γ y p ≠ 0 := by
  intro h0
  have hle : m R p / G.prodCharge γ y p ≤ (y R)⁻¹ :=
    (hy.tsum_div_prodCharge R) ▸ ENNReal.le_tsum p
  rw [h0, ENNReal.div_zero hm, top_le_iff, ENNReal.inv_eq_top] at hle
  exact (hy.pos R).ne' hle

/-- The production charge at a solved charge `y` exceeds that at any `x` by at most the references'
share of `y` left uncovered by `x`: `γ_y(p) ≤ γ_x(p) + Σ_S c_p(S)·y(S)·(1 − x(S)/y(S))`. -/
theorem IsSolvedCharge.prodCharge_le_add (hy : G.IsSolvedCharge γ m y) (x : V → ℝ≥0∞)
    {R : V} (p : G.Production R) :
    G.prodCharge γ y p ≤
      G.prodCharge γ x p + ∑' S, (G.mult R p S : ℝ≥0∞) * (y S * (1 - x S / y S)) := by
  rw [prodCharge_eq_tsum, prodCharge_eq_tsum, add_assoc, ← ENNReal.tsum_add]
  gcongr with S
  rw [← mul_add]
  gcongr
  calc y S = y S * 1 := (mul_one _).symm
    _ ≤ y S * (x S / y S + (1 - x S / y S)) := by gcongr; exact le_add_tsub
    _ = x S + y S * (1 - x S / y S) := by
      rw [mul_add, ENNReal.mul_div_cancel (hy.pos S).ne' (hy.ne_top S)]

/-- **The comparison of two solved charges.** For solved charges `x` and `y` at the same shares,
`1 − x/y` at a rule is at most its average over the references of the pricing
output at `x`, each reference `S` of a production `p` weighted by `c_p(S)·y(S)/γ_y(p)`. -/
theorem IsSolvedCharge.one_sub_div_le (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) (R : V) :
    1 - x R / y R ≤ ∑' p, G.pricingOutput γ m x R p *
      ∑' S, (G.mult R p S : ℝ≥0∞) * y S / G.prodCharge γ y p * (1 - x S / y S) := by
  set F : G.Production R → ℝ≥0∞ :=
    fun p => ∑' S, (G.mult R p S : ℝ≥0∞) * (y S * (1 - x S / y S)) with hF
  -- one production
  have hprod : ∀ p : G.Production R, m R p / G.prodCharge γ x p ≤
      m R p / G.prodCharge γ y p +
        m R p / G.prodCharge γ x p * (F p / G.prodCharge γ y p) := by
    intro p
    by_cases hm : m R p = 0
    · simp [hm]
    have hb0 := hx.prodCharge_ne_zero hm
    have hc0 := hy.prodCharge_ne_zero hm
    have hbt := prodCharge_ne_top γ hx.ne_top p
    have hct := prodCharge_ne_top γ hy.ne_top p
    have hle := hy.prodCharge_le_add x p
    simp only [div_eq_mul_inv]
    rw [mul_assoc, ← mul_add]
    gcongr
    calc (G.prodCharge γ x p)⁻¹
        = (G.prodCharge γ x p)⁻¹ * (G.prodCharge γ y p * (G.prodCharge γ y p)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hc0 hct, mul_one]
      _ ≤ (G.prodCharge γ x p)⁻¹ * ((G.prodCharge γ x p + F p) * (G.prodCharge γ y p)⁻¹) := by
          gcongr
      _ = (G.prodCharge γ y p)⁻¹ +
            (G.prodCharge γ x p)⁻¹ * (F p * (G.prodCharge γ y p)⁻¹) := by
          rw [add_mul, mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hb0 hbt, one_mul]
  -- the sum over the row
  have hsum : (x R)⁻¹ ≤ (y R)⁻¹ +
      ∑' p, m R p / G.prodCharge γ x p * (F p / G.prodCharge γ y p) := by
    rw [← hx.tsum_div_prodCharge R, ← hy.tsum_div_prodCharge R, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum hprod
  have hone : 1 ≤ x R / y R + ∑' p, G.pricingOutput γ m x R p *
      ∑' S, (G.mult R p S : ℝ≥0∞) * y S / G.prodCharge γ y p * (1 - x S / y S) := by
    calc (1 : ℝ≥0∞) = x R * (x R)⁻¹ := (ENNReal.mul_inv_cancel (hx.pos R).ne' (hx.ne_top R)).symm
      _ ≤ x R * ((y R)⁻¹ +
          ∑' p, m R p / G.prodCharge γ x p * (F p / G.prodCharge γ y p)) := by gcongr
      _ = _ := by
        rw [mul_add, ← div_eq_mul_inv, ← ENNReal.tsum_mul_left]
        congr 1
        refine tsum_congr fun p => ?_
        rw [hF, pricingOutput_apply]
        simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun S => ?_
        ring
  exact tsub_le_iff_left.mpr hone

/-- The weight `c_p(S)·y(S)/γ_y(p)` of a reference at any vector `y` is at most the multiplicity
`c_p(S)`. -/
theorem mult_mul_div_prodCharge_le (γ : ∀ R, G.Production R → ℝ≥0) (y : V → ℝ≥0∞) {R : V}
    (p : G.Production R) (S : V) :
    (G.mult R p S : ℝ≥0∞) * y S / G.prodCharge γ y p ≤ G.mult R p S := by
  by_cases hS : G.mult R p S = 0
  · simp [hS]
  refine ENNReal.div_le_of_le_mul (mul_le_mul_right ?_ _)
  calc y S ≤ (G.mult R p S : ℝ≥0∞) * y S :=
        le_mul_of_one_le_left' (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hS))
    _ ≤ ∑' S', (G.mult R p S' : ℝ≥0∞) * y S' := ENNReal.le_tsum S
    _ ≤ G.prodCharge γ y p := by rw [prodCharge_eq_tsum]; exact le_add_self

/-- The weights `c_p(S)·y(S)/γ_y(p)` of the references of a production sum to at most one, at
any vector `y`. -/
theorem tsum_mult_mul_div_prodCharge_le_one (γ : ∀ R, G.Production R → ℝ≥0) (y : V → ℝ≥0∞)
    {R : V} (p : G.Production R) :
    ∑' S, (G.mult R p S : ℝ≥0∞) * y S / G.prodCharge γ y p ≤ 1 := by
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, prodCharge_eq_tsum]
  exact le_add_self

/-- **A solved charge whose output's generations vanish lies above every solved charge.** If `x`
is a solved charge and the pricing output at `x` has `(M^N 𝟙)(R) → 0` at every rule, every solved
charge at the same shares lies below `x`. -/
theorem IsSolvedCharge.le_of_tendsto_meanMatrix_pow_smul (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y)
    (hgen : ∀ R, Tendsto (fun N => (G.meanMatrix (G.pricingOutput γ m x) ^ N • (1 : V → ℝ≥0∞)) R)
      atTop
      (𝓝 0)) :
    y ≤ x := by
  set f : V → ℝ≥0∞ := fun R => 1 - x R / y R with hf
  have hfM : f ≤ G.meanMatrix (G.pricingOutput γ m x) • f := by
    intro R
    refine (hx.one_sub_div_le hy R).trans ?_
    rw [NonnegKernel.smul_apply]
    simp only [meanMatrix_apply]
    rw [ENNReal.tsum_tsum_mul_assoc]
    gcongr with p S
    exact mult_mul_div_prodCharge_le γ y p S
  have hf1 : f ≤ 1 := fun R => tsub_le_self
  intro R
  have h0 := NonnegKernel.eq_zero_of_le_smul hfM hf1 (hgen R)
  rw [hf, tsub_eq_zero_iff_le,
    ENNReal.le_div_iff_mul_le (Or.inl (hy.pos R).ne') (Or.inl (hy.ne_top R)), one_mul] at h0
  exact h0

/-! ### Path divergence -/

/-- **No production path of bounded charge.** If the charges sum to `∞` along every path of
productions, a function `B : V → ℝ≥0 → [0, ∞]` that is nonzero at `(R, c)` only when some
production `p` of `R` of charge at most `c` references a rule `S` with `B S (c − γ(p))` nonzero
vanishes identically. -/
theorem eq_zero_of_ne_zero_imp_exists_reference {B : V → ℝ≥0 → ℝ≥0∞}
    (hpath : ∀ (R : ℕ → V) (p : ∀ n, G.Production (R n)), G.IsProductionPath R p →
      ∑' n, (γ (R n) (p n) : ℝ≥0∞) = ⊤)
    (hB : ∀ R c, B R c ≠ 0 →
      ∃ (p : G.Production R) (S : V), G.mult R p S ≠ 0 ∧ γ R p ≤ c ∧ B S (c - γ R p) ≠ 0) :
    ∀ R c, B R c = 0 := by
  intro R₀ c₀
  by_contra hne
  let T := {s : V × ℝ≥0 // B s.1 s.2 ≠ 0}
  have H : ∀ s : T, ∃ (p : G.Production s.1.1) (t : T), G.mult s.1.1 p t.1.1 ≠ 0 ∧
      γ s.1.1 p ≤ s.1.2 ∧ t.1.2 = s.1.2 - γ s.1.1 p := by
    intro s
    obtain ⟨p, S, hb, hγ, hS⟩ := hB s.1.1 s.1.2 s.2
    exact ⟨p, ⟨(S, s.1.2 - γ s.1.1 p), hS⟩, hb, hγ, rfl⟩
  choose P nxt hP using H
  let sq : ℕ → T := fun n => nxt^[n] ⟨(R₀, c₀), hne⟩
  have hsq : ∀ n, sq (n + 1) = nxt (sq n) := fun n => Function.iterate_succ_apply' _ _ _
  have hpath' : G.IsProductionPath (fun n => (sq n).1.1) (fun n => P (sq n)) := by
    intro n
    simp only [hsq]
    exact (hP (sq n)).1
  have hsum : ∀ n, ∑ k ∈ Finset.range n, γ (sq k).1.1 (P (sq k)) + (sq n).1.2 = c₀ := by
    intro n
    induction n with
    | zero => simp [sq]
    | succ n ih =>
      rw [Finset.sum_range_succ, hsq, (hP (sq n)).2.2, add_assoc,
        add_tsub_cancel_of_le (hP (sq n)).2.1, ih]
  have hle : ∑' n, (γ (sq n).1.1 (P (sq n)) : ℝ≥0∞) ≤ c₀ := by
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe, ← hsum n]
    exact le_self_add
  exact ENNReal.coe_ne_top (top_le_iff.mp ((hpath _ _ hpath').symm.le.trans hle))

/-- **A function dominated by its average along references vanishes under divergent path
charges.** Let `W R p S` weigh the passage from `R` through `p` to a reference `S` of `p`, with
total weight at most one at every rule, and with `Σ_{p,S} W(R,p,S)·(γ(p) + x(S)) ≤ x(R)` for a
finite `x`. If the charges sum to `∞` along every path of productions, a function `f ≤ 1` with
`f(R) ≤ Σ_{p,S} W(R,p,S)·f(S)` at every rule vanishes. -/
theorem eq_zero_of_le_tsum_tsum_mul {W : ∀ R, G.Production R → V → ℝ≥0∞} {f x : V → ℝ≥0∞}
    (hpath : ∀ (R : ℕ → V) (p : ∀ n, G.Production (R n)), G.IsProductionPath R p →
      ∑' n, (γ (R n) (p n) : ℝ≥0∞) = ⊤)
    (hW : ∀ R p S, W R p S ≠ 0 → G.mult R p S ≠ 0) (hW1 : ∀ R, ∑' p, ∑' S, W R p S ≤ 1)
    (hWx : ∀ R, ∑' p, ∑' S, W R p S * (γ R p + x S) ≤ x R) (hx : ∀ R, x R ≠ ⊤)
    (hf1 : f ≤ 1) (hf : ∀ R, f R ≤ ∑' p, ∑' S, W R p S * f S) : f = 0 := by
  -- `u N R c`: the weight of the reference paths of length `N` from `R` of charge at most `c`
  obtain ⟨u, hu0, hus⟩ : ∃ u : ℕ → V → ℝ≥0 → ℝ≥0∞, (∀ R c, u 0 R c = 1) ∧
      ∀ N R c, u (N + 1) R c =
        ∑' p, ∑' S, W R p S * if γ R p ≤ c then u N S (c - γ R p) else 0 :=
    ⟨fun N => Nat.rec (fun _ _ => 1)
      (fun _ uN R c => ∑' p, ∑' S, W R p S * if γ R p ≤ c then uN S (c - γ R p) else 0) N,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hite : ∀ (P : Prop) [Decidable P] (a : ℝ≥0∞), (if P then a else 0) ≤ a := by
    intro P _ a
    split_ifs <;> simp
  have hu1 : ∀ N R c, u N R c ≤ 1 := by
    intro N
    induction N with
    | zero => intro R c; rw [hu0]
    | succ N ih =>
      intro R c
      rw [hus]
      refine le_trans (ENNReal.tsum_le_tsum fun p => ENNReal.tsum_le_tsum fun S =>
        mul_le_of_le_one_right' ?_) (hW1 R)
      split_ifs
      · exact ih _ _
      · exact zero_le_one
  have hanti : ∀ R c, Antitone fun N => u N R c := by
    have hsucc : ∀ N R c, u (N + 1) R c ≤ u N R c := by
      intro N
      induction N with
      | zero => intro R c; rw [hu0]; exact hu1 1 R c
      | succ N ih =>
        intro R c
        rw [hus, hus]
        gcongr with p S
        split_ifs
        · exact ih _ _
        · exact le_rfl
    exact fun R c => antitone_nat_of_succ_le fun N => hsucc N R c
  -- the Markov bound: the weight of the paths of charge above `c` is at most `x/c`
  have hbound : ∀ N R (c : ℝ≥0), (c : ℝ≥0∞) * f R ≤ c * u N R c + x R := by
    intro N
    induction N with
    | zero =>
      intro R c
      rw [hu0, mul_one]
      exact le_add_right (mul_le_of_le_one_right' (hf1 R))
    | succ N ih =>
      intro R c
      have hterm : ∀ (p : G.Production R) (S : V), (c : ℝ≥0∞) * f S ≤
          c * (if γ R p ≤ c then u N S (c - γ R p) else 0) + (γ R p + x S) := by
        intro p S
        split_ifs with hγ
        · have hc : (c : ℝ≥0∞) = ((c - γ R p : ℝ≥0) : ℝ≥0∞) + γ R p := by
            rw [← ENNReal.coe_add, tsub_add_cancel_of_le hγ]
          calc (c : ℝ≥0∞) * f S = ((c - γ R p : ℝ≥0) : ℝ≥0∞) * f S + γ R p * f S := by
                rw [← add_mul, ← hc]
            _ ≤ (((c - γ R p : ℝ≥0) : ℝ≥0∞) * u N S (c - γ R p) + x S) + γ R p * 1 := by
                gcongr
                · exact ih S _
                · exact hf1 S
            _ ≤ c * u N S (c - γ R p) + (γ R p + x S) := by
                rw [mul_one, add_comm (γ R p : ℝ≥0∞), ← add_assoc]
                gcongr
                exact tsub_le_self
        · push Not at hγ
          calc (c : ℝ≥0∞) * f S ≤ c * 1 := by gcongr; exact hf1 S
            _ ≤ γ R p := by rw [mul_one]; exact ENNReal.coe_le_coe.mpr hγ.le
            _ ≤ c * 0 + (γ R p + x S) := by rw [mul_zero, zero_add]; exact le_self_add
      calc (c : ℝ≥0∞) * f R ≤ c * ∑' p, ∑' S, W R p S * f S := by gcongr; exact hf R
        _ = ∑' p, ∑' S, W R p S * (c * f S) := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun p => ?_
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun S => ?_
            ring
        _ ≤ ∑' p, ∑' S, W R p S *
              (c * (if γ R p ≤ c then u N S (c - γ R p) else 0) + (γ R p + x S)) := by
            gcongr with p S
            exact hterm p S
        _ = c * u (N + 1) R c + ∑' p, ∑' S, W R p S * (γ R p + x S) := by
            rw [hus, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
            refine tsum_congr fun p => ?_
            rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
            refine tsum_congr fun S => ?_
            ring
        _ ≤ c * u (N + 1) R c + x R := by gcongr; exact hWx R
  -- the limit `⨅ N, u N R c` propagates along a reference of charge at most `c`
  have hprop : ∀ R c, ⨅ N, u N R c ≠ 0 →
      ∃ (p : G.Production R) (S : V), G.mult R p S ≠ 0 ∧ γ R p ≤ c ∧
        ⨅ N, u N S (c - γ R p) ≠ 0 := by
    intro R c hne
    by_contra H
    push Not at H
    refine hne (le_antisymm ?_ bot_le)
    have hfin : ∀ p S, W R p S ≠ ⊤ := fun p S =>
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (((ENNReal.le_tsum S).trans (ENNReal.le_tsum p)).trans (hW1 R))
    calc ⨅ N, u N R c ≤ ⨅ N, u (N + 1) R c := le_iInf fun N => iInf_le _ (N + 1)
      _ = ⨅ N, ∑' p, ∑' S, W R p S * if γ R p ≤ c then u N S (c - γ R p) else 0 := by
          simp only [hus]
      _ = ∑' p, ⨅ N, ∑' S, W R p S * if γ R p ≤ c then u N S (c - γ R p) else 0 := by
          refine (ENNReal.tsum_iInf_of_antitone (fun p N₁ N₂ h => ?_) ?_).symm
          · gcongr with S
            split_ifs
            · exact hanti _ _ h
            · exact le_rfl
          · refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans ?_ (hW1 R))
            gcongr with p S
            exact mul_le_of_le_one_right' ((hite (γ R p ≤ c) _).trans (hu0 _ _).le)
      _ = ∑' p, ∑' S, ⨅ N, W R p S * if γ R p ≤ c then u N S (c - γ R p) else 0 := by
          refine tsum_congr fun p => (ENNReal.tsum_iInf_of_antitone (fun S N₁ N₂ h => ?_) ?_).symm
          · gcongr
            split_ifs
            · exact hanti _ _ h
            · exact le_rfl
          · refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans ?_ ((ENNReal.le_tsum p).trans
              (hW1 R)))
            gcongr with S
            exact mul_le_of_le_one_right' ((hite (γ R p ≤ c) _).trans (hu0 _ _).le)
      _ = 0 := by
          refine ENNReal.tsum_eq_zero.mpr fun p => ENNReal.tsum_eq_zero.mpr fun S => ?_
          by_cases hWz : W R p S = 0
          · simp [hWz]
          by_cases hγ : γ R p ≤ c
          · simp only [hγ, if_true]
            rw [← ENNReal.mul_iInf_of_ne hWz (hfin p S), H p S (hW R p S hWz) hγ, mul_zero]
          · simp [hγ]
  -- no reference path of bounded charge: the limit vanishes
  have hzero := eq_zero_of_ne_zero_imp_exists_reference hpath hprop
  -- conclusion: `n · f R ≤ x R` at every `n`
  funext R
  by_contra hfR
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hfR (hx R)
  have hlim : ((n : ℝ≥0) : ℝ≥0∞) * f R ≤ x R := by
    have h : ∀ N, ((n : ℝ≥0) : ℝ≥0∞) * f R ≤ (n : ℝ≥0) * u N R n + x R :=
      fun N => hbound N R n
    calc ((n : ℝ≥0) : ℝ≥0∞) * f R ≤ ⨅ N, ((n : ℝ≥0) * u N R n + x R) := le_iInf h
      _ = (n : ℝ≥0) * (⨅ N, u N R n) + x R := by
          rw [← ENNReal.iInf_add, ENNReal.mul_iInf fun h _ => absurd h ENNReal.coe_ne_top]
      _ = x R := by rw [hzero R n, mul_zero, zero_add]
  rw [ENNReal.coe_natCast] at hlim
  exact absurd (hn.trans_le hlim) (lt_irrefl _)

/-- **Two solved charges under path divergence.** At shares of share scale at most one at every
rule, under path divergence (PD), `y ≤ x` for any two solved charges `x`, `y`. -/
theorem IsSolvedCharge.le_of_isPathDivergent (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) (hpd : G.IsPathDivergent γ m)
    (hms : ∀ R, G.shareScale m R ≤ 1) : y ≤ x := by
  set f : V → ℝ≥0∞ := fun R => 1 - x R / y R with hfdef
  have hP1 : ∀ R, ∑' p, G.pricingOutput γ m x R p = 1 := fun R =>
    tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)
  have hf0 : f = 0 := by
    refine eq_zero_of_le_tsum_tsum_mul (γ := γ) (x := x)
      (W := fun R p S => G.pricingOutput γ m x R p *
        ((G.mult R p S : ℝ≥0∞) * y S / G.prodCharge γ y p)) hpd.2 ?_ ?_ ?_ hx.ne_top
      (fun R => tsub_le_self) ?_
    · intro R p S hW hS
      simp [hS] at hW
    · intro R
      simp only [ENNReal.tsum_mul_left]
      calc ∑' p, G.pricingOutput γ m x R p *
            ∑' S, (G.mult R p S : ℝ≥0∞) * y S / G.prodCharge γ y p
          ≤ ∑' p, G.pricingOutput γ m x R p * 1 := by
            gcongr with p
            exact tsum_mult_mul_div_prodCharge_le_one γ y p
        _ = 1 := by simp only [mul_one, hP1]
    · intro R
      have hinner : ∀ p : G.Production R, ∑' S, (G.mult R p S : ℝ≥0∞) * y S /
          G.prodCharge γ y p * (γ R p + x S) ≤ G.prodCharge γ x p := by
        intro p
        simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right]
        rw [prodCharge_eq_tsum γ x p]
        gcongr
        · exact mul_le_of_le_one_left' (tsum_mult_mul_div_prodCharge_le_one γ y p)
        · exact mult_mul_div_prodCharge_le γ y p _
      calc ∑' p, ∑' S, G.pricingOutput γ m x R p *
            ((G.mult R p S : ℝ≥0∞) * y S / G.prodCharge γ y p) * (γ R p + x S)
          = ∑' p, G.pricingOutput γ m x R p * ∑' S, (G.mult R p S : ℝ≥0∞) * y S /
              G.prodCharge γ y p * (γ R p + x S) := by
            simp only [mul_assoc, ENNReal.tsum_mul_left]
        _ ≤ ∑' p, G.pricingOutput γ m x R p * G.prodCharge γ x p := by
            gcongr with p
            exact hinner p
        _ ≤ ∑' p, m R p * x R := by
            refine ENNReal.tsum_le_tsum fun p => ?_
            rw [pricingOutput_apply, ENNReal.mul_comm_div]
            exact mul_le_of_le_one_right' ENNReal.div_self_le_one
        _ = G.shareScale m R * x R := by rw [ENNReal.tsum_mul_right, shareScale_apply]
        _ ≤ x R := mul_le_of_le_one_left' (hms R)
    · intro R
      refine (hx.one_sub_div_le hy R).trans (le_of_eq ?_)
      refine tsum_congr fun p => ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun S => by ring
  intro R
  have h0 := congrFun hf0 R
  rw [hfdef, Pi.zero_apply, tsub_eq_zero_iff_le,
    ENNReal.le_div_iff_mul_le (Or.inl (hy.pos R).ne') (Or.inl (hy.ne_top R)), one_mul] at h0
  exact h0

/-! ### Uniqueness of the solved charge -/

/-- Under (RF), as soon as some solved charge exists the least fixed point is a solved charge: it
lies below the solved charge and above the positive rule floor. -/
theorem isSolvedCharge_chargedLfp_of_isSolvedCharge
    (hrf : G.HasPositiveRuleFloor γ m) (hy : G.IsSolvedCharge γ m y) :
    G.IsSolvedCharge γ m (G.chargedLfp γ m) where
  pos := chargedLfp_pos hrf
  ne_top R := ne_top_of_le_ne_top (hy.ne_top R) (OrderHom.lfp_le_fixed _ hy.fixed R)
  fixed := chargedPhiAtShares_chargedLfp γ m

/-- **Uniqueness under path divergence.** At shares of share scale at most one at every rule, in
particular at every share profile, under path divergence (PD) every solved charge is the least fixed
point `Γ̄_m`: there is at most one fixed point finite and positive at every rule, and it is `Γ̄_m`.
-/
theorem eq_chargedLfp_of_isPathDivergent (hpd : G.IsPathDivergent γ m)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hy : G.IsSolvedCharge γ m y) :
    y = G.chargedLfp γ m :=
  le_antisymm
    ((isSolvedCharge_chargedLfp_of_isSolvedCharge hpd.1 hy).le_of_isPathDivergent hy hpd
      hms)
    (OrderHom.lfp_le_fixed _ hy.fixed)

/-- **The solved charge under path divergence.** On a productive skeleton, at unnormalised shares
of share scale at most one at every rule, under path divergence (PD), the least fixed point
`Γ̄_m` is the only fixed point finite and positive at every rule. -/
theorem isSolvedCharge_iff_eq_chargedLfp_of_isPathDivergent (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hpd : G.IsPathDivergent γ m)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    G.IsSolvedCharge γ m y ↔ y = G.chargedLfp γ m := by
  refine ⟨eq_chargedLfp_of_isPathDivergent hpd hms, ?_⟩
  rintro rfl
  exact isSolvedCharge_chargedLfp hG hm hpd.1

/-- **Uniqueness under path divergence, at a share profile.** At every share profile, under path
divergence (PD), every solved charge is the least fixed point. -/
theorem eq_chargedLfp_of_isPathDivergent_of_isShareProfile
    (hsp : G.IsShareProfile m) (hpd : G.IsPathDivergent γ m) (hy : G.IsSolvedCharge γ m y) :
    y = G.chargedLfp γ m :=
  eq_chargedLfp_of_isPathDivergent hpd (fun R => (hsp.2 R).le) hy

/-- **Uniqueness under a charge floor, at share scale at most one.** Under a charge floor, at all
shares of share scale at most one at every rule (every share profile among them), every solved
charge is the least fixed point `Γ̄_m`. -/
theorem eq_chargedLfp_of_hasChargeFloor (hγ : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hy : G.IsSolvedCharge γ m y) :
    y = G.chargedLfp γ m :=
  eq_chargedLfp_of_isPathDivergent
    (hγ.isPathDivergent fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)) hms hy

/-- **The solved charge under a charge floor, at share scale at most one.** On a productive
skeleton, under a charge floor, at all unnormalised shares of share scale at most one at every
rule (every share profile among them), the least fixed point `Γ̄_m` is the only fixed point finite
and positive at every rule. -/
theorem isSolvedCharge_iff_eq_chargedLfp_of_hasChargeFloor (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hγ : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    G.IsSolvedCharge γ m y ↔ y = G.chargedLfp γ m :=
  isSolvedCharge_iff_eq_chargedLfp_of_isPathDivergent hG hm
    (hγ.isPathDivergent fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)) hms

/-- **Uniqueness where the generations vanish, at every share scale.** At every charge and all
shares: if the least fixed point `Γ̄_m` is finite and positive at every rule and the pricing output
at `Γ̄_m` has `(M^N 𝟙)(R) → 0` at every rule, then the solved charges are exactly `Γ̄_m`. -/
theorem isSolvedCharge_iff_eq_chargedLfp_of_tendsto
    (hpos : ∀ R, 0 < G.chargedLfp γ m R) (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤)
    (hgen : ∀ R, Tendsto (fun N => (G.meanMatrix (G.pricingOutput γ m
      (G.chargedLfp γ m)) ^ N • (1 : V → ℝ≥0∞)) R) atTop (𝓝 0)) :
    G.IsSolvedCharge γ m y ↔ y = G.chargedLfp γ m := by
  have hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m) :=
    ⟨hpos, hfin, chargedPhiAtShares_chargedLfp γ m⟩
  refine ⟨fun hy => le_antisymm (hΓ.le_of_tendsto_meanMatrix_pow_smul hy hgen)
    (OrderHom.lfp_le_fixed _ hy.fixed), ?_⟩
  rintro rfl
  exact hΓ

/-- **Uniqueness at finite expected size.** At every charge and all shares: if the least fixed
point `Γ̄_m` is finite and positive at every rule and the pricing output at `Γ̄_m` has finite
expected size from every rule, then the solved charges are exactly `Γ̄_m`. -/
theorem isSolvedCharge_iff_eq_chargedLfp_of_hasFiniteExpectedSize
    (hpos : ∀ R, 0 < G.chargedLfp γ m R) (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤)
    (hFS : G.HasFiniteExpectedSize (G.pricingOutput γ m (G.chargedLfp γ m))) :
    G.IsSolvedCharge γ m y ↔ y = G.chargedLfp γ m :=
  isSolvedCharge_iff_eq_chargedLfp_of_tendsto hpos hfin fun R =>
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hFS R)

/-! ### Finishing under path divergence -/

/-- **The mass of the cheap reference lines** of length `N` from `R` at charge budget `c`, for
rows `P`: one at `N = 0`; at `N + 1` the sum over the productions `p` of `R` of charge at most `c`
of `P(p|R) min 1 (Σ_S c_p(S) A(N, S, c - γ(p)))`. -/
private def cheapLineMass (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0)
    (P : ∀ R, G.Production R → ℝ≥0∞) : ℕ → V → ℝ≥0 → ℝ≥0∞
  | 0, _, _ => 1
  | N + 1, R, c => ∑' p, P R p *
      if γ R p ≤ c then
        min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * cheapLineMass G γ P N S (c - γ R p)) else 0

/-- For rows of total at most one the mass of the cheap reference lines is at most one. -/
private theorem cheapLineMass_le_one {P : ∀ R, G.Production R → ℝ≥0∞}
    (hP1 : ∀ R, ∑' p, P R p ≤ 1) (N : ℕ) (R : V) (c : ℝ≥0) : cheapLineMass G γ P N R c ≤ 1 := by
  cases N with
  | zero => exact le_rfl
  | succ N =>
    refine le_trans (ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right' ?_) (hP1 R)
    split_ifs
    exacts [min_le_left _ _, zero_le_one]

/-- For rows of total at most one the mass of the cheap reference lines is antitone in their
length. -/
private theorem antitone_cheapLineMass {P : ∀ R, G.Production R → ℝ≥0∞}
    (hP1 : ∀ R, ∑' p, P R p ≤ 1) (R : V) (c : ℝ≥0) :
    Antitone fun N => cheapLineMass G γ P N R c := by
  have hsucc : ∀ N R c, cheapLineMass G γ P (N + 1) R c ≤ cheapLineMass G γ P N R c := by
    intro N
    induction N with
    | zero => intro R c; exact cheapLineMass_le_one hP1 1 R c
    | succ N ih =>
      intro R c
      change (∑' p, P R p * if γ R p ≤ c then
            min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * cheapLineMass G γ P (N + 1) S (c - γ R p))
          else 0) ≤
        ∑' p, P R p * if γ R p ≤ c then
            min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * cheapLineMass G γ P N S (c - γ R p))
          else 0
      gcongr with p
      split_ifs
      · gcongr with S
        exact ih _ _
      · exact le_rfl
  exact antitone_nat_of_succ_le fun N => hsucc N R c

/-- **The Markov bound for the survival**: for a law and a row function `x` with
`Σ_p Q(p|R) γ_x(p) ≤ x(R)` at every rule, `c (1 - T^N(0)(R)) ≤ c A(N, R, c) + x(R)`, `T` the tree
system and `A` the mass of the cheap reference lines. -/
private theorem mul_one_sub_iterate_generatingMap_zero_le (Q : G.ProperLaw)
    (hx : ∀ R, ∑' p, Q.rows R p * G.prodCharge γ x p ≤ x R) (N : ℕ) (R : V) (c : ℝ≥0) :
    (c : ℝ≥0∞) * (1 - (G.generatingMap Q.rows)^[N] 0 R) ≤
      c * cheapLineMass G γ Q.rows N R c + x R := by
  set P := Q.rows with hPdef
  set t : ℕ → V → ℝ≥0∞ := fun N => (G.generatingMap P)^[N] 0 with htdef
  set A := cheapLineMass G γ P with hA
  change (c : ℝ≥0∞) * (1 - t N R) ≤ c * A N R c + x R
  induction N generalizing R c with
  | zero =>
    change (c : ℝ≥0∞) * (1 - t 0 R) ≤ c * 1 + x R
    rw [mul_one]
    exact le_add_right (mul_le_of_le_one_right' tsub_le_self)
  | succ N ih =>
    have hterm : ∀ p : G.Production R,
        (c : ℝ≥0∞) * min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * (1 - t N S)) ≤
          c * (if γ R p ≤ c then
            min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * A N S (c - γ R p)) else 0) +
            G.prodCharge γ x p := by
      intro p
      split_ifs with hγ
      · set c' : ℝ≥0 := c - γ R p
        have hc : (c : ℝ≥0∞) = c' + γ R p := by
          rw [← ENNReal.coe_add, tsub_add_cancel_of_le hγ]
        set X := ∑' S, (G.mult R p S : ℝ≥0∞) * (1 - t N S)
        set Y := ∑' S, (G.mult R p S : ℝ≥0∞) * A N S c'
        have hXY : (c' : ℝ≥0∞) * X ≤ c' * Y + ∑' S, (G.mult R p S : ℝ≥0∞) * x S := by
          simp only [X, Y, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine ENNReal.tsum_le_tsum fun S => ?_
          calc (c' : ℝ≥0∞) * ((G.mult R p S : ℝ≥0∞) * (1 - t N S))
              = (G.mult R p S : ℝ≥0∞) * (c' * (1 - t N S)) := by ring
            _ ≤ (G.mult R p S : ℝ≥0∞) * (c' * A N S c' + x S) := by gcongr; exact ih S c'
            _ = c' * ((G.mult R p S : ℝ≥0∞) * A N S c') +
                  (G.mult R p S : ℝ≥0∞) * x S := by ring
        have hmin : (c' : ℝ≥0∞) * min 1 X ≤
            c' * min 1 Y + ∑' S, (G.mult R p S : ℝ≥0∞) * x S := by
          rcases le_total Y 1 with hY | hY
          · rw [min_eq_right hY]
            exact le_trans (by gcongr; exact min_le_right _ _) hXY
          · rw [min_eq_left hY, mul_one]
            exact (mul_le_of_le_one_right' (min_le_left _ _)).trans le_self_add
        calc (c : ℝ≥0∞) * min 1 X = c' * min 1 X + γ R p * min 1 X := by rw [hc, add_mul]
          _ ≤ (c' * min 1 Y + ∑' S, (G.mult R p S : ℝ≥0∞) * x S) + γ R p * 1 := by
              gcongr
              exact min_le_left _ _
          _ ≤ c * min 1 Y + G.prodCharge γ x p := by
              rw [prodCharge_eq_tsum, mul_one, add_assoc,
                add_comm (∑' S, (G.mult R p S : ℝ≥0∞) * x S)]
              gcongr
              exact tsub_le_self
      · push Not at hγ
        calc (c : ℝ≥0∞) * min 1 _ ≤ c * 1 := by gcongr; exact min_le_left _ _
          _ ≤ γ R p := by rw [mul_one]; exact ENNReal.coe_le_coe.mpr hγ.le
          _ ≤ c * 0 + G.prodCharge γ x p := by rw [mul_zero, zero_add]; exact le_prodCharge _ _ _
    calc (c : ℝ≥0∞) * (1 - t (N + 1) R)
        ≤ c * ∑' p, P R p * min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * (1 - t N S)) := by
          gcongr
          exact one_sub_iterate_generatingMap_zero_succ_le Q N R
      _ = ∑' p, P R p * (c * min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * (1 - t N S))) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun p => by ring
      _ ≤ ∑' p, P R p * (c * (if γ R p ≤ c then
            min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * A N S (c - γ R p)) else 0) +
            G.prodCharge γ x p) := by
          gcongr with p
          exact hterm p
      _ = c * A (N + 1) R c + ∑' p, P R p * G.prodCharge γ x p := by
          change _ = c * (∑' p, P R p * if γ R p ≤ c then
              min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * A N S (c - γ R p)) else 0) + _
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          exact tsum_congr fun p => by ring
      _ ≤ c * A (N + 1) R c + x R := by
          gcongr
          exact hx R

/-- **A cheap reference line of positive limit mass extends by one reference**: for rows of total
at most one, if `inf_N A(N, R, c) ≠ 0`, `A` the mass of the cheap reference lines, then some
production `p` of `R` of charge at most `c` references a rule `S` with
`inf_N A(N, S, c - γ(p)) ≠ 0`. -/
private theorem exists_reference_iInf_cheapLineMass_ne_zero {P : ∀ R, G.Production R → ℝ≥0∞}
    (hP1 : ∀ R, ∑' p, P R p ≤ 1) (R : V) (c : ℝ≥0) (hne : ⨅ N, cheapLineMass G γ P N R c ≠ 0) :
    ∃ (p : G.Production R) (S : V), G.mult R p S ≠ 0 ∧ γ R p ≤ c ∧
      ⨅ N, cheapLineMass G γ P N S (c - γ R p) ≠ 0 := by
  set A := cheapLineMass G γ P with hA
  have hA1 : ∀ N R c, A N R c ≤ 1 := cheapLineMass_le_one hP1
  have hanti : ∀ R c, Antitone fun N => A N R c := antitone_cheapLineMass hP1
  have hite1 : ∀ (Q : Prop) [Decidable Q] (a : ℝ≥0∞), (if Q then min 1 a else 0) ≤ 1 := by
    intro Q _ a
    split_ifs
    exacts [min_le_left _ _, zero_le_one]
  by_contra H
  push Not at H
  refine hne (le_antisymm ?_ bot_le)
  have hbody : ∀ p : G.Production R, ∑' S, (G.mult R p S : ℝ≥0∞) ≠ ⊤ := fun p => by
    rw [tsum_eq_sum (s := (G.mult R p).support) fun S hS => by
      rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero]]
    exact ENNReal.sum_ne_top.mpr fun S _ => ENNReal.natCast_ne_top _
  calc ⨅ N, A N R c ≤ ⨅ N, A (N + 1) R c := le_iInf fun N => iInf_le _ (N + 1)
    _ = ⨅ N, ∑' p, P R p * (if γ R p ≤ c then
          min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * A N S (c - γ R p)) else 0) := by
        rfl
    _ = ∑' p, ⨅ N, P R p * (if γ R p ≤ c then
          min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * A N S (c - γ R p)) else 0) := by
        refine (ENNReal.tsum_iInf_of_antitone (fun p N₁ N₂ h => ?_) ?_).symm
        · gcongr
          split_ifs
          · gcongr with S
            exact hanti _ _ h
          · exact le_rfl
        · refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans ?_ (hP1 R))
          exact ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right' (hite1 _ _)
    _ = 0 := by
        refine ENNReal.tsum_eq_zero.mpr fun p => le_antisymm ?_ bot_le
        by_cases hγ : γ R p ≤ c
        · simp only [hγ, if_true]
          calc ⨅ N, P R p * min 1 (∑' S, (G.mult R p S : ℝ≥0∞) * A N S (c - γ R p))
              ≤ ⨅ N, P R p * ∑' S, (G.mult R p S : ℝ≥0∞) * A N S (c - γ R p) :=
                iInf_mono fun N => by gcongr; exact min_le_right _ _
            _ ≤ ⨅ N, ∑' S, (G.mult R p S : ℝ≥0∞) * A N S (c - γ R p) :=
                iInf_mono fun N => mul_le_of_le_one_left' ((ENNReal.le_tsum p).trans (hP1 R))
            _ = ∑' S, ⨅ N, (G.mult R p S : ℝ≥0∞) * A N S (c - γ R p) := by
                rw [ENNReal.tsum_iInf_of_antitone (fun S N₁ N₂ h => by
                  gcongr; exact hanti _ _ h) ?_]
                refine ne_top_of_le_ne_top (hbody p) (ENNReal.tsum_le_tsum fun S => ?_)
                exact mul_le_of_le_one_right' (hA1 0 S _)
            _ = 0 := by
                refine ENNReal.tsum_eq_zero.mpr fun S => ?_
                by_cases hS : G.mult R p S = 0
                · simp [hS]
                rw [← ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.mpr hS)
                  (ENNReal.natCast_ne_top _), H p S hS hγ, mul_zero]
        · simp [hγ]

/-- **Every pricing output finishes under path divergence.** At shares of share scale at most one at
every rule, under path divergence (PD), the pricing output at every solved charge finishes: its
finishing probabilities are `1` at every rule. -/
theorem IsSolvedCharge.isFinishing_pricingOutput (hx : G.IsSolvedCharge γ m x)
    (hpd : G.IsPathDivergent γ m) (hms : ∀ R, G.shareScale m R ≤ 1) :
    G.IsFinishing (G.pricingOutput γ m x) := by
  set P := G.pricingOutput γ m x with hPdef
  have hP1 : ∀ R, ∑' p, P R p = 1 := fun R =>
    tsum_pricingOutput (hx.pos R) (hx.ne_top R) (congrFun hx.fixed R)
  have hq1 : G.extinctionVector P ≤ 1 := extinctionVector_le_one hx.pricedLaw
  -- the iterates of the tree system from `0`, below the finishing probabilities
  set t : ℕ → V → ℝ≥0∞ := fun N => (G.generatingMap P)^[N] 0 with htdef
  have htq : ∀ N, t N ≤ G.extinctionVector P :=
    OrderHom.iterate_bot_le_lfp (G.generatingMap P)
  -- the mass `A N R c` of the cheap lines
  set A := cheapLineMass G γ P with hA
  have hP1le : ∀ R, ∑' p, P R p ≤ 1 := fun R => (hP1 R).le
  -- the Markov bound
  have hx' : ∀ R, ∑' p, P R p * G.prodCharge γ x p ≤ x R := fun R => by
    calc ∑' p, P R p * G.prodCharge γ x p ≤ ∑' p, m R p * x R := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          rw [hPdef, pricingOutput_apply, ENNReal.mul_comm_div]
          exact mul_le_of_le_one_right' ENNReal.div_self_le_one
      _ = G.shareScale m R * x R := by rw [ENNReal.tsum_mul_right, shareScale_apply]
      _ ≤ x R := mul_le_of_le_one_left' (hms R)
  have hbound : ∀ N R (c : ℝ≥0), (c : ℝ≥0∞) * (1 - t N R) ≤ c * A N R c + x R :=
    mul_one_sub_iterate_generatingMap_zero_le hx.pricedLaw hx'
  -- the limit of the cheap-line mass propagates along a reference of charge at most `c`
  have hzero := eq_zero_of_ne_zero_imp_exists_reference hpd.2
    (exists_reference_iInf_cheapLineMass_ne_zero (γ := γ) hP1le)
  -- conclusion: `n · (1 - q R) ≤ x R` at every `n`
  funext R
  refine le_antisymm (hq1 R) ?_
  by_contra hlt
  have hpos : 1 - G.extinctionVector P R ≠ 0 := (tsub_pos_of_lt (not_le.mp hlt)).ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hpos (hx.ne_top R)
  have hlim : ((n : ℝ≥0) : ℝ≥0∞) * (1 - G.extinctionVector P R) ≤ x R := by
    have h : ∀ N, ((n : ℝ≥0) : ℝ≥0∞) * (1 - G.extinctionVector P R) ≤
        (n : ℝ≥0) * A N R n + x R := fun N =>
      le_trans (by gcongr; exact htq N R) (hbound N R n)
    calc ((n : ℝ≥0) : ℝ≥0∞) * (1 - G.extinctionVector P R)
        ≤ ⨅ N, ((n : ℝ≥0) * A N R n + x R) := le_iInf h
      _ = (n : ℝ≥0) * (⨅ N, A N R n) + x R := by
          rw [← ENNReal.iInf_add, ENNReal.mul_iInf fun h _ => absurd h ENNReal.coe_ne_top]
      _ = x R := by rw [hzero R n, mul_zero, zero_add]
  rw [ENNReal.coe_natCast] at hlim
  exact absurd (hn.trans_le hlim) (lt_irrefl _)

end CountableSkeleton

end PricedGrammars
