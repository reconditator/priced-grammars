/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.ChargedOperator.ChargedWellPosed
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.Order.FiniteHeightFixedPoint

/-!
# A nonnegative function in place of the charge: the fixed point at shares

The operator at shares `Φ_{γ,m}` (`Skeleton.chargedPhiAtShares`) is read here with a nonnegative
function `γ` on productions in place of a positive charge. Under the no-free-derivation condition
(`Skeleton.NoFreeDerivation`; by `Skeleton.noFreeDerivation_iff` it says: `γ ≠ 0` on every
production that references no rule) on a productive skeleton, at positive subnormalised shares, the
operator has exactly one fixed point in the nonnegative orthant (under the reading of a vanishing
term described below); that fixed point is strictly positive and at least every `c` that is at most
`γ` on the productions that reference no rule.

## Main results

* `exists_isNonnegFixedPoint_of_noFreeDerivation` — `0 ≤ γ`,
  productive, positive subnormalised shares, `0 < c ≤ γ` on the productions that reference no
  rule: a fixed point at least `c` everywhere.
* `pos_of_isNonnegFixedPoint_of_noFreeDerivation` — `0 ≤ γ`, no free derivation,
  productive, positive shares: every fixed point is strictly positive.
* `isNonnegFixedPoint_le_of_reachesCharged` — `0 ≤ γ`, nonempty, every rule reaches a charged
  production, positive shares: a strictly positive fixed point with positive production charges lies
  below every strictly positive fixed point.
* `existsUnique_isNonnegFixedPoint_of_noFreeDerivation` — `0 ≤ γ`, no free derivation,
  productive, positive subnormalised shares: exactly one fixed point.
* `le_of_isNonnegFixedPoint_of_noFreeDerivation` — the same hypotheses: every fixed point is at
  least every `c` at most `γ` on the productions that reference no rule.
* `noFreeDerivation_of_prodCharge_pos` — a state at which every production charge is
  positive forces the no-free-derivation condition.
* `prodCharge_pos_of_nonneg_of_pos_free` — `0 ≤ γ`, `γ > 0` on every production that references
  no rule, a strictly positive state: every production charge is positive
  there (no hypothesis on the skeleton or the shares). It restates `Skeleton.prodCharge_pos`
  under the condition on the productions that reference no rule; its converse, at any state, is
  `charge_pos_of_prodCharge_pos`.

## Modeling decisions

* This is a statement about the operator beyond the contract of the pricing, which requires a
  positive charge on every active production; it widens nothing that is priced. Here `γ` is a
  real function on productions with `0 ≤ γ`, and its value at a production that references a rule
  is any nonnegative number, zero included.
* Shares are positive (`IsUnnormalizedShares`). Existence, uniqueness and the floor also read
  subnormalisation `Σ_p m_p ≤ n_R` (`IsShareSubnormalized`), which every share vector satisfies;
  strict positivity of a fixed point reads positivity of the shares only.
* The harmonic sum reads `0⁻¹` as `0`, so a production whose production charge vanishes at a state
  drops out of the sum there. Under the no-free-derivation condition every production
  charge is positive at a strictly positive state
  (`NoFreeDerivation.prodCharge_pos`), and every fixed point is strictly positive; so at a fixed
  point no vanishing term is met. That no fixed point has a zero coordinate is proved under this
  reading of a vanishing term only; no statement is made under a reading that gives the rule the
  value `0` there.
* Existence is a fixed point of the operator in the box between the constant `c` and a fixed
  point of the positive charge `γ + 1` (`ChargedSolveDynamics.exists_isNonnegFixedPoint`), on
  which the operator is monotone, by Knaster–Tarski on an order interval
  (`MonotoneOn.exists_isFixedPt_of_monotoneOn_Icc`); leastness is not claimed.

## Scope

* Finite skeletons; no countable statement is made.
* Every result assumes `0 ≤ γ`; a function with a negative value is not treated.
* The iteration is not treated: neither the iteration from zero, nor convergence from other
  starts, the stopping rule or rates; nor an upper bound on the fixed point.
* The converse is stated for a state at which every production charge is
  positive; at a state where one vanishes no converse is claimed.

## Tags

charge, harmonic mean, fixed point, existence, uniqueness, share vector
-/

@[expose] public section

noncomputable section

namespace PricedGrammars
namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- Under the no-free-derivation condition a nonnegative function on productions has a positive
lower bound on the productions that reference no rule. -/
theorem exists_pos_le_charge_of_noFreeDerivation {γ : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hnfd : G.NoFreeDerivation γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → c ≤ γ R p := by
  classical
  have h2 := (noFreeDerivation_iff γ).mp hnfd
  set T : Finset (Σ R, G.Production R) :=
    Finset.univ.filter (fun e => ∀ S, G.mult e.1 e.2 S = 0)
  by_cases hT : T.Nonempty
  · obtain ⟨e, he, hmin⟩ := T.exists_min_image (fun e => γ e.1 e.2) hT
    have hep : (∀ S, G.mult e.1 e.2 S = 0) := (Finset.mem_filter.mp he).2
    refine ⟨γ e.1 e.2, lt_of_le_of_ne (hγ _ _) (Ne.symm (h2 _ _ hep)), fun R p hp => ?_⟩
    exact hmin ⟨R, p⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  · exact ⟨1, one_pos, fun R p hp =>
      absurd ⟨⟨R, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩ hT⟩

/-- If `c ≥ 0` bounds `γ` from below on the productions that reference no rule and the state from
below everywhere, it bounds every production charge from below. Here `γ` is nonnegative. -/
theorem le_prodCharge_of_le_charge {γ : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) {c : ℝ} (hc : 0 ≤ c)
    (hcγ : ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → c ≤ γ R p)
    {x : V → ℝ} (hx : ∀ S, c ≤ x S) {R : V} (p : G.Production R) :
    c ≤ G.prodCharge γ x p := by
  have hs : 0 ≤ ∑ S', (G.mult R p S' : ℝ) * x S' :=
    Finset.sum_nonneg fun S' _ => mul_nonneg (Nat.cast_nonneg _) (hc.trans (hx S'))
  by_cases hex : ∃ S, G.mult R p S ≠ 0
  · obtain ⟨S, hS⟩ := hex
    have h1 : (1 : ℝ) ≤ G.mult R p S := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
    have hle : (G.mult R p S : ℝ) * x S ≤ ∑ S', (G.mult R p S' : ℝ) * x S' :=
      Finset.single_le_sum (f := fun S' => (G.mult R p S' : ℝ) * x S')
        (fun S' _ => mul_nonneg (Nat.cast_nonneg _) (hc.trans (hx S'))) (Finset.mem_univ S)
    have : c ≤ (G.mult R p S : ℝ) * x S := by nlinarith [hx S]
    simp only [prodCharge]
    linarith [hγ R p]
  · push Not at hex
    have := hcγ R p hex
    simp only [prodCharge]
    linarith

/-- **Existence with a floor.** For a nonnegative `γ` on a productive skeleton, at positive
subnormalised shares, the operator at shares has a fixed point at least `c`, for every `c > 0` at
most `γ` on the productions that reference no rule; where such a `c` exists there is no free
derivation, since every derivation has a leaf. By a monotone map of the box between `c` and a fixed
point of the positive charge `γ + 1` into itself. -/
theorem exists_isNonnegFixedPoint_of_noFreeDerivation
    {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hG : G.Productive) (hm : G.IsUnnormalizedShares m) (hsub : G.IsShareSubnormalized m)
    {c : ℝ} (hc : 0 < c)
    (hcγ : ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → c ≤ γ R p) :
    ∃ Γ, G.IsNonnegFixedPoint γ m Γ ∧ ∀ R, c ≤ Γ R := by
  classical
  set γ' : G.ProdFun := fun R p => γ R p + 1 with hγ'def
  have hγ'pos : G.IsPositiveCharge γ' := fun R p => by simp only [hγ'def]; linarith [hγ R p]
  have hγle : ∀ R (p : G.Production R), γ R p ≤ γ' R p := fun R p => by
    simp only [hγ'def]; linarith
  obtain ⟨B, hB⟩ := ChargedSolveDynamics.exists_isNonnegFixedPoint hγ'pos hm hG
  have hfl : ∀ x : V → ℝ, (∀ S, c ≤ x S) → ∀ R, c ≤ G.chargedPhiAtShares γ m x R :=
    fun x hx R => ChargedSolveBracket.le_chargedPhiAtShares_of_le_prodCharge hm hsub hc
      fun p => le_prodCharge_of_le_charge hγ hc.le hcγ hx p
  have hcB : (fun _ => c) ≤ B := by
    refine ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ'pos hm
      ⟨fun _ => hc.le, fun R => ?_⟩ hB.isSupersolution
    exact ChargedSolveBracket.le_chargedPhiAtShares_of_le_prodCharge hm hsub hc
      fun p => (le_prodCharge_of_le_charge hγ hc.le hcγ (fun _ => le_rfl) p).trans
        (prodCharge_mono_charge hγle _ p)
  have hpc : ∀ x : V → ℝ, (∀ S, c ≤ x S) → ∀ R (p : G.Production R),
      0 < G.prodCharge γ x p := fun x hx R p =>
    hc.trans_le (le_prodCharge_of_le_charge hγ hc.le hcγ hx p)
  have hmaps : ∀ x ∈ Set.Icc (fun _ : V => c) B,
      G.chargedPhiAtShares γ m x ∈ Set.Icc (fun _ => c) B := by
    intro x hx
    refine ⟨fun R => hfl x hx.1 R, fun R => ?_⟩
    calc G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ m B R :=
          chargedPhiAtShares_mono hm hx.2 (hpc x hx.1) R
      _ ≤ G.chargedPhiAtShares γ' m B R :=
          chargedPhiAtShares_mono_charge hm hγle (hpc B fun S => hcB S) R
      _ = B R := hB.2 R
  obtain ⟨x, hx, hfx⟩ := MonotoneOn.exists_isFixedPt_of_monotoneOn_Icc hcB hmaps
    (fun x hx _ _ hxy => chargedPhiAtShares_mono hm hxy (hpc x hx.1))
  exact ⟨x, ⟨fun R => hc.le.trans (hx.1 R), fun R => congrFun hfx R⟩, fun R => hx.1 R⟩

/-- **Every fixed point is strictly positive.** For a nonnegative `γ` without free derivations
on a productive skeleton, at positive shares, every fixed point of the operator at shares
(nonnegative by definition) is strictly positive at every rule. -/
theorem pos_of_isNonnegFixedPoint_of_noFreeDerivation
    {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hnfd : G.NoFreeDerivation γ)
    (hG : G.Productive) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) : 0 < Γ R := by
  by_contra hcon
  have hzero : ∀ R, ¬ 0 < Γ R → ∀ p : G.Production R,
      γ R p = 0 ∧ ∀ S, G.mult R p S ≠ 0 → Γ S = 0 := by
    intro R hR p
    have h0 : Γ R = 0 := le_antisymm (not_lt.mp hR) (hΓ.1 R)
    have hfix := hΓ.2 R
    rw [chargedPhiAtShares_apply, h0] at hfix
    have hn : (0 : ℝ) < G.n R := by exact_mod_cast G.n_pos R
    have hsum : ∑ q : G.Production R, m R q * (G.prodCharge γ Γ q)⁻¹ = 0 := by
      rcases div_eq_zero_iff.mp hfix with h | h
      · exact absurd h hn.ne'
      · exact h
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => mul_nonneg (hm R q).le
      (inv_nonneg.mpr (prodCharge_nonneg hγ hΓ.1 q)))).mp hsum p (Finset.mem_univ p)
    have hpc : G.prodCharge γ Γ p = 0 := by
      rcases mul_eq_zero.mp hterm with h | h
      · exact absurd h (hm R p).ne'
      · exact inv_eq_zero.mp h
    simp only [prodCharge] at hpc
    have hs : 0 ≤ ∑ S, (G.mult R p S : ℝ) * Γ S :=
      Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hΓ.1 S)
    have hg : γ R p = 0 := le_antisymm (by linarith) (hγ R p)
    refine ⟨hg, fun S hS => ?_⟩
    have h0s : ∑ S, (G.mult R p S : ℝ) * Γ S = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => mul_nonneg (Nat.cast_nonneg _)
      (hΓ.1 S))).mp h0s S (Finset.mem_univ S)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by exact_mod_cast h) hS
    · exact h
  have key : ∀ R, G.IsProductive R → ¬ 0 < Γ R → G.IsNullable γ R := by
    intro R hR
    induction hR with
    | step p _ ih =>
        intro hz
        obtain ⟨hg, hrefs⟩ := hzero _ hz p
        exact IsNullable.step p hg fun S hS => ih S hS (by rw [hrefs S hS]; exact lt_irrefl 0)
  exact hnfd R (key R (hG R) hcon)

/-- The strict harmonic comparison at shares: if `t·γ_y(p) ≤ γ_x(p)` at every production of a rule,
with strict inequality at one, then `t·Φ(y) < Φ(x)` there. Here `0 < t`, `m` is a family of
unnormalised shares, and the production charges of `y` at the rule are positive. -/
lemma lt_chargedPhiAtShares_of_prodCharge_lt {γ m : G.ProdFun} {x y : V → ℝ} {t : ℝ}
    (hm : G.IsUnnormalizedShares m) (ht : 0 < t) {R : V}
    (hy : ∀ p : G.Production R, 0 < G.prodCharge γ y p)
    (hle : ∀ p : G.Production R, t * G.prodCharge γ y p ≤ G.prodCharge γ x p)
    {p₀ : G.Production R} (hlt : t * G.prodCharge γ y p₀ < G.prodCharge γ x p₀) :
    t * G.chargedPhiAtShares γ m y R < G.chargedPhiAtShares γ m x R := by
  have hxpos : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
    lt_of_lt_of_le (mul_pos ht (hy p)) (hle p)
  have hSx := sum_mul_inv_prodCharge_pos hm hxpos
  have hSy := sum_mul_inv_prodCharge_pos hm hy
  have hsum : ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      < ∑ p : G.Production R, t⁻¹ * (m R p * (G.prodCharge γ y p)⁻¹) := by
    refine Finset.sum_lt_sum (fun p _ => ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
    · rw [mul_left_comm, ← mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos ht (hy p)) (hle p)) (hm R p).le
    · rw [mul_left_comm, ← mul_inv]
      exact mul_lt_mul_of_pos_left (inv_strictAnti₀ (mul_pos ht (hy p₀)) hlt) (hm R p₀)
  rw [← Finset.mul_sum] at hsum
  have h2 : t * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      < ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹ := by
    have := mul_lt_mul_of_pos_left hsum ht
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at this
  have hn : (0 : ℝ) < (G.n R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply, ← mul_div_assoc,
    div_lt_div_iff₀ hSy hSx]
  nlinarith [mul_lt_mul_of_pos_left h2 hn]

/-- **Comparison of strictly positive fixed points at shares.** For a nonnegative `γ` on a
nonempty skeleton in which every rule reaches a charged production, at positive
shares, a strictly positive fixed point `y` whose production charges are
positive lies below every strictly positive fixed point `x`. By a minimum-ratio comparison. -/
theorem isNonnegFixedPoint_le_of_reachesCharged [Nonempty V] {γ m : G.ProdFun}
    {x y : V → ℝ} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hm : G.IsUnnormalizedShares m)
    (hreach : ∀ R, G.ReachesCharged γ R)
    (hx : ∀ S, 0 < x S) (hy : ∀ S, 0 < y S)
    (hypay : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ y p)
    (hxfix : G.IsNonnegFixedPoint γ m x) (hyfix : G.IsNonnegFixedPoint γ m y) :
    ∀ S, y S ≤ x S := by
  classical
  obtain ⟨R₀, hR₀⟩ := Finite.exists_min fun R => x R / y R
  set t : ℝ := x R₀ / y R₀ with htdef
  have htpos : 0 < t := div_pos (hx R₀) (hy R₀)
  have hty : ∀ R, t * y R ≤ x R := fun R => (le_div_iff₀ (hy R)).mp (hR₀ R)
  have htR₀ : t * y R₀ = x R₀ := div_mul_cancel₀ (x R₀) (hy R₀).ne'
  have hone : 1 ≤ t := by
    by_contra hcon
    push Not at hcon
    have hstrict : ∀ R, G.ReachesCharged γ R → t * y R < x R := by
      intro R hR
      induction hR with
      | here R p hp =>
          have := lt_chargedPhiAtShares_of_prodCharge_lt hm htpos (hypay _)
            (fun q => mul_prodCharge_le hγ hcon.le hty q) (mul_prodCharge_lt_of_charge hcon hty hp)
          rwa [hxfix.2 _, hyfix.2 _] at this
      | step R p S hS _hreach ih =>
          have := lt_chargedPhiAtShares_of_prodCharge_lt hm htpos (hypay _)
            (fun q => mul_prodCharge_le hγ hcon.le hty q)
            (mul_prodCharge_lt_of_reference hγ hcon.le hty hS ih)
          rwa [hxfix.2 _, hyfix.2 _] at this
    exact absurd (hstrict R₀ (hreach R₀)) (by rw [htR₀]; exact lt_irrefl _)
  intro S
  calc y S = 1 * y S := (one_mul _).symm
    _ ≤ t * y S := mul_le_mul_of_nonneg_right hone (hy S).le
    _ ≤ x S := hty S

/-- **Exactly one fixed point.** For a nonnegative `γ` without free derivations on a productive
skeleton, at positive subnormalised shares, the operator at shares has exactly one fixed point
in the nonnegative orthant. -/
theorem existsUnique_isNonnegFixedPoint_of_noFreeDerivation
    {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hnfd : G.NoFreeDerivation γ)
    (hG : G.Productive) (hm : G.IsUnnormalizedShares m) (hsub : G.IsShareSubnormalized m) :
    ∃! Γ, G.IsNonnegFixedPoint γ m Γ := by
  obtain ⟨c, hc, hcγ⟩ := exists_pos_le_charge_of_noFreeDerivation hγ hnfd
  obtain ⟨Γ, hΓ, -⟩ :=
    exists_isNonnegFixedPoint_of_noFreeDerivation hγ hG hm hsub hc hcγ
  refine ⟨Γ, hΓ, fun Γ' hΓ' => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact funext fun R => isEmptyElim R
  have hp := pos_of_isNonnegFixedPoint_of_noFreeDerivation hγ hnfd hG hm hΓ
  have hp' := pos_of_isNonnegFixedPoint_of_noFreeDerivation hγ hnfd hG hm hΓ'
  have hreach := fun R => IsProductive.reachesCharged hγ hnfd (hG R)
  exact funext fun S => le_antisymm
    (isNonnegFixedPoint_le_of_reachesCharged hγ hm hreach hp hp'
      (fun R p => NoFreeDerivation.prodCharge_pos hγ hnfd hp' p) hΓ hΓ' S)
    (isNonnegFixedPoint_le_of_reachesCharged hγ hm hreach hp' hp
      (fun R p => NoFreeDerivation.prodCharge_pos hγ hnfd hp p) hΓ' hΓ S)

/-- **The floor.** For a nonnegative `γ` without free derivations on a productive skeleton, at
positive subnormalised shares, every fixed point of the operator at shares is at least every `c`
that is at most `γ` on the productions that reference no rule. -/
theorem le_of_isNonnegFixedPoint_of_noFreeDerivation {γ m : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hnfd : G.NoFreeDerivation γ)
    (hG : G.Productive) (hm : G.IsUnnormalizedShares m) (hsub : G.IsShareSubnormalized m)
    {c : ℝ} (hcγ : ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → c ≤ γ R p)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) : c ≤ Γ R := by
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (hΓ.1 R)
  obtain ⟨Γ', hΓ', hle⟩ :=
    exists_isNonnegFixedPoint_of_noFreeDerivation hγ hG hm hsub hc hcγ
  rw [(existsUnique_isNonnegFixedPoint_of_noFreeDerivation hγ hnfd hG hm hsub).unique
    hΓ hΓ']
  exact hle R

/-- At a production that references no rule its production charge is `γ` itself, so a
state at which every production charge is positive forces `γ > 0` there. -/
theorem charge_pos_of_prodCharge_pos {γ : G.ProdFun} {Γ : V → ℝ}
    (hpay : ∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p) {R : V} {p : G.Production R}
    (hp : ∀ S, G.mult R p S = 0) : 0 < γ R p := by
  have := hpay R p
  simpa only [prodCharge, hp, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    using this

/-- **The converse.** On a skeleton, a state at which every production
charge is positive exists only if `γ` has no free derivation. -/
theorem noFreeDerivation_of_prodCharge_pos {γ : G.ProdFun} {Γ : V → ℝ}
    (hpay : ∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p) : G.NoFreeDerivation γ :=
  (noFreeDerivation_iff γ).mpr fun _ _ hp => (charge_pos_of_prodCharge_pos hpay hp).ne'

/-- **Positive production charges at a strictly positive state.** For `γ ≥ 0`, positive on every
production that references no rule, every production charge is positive at
every strictly positive state. -/
theorem prodCharge_pos_of_nonneg_of_pos_free {γ : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hfree : ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → 0 < γ R p)
    {x : V → ℝ} (hx : ∀ S, 0 < x S) {R : V} (p : G.Production R) :
    0 < G.prodCharge γ x p := by
  by_cases h : ∀ S, G.mult R p S = 0
  · exact prodCharge_pos hγ hx (Or.inl (hfree R p h).ne')
  · exact prodCharge_pos hγ hx (Or.inr (not_forall.mp h))

end Skeleton
end PricedGrammars
