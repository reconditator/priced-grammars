/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Skeleton.ReferenceComponents
public import PricedGrammars.Solver.ExpectedChargeCertificates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Pricing.ComponentSystems
import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Skeleton.ComponentStructure

/-!
# Fixed points of one component's tree system with the values below frozen

For a strongly connected class `C` of the reference graph of a productive finite skeleton `G`,
a proper strictly positive law `Q`, and a vector `b ∈ [0,1]^V` of values frozen off `C`, the
*frame fixed points* are the vectors `x ∈ [0,1]^V` with `x = b` off `C` and `f_Q(x) = x` on `C`.

## Main results

* `Skeleton.frameFixed_defect_exists`, `Skeleton.frameFixed_defect_unique` — with a defect (some
  rule referenced from `C` and outside it has `b < 1`) there is exactly one frame fixed point,
  and it is `< 1` on `C`.
* `Skeleton.frameFixed_noDefect_dichotomy`, `..._radius_gt_one`, `..._exists`, `..._unique`,
  `..._le` — a frame fixed point is `1` on `C` or `< 1` on it; without a defect one `< 1` exists
  iff the block radius of the mean matrix on `C` exceeds one, is unique, and lies below every
  frame fixed point.

## Modeling decisions

* The radius is the real component radius `Matrix.componentRadius (G.meanMatrix Q) C`.
* Productivity enters only where the singular case (every production of every rule of `C`
  has exactly one reference in `C`) must be excluded.

## Scope

Finite skeletons only.

## Tags

tree system, fixed point, component, defect, Perron vector
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Algebra of products -/

/-- **Convexity of a product along a segment**: nonnegative factors lying under the chord between
nonnegative endpoints `a ≤ b`, all at one parameter `0 ≤ l ≤ 1`, give a product under the chord of
the products. -/
theorem prod_convex_le {ι : Type*} (s : Finset ι) {a b f : ι → ℝ} {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (hf0 : ∀ i, 0 ≤ f i)
    (hf : ∀ i, f i ≤ (1 - l) * a i + l * b i) :
    ∏ i ∈ s, f i ≤ (1 - l) * ∏ i ∈ s, a i + l * ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    have hA : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i _ => ha i
    have hAB : ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i :=
      Finset.prod_le_prod (fun i _ => ha i) fun i _ => hab i
    have hF : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i _ => hf0 i
    have h1 : f j * ∏ i ∈ s, f i ≤
        ((1 - l) * a j + l * b j) * ((1 - l) * ∏ i ∈ s, a i + l * ∏ i ∈ s, b i) :=
      mul_le_mul (hf j) ih hF (by nlinarith [ha j, hab j])
    have h2 : 0 ≤ l * (1 - l) * ((b j - a j) * (∏ i ∈ s, b i - ∏ i ∈ s, a i)) :=
      mul_nonneg (mul_nonneg hl0 (sub_nonneg.2 hl1))
        (mul_nonneg (sub_nonneg.2 (hab j)) (sub_nonneg.2 hAB))
    nlinarith

/-- **Powers are convex along a chord**: `((1 − l)·a + l·b)^n ≤ (1 − l)·a^n + l·b^n` for `a, b ≥ 0`
and `0 ≤ l ≤ 1`. -/
theorem pow_chord_le {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (n : ℕ) :
    ((1 - l) * a + l * b) ^ n ≤ (1 - l) * a ^ n + l * b ^ n := by
  have := (convexOn_pow n).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) (sub_nonneg.2 hl1) hl0
    (by ring)
  simpa [smul_eq_mul] using this

omit [DecidableEq V] in
/-- **Monomials are convex along a segment between ordered nonnegative points**: for `0 ≤ e ≤ z` and
`0 ≤ l ≤ 1`, `Π_S ((1 − l)·e_S + l·z_S)^{c_S} ≤ (1 − l)·Π_S e_S^{c_S} + l·Π_S z_S^{c_S}`. -/
theorem monomial_chord_le (c : V → ℕ) {e z : V → ℝ} {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (he : ∀ S, 0 ≤ e S) (hez : ∀ S, e S ≤ z S) :
    ∏ S, ((1 - l) * e S + l * z S) ^ c S ≤
      (1 - l) * ∏ S, e S ^ c S + l * ∏ S, z S ^ c S := by
  refine prod_convex_le Finset.univ hl0 hl1 (fun S => pow_nonneg (he S) _)
    (fun S => pow_le_pow_left₀ (he S) (hez S) _)
    (fun S => pow_nonneg (by nlinarith [he S, hez S]) _) fun S => ?_
  exact pow_chord_le (he S) ((he S).trans (hez S)) hl0 hl1 _

/-- The invariant of the strict chord inequality at `τ`, for two numbers `A`, `B` and a count `k`:
`0 ≤ A`, `0 ≤ B ≤ 1` and `A ≤ (1 − τ) + τ·B`, with `B < 1` once `k ≥ 1` and `A < (1 − τ) + τ·B` once
`k ≥ 2`. -/
def StrictInv (τ : ℝ) (t : ℝ × ℝ × Multiplicative ℕ) : Prop :=
  0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ t.2.1 ≤ 1 ∧ t.1 ≤ (1 - τ) + τ * t.2.1 ∧
    (1 ≤ Multiplicative.toAdd t.2.2 → t.2.1 < 1) ∧
    (2 ≤ Multiplicative.toAdd t.2.2 → t.1 < (1 - τ) + τ * t.2.1)

theorem strictInv_mul {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {s t : ℝ × ℝ × Multiplicative ℕ}
    (hs : StrictInv τ s) (ht : StrictInv τ t) : StrictInv τ (s * t) := by
  obtain ⟨X1, Y1, N1⟩ := s
  obtain ⟨X2, Y2, N2⟩ := t
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ht
  simp only [Prod.mk_mul_mk] at *
  have hB1 : 0 < (1 - τ) + τ * Y1 := by nlinarith
  have hB2 : 0 < (1 - τ) + τ * Y2 := by nlinarith
  have hslack : (1 - τ) + τ * (Y1 * Y2) - ((1 - τ) + τ * Y1) * ((1 - τ) + τ * Y2) =
      τ * (1 - τ) * ((1 - Y1) * (1 - Y2)) := by ring
  have hs0 : 0 ≤ τ * (1 - τ) * ((1 - Y1) * (1 - Y2)) :=
    mul_nonneg (mul_nonneg h0.le (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hw : X1 * X2 ≤ ((1 - τ) + τ * Y1) * ((1 - τ) + τ * Y2) :=
    mul_le_mul a4 b4 b1 hB1.le
  refine ⟨mul_nonneg a1 b1, mul_nonneg a2 b2, by nlinarith, by nlinarith, ?_, ?_⟩
  · intro hN
    simp only [toAdd_mul] at hN
    rcases Nat.lt_or_ge 0 (Multiplicative.toAdd N1) with h | h
    · nlinarith [a5 h]
    · have : 1 ≤ Multiplicative.toAdd N2 := by omega
      nlinarith [b5 this]
  · intro hN
    simp only [toAdd_mul] at hN ⊢
    by_cases hN1 : 2 ≤ Multiplicative.toAdd N1
    · have h6 := a6 hN1
      have : X1 * X2 ≤ X1 * ((1 - τ) + τ * Y2) := mul_le_mul_of_nonneg_left b4 a1
      nlinarith [mul_lt_mul_of_pos_right h6 hB2]
    · by_cases hN2 : 2 ≤ Multiplicative.toAdd N2
      · have h6 := b6 hN2
        have : X1 * X2 ≤ ((1 - τ) + τ * Y1) * X2 := mul_le_mul_of_nonneg_right a4 b1
        nlinarith [mul_lt_mul_of_pos_left h6 hB1]
      · have e1 : 1 ≤ Multiplicative.toAdd N1 := by omega
        have e2 : 1 ≤ Multiplicative.toAdd N2 := by omega
        have y1 := a5 e1
        have y2 := b5 e2
        have : 0 < τ * (1 - τ) * ((1 - Y1) * (1 - Y2)) :=
          mul_pos (mul_pos h0 (by linarith)) (mul_pos (by linarith) (by linarith))
        nlinarith

omit [DecidableEq V] in
/-- **Strict chord inequality for monomials**: for `y ∈ [0,1]^V`, `τ ∈ (0,1)`, the monomial at
`(1 - τ) + τ y` lies strictly under the chord towards the monomial at `y` as soon as the
exponents of coordinates `< 1` add up to at least two. -/
theorem monomial_strict_chord (c : V → ℕ) {y : V → ℝ} {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1)
    (hy : ∀ S, 0 ≤ y S ∧ y S ≤ 1)
    (hc : 2 ≤ ∑ S ∈ Finset.univ.filter (fun S => y S < 1), c S) :
    ∏ S, ((1 - τ) + τ * y S) ^ c S < (1 - τ) + τ * ∏ S, y S ^ c S := by
  let M : Submonoid (ℝ × ℝ × Multiplicative ℕ) :=
    { carrier := {t | StrictInv τ t}
      mul_mem' := fun hs ht => strictInv_mul h0 h1 hs ht
      one_mem' := by
        refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩ <;> simp }
  have hg : ∀ S, ((1 - τ) + τ * y S, y S, Multiplicative.ofAdd (if y S < 1 then 1 else 0)) ∈ M := by
    intro S
    obtain ⟨hy0, hy1⟩ := hy S
    refine ⟨by nlinarith, hy0, hy1, le_refl _, ?_, ?_⟩
    · by_cases h : y S < 1 <;> simp [h]
    · by_cases h : y S < 1 <;> simp [h]
  have hmem : ∏ S, ((1 - τ) + τ * y S, y S, Multiplicative.ofAdd (if y S < 1 then 1 else 0)) ^ c S
      ∈ M := M.prod_mem fun S _ => M.pow_mem (hg S) _
  have := hmem.2.2.2.2.2
  simp only [Prod.fst_prod, Prod.snd_prod, Prod.pow_fst, Prod.pow_snd, toAdd_prod,
    toAdd_pow] at this
  refine this ?_
  simpa [Finset.sum_filter, smul_eq_mul, mul_ite] using hc

/-- A *frame fixed point* of the tree system of `Q` on `C` with values `b` frozen off `C`: a vector
of `[0,1]^V` that equals `b` off `C` and that the generating map of `Q` fixes at every rule of `C`.
-/
def IsFrameFixed (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) (b x : V → ℝ) : Prop :=
  (∀ R, 0 ≤ x R ∧ x R ≤ 1) ∧ (∀ S, S ∉ C → x S = b S) ∧
    ∀ R ∈ C, G.generatingMap Q x R = x R

/-- No defect: every rule referenced from `C` and lying outside `C` is frozen at one. -/
def NoDefect (G : Skeleton V) (C : Finset V) (b : V → ℝ) : Prop :=
  ∀ R ∈ C, ∀ p : G.Production R, ∀ S, G.mult R p S ≠ 0 → S ∉ C → b S = 1

/-- A defect: some rule referenced from `C` and lying outside `C` is frozen below one. -/
def HasDefect (G : Skeleton V) (C : Finset V) (b : V → ℝ) : Prop :=
  ∃ R ∈ C, ∃ p : G.Production R, ∃ S, G.mult R p S ≠ 0 ∧ S ∉ C ∧ b S < 1

/-! ### The generating map on the cube, propagation, and least frame fixed points -/

omit [DecidableEq V] in
theorem gen_nonneg {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {z : V → ℝ} (hz : ∀ R, 0 ≤ z R)
    (R : V) : 0 ≤ G.generatingMap Q z R :=
  Finset.sum_nonneg fun p _ =>
    mul_nonneg (hQ.1 R p) (Finset.prod_nonneg fun S _ => pow_nonneg (hz S) _)

omit [DecidableEq V] in
theorem gen_le_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {z : V → ℝ}
    (hz : ∀ R, 0 ≤ z R ∧ z R ≤ 1) (R : V) : G.generatingMap Q z R ≤ 1 := by
  rw [generatingMap_apply]
  calc ∑ p : G.Production R, Q R p * ∏ S, z S ^ G.mult R p S
      ≤ ∑ p : G.Production R, Q R p * 1 :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (Finset.prod_le_one (fun S _ => pow_nonneg (hz S).1 _)
            fun S _ => pow_le_one₀ (hz S).1 (hz S).2) (hQ.1 R p)
    _ = 1 := by simp [hQ.2 R]

omit [DecidableEq V] in
theorem gen_mono {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {z z' : V → ℝ} (hz : ∀ R, 0 ≤ z R)
    (hzz : ∀ R, z R ≤ z' R) (R : V) : G.generatingMap Q z R ≤ G.generatingMap Q z' R :=
  Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun S _ => pow_nonneg (hz S) _)
      fun S _ => pow_le_pow_left₀ (hz S) (hzz S) _) (hQ.1 R p)

omit [DecidableEq V] in
/-- **Propagation, one step**: at a vector of the cube where the generating map of a strictly
positive proper law equals `1` at `R`, every rule referenced by `R` is at `1`. -/
theorem eq_one_of_gen_eq_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    {z : V → ℝ} (hz : ∀ R, 0 ≤ z R ∧ z R ≤ 1) {R S : V} (hR : G.generatingMap Q z R = 1)
    (p : G.Production R) (hS : G.mult R p S ≠ 0) : z S = 1 := by
  classical
  have hprod : ∀ p' : G.Production R, ∏ T, z T ^ G.mult R p' T ≤ 1 := fun p' =>
    Finset.prod_le_one (fun T _ => pow_nonneg (hz T).1 _)
      fun T _ => pow_le_one₀ (hz T).1 (hz T).2
  have hfix : 1 = ∑ p' : G.Production R, Q R p' * ∏ T, z T ^ G.mult R p' T := by
    rw [← generatingMap_apply]; exact hR.symm
  have hsum : ∑ p' : G.Production R, Q R p' * (1 - ∏ T, z T ^ G.mult R p' T) = 0 := by
    have : ∑ p' : G.Production R, Q R p' * (1 - ∏ T, z T ^ G.mult R p' T) =
        ∑ p' : G.Production R, Q R p' - ∑ p' : G.Production R, Q R p' *
          ∏ T, z T ^ G.mult R p' T := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hQ.2 R, ← hfix]
    ring
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
    mul_nonneg (hQ.1 R p') (sub_nonneg.2 (hprod p'))).1 hsum p (Finset.mem_univ p)
  have h1 : ∏ T, z T ^ G.mult R p T = 1 := by
    rcases mul_eq_zero.1 hterm with h | h
    · exact absurd h (hpos R p).ne'
    · linarith
  have hle : ∏ T, z T ^ G.mult R p T ≤ z S ^ G.mult R p S := by
    rw [← Finset.mul_prod_erase Finset.univ (fun T => z T ^ G.mult R p T) (Finset.mem_univ S)]
    refine mul_le_of_le_one_right (pow_nonneg (hz S).1 _) ?_
    exact Finset.prod_le_one (fun T _ => pow_nonneg (hz T).1 _)
      fun T _ => pow_le_one₀ (hz T).1 (hz T).2
  have h2 : z S ^ G.mult R p S = 1 :=
    le_antisymm (pow_le_one₀ (hz S).1 (hz S).2) (h1 ▸ hle)
  exact (pow_eq_one_iff_of_nonneg (hz S).1 hS).1 h2

/-- **Spreading through a component**: a property that passes from a rule of a component `C` to each
rule of `C` it references holds on all of `C` once it holds at one rule. -/
theorem spread_comp {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    (Z : V → Prop)
    (hZ : ∀ R ∈ C, Z R → ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → S ∈ C → Z S)
    {R S : V} (hR : R ∈ C) (hS : S ∈ C) (hZR : Z R) : Z S := by
  obtain ⟨R₀, rfl⟩ := hC
  by_cases hRS : R = S
  · exact hRS ▸ hZR
  · have hreach := Condensation.reach_of_mem_component_of_ne G hR hS hRS
    have key : ∀ S', Condensation.ReachByStep G R S' → S' ∈ Condensation.component G R₀ → Z S' := by
      intro S' h
      induction h with
      | single hab =>
          obtain ⟨p, hp⟩ := hab
          exact fun hS' => hZ R hR hZR p _ hp hS'
      | tail hRb hbc ih =>
          rename_i b c
          obtain ⟨p, hp⟩ := hbc
          intro hc
          have hb : b ∈ Condensation.component G R₀ :=
            Condensation.mem_component_of_reach_of_reach G hR hc hRb
              (Relation.TransGen.single ⟨p, hp⟩)
          exact hZ b hb (ih hb) p c hp hc
    exact key S hreach hS

omit [DecidableEq V] in
/-- There is a least frame fixed point, below every frame supersolution: every vector of `[0,1]^V`
that equals `b` off `C` and that the generating map of `Q` does not raise at any rule of `C`. Here
`Q` is proper, and `b`, whose values are frozen off `C`, lies between zero and one at every rule. -/
theorem exists_least_frameFixed {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {C : Finset V}
    {b : V → ℝ} (hb : ∀ S, 0 ≤ b S ∧ b S ≤ 1) :
    ∃ e, IsFrameFixed G Q C b e ∧ ∀ y : V → ℝ, (∀ R, 0 ≤ y R ∧ y R ≤ 1) →
      (∀ S, S ∉ C → y S = b S) → (∀ R ∈ C, G.generatingMap Q y R ≤ y R) → e ≤ y := by
  classical
  let toI : (V → unitInterval) → V → ℝ := fun y R => (y R : ℝ)
  have hI : ∀ y : V → unitInterval, ∀ R, 0 ≤ toI y R ∧ toI y R ≤ 1 := fun y R => (y R).2
  let T : (V → unitInterval) →o (V → unitInterval) :=
    { toFun := fun y R => if h : R ∈ C then
          ⟨G.generatingMap Q (toI y) R, gen_nonneg hQ (fun S => (hI y S).1) R,
            gen_le_one hQ (hI y) R⟩
        else ⟨b R, hb R⟩
      monotone' := by
        intro y y' hyy R
        by_cases h : R ∈ C
        · simp only [h, dite_true]
          exact gen_mono hQ (fun S => (hI y S).1) (fun S => hyy S) R
        · simp [h] }
  have hT : ∀ y R, (T y R : ℝ) = if R ∈ C then G.generatingMap Q (toI y) R else b R := by
    intro y R
    by_cases h : R ∈ C <;> simp [T, h]
  refine ⟨toI (OrderHom.lfp T), ⟨hI _, fun S hS => ?_, fun R hR => ?_⟩, fun y hy hyb hyC => ?_⟩
  · have := congrFun (OrderHom.map_lfp T) S
    have h2 := hT (OrderHom.lfp T) S
    rw [this] at h2
    simpa [hS, toI] using h2
  · have := congrFun (OrderHom.map_lfp T) R
    have h2 := hT (OrderHom.lfp T) R
    rw [this] at h2
    simpa [hR, toI] using h2.symm
  · let y' : V → unitInterval := fun R => ⟨y R, hy R⟩
    have : T y' ≤ y' := by
      intro R
      by_cases h : R ∈ C
      · change (T y' R : ℝ) ≤ y R
        rw [hT]; simpa [h, toI, y'] using hyC R h
      · change (T y' R : ℝ) ≤ y R
        rw [hT]; simp [h, hyb R h]
    intro R
    exact OrderHom.lfp_le T this R

omit [DecidableEq V] in
/-- **The first-hitting point.** Between two frame fixed points `e ≤ x`, with `x < 1` on `C` and `e
≠ x`, the ray from `e` through `x` leaves the cube at a time `t > 1`; at that point `z` the
generating map is above the identity on `C` (convexity along the ray), and some coordinate of `C`
equals one. Here `Q` is proper. -/
theorem exists_hitting {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {C : Finset V} {b e x : V → ℝ}
    (he : IsFrameFixed G Q C b e) (hx : IsFrameFixed G Q C b x) (hex : ∀ R, e R ≤ x R)
    (hxl : ∀ R ∈ C, x R < 1) (hne : ∃ R ∈ C, e R < x R) :
    ∃ (t : ℝ) (z : V → ℝ), 1 < t ∧ (∀ R, z R = e R + t * (x R - e R)) ∧
      (∀ R, 0 ≤ z R ∧ z R ≤ 1) ∧ (∃ i ∈ C, z i = 1) ∧
      ∀ R ∈ C, z R ≤ G.generatingMap Q z R := by
  classical
  obtain ⟨R1, hR1C, hR1⟩ := hne
  let I : Finset V := C.filter fun R => e R < x R
  have hI : I.Nonempty := ⟨R1, by simp [I, hR1C, hR1]⟩
  let τ : V → ℝ := fun R => (1 - e R) / (x R - e R)
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image I τ hI
  have hi0' : i0 ∈ C ∧ e i0 < x i0 := by simpa [I] using hi0
  have hden : 0 < x i0 - e i0 := sub_pos.2 hi0'.2
  have ht1 : 1 < τ i0 := by
    simp only [τ]
    rw [one_lt_div hden]
    linarith [hxl i0 hi0'.1]
  set t := τ i0 with ht
  have ht0 : 0 < t := by linarith
  have hxe_off : ∀ R, R ∉ C → x R = e R := fun R hR => by rw [hx.2.1 R hR, he.2.1 R hR]
  have hxe_eq : ∀ R, ¬ (R ∈ C ∧ e R < x R) → x R = e R := by
    intro R hR
    by_cases hRC : R ∈ C
    · exact le_antisymm (not_lt.1 fun h => hR ⟨hRC, h⟩) (hex R)
    · exact hxe_off R hRC
  have hz1 : ∀ R, e R + t * (x R - e R) ≤ 1 := by
    intro R
    by_cases hR : R ∈ C ∧ e R < x R
    · have hRI : R ∈ I := by simp [I, hR.1, hR.2]
      have h1 : t ≤ τ R := hmin R hRI
      have hd : 0 < x R - e R := sub_pos.2 hR.2
      have : t * (x R - e R) ≤ 1 - e R := by
        have := (le_div_iff₀ hd).1 h1
        linarith
      linarith
    · rw [hxe_eq R hR]; linarith [(he.1 R).2]
  have hzi : e i0 + t * (x i0 - e i0) = 1 := by
    simp only [ht, τ]
    field_simp
    ring
  refine ⟨t, fun R => e R + t * (x R - e R), ht1, fun R => rfl,
    fun R => ⟨?_, hz1 R⟩, ⟨i0, hi0'.1, hzi⟩, fun R hR => ?_⟩
  · nlinarith [(he.1 R).1, hex R]
  · set z : V → ℝ := fun R => e R + t * (x R - e R) with hz
    have hl0 : 0 < 1 / t := by positivity
    have hl1 : 1 / t ≤ 1 := by rw [div_le_one ht0]; linarith
    have hxz : ∀ S, x S = (1 - 1 / t) * e S + (1 / t) * z S := by
      intro S; simp only [hz]; field_simp; ring
    have hmono : ∀ S, e S ≤ z S := fun S => by
      simp only [hz]; nlinarith [hex S]
    have hchord : G.generatingMap Q x R ≤ (1 - 1 / t) * G.generatingMap Q e R +
        (1 / t) * G.generatingMap Q z R := by
      simp only [generatingMap_apply]
      calc ∑ p : G.Production R, Q R p * ∏ S, x S ^ G.mult R p S
          ≤ ∑ p : G.Production R, Q R p * ((1 - 1 / t) * ∏ S, e S ^ G.mult R p S +
              (1 / t) * ∏ S, z S ^ G.mult R p S) := by
            refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hQ.1 R p)
            have := monomial_chord_le (G.mult R p) hl0.le hl1 (fun S => (he.1 S).1) hmono
            simpa only [← hxz] using this
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
    rw [hx.2.2 R hR, he.2.2 R hR] at hchord
    have h2 : (1 / t) * z R ≤ (1 / t) * G.generatingMap Q z R := by
      have := hxz R
      linarith
    exact le_of_mul_le_mul_left h2 hl0

/-- **A defect keeps `C` below one**: at a vector of the cube equal to `b` off `C` with `z ≤ f_Q(z)`
on `C`, a defect forces `z < 1` on all of `C`. Here `Q` is proper and strictly positive and `C` is a
component. -/
theorem lt_one_of_defect {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    {C : Finset V} (hC : ∃ R₀, Condensation.component G R₀ = C) {b z : V → ℝ}
    (hd : HasDefect G C b) (hz : ∀ R, 0 ≤ z R ∧ z R ≤ 1) (hzb : ∀ S, S ∉ C → z S = b S)
    (hzs : ∀ R ∈ C, z R ≤ G.generatingMap Q z R) : ∀ R ∈ C, z R < 1 := by
  intro R hR
  by_contra hnot
  have h1 : z R = 1 := le_antisymm (hz R).2 (not_lt.1 hnot)
  have hall : ∀ T ∈ C, z T = 1 := fun T hT =>
    spread_comp hC (fun T => z T = 1) (fun T hT hzT p S hS _ => eq_one_of_gen_eq_one hQ hpos hz
      (le_antisymm (gen_le_one hQ hz T) (hzT ▸ hzs T hT)) p hS) hR hT h1
  obtain ⟨R', hR', p, S, hS, hSC, hbS⟩ := hd
  have := eq_one_of_gen_eq_one hQ hpos hz (le_antisymm (gen_le_one hQ hz R')
    ((hall R' hR').symm ▸ hzs R' hR')) p hS
  rw [hzb S hSC] at this
  linarith

/-- **Under a defect, one frame fixed point, below one on `C`.** Here `Q` is proper and strictly
positive, `C` is a component, and `b`, whose values are frozen off `C`, lies between zero and one at
every rule. -/
theorem frameFixed_defect_exists_aux {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b : V → ℝ} (hb : ∀ S, 0 ≤ b S ∧ b S ≤ 1) (hd : HasDefect G C b) :
    ∃ e, IsFrameFixed G Q C b e ∧ (∀ R ∈ C, e R < 1) ∧ ∀ y : V → ℝ, IsFrameFixed G Q C b y →
      y = e := by
  obtain ⟨e, he, hleast⟩ := exists_least_frameFixed (C := C) hQ hb
  refine ⟨e, he, lt_one_of_defect hQ hpos hC hd he.1 he.2.1 fun R hR => (he.2.2 R hR).ge,
    fun y hy => ?_⟩
  have hey : ∀ R, e R ≤ y R := hleast y hy.1 hy.2.1 fun R hR => (hy.2.2 R hR).le
  funext R
  by_contra hne
  have hylt := lt_one_of_defect hQ hpos hC hd hy.1 hy.2.1 fun R hR => (hy.2.2 R hR).ge
  obtain ⟨t, z, ht, hzf, hz, ⟨i, hiC, hi⟩, hzs⟩ := exists_hitting hQ he hy hey hylt (by
    by_cases hRC : R ∈ C
    · exact ⟨R, hRC, lt_of_le_of_ne (hey R) fun h => hne h.symm⟩
    · exact absurd (by rw [hy.2.1 R hRC, he.2.1 R hRC]) hne)
  have hzb : ∀ S, S ∉ C → z S = b S := fun S hS => by
    rw [hzf, hy.2.1 S hS, he.2.1 S hS]; ring
  exact (lt_one_of_defect hQ hpos hC hd hz hzb hzs i hiC).ne hi

omit [DecidableEq V] in
/-- The weak chord inequality for monomials, towards the point `1`: for `y ∈ [0,1]^V` and
`0 ≤ τ ≤ 1`, the monomial at `(1 - τ) + τ y` is at most `(1 - τ) + τ` times the monomial at `y`. -/
theorem monomial_chord_one_le (c : V → ℕ) {y : V → ℝ} {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hy : ∀ S, 0 ≤ y S ∧ y S ≤ 1) :
    ∏ S, ((1 - τ) + τ * y S) ^ c S ≤ (1 - τ) + τ * ∏ S, y S ^ c S := by
  have := monomial_chord_le c (e := y) (z := fun _ => 1) (l := 1 - τ) (by linarith) (by linarith)
    (fun S => (hy S).1) fun S => (hy S).2
  simpa [mul_comm, add_comm] using this

/-- **The singular case is impossible.** If a frame fixed point is `< 1` on `C` with nothing below
`C` defective, then some production of some rule of `C` keeps two references in `C`; otherwise every
production of every rule of `C` would keep exactly one, against productivity. Here `G` is
productive, `Q` is proper and strictly positive, and `C` is a component. -/
theorem noDefect_not_affine {Q : G.ProdFun} (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b e : V → ℝ} (hd : NoDefect G C b) (he : IsFrameFixed G Q C b e)
    (hel : ∀ R ∈ C, e R < 1)
    (haff : ∀ i ∈ C, ∀ p : G.Production i, ∑ S ∈ C, G.mult i p S ≤ 1) : False := by
  have hC' := hC
  obtain ⟨R₀, hR₀⟩ := hC'
  have hne : C.Nonempty := ⟨R₀, hR₀ ▸ Condensation.mem_component_self G R₀⟩
  obtain ⟨T0, hT0, hmax⟩ := Finset.exists_max_image C (fun R => 1 - e R) hne
  set m := 1 - e T0 with hmdef
  have hm : 0 < m := by have := hel T0 hT0; linarith
  have hoff : ∀ T ∈ C, ∀ p : G.Production T, ∀ S, S ∉ C → G.mult T p S ≠ 0 → e S = 1 := by
    intro T hT p S hS hc
    rw [he.2.1 S hS]; exact hd T hT p S hc hS
  have hmono : ∀ T ∈ C, ∀ p : G.Production T,
      ∏ S, e S ^ G.mult T p S = ∏ S ∈ C, e S ^ G.mult T p S := by
    intro T hT p
    symm
    refine Finset.prod_subset (Finset.subset_univ C) fun S _ hS => ?_
    by_cases hc : G.mult T p S = 0
    · simp [hc]
    · rw [hoff T hT p S hS hc, one_pow]
  have key : ∀ T ∈ C, e T = 1 - m → ∀ p : G.Production T,
      (∃ S ∈ C, G.mult T p S ≠ 0) ∧ ∀ S ∈ C, G.mult T p S ≠ 0 → e S = 1 - m := by
    intro T hT hTm
    have hbound : ∀ p : G.Production T, 1 - ∏ S, e S ^ G.mult T p S ≤ m ∧
        (1 - ∏ S, e S ^ G.mult T p S = m →
          (∃ S ∈ C, G.mult T p S ≠ 0) ∧ ∀ S ∈ C, G.mult T p S ≠ 0 → e S = 1 - m) := by
      intro p
      rw [hmono T hT p]
      have hle := haff T hT p
      by_cases h0 : ∀ S ∈ C, G.mult T p S = 0
      · have : ∏ S ∈ C, e S ^ G.mult T p S = 1 :=
          Finset.prod_eq_one fun S hS => by rw [h0 S hS, pow_zero]
        rw [this]
        exact ⟨by linarith, fun h => by linarith⟩
      · push Not at h0
        obtain ⟨σ, hσC, hσ⟩ := h0
        have h1 : G.mult T p σ = 1 := by
          have : G.mult T p σ ≤ ∑ S ∈ C, G.mult T p S :=
            Finset.single_le_sum (f := fun S => G.mult T p S) (fun _ _ => Nat.zero_le _) hσC
          omega
        have hrest : ∀ S ∈ C, S ≠ σ → G.mult T p S = 0 := by
          intro S hS hSσ
          have h2 : ∑ S ∈ C, G.mult T p S = G.mult T p σ +
              ∑ S ∈ C.erase σ, G.mult T p S := (Finset.add_sum_erase C _ hσC).symm
          have : ∑ S ∈ C.erase σ, G.mult T p S = 0 := by omega
          exact (Finset.sum_eq_zero_iff.1 this) S (Finset.mem_erase.2 ⟨hSσ, hS⟩)
        have hprod : ∏ S ∈ C, e S ^ G.mult T p S = e σ := by
          rw [Finset.prod_eq_single σ (fun S hS hSσ => by rw [hrest S hS hSσ, pow_zero])
            (fun h => absurd hσC h), h1, pow_one]
        rw [hprod]
        refine ⟨by linarith [hmax σ hσC], fun h => ⟨⟨σ, hσC, hσ⟩, fun S hS hSc => ?_⟩⟩
        have : S = σ := by_contra fun hne => hSc (hrest S hS hne)
        subst this; linarith
    have hrow : m = ∑ p : G.Production T, Q T p * (1 - ∏ S, e S ^ G.mult T p S) := by
      have h1 := he.2.2 T hT
      rw [generatingMap_apply] at h1
      have : ∑ p : G.Production T, Q T p * (1 - ∏ S, e S ^ G.mult T p S) =
          1 - e T := by
        rw [← h1]
        simp_rw [mul_sub, mul_one]
        rw [Finset.sum_sub_distrib, hQ.2 T]
      rw [this, hTm]; ring
    have hmsum : m = ∑ p : G.Production T, Q T p * m := by rw [← Finset.sum_mul, hQ.2 T, one_mul]
    have hall := (Finset.sum_eq_sum_iff_of_le (fun p _ =>
      mul_le_mul_of_nonneg_left (hbound p).1 (hQ.1 T p))).1 (hrow.symm.trans hmsum)
    intro p
    exact (hbound p).2 (mul_left_cancel₀ (hpos T p).ne' (hall p (Finset.mem_univ p)))
  have hZ : ∀ T ∈ C, e T = 1 - m := fun T hT =>
    spread_comp hC (fun T => e T = 1 - m)
      (fun T hT hTm p S hS hSC => (key T hT hTm p).2 S hSC hS) hT0 hT (by rw [hmdef]; ring)
  have hnp : ∀ R, G.IsProductive R → R ∉ C := by
    intro R h
    induction h with
    | step p hp ih =>
        rename_i R
        intro hRC
        obtain ⟨S, hSC, hS⟩ := (key R hRC (hZ R hRC) p).1
        exact ih S hS hSC
  exact hnp R₀ (hG R₀) (hR₀ ▸ Condensation.mem_component_self G R₀)

/-- **Uniqueness, against the least frame fixed point.** Here `G` is productive, `Q` is proper and
strictly positive, `C` is a component and `b` is one at every rule outside `C` referenced from `C`.
The vectors `e` and `z` are frame fixed points on `C` over `b` with `e ≤ z`, and `z < 1` on `C`. -/
theorem eq_of_le_of_lt_one {Q : G.ProdFun} (hG : G.Productive) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b e z : V → ℝ} (hd : NoDefect G C b) (he : IsFrameFixed G Q C b e)
    (hez : ∀ R, e R ≤ z R) (hz : IsFrameFixed G Q C b z) (hzl : ∀ R ∈ C, z R < 1) : z = e := by
  have hel : ∀ R ∈ C, e R < 1 := fun R hR => (hez R).trans_lt (hzl R hR)
  by_contra hne
  have hne' : ∃ R ∈ C, e R < z R := by
    by_contra h
    push Not at h
    apply hne; funext R
    by_cases hRC : R ∈ C
    · exact le_antisymm (h R hRC) (hez R)
    · rw [hz.2.1 R hRC, he.2.1 R hRC]
  obtain ⟨t, w, ht, hwf, hw, ⟨i0, hi0C, hi0⟩, hws⟩ := exists_hitting hQ he hz hez hzl hne'
  have hwall : ∀ T ∈ C, w T = 1 := fun T hT =>
    spread_comp hC (fun T => w T = 1) (fun T hT hzT p S hS _ => eq_one_of_gen_eq_one hQ hpos hw
      (le_antisymm (gen_le_one hQ hw T) (hzT ▸ hws T hT)) p hS) hi0C hT hi0
  set τ := 1 - 1 / t with hτ
  have hτ0 : 0 < τ := by
    have : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht
    linarith
  have hτ1 : τ < 1 := by
    have : 0 < 1 / t := by positivity
    linarith
  have hzC : ∀ R ∈ C, z R = (1 - τ) + τ * e R := by
    intro R hR
    have h1 := hwf R
    rw [hwall R hR] at h1
    simp only [hτ]
    field_simp
    nlinarith [h1]
  have hzS : ∀ T ∈ C, ∀ p : G.Production T, ∀ S, G.mult T p S ≠ 0 →
      z S = (1 - τ) + τ * e S := by
    intro T hT p S hS
    by_cases hSC : S ∈ C
    · exact hzC S hSC
    · have h1 := hd T hT p S hS hSC
      rw [hz.2.1 S hSC, he.2.1 S hSC, h1]; ring
  have hprodz : ∀ T ∈ C, ∀ p : G.Production T, ∏ S, z S ^ G.mult T p S =
      ∏ S, ((1 - τ) + τ * e S) ^ G.mult T p S := by
    intro T hT p
    refine Finset.prod_congr rfl fun S _ => ?_
    by_cases hc : G.mult T p S = 0
    · simp [hc]
    · rw [hzS T hT p S hc]
  have haff : ∀ i ∈ C, ∀ p : G.Production i, ∑ S ∈ C, G.mult i p S ≤ 1 := by
    intro i hi p
    by_contra hbig
    push Not at hbig
    have hsub : ∑ S ∈ C, G.mult i p S ≤ ∑ S ∈ Finset.univ.filter (fun S => e S < 1), G.mult i p S :=
      Finset.sum_le_sum_of_subset fun S hS => by simp [hel S hS]
    have hstrict := monomial_strict_chord (G.mult i p) hτ0 hτ1 he.1 (by omega)
    have hweak : ∀ p' : G.Production i, ∏ S, ((1 - τ) + τ * e S) ^ G.mult i p' S ≤
        (1 - τ) + τ * ∏ S, e S ^ G.mult i p' S := fun p' =>
      monomial_chord_one_le (G.mult i p') hτ0.le hτ1.le he.1
    have hzi := hz.2.2 i hi
    rw [generatingMap_apply] at hzi
    have he_i := he.2.2 i hi
    rw [generatingMap_apply] at he_i
    have hlhs : ∑ p' : G.Production i, Q i p' * ∏ S, ((1 - τ) + τ * e S) ^ G.mult i p' S =
        ∑ p' : G.Production i, Q i p' * ((1 - τ) + τ * ∏ S, e S ^ G.mult i p' S) := by
      calc _ = z i := by
            rw [← hzi]; exact Finset.sum_congr rfl fun p' _ => by rw [hprodz i hi p']
        _ = (1 - τ) + τ * e i := hzC i hi
        _ = _ := by
            have h2 : ∀ p' : G.Production i, Q i p' * ((1 - τ) + τ * ∏ S, e S ^ G.mult i p' S) =
                (1 - τ) * Q i p' + τ * (Q i p' * ∏ S, e S ^ G.mult i p' S) := fun p' => by ring
            simp_rw [h2]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQ.2 i, he_i]
            ring
    have hall := (Finset.sum_eq_sum_iff_of_le (fun p' _ =>
      mul_le_mul_of_nonneg_left (hweak p') (hQ.1 i p'))).1 hlhs
    have := mul_left_cancel₀ (hpos i p).ne' (hall p (Finset.mem_univ p))
    exact absurd this hstrict.ne
  exact noDefect_not_affine hG hQ hpos hC hd he hel haff

omit [DecidableEq V] in
/-- If there is a frame fixed point, there is a least one. Here `Q` is proper. -/
theorem exists_least_frameFixed_of_isFrameFixed {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {C : Finset
    V}
    {b x : V → ℝ} (hx : IsFrameFixed G Q C b x) :
    ∃ e, IsFrameFixed G Q C b e ∧ ∀ y, IsFrameFixed G Q C b y → e ≤ y := by
  obtain ⟨e, he, hleast⟩ := exists_least_frameFixed (C := C) hQ (b := x) hx.1
  refine ⟨e, ⟨he.1, fun S hS => by rw [he.2.1 S hS, hx.2.1 S hS], he.2.2⟩, fun y hy => ?_⟩
  exact hleast y hy.1 (fun S hS => by rw [hy.2.1 S hS, hx.2.1 S hS])
    fun R hR => (hy.2.2 R hR).le

/-- Under a defect there is a frame fixed point, and it is `< 1` on `C`. Here `Q` is proper and
strictly positive, `C` is a component, and `b`, whose values are frozen off `C`, lies between zero
and one at every rule. -/
theorem frameFixed_defect_exists {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b : V → ℝ}
    (hb : ∀ S, 0 ≤ b S ∧ b S ≤ 1) (hd : HasDefect G C b) :
    ∃ x, IsFrameFixed G Q C b x ∧ ∀ R ∈ C, x R < 1 := by
  obtain ⟨e, he, hlt, -⟩ := frameFixed_defect_exists_aux hQ hpos hC hb hd
  exact ⟨e, he, hlt⟩

/-- Under a defect the frame fixed point is unique. Here `Q` is proper and strictly positive, `C` is
a component, and `b`, whose values are frozen off `C`, lies between zero and one at every rule. -/
theorem frameFixed_defect_unique {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b : V → ℝ}
    (hb : ∀ S, 0 ≤ b S ∧ b S ≤ 1) (hd : HasDefect G C b) {x y : V → ℝ}
    (hx : IsFrameFixed G Q C b x) (hy : IsFrameFixed G Q C b y) : x = y := by
  obtain ⟨e, -, -, hu⟩ := frameFixed_defect_exists_aux hQ hpos hC hb hd
  rw [hu x hx, hu y hy]

/-- A frame fixed point is `1` on all of `C` or `< 1` on all of it. Here `Q` is proper and strictly
positive and `C` is a component. -/
theorem frameFixed_noDefect_dichotomy {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b : V → ℝ}
    {x : V → ℝ} (hx : IsFrameFixed G Q C b x) :
    (∀ R ∈ C, x R = 1) ∨ ∀ R ∈ C, x R < 1 := by
  by_cases h : ∃ R ∈ C, x R = 1
  · obtain ⟨R, hR, h1⟩ := h
    exact Or.inl fun T hT => spread_comp hC (fun T => x T = 1)
      (fun T hT hzT p S hS _ => eq_one_of_gen_eq_one hQ hpos hx.1
        (by rw [hx.2.2 T hT]; exact hzT) p hS) hR hT h1
  · push Not at h
    exact Or.inr fun R hR => lt_of_le_of_ne (hx.1 R).2 (h R hR)

/-! ### Tangent and second-order bounds for monomials -/

/-- The invariant of the Weierstrass product inequality, for a number `A`, a sum `t` and a count
`k`: `0 ≤ A ≤ 1`, `0 ≤ t` and `1 - t ≤ A`, with `A < 1` once `k ≥ 1` and `1 - t < A` once `k ≥ 2`.
-/
def WInv (t : ℝ × Multiplicative ℝ × Multiplicative ℕ) : Prop :=
  0 ≤ t.1 ∧ t.1 ≤ 1 ∧ 0 ≤ Multiplicative.toAdd t.2.1 ∧ 1 - Multiplicative.toAdd t.2.1 ≤ t.1 ∧
    (1 ≤ Multiplicative.toAdd t.2.2 → t.1 < 1) ∧
    (2 ≤ Multiplicative.toAdd t.2.2 → 1 - Multiplicative.toAdd t.2.1 < t.1)

theorem wInv_mul {s t : ℝ × Multiplicative ℝ × Multiplicative ℕ} (hs : WInv s) (ht : WInv t) :
    WInv (s * t) := by
  obtain ⟨X1, Y1, N1⟩ := s
  obtain ⟨X2, Y2, N2⟩ := t
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ht
  change WInv (X1 * X2, Y1 * Y2, N1 * N2)
  simp only [WInv, toAdd_mul]
  have hA : 0 ≤ (1 - X1) * (1 - X2) := mul_nonneg (by linarith) (by linarith)
  refine ⟨mul_nonneg a1 b1, by nlinarith, by linarith, by nlinarith, ?_, ?_⟩
  · intro hN
    rcases Nat.lt_or_ge 0 (Multiplicative.toAdd N1) with h | h
    · nlinarith [a5 h]
    · have : 1 ≤ Multiplicative.toAdd N2 := by omega
      nlinarith [b5 this]
  · intro hN
    by_cases hN1 : 2 ≤ Multiplicative.toAdd N1
    · nlinarith [a6 hN1]
    · by_cases hN2 : 2 ≤ Multiplicative.toAdd N2
      · nlinarith [b6 hN2]
      · have e1 : 1 ≤ Multiplicative.toAdd N1 := by omega
        have e2 : 1 ≤ Multiplicative.toAdd N2 := by omega
        have y1 := a5 e1
        have y2 := b5 e2
        have : 0 < (1 - X1) * (1 - X2) := mul_pos (by linarith) (by linarith)
        nlinarith

omit [DecidableEq V] in
/-- **The tangent (Weierstrass) bound for monomials**: for `y ∈ [0,1]^V` the monomial is at least `1
- Σ c_S (1 - y_S)`, and strictly more when the exponents of coordinates `< 1` add up to at least
two. -/
theorem weierstrass_prod (c : V → ℕ) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S ∧ y S ≤ 1) :
    1 - ∑ S, (c S : ℝ) * (1 - y S) ≤ ∏ S, y S ^ c S ∧
    (2 ≤ ∑ S ∈ Finset.univ.filter (fun S => y S < 1), c S →
      1 - ∑ S, (c S : ℝ) * (1 - y S) < ∏ S, y S ^ c S) := by
  let M : Submonoid (ℝ × Multiplicative ℝ × Multiplicative ℕ) :=
    { carrier := {t | WInv t}
      mul_mem' := fun hs ht => wInv_mul hs ht
      one_mem' := by
        refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩ <;> simp }
  have hg : ∀ S, (y S, Multiplicative.ofAdd (1 - y S),
      Multiplicative.ofAdd (if y S < 1 then 1 else 0)) ∈ M := by
    intro S
    obtain ⟨hy0, hy1⟩ := hy S
    refine ⟨hy0, hy1, ?_, ?_, ?_, ?_⟩
    · simpa using hy1
    · simp
    · by_cases h : y S < 1 <;> simp [h]
    · by_cases h : y S < 1 <;> simp [h]
  have hmem : ∏ S, (y S, Multiplicative.ofAdd (1 - y S),
      Multiplicative.ofAdd (if y S < 1 then 1 else 0)) ^ c S ∈ M :=
    M.prod_mem fun S _ => M.pow_mem (hg S) _
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmem
  simp only [Prod.fst_prod, Prod.snd_prod, Prod.pow_fst, Prod.pow_snd, toAdd_prod, toAdd_pow,
    toAdd_ofAdd, nsmul_eq_mul] at h4 h6
  refine ⟨by linarith, fun hc => ?_⟩
  have := h6 (by simpa [Finset.sum_filter, smul_eq_mul, mul_ite] using hc)
  linarith

/-- One step of the second-order bound: if `P ≤ 1 - s + s²/2` and `0 ≤ a ≤ 1`, then
`(1 - a)^k P ≤ 1 - t + t²/2` with `t = s + k a`. -/
theorem bonf_pow_step {a s P : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hP : P ≤ 1 - s + s ^ 2 / 2) (k : ℕ) :
    (1 - a) ^ k * P ≤ 1 - (s + k * a) + (s + k * a) ^ 2 / 2 := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    have h1 : (1 - a) ^ (k + 1) * P = (1 - a) * ((1 - a) ^ k * P) := by ring
    rw [h1]
    have h2 : (1 - a) * ((1 - a) ^ k * P) ≤ (1 - a) * (1 - (s + k * a) + (s + k * a) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    push_cast
    nlinarith [mul_nonneg ha0 (sq_nonneg (s + k * a)), sq_nonneg a]

/-- **Second-order bound for a product of powers of factors in `[0,1]`**
(a Bonferroni-type bound): `∏ (1 - a_i)^{n_i} ≤ 1 - t + t²/2` with `t = Σ n_i a_i`. -/
theorem bonf_prod {ι : Type*} (s : Finset ι) {a : ι → ℝ} (n : ι → ℕ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    ∏ i ∈ s, (1 - a i) ^ n i ≤
      1 - ∑ i ∈ s, (n i : ℝ) * a i + (∑ i ∈ s, (n i : ℝ) * a i) ^ 2 / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hs : 0 ≤ ∑ i ∈ s, (n i : ℝ) * a i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (ha0 i)
    have := bonf_pow_step (ha0 j) (ha1 j) ih (n j)
    rw [add_comm ((n j : ℝ) * a j)]
    exact this

/-! ### The component sum of the mean matrix, products reduced to the component -/

omit [DecidableEq V] in
theorem prod_eq_prod_comp {C : Finset V} {b y : V → ℝ} (hd : NoDefect G C b)
    (hyb : ∀ S, S ∉ C → y S = b S) {T : V} (hT : T ∈ C) (p : G.Production T) :
    ∏ S, y S ^ G.mult T p S = ∏ S ∈ C, y S ^ G.mult T p S := by
  symm
  refine Finset.prod_subset (Finset.subset_univ C) fun S _ hS => ?_
  by_cases hc : G.mult T p S = 0
  · simp [hc]
  · rw [hyb S hS, hd T hT p S hc hS, one_pow]

omit [DecidableEq V] in
/-- **A frame fixed point is a supersolution for the mean matrix of the defect `1 - x`** (no defect
below `C`): `1 - x R ≤ Σ_{S ∈ C} M(R,S)(1 - x S)` on `C`, strictly at a rule one of whose
productions keeps at least two references in `C` when `x < 1` on `C`. Here `Q` is proper and
strictly positive. -/
theorem noDefect_supersolution {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    {C : Finset V} {b x : V → ℝ} (hd : NoDefect G C b) (hx : IsFrameFixed G Q C b x) {R : V}
    (hR : R ∈ C) :
    1 - x R ≤ ∑ S ∈ C, G.meanMatrix Q R S * (1 - x S) ∧
      ((∃ p : G.Production R, 2 ≤ ∑ S ∈ C, G.mult R p S) → (∀ S ∈ C, x S < 1) →
        1 - x R < ∑ S ∈ C, G.meanMatrix Q R S * (1 - x S)) := by
  rw [ShareCeilingFence.sum_meanMatrix_mul_eq]
  have h1 := hx.2.2 R hR
  rw [generatingMap_apply] at h1
  have hlhs : 1 - x R = ∑ p : G.Production R, Q R p * (1 - ∏ S, x S ^ G.mult R p S) := by
    rw [← h1]
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hQ.2 R]
  have hsumC : ∀ p : G.Production R, ∑ S, (G.mult R p S : ℝ) * (1 - x S) =
      ∑ S ∈ C, (G.mult R p S : ℝ) * (1 - x S) := by
    intro p
    symm
    refine Finset.sum_subset (Finset.subset_univ C) fun S _ hS => ?_
    by_cases hc : G.mult R p S = 0
    · simp [hc]
    · rw [hx.2.1 S hS, hd R hR p S hc hS]; ring
  have hp : ∀ p : G.Production R, 1 - ∏ S, x S ^ G.mult R p S ≤
      ∑ S ∈ C, (G.mult R p S : ℝ) * (1 - x S) := fun p => by
    rw [← hsumC p]; linarith [(weierstrass_prod (G.mult R p) hx.1).1]
  refine ⟨?_, fun ⟨p, hp2⟩ hlt => ?_⟩
  · rw [hlhs]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hp p) (hQ.1 R p)
  · rw [hlhs]
    refine Finset.sum_lt_sum (fun p' _ => mul_le_mul_of_nonneg_left (hp p') (hQ.1 R p'))
      ⟨p, Finset.mem_univ p, mul_lt_mul_of_pos_left ?_ (hpos R p)⟩
    have hsub : ∑ S ∈ C, G.mult R p S ≤
        ∑ S ∈ Finset.univ.filter (fun S => x S < 1), G.mult R p S :=
      Finset.sum_le_sum_of_subset fun S hS => by simp [hlt S hS]
    rw [← hsumC p]
    linarith [(weierstrass_prod (G.mult R p) hx.1).2 (le_trans hp2 hsub)]

/-- Without a defect, a frame fixed point `< 1` on `C` forces radius `> 1`. Here `G` is productive,
`Q` proper and strictly positive, and `C` a component. -/
theorem frameFixed_noDefect_radius_gt_one {Q : G.ProdFun} (hG : G.Productive)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b : V → ℝ} (hd : NoDefect G C b) {x : V → ℝ} (hx : IsFrameFixed G Q C b x)
    (hlt : ∀ R ∈ C, x R < 1) : 1 < Matrix.componentRadius (G.meanMatrix Q) C := by
  classical
  obtain ⟨R₀, hR₀⟩ := hC
  have hR₀C : R₀ ∈ C := hR₀ ▸ Condensation.mem_component_self G R₀
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p => (hpos R p).le
  by_cases hac : Condensation.IsAcyclicComponent G R₀
  · exfalso
    obtain ⟨hsing, hnref⟩ := hac
    have hC1 : C = {R₀} := by rw [← hR₀]; exact hsing
    have h1 := hx.2.2 R₀ hR₀C
    rw [generatingMap_apply] at h1
    have hone : ∀ p : G.Production R₀, ∏ S, x S ^ G.mult R₀ p S = 1 := by
      intro p
      refine Finset.prod_eq_one fun S _ => ?_
      by_cases hc : G.mult R₀ p S = 0
      · simp [hc]
      · have hS : S ∉ C := by
          rw [hC1, Finset.mem_singleton]
          rintro rfl
          exact hnref ⟨p, hc⟩
        rw [hx.2.1 S hS, hd R₀ hR₀C p S hc hS, one_pow]
    simp_rw [hone, mul_one, hQ.2 R₀] at h1
    linarith [hlt R₀ hR₀C]
  · have hcyc : C ∈ Condensation.cycComponents G :=
      (Condensation.mem_cycComponents G C).2 ⟨R₀, hac, hR₀⟩
    have hcl := isClass_meanMatrix hpos hcyc
    obtain ⟨u, v, hu, hu0, -, -, hue, -, -⟩ :=
      PoweredComponent.exists_perron_pair_componentRadius hMnn hcl
    by_contra hle
    push Not at hle
    set ρ := Matrix.componentRadius (G.meanMatrix Q) C with hρ
    set B := (G.meanMatrix Q).blockOn (C : Set V) with hB
    let w : V → ℝ := fun S => if S ∈ C then 1 - x S else 0
    have hw0 : ∀ S, 0 ≤ w S := fun S => by
      by_cases hS : S ∈ C
      · simp only [w, hS, if_true]; linarith [(hx.1 S).2]
      · simp [w, hS]
    have hBw : ∀ i, (B.mulVec w) i =
        if i ∈ C then ∑ S ∈ C, G.meanMatrix Q i S * (1 - x S) else 0 := by
      intro i
      by_cases hi : i ∈ C
      · simp only [hi, if_true]
        simp only [Matrix.mulVec, dotProduct, hB, Matrix.blockOn, Matrix.of_apply, Finset.mem_coe,
          hi, true_and, ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun S hS => by simp [w, hS]
      · simp only [hi, if_false]
        simp [Matrix.mulVec, dotProduct, hB, Matrix.blockOn, hi]
    have hu0' : ∀ i, 0 ≤ u i := fun i => by
      by_cases hi : i ∈ C
      · exact (hu i hi).le
      · rw [hu0 i hi]
    have hdiff : ∀ i, 0 ≤ (B.mulVec w) i - w i := by
      intro i
      rw [hBw i]
      by_cases hi : i ∈ C
      · simp only [hi, if_true, w]
        linarith [(noDefect_supersolution hQ hpos hd hx hi).1]
      · simp [hi, w]
    have hpair : ∑ i, u i * (B.mulVec w) i = ρ * ∑ i, u i * w i := by
      have := Matrix.dotProduct_mulVec u B w
      rw [hue, smul_dotProduct, smul_eq_mul] at this
      exact this
    have hsum : ∑ i, u i * ((B.mulVec w) i - w i) = (ρ - 1) * ∑ i, u i * w i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hpair]; ring
    have hnn : 0 ≤ ∑ i, u i * w i := Finset.sum_nonneg fun i _ => mul_nonneg (hu0' i) (hw0 i)
    have hzero : ∑ i, u i * ((B.mulVec w) i - w i) = 0 :=
      le_antisymm (by rw [hsum]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hu0' i) (hdiff i))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hu0' i) (hdiff i)).1 hzero
    have haff : ∀ i ∈ C, ∀ p : G.Production i, ∑ S ∈ C, G.mult i p S ≤ 1 := by
      intro i hi p
      by_contra hbig
      push Not at hbig
      have h0 := hall i (Finset.mem_univ i)
      have h1 : (B.mulVec w) i - w i = 0 :=
        (mul_eq_zero.1 h0).resolve_left (hu i hi).ne'
      rw [hBw i] at h1
      simp only [hi, if_true, w] at h1
      have := (noDefect_supersolution hQ hpos hd hx hi).2 ⟨p, by omega⟩ hlt
      linarith
    exact noDefect_not_affine hG hQ hpos ⟨R₀, hR₀⟩ hd hx hlt haff

/-- Without a defect, radius `> 1` of the mean matrix of `Q` on `C` gives a frame fixed point `< 1`
on `C`. Here `Q` is proper and strictly positive, `C` is a component, and `b`, whose values are
frozen off `C`, lies between zero and one at every rule. -/
theorem frameFixed_noDefect_exists {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b : V → ℝ} (hb : ∀ S, 0 ≤ b S ∧ b S ≤ 1) (hd : NoDefect G C b)
    (hrad : 1 < Matrix.componentRadius (G.meanMatrix Q) C) :
    ∃ x, IsFrameFixed G Q C b x ∧ ∀ R ∈ C, x R < 1 := by
  classical
  obtain ⟨R₀, hR₀⟩ := hC
  have hR₀C : R₀ ∈ C := hR₀ ▸ Condensation.mem_component_self G R₀
  have hne : C.Nonempty := ⟨R₀, hR₀C⟩
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p => (hpos R p).le
  have hac : ¬ Condensation.IsAcyclicComponent G R₀ := by
    rintro ⟨hsing, hnref⟩
    have hC1 : C = {R₀} := by rw [← hR₀]; exact hsing
    have hself : G.meanMatrix Q R₀ R₀ = 0 := by
      rw [meanMatrix_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      have : G.mult R₀ p R₀ = 0 := by
        by_contra h
        exact hnref ⟨p, h⟩
      simp [this]
    rw [hC1, Matrix.componentRadius_singleton hMnn, hself] at hrad
    exact absurd hrad (by norm_num)
  have hcyc : C ∈ Condensation.cycComponents G :=
    (Condensation.mem_cycComponents G C).2 ⟨R₀, hac, hR₀⟩
  have hcl := isClass_meanMatrix hpos hcyc
  obtain ⟨-, v, -, -, hv, hv0, -, hve, -⟩ :=
    PoweredComponent.exists_perron_pair_componentRadius hMnn hcl
  set ρ := Matrix.componentRadius (G.meanMatrix Q) C with hρ
  set B := (G.meanMatrix Q).blockOn (C : Set V) with hB
  have hBv : ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * v S = ρ * v R := by
    intro R hR
    have h1 := congrFun hve R
    simp only [Matrix.mulVec, dotProduct, hB, Matrix.blockOn, Matrix.of_apply, Finset.mem_coe,
      hR, true_and, ite_mul, zero_mul, Pi.smul_apply, smul_eq_mul] at h1
    rw [Finset.sum_ite_mem, Finset.univ_inter] at h1
    exact h1
  have hv0' : ∀ S, 0 ≤ v S := fun S => by
    by_cases hS : S ∈ C
    · exact (hv S hS).le
    · rw [hv0 S hS]
  let σ : ∀ R : V, G.Production R → ℝ := fun R p => ∑ S ∈ C, (G.mult R p S : ℝ) * v S
  have hσ0 : ∀ R p, 0 ≤ σ R p := fun R p =>
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hv0' S)
  have hσ : ∀ R ∈ C, ∑ p : G.Production R, Q R p * σ R p = ρ * v R := fun R hR => by
    rw [← hBv R hR, ShareCeilingFence.sum_meanMatrix_mul_eq]
  let K : ℝ := ∑ R, ∑ p : G.Production R, σ R p ^ 2
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ => sq_nonneg _
  have hKR : ∀ R, ∑ p : G.Production R, Q R p * σ R p ^ 2 ≤ K := by
    intro R
    have hQ1 : ∀ p : G.Production R, Q R p ≤ 1 := fun p => by
      rw [← hQ.2 R]
      exact Finset.single_le_sum (f := Q R) (fun p _ => hQ.1 R p) (Finset.mem_univ p)
    calc ∑ p : G.Production R, Q R p * σ R p ^ 2 ≤ ∑ p : G.Production R, σ R p ^ 2 :=
          Finset.sum_le_sum fun p _ => mul_le_of_le_one_left (sq_nonneg _) (hQ1 p)
      _ ≤ K := Finset.single_le_sum (f := fun R => ∑ p : G.Production R, σ R p ^ 2)
          (fun R _ => Finset.sum_nonneg fun p _ => sq_nonneg _) (Finset.mem_univ R)
  obtain ⟨Rm, hRmC, hmin⟩ := Finset.exists_min_image C v hne
  set m := v Rm with hm
  have hm0 : 0 < m := hv Rm hRmC
  set Vs : ℝ := ∑ S ∈ C, v S + 1 with hVs
  have hVs0 : 0 < Vs := by
    have : 0 ≤ ∑ S ∈ C, v S := Finset.sum_nonneg fun S _ => hv0' S
    linarith
  have hvVs : ∀ S ∈ C, v S ≤ Vs := fun S hS => by
    have : v S ≤ ∑ T ∈ C, v T :=
      Finset.single_le_sum (f := v) (fun T _ => hv0' T) hS
    linarith
  set ε : ℝ := min ((ρ - 1) * m / (K + 1)) (1 / Vs) with hε
  have hε0 : 0 < ε := lt_min (by apply div_pos (mul_pos (by linarith) hm0); linarith)
    (by positivity)
  have hεa : ε ≤ (ρ - 1) * m / (K + 1) := min_le_left _ _
  have hεb : ε ≤ 1 / Vs := min_le_right _ _
  have hεV : ε * Vs ≤ 1 := by
    have := (le_div_iff₀ hVs0).1 hεb
    exact this
  have hεK : ε * (K + 1) ≤ (ρ - 1) * m := by
    have := (le_div_iff₀ (by linarith : 0 < K + 1)).1 hεa
    exact this
  let y : V → ℝ := fun S => if S ∈ C then 1 - ε * v S else b S
  have hyC : ∀ S ∈ C, y S = 1 - ε * v S := fun S hS => by simp [y, hS]
  have hyb : ∀ S, S ∉ C → y S = b S := fun S hS => by simp [y, hS]
  have hεv : ∀ S ∈ C, ε * v S ≤ 1 := fun S hS =>
    (mul_le_mul_of_nonneg_left (hvVs S hS) hε0.le).trans hεV
  have hy01 : ∀ R, 0 ≤ y R ∧ y R ≤ 1 := fun R => by
    by_cases hR : R ∈ C
    · rw [hyC R hR]
      exact ⟨by linarith [hεv R hR], by nlinarith [mul_nonneg hε0.le (hv0' R)]⟩
    · rw [hyb R hR]; exact hb R
  have hsuper : ∀ R ∈ C, G.generatingMap Q y R ≤ y R := by
    intro R hR
    rw [generatingMap_apply, hyC R hR]
    have hp : ∀ p : G.Production R, ∏ S, y S ^ G.mult R p S ≤
        1 - ε * σ R p + (ε * σ R p) ^ 2 / 2 := by
      intro p
      rw [prod_eq_prod_comp hd hyb hR p]
      have hcongr : ∏ S ∈ C, y S ^ G.mult R p S = ∏ S ∈ C, (1 - ε * v S) ^ G.mult R p S :=
        Finset.prod_congr rfl fun S hS => by rw [hyC S hS]
      rw [hcongr]
      have hb' := bonf_prod C (a := fun S => ε * v S) (G.mult R p)
        (fun S => mul_nonneg hε0.le (hv0' S))
        (fun S => by
          by_cases hS : S ∈ C
          · exact hεv S hS
          · show ε * v S ≤ 1
            rw [hv0 S hS]; linarith)
      have hsig : ∑ S ∈ C, (G.mult R p S : ℝ) * (ε * v S) = ε * σ R p := by
        simp only [σ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
      rw [hsig] at hb'
      exact hb'
    have hQ1 : ∀ p : G.Production R, Q R p ≤ 1 := fun p => by
      rw [← hQ.2 R]
      exact Finset.single_le_sum (f := Q R) (fun p _ => hQ.1 R p) (Finset.mem_univ p)
    calc ∑ p : G.Production R, Q R p * ∏ S, y S ^ G.mult R p S
        ≤ ∑ p : G.Production R, Q R p * (1 - ε * σ R p + (ε * σ R p) ^ 2 / 2) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hp p) (hQ.1 R p)
      _ = 1 - ε * ∑ p : G.Production R, Q R p * σ R p +
            ε ^ 2 / 2 * ∑ p : G.Production R, Q R p * σ R p ^ 2 := by
          have : ∀ p : G.Production R, Q R p * (1 - ε * σ R p + (ε * σ R p) ^ 2 / 2) =
              Q R p - ε * (Q R p * σ R p) + ε ^ 2 / 2 * (Q R p * σ R p ^ 2) :=
            fun p => by ring
          simp_rw [this]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hQ.2 R]
      _ ≤ 1 - ε * (ρ * v R) + ε ^ 2 / 2 * K := by
          rw [hσ R hR]
          have := hKR R
          have h2 : 0 ≤ ε ^ 2 / 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left this h2]
      _ ≤ 1 - ε * v R := by
          have hmv : m ≤ v R := hmin R hR
          have h3 : ε * K ≤ (ρ - 1) * v R := by
            nlinarith [mul_le_mul_of_nonneg_left hmv (by linarith : 0 ≤ ρ - 1)]
          nlinarith [mul_le_mul_of_nonneg_left h3 hε0.le]
  obtain ⟨e, he, hleast⟩ := exists_least_frameFixed hQ hb (C := C)
  refine ⟨e, he, fun R hR => ?_⟩
  have := hleast y hy01 hyb hsuper R
  rw [hyC R hR] at this
  nlinarith [mul_pos hε0 (hv R hR)]

/-- Without a defect, two frame fixed points `< 1` on `C` coincide. Here `G` is productive, `Q`
proper and strictly positive, and `C` a component. -/
theorem frameFixed_noDefect_unique {Q : G.ProdFun} (hG : G.Productive)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b : V → ℝ} (hd : NoDefect G C b) {x y : V → ℝ} (hx : IsFrameFixed G Q C b x)
    (hy : IsFrameFixed G Q C b y) (hxl : ∀ R ∈ C, x R < 1) (hyl : ∀ R ∈ C, y R < 1) :
    x = y := by
  obtain ⟨e, he, hleast⟩ := exists_least_frameFixed_of_isFrameFixed hQ hx
  rw [eq_of_le_of_lt_one hG hQ hpos hC hd he (hleast x hx) hx hxl,
    eq_of_le_of_lt_one hG hQ hpos hC hd he (hleast y hy) hy hyl]

/-- Without a defect, the frame fixed point `< 1` on `C` is below every frame fixed point. Here `G`
is productive, `Q` proper and strictly positive, and `C` a component. -/
theorem frameFixed_noDefect_le {Q : G.ProdFun} (hG : G.Productive)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b : V → ℝ} (hd : NoDefect G C b) {x y : V → ℝ} (hx : IsFrameFixed G Q C b x)
    (hy : IsFrameFixed G Q C b y) (hxl : ∀ R ∈ C, x R < 1) : x ≤ y := by
  obtain ⟨e, he, hleast⟩ := exists_least_frameFixed_of_isFrameFixed hQ hx
  rw [eq_of_le_of_lt_one hG hQ hpos hC hd he (hleast x hx) hx hxl]
  exact hleast y hy

end Skeleton

end PricedGrammars
