/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SolvedChargeExponent
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Pricing.CheapestShares
import PricedGrammars.Pricing.SolvedChargeExponentPositive
import PricedGrammars.Pricing.SolvedChargeParityEmbedding
import PricedGrammars.Pricing.UnitChargePositive

/-!
# The greatest solved charge when every share is at least `ε`

On a productive skeleton, at a positive charge, consider the share vectors with every share at least
`ε`. The greatest solved charge of a rule among them is, up to a constant factor, a power `ε^{-a}`
with an exponent `a`, the *floor exponent*, that depends on the rule and the skeleton only. Some
share vector is dearest at every rule at once and has at every rule at most one share above `ε`. So
`a` is the greatest of the exponents of the solved charge over finitely many powers, one for each
choice of a production at every rule: the power is `0` at the chosen productions and `1` at the
others. The floor exponent is an integer multiple of `2^{-|V|}` and at most the productive depth of
the rule.

## Main definitions

* `Skeleton.chosenPowers` — the powers `0` at a chosen production of each rule and `1` at the
  others.
* `Skeleton.floorExponent` — the greatest exponent of the solved charge over these choices.

## Main results

On a productive skeleton:

* `Skeleton.exists_forall_floor_bounds` — at a positive charge there are `0 < c ≤ C` such that for
  every `ε ∈ (0, 1]` some share vector with every share at least `ε` has the greatest solved charge
  among all of them at every rule `R` at once, with at most one production of each rule above the
  floor, and that charge is between `c·ε^{-a}` and `C·ε^{-a}`, `a` the floor exponent of `R`.
* `Skeleton.exists_forall_solvedChargeExponent_chosenPowers_eq` — at the powers of one choice of
  productions the exponent of every rule is its floor exponent.
* `Skeleton.chargedLfp_le_of_floor` — so every share vector with every share at least `ε` has
  `Γ̄(R) ≤ C·ε^{-a}`.
* `Skeleton.floorExponent_le_depth` — the floor exponent is at most the productive depth.
* `Skeleton.exists_int_two_pow_mul_floorExponent_eq` — `2^{|V|}` times the floor exponent is an
  integer.

## Modeling decisions

* The shares of a rule sum to the number of its productions, so the floor is at most `1`; at `ε = 1`
  the only share vector is the one with all shares equal to one.
* The floor is the same at every rule.

## Scope

* Which choice of productions gives the floor exponents is not determined in this module.
* The constants depend on the charge and the skeleton and are not computed.

## Tags

solved charge, share floor, exponent, extreme point, productive depth
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

open Classical in
/-- **The powers of a choice of productions**, one at each rule: `0` at the chosen production and
`1` at the others. -/
noncomputable def chosenPowers (c : ∀ S, G.Production S) : G.ProdFun :=
  fun S p => if p = c S then 0 else 1

variable (G) in
/-- **The floor exponent** of a rule: the greatest exponent of its solved charge over the powers of
all choices of one production at each rule. -/
noncomputable def floorExponent (R : V) : ℝ :=
  ⨆ c : ∀ S, G.Production S, G.solvedChargeExponent (chosenPowers c) R

/-- At the powers of a choice of productions the least power at every rule is zero. -/
lemma leastPower_chosenPowers (c : ∀ S, G.Production S) (R : V) :
    leastPower (chosenPowers c) R = 0 := by
  refine le_antisymm ((leastPower_le _ R (c R)).trans_eq (if_pos rfl)) ?_
  obtain ⟨p, hp⟩ := exists_leastPower_eq (chosenPowers c) R
  rw [hp, chosenPowers]
  split_ifs <;> norm_num

/-- There are finitely many choices of one production at each rule, and at least one. -/
lemma finite_and_nonempty_productionChoice :
    Finite (∀ S, G.Production S) ∧ Nonempty (∀ S, G.Production S) := by
  classical
  exact ⟨inferInstance, ⟨fun S => (G.nonempty S).some⟩⟩

section Floor

variable (hG : G.Productive)

include hG

omit hG in
/-- The exponent at the powers of a choice of productions is at most the floor exponent. -/
lemma solvedChargeExponent_chosenPowers_le (c : ∀ S, G.Production S) (R : V) :
    G.solvedChargeExponent (chosenPowers c) R ≤ G.floorExponent R := by
  have := (finite_and_nonempty_productionChoice (G := G)).1
  exact le_ciSup (f := fun c : ∀ S, G.Production S => G.solvedChargeExponent (chosenPowers c) R)
    (Set.finite_range _).bddAbove c

omit hG in
/-- The floor exponent is the exponent at the powers of some choice of productions. -/
lemma exists_solvedChargeExponent_eq_floorExponent (R : V) :
    ∃ c : ∀ S, G.Production S, G.solvedChargeExponent (chosenPowers c) R = G.floorExponent R := by
  have := (finite_and_nonempty_productionChoice (G := G)).1
  have := (finite_and_nonempty_productionChoice (G := G)).2
  exact exists_eq_ciSup_of_finite

/-- **The floor exponent is at most the productive depth**, on a productive skeleton. -/
theorem floorExponent_le_depth (R : V) : G.floorExponent R ≤ G.depth R := by
  obtain ⟨c, hc⟩ := exists_solvedChargeExponent_eq_floorExponent (G := G) R
  rw [← hc, ← mul_one (G.depth R : ℝ)]
  refine solvedChargeExponent_le_depth_mul hG (fun S p => ?_) R
  rw [leastPower_chosenPowers, sub_zero, chosenPowers]
  split_ifs <;> norm_num

/-- `2^{|V|}` times the floor exponent is an integer, on a productive skeleton. -/
theorem exists_int_two_pow_mul_floorExponent_eq (R : V) :
    ∃ z : ℤ, 2 ^ Fintype.card V * G.floorExponent R = z := by
  classical
  obtain ⟨c, hc⟩ := exists_solvedChargeExponent_eq_floorExponent (G := G) R
  obtain ⟨N, hN⟩ := exists_int_forms_exponent hG
  obtain ⟨a, _, _, ha⟩ := hN (chosenPowers c) R
  refine ⟨∑ S, ∑ p, if p = c S then 0 else a S p, ?_⟩
  rw [← hc, ha]
  push_cast
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => ?_
  rw [chosenPowers]
  split_ifs <;> simp

/-- **The greatest solved charge over the shares above a floor.** On a productive skeleton, at a
positive charge, there are `0 < c ≤ C` such that for every `ε ∈ (0, 1]` one share vector `m` with
every share at least `ε` has, at every rule `R` at once, the greatest solved charge among all share
vectors with every share at least `ε`, has at most one production of each rule above `ε`, and that
charge lies between `c·ε^{-a}` and `C·ε^{-a}`, `a` the floor exponent of `R`. -/
theorem exists_forall_floor_bounds {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ m : G.ProdFun, G.IsShareVector m ∧ (∀ R p, ε ≤ m R p) ∧
        (∀ m' : G.ProdFun, G.IsShareVector m' → (∀ R p, ε ≤ m' R p) →
          ∀ R, G.chargedLfp γ m' R ≤ G.chargedLfp γ m R) ∧
        (∀ R (p q : G.Production R), ε < m R p → ε < m R q → p = q) ∧
        ∀ R, c * ε ^ (-G.floorExponent R) ≤ G.chargedLfp γ m R ∧
          G.chargedLfp γ m R ≤ C * ε ^ (-G.floorExponent R) := by
  classical
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_forall_abs_log_chargedLfp_sub_mul_le hG hγ
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_forall_abs_log_chargedLfp_sub_mul_exponent_le hG hγ
  let B : ℝ := ∑ R, Real.log (G.n R)
  have hn1 : ∀ R, (1 : ℝ) ≤ G.n R := fun R => by exact_mod_cast G.n_pos R
  have hB : ∀ R, Real.log (G.n R) ≤ B := fun R =>
    Finset.single_le_sum (f := fun R => Real.log (G.n R)) (fun R _ => Real.log_nonneg (hn1 R))
      (Finset.mem_univ R)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun R _ => Real.log_nonneg (hn1 R)
  set D := K₂ + Fintype.card V * B
  have hD : 0 ≤ D := by positivity
  refine ⟨Real.exp (-K₁), Real.exp D, Real.exp_pos _, Real.exp_le_exp.2 (by linarith),
    fun ε hε hε1 => ?_⟩
  have hsum1 : ∀ R, ∑ _p : G.Production R, (1 : ℝ) = G.n R := fun R => by simp [n]
  obtain ⟨_, m, _, hm, _, hcorner, hbest⟩ := exists_vertex_shares_of_floor hG hγ
    (lo := fun _ _ => ε) (c := fun R => (G.n R : ℝ)) (fun _ _ => hε)
    fun R => ⟨fun _ => 1, fun _ => hε1, hsum1 R⟩
  have hsv : G.IsShareVector m := ⟨fun R p => hε.trans_le ((hm R).1 p), fun R => (hm R).2⟩
  refine ⟨m, hsv, fun R => (hm R).1, fun m' hm' h R =>
    (hbest m' (fun S => ⟨h S, hm'.2 S⟩) R).2, hcorner, fun R => ?_⟩
  set t := -Real.log ε
  have ht : 0 ≤ t := neg_nonneg.2 (Real.log_nonpos hε.le hε1)
  have hpow : ε ^ (-G.floorExponent R) = Real.exp (t * G.floorExponent R) := by
    rw [Real.rpow_def_of_pos hε]
    congr 1
    ring
  have hΓ := chargedLfp_pos hG hγ hsv.1
  rw [hpow, ← Real.exp_add, ← Real.exp_add, ← Real.le_log_iff_exp_le (hΓ R),
    ← Real.log_le_iff_le_exp (hΓ R)]
  constructor
  · obtain ⟨c, hc⟩ := exists_solvedChargeExponent_eq_floorExponent (G := G) R
    have hm' := isShareVector_softmaxShare (G := G) (-(t • chosenPowers c))
    have hfloor : ∀ S p, ε ≤ G.softmaxShare (-(t • chosenPowers c)) S p := by
      intro S p
      have hval : ∀ q, Real.exp ((-(t • chosenPowers c)) S q) = if q = c S then 1 else ε := by
        intro q
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, chosenPowers]
        split_ifs
        · simp
        · simp [t, Real.exp_log hε]
      have hle : ∀ q, (if q = c S then 1 else ε) ≤ (1 : ℝ) := fun q => by
        split_ifs <;> linarith
      have hge : ε ≤ if p = c S then 1 else ε := by split_ifs <;> linarith
      have hZ : ∑ q, (if q = c S then 1 else ε) ≤ (G.n S : ℝ) :=
        (Finset.sum_le_sum fun q _ => hle q).trans_eq (hsum1 S)
      have hZ0 : 0 < ∑ q, (if q = c S then 1 else ε) :=
        Finset.sum_pos (fun q _ => by split_ifs <;> linarith)
          (Finset.univ_nonempty_iff.2 (G.nonempty S))
      rw [softmaxShare]
      simp only [hval]
      rw [← mul_div_assoc, le_div_iff₀ hZ0]
      nlinarith [cast_n_pos (G := G) S]
    have h1 := (abs_le.1 (hK₁ (chosenPowers c) t ht R)).1
    rw [hc] at h1
    have h2 := Real.log_le_log (chargedLfp_pos hG hγ hm'.1 R)
      (hbest _ (fun S => ⟨hfloor S, hm'.2 S⟩) R).2
    linarith
  · have hc : ∀ S, ∃ p : G.Production S, ∀ q, q ≠ p → m S q = ε := by
      intro S
      by_cases h : ∃ p, ε < m S p
      · obtain ⟨p, hp⟩ := h
        exact ⟨p, fun q hq => le_antisymm
          (not_lt.1 fun hlt => hq (hcorner S q p hlt hp)) ((hm S).1 q)⟩
      · push Not at h
        exact ⟨(G.nonempty S).some, fun q _ => le_antisymm (h q) ((hm S).1 q)⟩
    choose c hc using hc
    have hbig : ∀ S, 1 ≤ m S (c S) ∧ m S (c S) ≤ G.n S := by
      intro S
      refine ⟨?_, (le_abs_self _).trans (abs_le_n_of_isShareVector hsv S _)⟩
      by_contra hlt
      push Not at hlt
      have h1 : ∑ q, m S q < ∑ _q : G.Production S, (1 : ℝ) := by
        refine Finset.sum_lt_sum (fun q _ => ?_) ⟨c S, Finset.mem_univ _, hlt⟩
        by_cases hq : q = c S
        · rw [hq]; exact hlt.le
        · rw [hc S q hq]; exact hε1
      rw [(hm S).2, hsum1 S] at h1
      exact lt_irrefl _ h1
    have hlogm : ∀ S p, 0 ≤ Real.log (m S p) + t * chosenPowers c S p ∧
        Real.log (m S p) + t * chosenPowers c S p ≤ Real.log (G.n S) := by
      intro S p
      by_cases hp : p = c S
      · rw [chosenPowers, if_pos hp, mul_zero, add_zero, hp]
        exact ⟨Real.log_nonneg (hbig S).1,
          Real.log_le_log (by linarith [(hbig S).1]) (hbig S).2⟩
      · rw [chosenPowers, if_neg hp, hc S p hp, mul_one]
        simp only [t, add_neg_cancel]
        exact ⟨le_rfl, Real.log_nonneg (hn1 S)⟩
    have h1 := (abs_le.1 (hK₂ m hsv (chosenPowers c) t B ht (fun S p q => by
      have h2 := hlogm S p
      have h3 := hlogm S q
      have h4 := hB S
      rw [abs_le]
      constructor <;> linarith) R)).2
    have h5 := mul_le_mul_of_nonneg_left (solvedChargeExponent_chosenPowers_le c R) ht
    linarith

/-- **The bound over the shares above a floor.** On a productive skeleton, at a positive charge,
there is `C` such that `Γ̄(R) ≤ C·ε^{-a}` at every rule `R`, for every `ε ∈ (0, 1]` and every share
vector with every share at least `ε`, `a` the floor exponent of `R`. -/
theorem chargedLfp_le_of_floor {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ m : G.ProdFun, G.IsShareVector m →
      (∀ R p, ε ≤ m R p) → ∀ R, G.chargedLfp γ m R ≤ C * ε ^ (-G.floorExponent R) := by
  obtain ⟨c, C, hc, hcC, h⟩ := exists_forall_floor_bounds hG hγ
  refine ⟨C, hc.trans_le hcC, fun ε hε hε1 m hm hfl R => ?_⟩
  obtain ⟨m₂, _, _, hbest, -, hb⟩ := h ε hε hε1
  exact (hbest m hm hfl R).trans (hb R).2

/-- **One choice of productions gives the floor exponent at every rule at once**, on a productive
skeleton. -/
theorem exists_forall_solvedChargeExponent_chosenPowers_eq :
    ∃ c : ∀ S, G.Production S, ∀ R,
      G.solvedChargeExponent (chosenPowers c) R = G.floorExponent R := by
  classical
  have := (finite_and_nonempty_productionChoice (G := G)).1
  have := (finite_and_nonempty_productionChoice (G := G)).2
  have hγ := G.isPositiveCharge_unitCharge
  obtain ⟨c₀, C₀, hc₀, -, hfl⟩ := exists_forall_floor_bounds hG hγ
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_forall_abs_log_chargedLfp_sub_mul_exponent_le hG hγ
  let B : ℝ := ∑ R, Real.log (G.n R)
  have hn1 : ∀ R, (1 : ℝ) ≤ G.n R := fun R => by exact_mod_cast G.n_pos R
  have hB : ∀ R, Real.log (G.n R) ≤ B := fun R =>
    Finset.single_le_sum (f := fun R => Real.log (G.n R)) (fun R _ => Real.log_nonneg (hn1 R))
      (Finset.mem_univ R)
  -- at every `t` one choice is within a constant of the floor exponent at every rule
  have key : ∀ t : ℝ, 0 ≤ t → ∃ c : ∀ S, G.Production S, ∀ R,
      t * G.floorExponent R ≤ t * G.solvedChargeExponent (chosenPowers c) R +
        (K₂ + Fintype.card V * B - Real.log c₀) := by
    intro t ht
    set ε := Real.exp (-t) with hεd
    have hε : 0 < ε := Real.exp_pos _
    have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hsum1 : ∀ R, ∑ _p : G.Production R, (1 : ℝ) = G.n R := fun R => by simp [n]
    obtain ⟨m, hsv, hmε, -, hcorner, hb⟩ := hfl ε hε hε1
    have hc : ∀ S, ∃ p : G.Production S, ∀ q, q ≠ p → m S q = ε := by
      intro S
      by_cases h : ∃ p, ε < m S p
      · obtain ⟨p, hp⟩ := h
        exact ⟨p, fun q hq => le_antisymm
          (not_lt.1 fun hlt => hq (hcorner S q p hlt hp)) (hmε S q)⟩
      · push Not at h
        exact ⟨(G.nonempty S).some, fun q _ => le_antisymm (h q) (hmε S q)⟩
    choose c hc using hc
    refine ⟨c, fun R => ?_⟩
    have hbig : ∀ S, 1 ≤ m S (c S) ∧ m S (c S) ≤ G.n S := by
      intro S
      refine ⟨?_, (le_abs_self _).trans (abs_le_n_of_isShareVector hsv S _)⟩
      by_contra hlt
      push Not at hlt
      have h1 : ∑ q, m S q < ∑ _q : G.Production S, (1 : ℝ) := by
        refine Finset.sum_lt_sum (fun q _ => ?_) ⟨c S, Finset.mem_univ _, hlt⟩
        by_cases hq : q = c S
        · rw [hq]; exact hlt.le
        · rw [hc S q hq]; exact hε1
      rw [hsv.2 S, hsum1 S] at h1
      exact lt_irrefl _ h1
    have hlogm : ∀ S p, 0 ≤ Real.log (m S p) + t * chosenPowers c S p ∧
        Real.log (m S p) + t * chosenPowers c S p ≤ Real.log (G.n S) := by
      intro S p
      by_cases hp : p = c S
      · rw [chosenPowers, if_pos hp, mul_zero, add_zero, hp]
        exact ⟨Real.log_nonneg (hbig S).1,
          Real.log_le_log (by linarith [(hbig S).1]) (hbig S).2⟩
      · rw [chosenPowers, if_neg hp, hc S p hp, mul_one, hεd, Real.log_exp]
        exact ⟨by linarith, by linarith [Real.log_nonneg (hn1 S)]⟩
    have h1 := (abs_le.1 (hK₂ m hsv (chosenPowers c) t B ht (fun S p q => by
      have h2 := hlogm S p
      have h3 := hlogm S q
      have h4 := hB S
      rw [abs_le]
      constructor <;> linarith) R)).2
    have h2 := (hb R).1
    have h3 : c₀ * ε ^ (-G.floorExponent R) =
        Real.exp (Real.log c₀ + t * G.floorExponent R) := by
      rw [Real.exp_add, Real.exp_log hc₀, hεd, ← Real.exp_mul]
      congr 2
      ring
    rw [h3, ← Real.le_log_iff_exp_le (chargedLfp_pos hG hγ hsv.1 R)] at h2
    linarith
  by_contra hcon
  push Not at hcon
  choose r hr using hcon
  have hlt : ∀ c, 0 < G.floorExponent (r c) - G.solvedChargeExponent (chosenPowers c) (r c) :=
    fun c => sub_pos.2 (lt_of_le_of_ne (solvedChargeExponent_chosenPowers_le c (r c)) (hr c))
  obtain ⟨c₁, hc₁⟩ := Finite.exists_min fun c =>
    G.floorExponent (r c) - G.solvedChargeExponent (chosenPowers c) (r c)
  set d := G.floorExponent (r c₁) - G.solvedChargeExponent (chosenPowers c₁) (r c₁)
  set K := K₂ + Fintype.card V * B - Real.log c₀
  obtain ⟨c, hc⟩ := key ((|K| + 1) / d) (div_nonneg (by positivity) (hlt c₁).le)
  have h1 := hc (r c)
  have h2 := mul_le_mul_of_nonneg_left (hc₁ c)
    (div_nonneg (by positivity : 0 ≤ |K| + 1) (hlt c₁).le)
  rw [div_mul_cancel₀ _ (hlt c₁).ne'] at h2
  linarith [le_abs_self K]

end Floor

end Skeleton

end PricedGrammars
