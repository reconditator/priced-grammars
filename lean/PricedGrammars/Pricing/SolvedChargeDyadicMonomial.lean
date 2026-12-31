/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Classical.Order.DyadicMonomial
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ThomsonEquality

/-!
# Up to a constant factor the solved charge is a monomial in the shares

How large is the solved charge of a rule as a function of the shares? On a productive skeleton, at a
fixed positive charge, it is at every share vector, up to a constant factor, a product of powers of
the normalised shares with exponents in `2^{-|V|}ℤ`. The exponents may change with the share vector,
but they come from one finite list, and one constant serves all share vectors.

The proof works in an ordered field with infinite elements, where a sequence of share vectors
becomes one solution of the pricing equation over the ultrapower of the reals. There the rules are
sorted by the size of their solved charge, and the pricing equations of the rules of one size give
that size, or its square, in terms of the shares and of the smaller sizes; hence at most one factor
`2` in the denominators for each size.

## Main results

* `Skeleton.isDyadicMonomial_of_harmonic` — positive values in an ordered field that satisfy the
  pricing equation, at a positive charge comparable to `1` and positive shares of total one at each
  rule, are dyadic monomials of order `|V|` in the shares (`ArchimedeanClass.IsDyadicMonomial`): the
  `2^{|V|}`-th power is, up to factors that are neither infinite nor infinitesimal, a product of
  integer powers of the shares.
* `Skeleton.exists_forall_abs_log_chargedLfp_sub_le` — on a productive skeleton, at a positive
  charge, there is `N` with `|2^{|V|} ln Γ̄(R) − Σ_i n_i ln(m_i/n_S)| ≤ N` at every share
  vector `m`, for integers `n_i` with `|n_i| ≤ N` that may depend on `m`.

## Modeling decisions

* Productions of all rules are indexed together by `Σ R, G.Production R`; the normalised share is
  `m_p/n_R`.
* Over an ordered field the pricing equation is the harmonic form `Σ_p μ_p/Γ(p) = 1/Γ_R`, and the
  shares must have total one at each rule.

## Scope

* The number `N` is not computed and may depend on the charge.
* Uniqueness of the integers `n_i` is not treated here, and no rule to find them is given.
* Finite skeletons only.

## Tags

solved charge, share vector, Archimedean class, ultrapower, dyadic exponent
-/

@[expose] public section

open ArchimedeanClass

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The difference of the reciprocals of a value and of a larger one.** Let `a`, `s` and `h` be
positive with `s` in the Archimedean class of `a`, and let `h` be a dyadic monomial of order `j`
whenever its class is above that of `a`. Then `s⁻¹ − (h + s)⁻¹` is positive, and its product with
`a` or with `a·a` is a dyadic monomial of order `j`. -/
private theorem isDyadicMonomial_inv_sub_inv_add_mul {ι : Type*} [Fintype ι] {μ : ι → K} {j : ℕ}
    {a s h : K} (ha : 0 < a) (hs : 0 < s) (h0 : 0 < h)
    (hsa : ArchimedeanClass.mk s = ArchimedeanClass.mk a)
    (hh : ArchimedeanClass.mk a < ArchimedeanClass.mk h → IsDyadicMonomial μ j h) :
    0 < s⁻¹ - (h + s)⁻¹ ∧ (IsDyadicMonomial μ j ((s⁻¹ - (h + s)⁻¹) * a) ∨
      IsDyadicMonomial μ j ((s⁻¹ - (h + s)⁻¹) * (a * a))) := by
  have hg : 0 < h + s := add_pos h0 hs
  have hval : s⁻¹ - (h + s)⁻¹ = h * s⁻¹ * (h + s)⁻¹ := by
    have h1 := hs.ne'
    have h2 := hg.ne'
    field_simp
    ring
  have hpos : 0 < h * s⁻¹ * (h + s)⁻¹ := mul_pos (mul_pos h0 (inv_pos.2 hs)) (inv_pos.2 hg)
  have hmg : ArchimedeanClass.mk (h + s) =
      min (ArchimedeanClass.mk h) (ArchimedeanClass.mk a) := by
    rw [mk_add_of_pos h0 hs, hsa]
  rw [hval]
  refine ⟨hpos, ?_⟩
  rcases le_or_gt (ArchimedeanClass.mk h) (ArchimedeanClass.mk a) with hle | hgt
  · left
    refine IsDyadicMonomial.of_mk_zero (mul_pos hpos ha) ?_
    rw [min_eq_left hle] at hmg
    have e : ArchimedeanClass.mk (h * s⁻¹ * (h + s)⁻¹ * a) =
        ArchimedeanClass.mk ((h + s) * a⁻¹ * (h + s)⁻¹ * a) := by
      simp only [mk_mul, mk_inv, hsa, hmg]
    rw [e, ← mk_one (R := K)]
    congr 1
    have h1 := hg.ne'
    have h2 := ha.ne'
    field_simp
  · right
    rw [min_eq_right hgt.le] at hmg
    refine (hh hgt).congr (mul_pos hpos (mul_pos ha ha)) ?_
    have e : ArchimedeanClass.mk (h * s⁻¹ * (h + s)⁻¹ * (a * a)) =
        ArchimedeanClass.mk (h * a⁻¹ * a⁻¹ * (a * a)) := by
      simp only [mk_mul, mk_inv, hsa, hmg]
    rw [e]
    congr 1
    have h2 := ha.ne'
    field_simp

/-- **A solved charge over an ordered field is a dyadic monomial in the shares.** Let the normalised
shares `μ` be positive and sum to one at each rule, let the charge `γ` be positive and comparable to
`1`, and let `Γ > 0` satisfy the pricing equation `1/Γ_R = Σ_p μ_p/Γ(p)`, all with values in an
ordered field. Then at every rule the `2^{|V|}`-th power of `Γ_R` is, up to a factor that is neither
infinite nor infinitesimal, a product of integer powers of the shares. The field may have infinite
and infinitesimal elements; productivity is not read. -/
theorem isDyadicMonomial_of_harmonic (μ γ : (Σ R, G.Production R) → K) (Γ : V → K)
    (hμ : ∀ i, 0 < μ i) (hγ : ∀ i, 0 < γ i) (hγ0 : ∀ i, ArchimedeanClass.mk (γ i) = 0)
    (hΓ : ∀ R, 0 < Γ R)
    (hrow : ∀ R, ∑ p : G.Production R, μ ⟨R, p⟩ = 1)
    (hfix : ∀ R, ∑ p : G.Production R, μ ⟨R, p⟩ *
      (γ ⟨R, p⟩ + ∑ S, (G.mult R p S : K) * Γ S)⁻¹ = (Γ R)⁻¹) (R : V) :
    IsDyadicMonomial μ (Fintype.card V) (Γ R) := by
  classical
  -- number of rules of strictly smaller size
  let b : V → Finset V := fun R =>
    Finset.univ.filter fun S => ArchimedeanClass.mk (Γ R) < ArchimedeanClass.mk (Γ S)
  suffices H : ∀ N R, (b R).card = N → IsDyadicMonomial μ (N + 1) (Γ R) by
    refine (H _ R rfl).mono ?_
    exact Finset.card_lt_univ_of_notMem (x := R) (by simp [b])
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro R hR
  set a := Γ R with ha
  have ha0 : 0 < a := hΓ R
  have hlow : ∀ S, ArchimedeanClass.mk a < ArchimedeanClass.mk (Γ S) →
      IsDyadicMonomial μ N (Γ S) := by
    intro S hS
    have hlt : (b S).card < N := by
      rw [← hR]
      refine Finset.card_lt_card ⟨fun T hT => ?_, fun h => ?_⟩
      · simp only [b, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact hS.trans hT
      · have : S ∈ b S := h (by simp [b, ← ha, hS])
        simp [b] at this
    exact (ih _ hlt S rfl).mono hlt
  have hQa' : ∀ x y : K, (x = 0 ∨ IsDyadicMonomial μ N x) → (y = 0 ∨ IsDyadicMonomial μ N y) →
      (x + y = 0 ∨ IsDyadicMonomial μ N (x + y)) := by
    rintro x y (rfl | hx) (rfl | hy)
    · simp
    · simp [hy]
    · simp [hx]
    · exact Or.inr (hx.add hy)
  -- a finite charge plus references, all below the level, is a monomial
  have hprice : ∀ (i : Σ R, G.Production R) (d : V → ℕ),
      (∀ S, d S ≠ 0 → ArchimedeanClass.mk a < ArchimedeanClass.mk (Γ S)) →
      IsDyadicMonomial μ N (γ i + ∑ S, (d S : K) * Γ S) := by
    intro i d hd
    have h1 : IsDyadicMonomial μ N (γ i) := IsDyadicMonomial.of_mk_zero (hγ i) (hγ0 i)
    have h2 : (∑ S, (d S : K) * Γ S) = 0 ∨ IsDyadicMonomial μ N (∑ S, (d S : K) * Γ S) := by
      refine Finset.sum_induction _ (fun x => x = 0 ∨ IsDyadicMonomial μ N x) hQa'
        (Or.inl rfl) fun S _ => ?_
      by_cases h : d S = 0
      · simp [h]
      · refine Or.inr ((hlow S (hd S h)).congr
          (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h) (hΓ S)) ?_)
        rw [mk_mul, mk_natCast h, zero_add]
    rcases h2 with h2 | h2
    · rw [h2, add_zero]; exact h1
    · exact h1.add h2
  have hterm : ∀ (i : Σ R, G.Production R) (d : V → ℕ) S, d S ≠ 0 →
      Γ S < γ i + ∑ S, (d S : K) * Γ S := by
    intro i d S hS
    have h1 : (d S : K) * Γ S ≤ ∑ S, (d S : K) * Γ S :=
      Finset.single_le_sum (f := fun S => (d S : K) * Γ S)
        (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hΓ T).le) (Finset.mem_univ S)
    have h2 : (1 : K) ≤ d S := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hS
    have := hγ i
    have := hΓ S
    nlinarith
  -- the charge through a production
  let g' : ∀ A, G.Production A → K := fun A p => γ ⟨A, p⟩ + ∑ S, (G.mult A p S : K) * Γ S
  have hg'0 : ∀ A p, 0 < g' A p := fun A p =>
    add_pos_of_pos_of_nonneg (hγ _)
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hΓ S).le)
  by_cases hdone : IsDyadicMonomial μ N a
  · exact hdone.mono (Nat.le_succ N)
  -- the values whose product with `a` or with `a²` is a monomial
  let L : K → Prop := fun x =>
    0 < x ∧ (IsDyadicMonomial μ N (x * a) ∨ IsDyadicMonomial μ N (x * (a * a)))
  have hLc : ∀ x y, L x → 0 < y → ArchimedeanClass.mk x = ArchimedeanClass.mk y → L y := by
    rintro x y ⟨_, h⟩ hy hxy
    refine ⟨hy, h.imp (fun h => h.congr (mul_pos hy ha0) ?_)
      (fun h => h.congr (mul_pos hy (mul_pos ha0 ha0)) ?_)⟩ <;> simp only [mk_mul, hxy]
  have hLa : ∀ x y, L x → L y → L (x + y) := by
    intro x y hx hy
    rcases le_total (ArchimedeanClass.mk x) (ArchimedeanClass.mk y) with h | h
    · exact hLc x _ hx (add_pos hx.1 hy.1) (by rw [mk_add_of_pos hx.1 hy.1, min_eq_left h])
    · exact hLc y _ hy (add_pos hx.1 hy.1) (by rw [mk_add_of_pos hx.1 hy.1, min_eq_right h])
  have hQL : ∀ x y, IsDyadicMonomial μ N x → L y → L (x * y) := by
    rintro x y hx ⟨hy, h⟩
    refine ⟨mul_pos hx.1 hy, h.imp (fun h => ?_) (fun h => ?_)⟩
    · rw [mul_assoc]; exact hx.mul hμ h
    · rw [mul_assoc]; exact hx.mul hμ h
  let C : Finset V := Finset.univ.filter fun A => ArchimedeanClass.mk (Γ A) = ArchimedeanClass.mk a
  have hCm : ∀ A, A ∈ C ↔ ArchimedeanClass.mk (Γ A) = ArchimedeanClass.mk a := fun A => by simp [C]
  -- loops: some reference at the level
  let loop : ∀ A, G.Production A → Prop := fun A p =>
    ∃ S, G.mult A p S ≠ 0 ∧ ArchimedeanClass.mk (Γ S) = ArchimedeanClass.mk a
  let σ : ∀ A, G.Production A → V := fun A p => if h : loop A p then h.choose else A
  have hσ : ∀ A p, loop A p → G.mult A p (σ A p) ≠ 0 ∧
      ArchimedeanClass.mk (Γ (σ A p)) = ArchimedeanClass.mk a := by
    intro A p h
    simp only [σ, dif_pos h]
    exact h.choose_spec
  let src : ∀ A, G.Production A → Prop := fun A p =>
    ArchimedeanClass.mk a < ArchimedeanClass.mk (g' A p)
  -- three facts, one for each kind of production
  have hsrc : ∀ A ∈ C, ∀ p, ¬ loop A p → src A p →
      IsDyadicMonomial μ N (μ ⟨A, p⟩ * ((g' A p)⁻¹ - (Γ A)⁻¹)) := by
    intro A hA p _ hs
    have hM : IsDyadicMonomial μ N (g' A p) := hprice ⟨A, p⟩ (G.mult A p) fun S hS =>
      hs.trans_le (mk_le_mk_of_pos_of_le (hΓ S) (hterm ⟨A, p⟩ (G.mult A p) S hS).le)
    have hlt : ArchimedeanClass.mk (g' A p)⁻¹ < ArchimedeanClass.mk (Γ A)⁻¹ := by
      exact mk_inv_lt_mk_inv (hg'0 A p) (hΓ A) (by rw [(hCm A).1 hA]; exact hs)
    have hpos : (Γ A)⁻¹ < (g' A p)⁻¹ :=
      lt_of_mk_lt_mk_of_nonneg hlt (inv_pos.2 (hg'0 A p)).le
    exact (IsDyadicMonomial.gen hμ _).mul hμ (hM.inv.congr (sub_pos.2 hpos)
      (by rw [mk_sub_eq_mk_left hlt]))
  have hdr : ∀ A ∈ C, ∀ p, ¬ loop A p → ¬ src A p →
      L (μ ⟨A, p⟩ * ((Γ A)⁻¹ - (g' A p)⁻¹)) := by
    intro A hA p hl hs
    have hlt : ArchimedeanClass.mk (g' A p) < ArchimedeanClass.mk a := by
      refine lt_of_le_of_ne (not_lt.1 hs) fun he => hdone ?_
      refine (hprice ⟨A, p⟩ (G.mult A p) fun S hS => ?_).congr ha0 he
      refine lt_of_le_of_ne ?_ fun h => hl ⟨S, hS, h.symm⟩
      rw [← he]
      exact mk_le_mk_of_pos_of_le (hΓ S) (hterm ⟨A, p⟩ (G.mult A p) S hS).le
    have hlt' : ArchimedeanClass.mk (Γ A)⁻¹ < ArchimedeanClass.mk (g' A p)⁻¹ := by
      exact mk_inv_lt_mk_inv (hΓ A) (hg'0 A p) (by rw [(hCm A).1 hA]; exact hlt)
    have hpos : (g' A p)⁻¹ < (Γ A)⁻¹ :=
      lt_of_mk_lt_mk_of_nonneg hlt' (inv_pos.2 (hΓ A)).le
    refine hQL _ _ (IsDyadicMonomial.gen hμ _) ⟨sub_pos.2 hpos, Or.inl ?_⟩
    refine IsDyadicMonomial.of_mk_zero (mul_pos (sub_pos.2 hpos) ha0) ?_
    rw [mk_mul, mk_sub_eq_mk_left hlt', ← (hCm A).1 hA, ← mk_mul,
      inv_mul_cancel₀ (hΓ A).ne', mk_one]
  have hlp : ∀ A ∈ C, ∀ p, loop A p →
      L (μ ⟨A, p⟩ * ((Γ (σ A p))⁻¹ - (g' A p)⁻¹)) := by
    intro A hA p hl
    obtain ⟨hc, hm⟩ := hσ A p hl
    set S := σ A p
    let d : V → ℕ := fun T => if T = S then G.mult A p T - 1 else G.mult A p T
    set h := γ ⟨A, p⟩ + ∑ T, (d T : K) * Γ T with hh
    have h0 : 0 < h := add_pos_of_pos_of_nonneg (hγ _)
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hΓ S).le)
    have hsplit : g' A p = h + Γ S := by
      have : ∀ T, (G.mult A p T : K) * Γ T = (d T : K) * Γ T + if T = S then Γ T else 0 := by
        intro T
        by_cases hT : T = S
        · subst hT
          simp only [d, if_true]
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hc)]
          push_cast; ring
        · simp [d, hT]
      simp only [g', hh, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    obtain ⟨hpos, hor⟩ := isDyadicMonomial_inv_sub_inv_add_mul (μ := μ) (j := N) ha0 (hΓ S)
      h0 hm fun hgt => hprice ⟨A, p⟩ d fun T hT =>
        hgt.trans_le (mk_le_mk_of_pos_of_le (hΓ T) (hterm ⟨A, p⟩ d T hT).le)
    rw [hsplit]
    exact hQL _ _ (IsDyadicMonomial.gen hμ _) ⟨hpos, hor⟩
  -- the balance over the level
  obtain ⟨x, hxL, hxQ⟩ := exists_mem_of_balance (IsDyadicMonomial μ N) L (fun x h => h.1)
    (fun x h => h.1) (fun x y => IsDyadicMonomial.add) (fun x y => IsDyadicMonomial.mul hμ)
    (fun x => IsDyadicMonomial.inv) hLa hQL
    (fun A => (Γ A)⁻¹) ⟨R, (hCm R).2 rfl⟩
    (fun A B => ∑ p, if loop A p ∧ σ A p = B then μ ⟨A, p⟩ else 0)
    (fun A => ∑ p, if loop A p then μ ⟨A, p⟩ * ((Γ (σ A p))⁻¹ - (g' A p)⁻¹) else
      if src A p then 0 else μ ⟨A, p⟩ * ((Γ A)⁻¹ - (g' A p)⁻¹))
    (fun A => ∑ p, if loop A p then 0 else
      if src A p then μ ⟨A, p⟩ * ((g' A p)⁻¹ - (Γ A)⁻¹) else 0)
    (fun A hA B hB => by
      refine Finset.sum_induction _ (fun x => x = 0 ∨ IsDyadicMonomial μ N x) hQa'
        (Or.inl rfl) fun p _ => ?_
      split_ifs
      · exact Or.inr (IsDyadicMonomial.gen hμ _)
      · exact Or.inl rfl)
    (fun A hA => by
      refine Finset.sum_induction _ (fun x => x = 0 ∨ L x) ?_ (Or.inl rfl) fun p _ => ?_
      · rintro x y (rfl | hx) (rfl | hy)
        · simp
        · simp [hy]
        · simp [hx]
        · exact Or.inr (hLa _ _ hx hy)
      · split_ifs with h1 h2
        · exact Or.inr (hlp A hA p h1)
        · exact Or.inl rfl
        · exact Or.inr (hdr A hA p h1 h2))
    (fun A hA => by
      refine Finset.sum_induction _ (fun x => x = 0 ∨ IsDyadicMonomial μ N x) hQa'
        (Or.inl rfl) fun p _ => ?_
      split_ifs with h1 h2
      · exact Or.inl rfl
      · exact Or.inr (hsrc A hA p h1 h2)
      · exact Or.inl rfl)
    (fun A hA => by
      rw [← Finset.sum_add_distrib]
      have hne : (Finset.univ : Finset (G.Production A)).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have := hrow A
        rw [h, Finset.sum_empty] at this
        exact zero_ne_one this
      refine Finset.sum_pos (fun p _ => ?_) hne
      split_ifs with h1 h2
      · rw [add_zero]; exact (hlp A hA p h1).1
      · rw [zero_add]; exact (hsrc A hA p h1 h2).1
      · rw [add_zero]; exact (hdr A hA p h1 h2).1)
    (fun A hA => by
      have h1 : ∑ B ∈ C, (∑ p, if loop A p ∧ σ A p = B then μ ⟨A, p⟩ else 0) *
          ((Γ A)⁻¹ - (Γ B)⁻¹) =
          ∑ p, if loop A p then μ ⟨A, p⟩ * ((Γ A)⁻¹ - (Γ (σ A p))⁻¹) else 0 := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hl : loop A p
        · have hmem : σ A p ∈ C := (hCm _).2 (hσ A p hl).2
          rw [Finset.sum_eq_single (σ A p)]
          · simp [hl]
          · intro B _ hB; simp [Ne.symm hB]
          · intro h; exact absurd hmem h
        · simp [hl]
      rw [h1, ← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      have h2 : ∑ p, μ ⟨A, p⟩ * ((Γ A)⁻¹ - (g' A p)⁻¹) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow A, one_mul]
        rw [hfix A, sub_self]
      refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h2
      split_ifs <;> ring)
  rcases hxL with ⟨hx0, h | h⟩
  · refine absurd ((h.mul hμ hxQ.inv).congr ha0 ?_) hdone
    congr 1; field_simp
  · refine IsDyadicMonomial.of_sq ha0 ((h.mul hμ hxQ.inv).congr (mul_pos ha0 ha0) ?_)
    congr 1; field_simp

end OrderedField

section Transfer

open Filter

/-- **Finitely many monomials suffice.** On a productive skeleton, at a positive charge, there is
one number `N` such that at every share vector the `2^{|V|}`-th power of the solved charge of `R`
is, up to a factor of at most `e^N` either way, a product of integer powers of the normalised shares
`m_p/n_S`, `S` the rule of `p`, with exponents at most `N` in absolute value, which may depend on
the share vector. -/
theorem exists_forall_abs_log_chargedLfp_sub_le (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (R : V) :
    ∃ N : ℕ, ∀ m : G.ProdFun, G.IsShareVector m → ∃ n : (Σ R, G.Production R) → ℤ,
      (∀ i, |n i| ≤ N) ∧ |2 ^ Fintype.card V * Real.log (G.chargedLfp γ m R)
        - ∑ i, (n i : ℝ) * Real.log (m i.1 i.2 / G.n i.1)| ≤ N := by
  by_contra hcon
  push Not at hcon
  choose m hm hbad using hcon
  let φ := Germ.coeRingHom (R := ℝ) (hyperfilter ℕ : Filter ℕ)
  let μs : (Σ R, G.Production R) → ℕ → ℝ := fun i N => m N i.1 i.2 / G.n i.1
  let Γs : V → ℕ → ℝ := fun S N => G.chargedLfp γ (m N) S
  have hn : ∀ S, (0 : ℝ) < G.n S := fun S => by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero S)
  have hμs : ∀ i N, 0 < μs i N := fun i N => div_pos ((hm N).1 i.1 i.2) (hn _)
  have hfixN : ∀ N, G.IsNonnegFixedPoint γ (m N) (G.chargedLfp γ (m N)) := fun N =>
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ (hm N).1 hG
  have hΓs : ∀ S N, 0 < Γs S N := fun S N =>
    UnnormalizedSharePricing.nonnegFixedPoint_pos hγ (hm N).1 (hfixN N) S
  have hpos : ∀ f : ℕ → ℝ, (∀ N, 0 < f N) → 0 < φ f := fun f hf =>
    Germ.coe_pos.2 (Eventually.of_forall hf)
  have hinv : ∀ f : ℕ → ℝ, (φ f)⁻¹ = φ (fun N => (f N)⁻¹) := fun f => rfl
  have key := isDyadicMonomial_of_harmonic (G := G) (K := Germ (hyperfilter ℕ : Filter ℕ) ℝ)
    (fun i => φ (μs i)) (fun i => φ (fun _ => γ i.1 i.2))
    (fun S => φ (Γs S)) (fun i => hpos _ (hμs i)) (fun i => hpos _ fun _ => hγ i.1 i.2)
    (fun i => mk_coeRingHom_const (hγ i.1 i.2)) (fun S => hpos _ (hΓs S))
    (fun S => by
      rw [← map_sum, ← map_one φ]
      congr 1
      funext N
      rw [Finset.sum_apply]
      simp only [μs, ← Finset.sum_div, Pi.one_apply]
      rw [(hm N).2 S, div_self (hn S).ne'])
    (fun S => by
      have e : ∀ p : G.Production S, φ (μs ⟨S, p⟩) * (φ (fun _ => γ S p) +
          ∑ T, (G.mult S p T : Germ (hyperfilter ℕ : Filter ℕ) ℝ) * φ (Γs T))⁻¹ =
          φ (fun N => m N S p / G.n S * (G.prodCharge γ (G.chargedLfp γ (m N)) p)⁻¹) := by
        intro p
        simp only [← map_natCast φ, ← map_mul, ← map_sum, ← map_add]
        rw [hinv, ← map_mul]
        congr 1
        funext N
        simp [μs, Γs, prodCharge, Finset.sum_apply]
      rw [Finset.sum_congr rfl fun p _ => e p, ← map_sum, hinv]
      congr 1
      funext N
      rw [Finset.sum_apply]
      have h1 := sum_mul_inv_prodCharge_fixed (hfixN N) S
      have h2 : ∀ p : G.Production S, m N S p / G.n S *
          (G.prodCharge γ (G.chargedLfp γ (m N)) p)⁻¹ =
          (m N S p * (G.prodCharge γ (G.chargedLfp γ (m N)) p)⁻¹) / G.n S := fun p => by ring
      rw [Finset.sum_congr rfl fun p _ => h2 p, ← Finset.sum_div, h1]
      have := (hn S).ne'
      have := (hΓs S N).ne'
      simp only [Γs]
      field_simp) R
  obtain ⟨_, n, hnk⟩ := key
  let x : ℕ → ℝ := fun N => Γs R N ^ 2 ^ Fintype.card V
  let y : ℕ → ℝ := fun N => ∏ i, μs i N ^ n i
  have hx : ∀ N, 0 < x N := fun N => pow_pos (hΓs R N) _
  have hy : ∀ N, 0 < y N := fun N => Finset.prod_pos fun i _ => zpow_pos (hμs i N) _
  have hz : ∀ i, φ (μs i) ^ n i = φ (fun N => μs i N ^ n i) := fun i => rfl
  have hxy : ArchimedeanClass.mk (φ x) = ArchimedeanClass.mk (φ y) := by
    have e1 : φ x = φ (Γs R) ^ 2 ^ Fintype.card V := (map_pow φ _ _).symm
    have e2 : φ y = ∏ i, φ (μs i) ^ n i := by
      simp only [hz, ← map_prod]
      congr 1
      funext N
      simp [y, Finset.prod_apply]
    rw [e1, e2]; exact hnk
  rw [mk_eq_mk] at hxy
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hxy
  rw [abs_of_pos (hpos x hx), abs_of_pos (hpos y hy), nsmul_eq_mul, ← map_natCast φ,
    ← map_mul] at ha hb
  have ha' : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), y N ≤ a * x N := Germ.coe_le.1 ha
  have hb' : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), x N ≤ b * y N := Germ.coe_le.1 hb
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (∑ i, |(n i : ℝ)| + a + b)
  have hge : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), N₀ ≤ N :=
    (eventually_ge_atTop N₀).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨N, hNa, hNb, hN⟩ := (ha'.and (hb'.and hge)).exists
  have hNr : (∑ i, |(n i : ℝ)| + a + b) ≤ N := hN₀.trans (by exact_mod_cast hN)
  have hs0 : (0 : ℝ) ≤ ∑ i, |(n i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine absurd (hbad N n fun i => ?_) (not_lt.2 ?_)
  · have h1 : |(n i : ℝ)| ≤ ∑ i, |(n i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(n i : ℝ)|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    have : ((|n i| : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by
      push_cast
      have := (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
      have := (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
      linarith
    exact_mod_cast this
  · have hlx : Real.log (x N) = 2 ^ Fintype.card V * Real.log (G.chargedLfp γ (m N) R) := by
      simp only [x, Γs, Real.log_pow]; push_cast; ring
    have hly : Real.log (y N) = ∑ i, (n i : ℝ) * Real.log (m N i.1 i.2 / G.n i.1) := by
      simp only [y]
      rw [Real.log_prod fun i _ => (zpow_pos (hμs i N) _).ne']
      exact Finset.sum_congr rfl fun i _ => Real.log_zpow _ _
    rw [← hlx, ← hly]
    have ha0 : (0 : ℝ) < a := by
      by_contra h
      nlinarith [hx N, hy N]
    have hb0 : (0 : ℝ) < b := by
      by_contra h
      nlinarith [hx N, hy N]
    have l1 := Real.log_le_log (hy N) hNa
    have l2 := Real.log_le_log (hx N) hNb
    rw [Real.log_mul ha0.ne' (hx N).ne'] at l1
    rw [Real.log_mul hb0.ne' (hy N).ne'] at l2
    have l3 := Real.log_le_self ha0.le
    have l4 := Real.log_le_self hb0.le
    rw [abs_le]
    constructor <;> linarith

end Transfer

end Skeleton

end PricedGrammars
