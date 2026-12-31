/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Order.Ring.Archimedean
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Monomials up to finite factors, and the balance of a linear system

In an ordered field two elements have the same Archimedean class when each is at most a natural
multiple of the other. On positive elements a sum has the class of its greatest term, so classes
turn sums into maxima exactly. This module records which elements are, up to finite factors, roots
of order a power of two of integer monomials in a given family, and shows how to read one such
element off a balance: in a linear system of differences with nonnegative rates, losses and gains,
some element is at once of the kind of the losses and of the kind of the gains.

## Main definitions

* `ArchimedeanClass.IsDyadicMonomial` — a positive element whose `2^j`-th power is in the class of
  a product of integer powers of the family.

## Main results

* `ArchimedeanClass.IsDyadicMonomial.add`, `ArchimedeanClass.IsDyadicMonomial.mul`,
  `ArchimedeanClass.IsDyadicMonomial.inv` — closure under sums, products and inverses, for a
  positive family.
* `ArchimedeanClass.IsDyadicMonomial.of_sq` — a square root raises the order by one.
* `ArchimedeanClass.exists_mem_of_balance` — if `Σ_B q_{AB}(u_A − u_B) + l_A = g_A` on a finite
  nonempty set, with `q, l, g ≥ 0` and `l_A + g_A > 0`, some positive element belongs both to the
  set of losses `L` and to the set of gains `Q`, for every `Q` closed under sums, products and
  inverses and every `L` closed under sums and under multiplication by `Q`, where `Q` and `L` hold
  only of positive elements, the nonzero rates and gains satisfy `Q` and the nonzero losses satisfy
  `L`.
* `ArchimedeanClass.mk_coeRingHom_const` — a positive constant sequence has the class of one in the
  ultrapower of `ℝ` over `ℕ`.

## Modeling decisions

* The class of Mathlib reverses the order: a greater element has a smaller class, and the class of
  zero is the top element.
* The family `μ` is indexed by a finite type and its exponents are integers; the order of the root
  is carried as the exponent `j` of `2^j`.
* In the balance the sets `Q` and `L` are predicates on the field whose elements are positive; a
  rate, a loss or a gain is either zero or in its set.

## Scope

* No statement about which monomial occurs: the balance gives existence only.
* Ordered fields only; nothing is proved here for rings.

## Tags

Archimedean class, ordered field, elimination, monomial
-/

@[expose] public section

namespace ArchimedeanClass

section Classes

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The class of a sum of two positive elements is the class of the greater one. -/
lemma mk_add_of_pos {x y : K} (hx : 0 < x) (hy : 0 < y) : mk (x + y) = min (mk x) (mk y) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact mk_antitoneOn hx.le (add_pos hx hy).le (by linarith)
    · exact mk_antitoneOn hy.le (add_pos hx hy).le (by linarith)
  · exact min_le_mk_add x y

/-- On positive elements the class reverses the order. -/
lemma mk_le_mk_of_pos_of_le {x y : K} (hx : 0 < x) (h : x ≤ y) : mk y ≤ mk x :=
  mk_antitoneOn hx.le (hx.le.trans h) h

/-- Inversion reverses a strict comparison of classes of positive elements. -/
lemma mk_inv_lt_mk_inv {x y : K} (hx : 0 < x) (hy : 0 < y) (h : mk y < mk x) : mk x⁻¹ < mk y⁻¹ := by
  by_contra hc
  have h1 : mk (x * y) + mk y⁻¹ ≤ mk (x * y) + mk x⁻¹ := by gcongr; exact not_lt.1 hc
  rw [← mk_mul, ← mk_mul] at h1
  have e1 : x * y * y⁻¹ = x := by field_simp
  have e2 : x * y * x⁻¹ = y := by field_simp
  rw [e1, e2] at h1
  exact absurd h (not_lt.2 h1)

variable {ι : Type*} [Fintype ι]

/-- `x` is a **dyadic monomial of order `j`** in the family `μ`: it is positive, and its `2^j`-th
power is in the same class as a product of integer powers of the `μ i`. -/
def IsDyadicMonomial (μ : ι → K) (j : ℕ) (x : K) : Prop :=
  0 < x ∧ ∃ n : ι → ℤ, mk (x ^ 2 ^ j) = mk (∏ i, μ i ^ n i)

variable {μ : ι → K} {j : ℕ} {x y : K}

/-- Being a dyadic monomial depends, among positive elements, only on the class. -/
lemma IsDyadicMonomial.congr (hx : IsDyadicMonomial μ j x) (hy : 0 < y) (h : mk x = mk y) :
    IsDyadicMonomial μ j y := by
  obtain ⟨_, n, hn⟩ := hx
  exact ⟨hy, n, by rw [← hn, mk_pow, mk_pow, h]⟩

/-- Dyadic monomials of one order are closed under products, for a positive family. -/
lemma IsDyadicMonomial.mul (hμ : ∀ i, 0 < μ i) (hx : IsDyadicMonomial μ j x)
    (hy : IsDyadicMonomial μ j y) :
    IsDyadicMonomial μ j (x * y) := by
  obtain ⟨h0, n, hn⟩ := hx
  obtain ⟨h1, m, hm⟩ := hy
  refine ⟨mul_pos h0 h1, n + m, ?_⟩
  rw [mul_pow, mk_mul, hn, hm, ← mk_mul, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (zpow_add₀ (hμ i).ne' _ _).symm

/-- Dyadic monomials of one order are closed under inverses. -/
lemma IsDyadicMonomial.inv (hx : IsDyadicMonomial μ j x) : IsDyadicMonomial μ j x⁻¹ := by
  obtain ⟨h0, n, hn⟩ := hx
  refine ⟨inv_pos.2 h0, -n, ?_⟩
  rw [inv_pow, mk_inv, hn, ← mk_inv, ← Finset.prod_inv_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by simp

/-- Dyadic monomials of one order are closed under sums. -/
lemma IsDyadicMonomial.add (hx : IsDyadicMonomial μ j x) (hy : IsDyadicMonomial μ j y) :
    IsDyadicMonomial μ j (x + y) := by
  have hp := add_pos hx.1 hy.1
  rcases le_total (mk x) (mk y) with h | h
  · exact hx.congr hp (by rw [mk_add_of_pos hx.1 hy.1, min_eq_left h])
  · exact hy.congr hp (by rw [mk_add_of_pos hx.1 hy.1, min_eq_right h])

/-- A dyadic monomial of order `j` is one of every higher order. -/
lemma IsDyadicMonomial.mono {j' : ℕ} (hj : j ≤ j') (hx : IsDyadicMonomial μ j x) :
    IsDyadicMonomial μ j' x := by
  obtain ⟨h0, n, hn⟩ := hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨h0, fun i => n i * 2 ^ d, ?_⟩
  rw [pow_add, pow_mul, mk_pow, hn, ← mk_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_mul]; norm_cast

/-- The positive square root of a dyadic monomial of order `j` is one of order `j + 1`. -/
lemma IsDyadicMonomial.of_sq (h0 : 0 < x) (hx : IsDyadicMonomial μ j (x * x)) :
    IsDyadicMonomial μ (j + 1) x := by
  obtain ⟨_, n, hn⟩ := hx
  exact ⟨h0, n, by rw [← hn]; congr 1; ring⟩

/-- A positive element comparable to `1` is a dyadic monomial of every order. -/
lemma IsDyadicMonomial.of_mk_zero (h0 : 0 < x) (h : mk x = 0) : IsDyadicMonomial μ j x :=
  ⟨h0, 0, by simp [mk_pow, h]⟩

/-- Each member of a positive family is a dyadic monomial of every order. -/
lemma IsDyadicMonomial.gen (hμ : ∀ i, 0 < μ i) (i : ι) : IsDyadicMonomial μ j (μ i) := by
  classical
  have : IsDyadicMonomial μ 0 (μ i) := ⟨hμ i, Pi.single i 1, by
    congr 1
    rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp⟩
  exact this.mono (Nat.zero_le _)

end Classes

section Balance

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **A balance has a loss of the size of a gain.** On a finite nonempty set let
`Σ_B q_{AB}(u_A − u_B) + l_A = g_A` with nonnegative rates `q`, losses `l` and gains `g`, not both
`l_A` and `g_A` zero. If the nonzero rates and gains satisfy `Q`, closed under sums, products and
inverses, and the nonzero losses satisfy `L`, closed under sums and under multiplication by `Q`,
then some element satisfies both. Here `Q` and `L` hold only of positive elements. -/
theorem exists_mem_of_balance (Q L : K → Prop) (hQ0 : ∀ x, Q x → 0 < x) (hL0 : ∀ x, L x → 0 < x)
    (hQa : ∀ x y, Q x → Q y → Q (x + y)) (hQm : ∀ x y, Q x → Q y → Q (x * y))
    (hQi : ∀ x, Q x → Q x⁻¹) (hLa : ∀ x y, L x → L y → L (x + y))
    (hQL : ∀ x y, Q x → L y → L (x * y)) (u : V → K) {C : Finset V} (hC : C.Nonempty)
    (q : V → V → K) (l g : V → K) (hq : ∀ A ∈ C, ∀ B ∈ C, q A B = 0 ∨ Q (q A B))
    (hl : ∀ A ∈ C, l A = 0 ∨ L (l A)) (hg : ∀ A ∈ C, g A = 0 ∨ Q (g A))
    (hlg : ∀ A ∈ C, 0 < l A + g A)
    (heq : ∀ A ∈ C, ∑ B ∈ C, q A B * (u A - u B) + l A = g A) : ∃ x, L x ∧ Q x := by
  classical
  have hQa' : ∀ x y, (x = 0 ∨ Q x) → (y = 0 ∨ Q y) → (x + y = 0 ∨ Q (x + y)) := by
    rintro x y (rfl | hx) (rfl | hy)
    · simp
    · simp [hy]
    · simp [hx]
    · exact Or.inr (hQa _ _ hx hy)
  have hLa' : ∀ x y, (x = 0 ∨ L x) → (y = 0 ∨ L y) → (x + y = 0 ∨ L (x + y)) := by
    rintro x y (rfl | hx) (rfl | hy)
    · simp
    · simp [hy]
    · simp [hx]
    · exact Or.inr (hLa _ _ hx hy)
  have hQm' : ∀ x y, (x = 0 ∨ Q x) → (y = 0 ∨ Q y) → (x * y = 0 ∨ Q (x * y)) := by
    rintro x y (rfl | hx) (rfl | hy)
    · simp
    · simp
    · simp
    · exact Or.inr (hQm _ _ hx hy)
  have hQL' : ∀ x y, (x = 0 ∨ Q x) → (y = 0 ∨ L y) → (x * y = 0 ∨ L (x * y)) := by
    rintro x y (rfl | hx) (rfl | hy)
    · simp
    · simp
    · simp
    · exact Or.inr (hQL _ _ hx hy)
  have hQnn : ∀ x, (x = 0 ∨ Q x) → 0 ≤ x := by
    rintro x (rfl | hx)
    · exact le_rfl
    · exact (hQ0 _ hx).le
  have hLnn : ∀ x, (x = 0 ∨ L x) → 0 ≤ x := by
    rintro x (rfl | hx)
    · exact le_rfl
    · exact (hL0 _ hx).le
  suffices H : ∀ (N : ℕ) (C : Finset V), C.card = N → C.Nonempty → ∀ (q : V → V → K) (l g : V → K),
      (∀ A ∈ C, ∀ B ∈ C, q A B = 0 ∨ Q (q A B)) → (∀ A ∈ C, l A = 0 ∨ L (l A)) →
      (∀ A ∈ C, g A = 0 ∨ Q (g A)) → (∀ A ∈ C, 0 < l A + g A) →
      (∀ A ∈ C, ∑ B ∈ C, q A B * (u A - u B) + l A = g A) → ∃ x, L x ∧ Q x from
    H _ C rfl hC q l g hq hl hg hlg heq
  clear hq hl hg hlg heq hC q l g C
  intro N
  induction N with
  | zero => intro C hC hne; simp [Finset.card_eq_zero.1 hC] at hne
  | succ N ih =>
    intro C hC hne q l g hq hl hg hlg heq
    obtain ⟨A, hA⟩ := hne
    set C' := C.erase A with hC'
    have hsub : ∀ {B}, B ∈ C' → B ∈ C := fun h => Finset.mem_of_mem_erase h
    have hsum : ∀ f : V → K, ∑ B ∈ C, f B = ∑ B ∈ C', f B + f A := fun f =>
      (Finset.sum_erase_add C f hA).symm
    set s := ∑ B ∈ C', q A B with hs
    have hsQ : s = 0 ∨ Q s := by
      refine Finset.sum_induction _ (fun x => x = 0 ∨ Q x) hQa' (Or.inl rfl) fun B hB => ?_
      exact hq A hA B (hsub hB)
    have hAeq : s * u A - ∑ B ∈ C', q A B * u B + l A = g A := by
      have := heq A hA
      rw [hsum] at this
      simp only [sub_self, mul_zero, add_zero, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul] at this
      exact this
    by_cases hs0 : s = 0
    · -- nothing leaves `A`: its own equation is the balance
      have hz : ∀ B ∈ C', q A B = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun B hB => hQnn _ (hq A hA B (hsub hB))).1 hs0
      have h1 : ∑ B ∈ C', q A B * u B = 0 :=
        Finset.sum_eq_zero fun B hB => by rw [hz B hB, zero_mul]
      have h2 : l A = g A := by rw [hs0, h1] at hAeq; simpa using hAeq
      have h3 : 0 < l A := by have := hlg A hA; rw [← h2] at this; linarith
      exact ⟨l A, (hl A hA).resolve_left h3.ne', h2 ▸ (hg A hA).resolve_left (h2 ▸ h3.ne')⟩
    · have hsQ' : Q s := hsQ.resolve_left hs0
      have hspos : 0 < s := hQ0 _ hsQ'
      have hne' : C'.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        exact hs0 (by rw [hs, h, Finset.sum_empty])
      have hc : ∀ D ∈ C', q D A * s⁻¹ = 0 ∨ Q (q D A * s⁻¹) := fun D hD =>
        hQm' _ _ (hq D (hsub hD) A hA) (Or.inr (hQi _ hsQ'))
      refine ih C' (by rw [hC', Finset.card_erase_of_mem hA, hC]; rfl) hne'
        (fun D B => q D B + q D A * s⁻¹ * q A B) (fun D => l D + q D A * s⁻¹ * l A)
        (fun D => g D + q D A * s⁻¹ * g A) ?_ ?_ ?_ ?_ ?_
      · exact fun D hD B hB => hQa' _ _ (hq D (hsub hD) B (hsub hB))
          (hQm' _ _ (hc D hD) (hq A hA B (hsub hB)))
      · exact fun D hD => hLa' _ _ (hl D (hsub hD)) (hQL' _ _ (hc D hD) (hl A hA))
      · exact fun D hD => hQa' _ _ (hg D (hsub hD)) (hQm' _ _ (hc D hD) (hg A hA))
      · intro D hD
        have h1 := hlg D (hsub hD)
        have h2 := mul_nonneg (hQnn _ (hc D hD)) (hLnn _ (hl A hA))
        have h3 := mul_nonneg (hQnn _ (hc D hD)) (hQnn _ (hg A hA))
        linarith
      · intro D hD
        have h1 := heq D (hsub hD)
        rw [hsum] at h1
        have h2 : ∑ B ∈ C', (q D B + q D A * s⁻¹ * q A B) * (u D - u B)
            = ∑ B ∈ C', q D B * (u D - u B)
              + q D A * s⁻¹ * (s * u D - ∑ B ∈ C', q A B * u B) := by
          rw [hs, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun B _ => by ring
        have h3 : q D A * s⁻¹ * (s * u D) = q D A * u D := by field_simp
        have h4 : q D A * s⁻¹ * (s * u A) = q D A * u A := by field_simp
        rw [h2]
        linear_combination h1 + (q D A * s⁻¹) * hAeq + h3 - h4

end Balance

section Ultrapower

open Filter

/-- A positive constant sequence is comparable to `1` in the ultrapower of `ℝ`. -/
lemma mk_coeRingHom_const {c : ℝ} (hc : 0 < c) :
    mk (Germ.coeRingHom (R := ℝ) (hyperfilter ℕ : Filter ℕ) fun _ => c) = 0 := by
  rw [← mk_one, mk_eq_mk]
  obtain ⟨a, ha⟩ := exists_nat_ge c⁻¹
  obtain ⟨b, hb⟩ := exists_nat_ge c
  have hpos : (0 : Germ (hyperfilter ℕ : Filter ℕ) ℝ) <
      Germ.coeRingHom (R := ℝ) (hyperfilter ℕ : Filter ℕ) fun _ => c :=
    Germ.coe_pos.2 (Eventually.of_forall fun _ => hc)
  rw [abs_of_pos hpos, abs_one]
  constructor
  · refine ⟨a, ?_⟩
    rw [nsmul_eq_mul, ← map_natCast (Germ.coeRingHom (R := ℝ) (hyperfilter ℕ : Filter ℕ)),
      ← map_mul, ← map_one (Germ.coeRingHom (R := ℝ) (hyperfilter ℕ : Filter ℕ))]
    refine Germ.coe_le.2 (Eventually.of_forall fun _ => ?_)
    change (1 : ℝ) ≤ a * c
    calc (1 : ℝ) = c⁻¹ * c := by field_simp
      _ ≤ a * c := by gcongr
  · refine ⟨b, ?_⟩
    rw [nsmul_eq_mul, mul_one, ← map_natCast (Germ.coeRingHom (R := ℝ) (hyperfilter ℕ : Filter ℕ))]
    exact Germ.coe_le.2 (Eventually.of_forall fun _ => hb)

end Ultrapower

end ArchimedeanClass
