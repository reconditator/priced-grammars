/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Topology.PiTsum

/-!
# Coordinate sums over a finite product, in `[0, ∞]`

Over a finite index type, a series over tuples of a product of per-coordinate masses times a sum
of per-coordinate statistics is at most the sum of the single-coordinate series when every
coordinate's total mass is at most one. With masses of total exactly one it is an equality
(`ENNReal.tsum_pi_prod_mul_sum`), and at any masses it is exactly the sum over the coordinates of
the single-coordinate series times the masses of the others. Against a function of two distinct
coordinates the product sum factors into the two coordinate sums and the masses of the others;
summed over the ordered off-diagonal pairs it is the off-diagonal sum of the coordinate sums (an
equality at masses one, an inequality at masses at most one). The square of a sum is split into
its diagonal and its ordered off-diagonal pairs. Over the slots of a finitely supported
multiplicity vector (each point of the support counted with its multiplicity), a sum of a value at
a slot times a product over the other slots is written in support form.

## Main results

* `ENNReal.tsum_pi_prod_mul_sum_le` — over a finite index type, if `Σ_x a_i(x) ≤ 1` for every `i`,
  then `Σ_f (Π_i a_i(f_i))·Σ_i b_i(f_i) ≤ Σ_i Σ_x a_i(x)·b_i(x)`.
* `ENNReal.tsum_pi_prod_mul_sum_eq` — at any masses,
  `Σ_f (Π_i a_i(f_i))·Σ_i b_i(f_i) = Σ_i (Σ_x a_i(x)·b_i(x))·Π_{j ≠ i} Σ_x a_j(x)`.
* `ENNReal.tsum_pi_prod_mul_mul_of_ne` — two distinct coordinates `i ≠ j`.
* `ENNReal.tsum_pi_prod_mul_sum_offDiag` — the ordered off-diagonal pairs, every factor of mass
  one; `ENNReal.tsum_pi_prod_mul_sum_offDiag_le` — the inequality at masses at most one.
* `ENNReal.add_sum_sq_eq` — `(a + Σ Aᵢ)² = a² + 2aΣ Aᵢ + Σ Aᵢ² + Σ_{i ≠ j} Aᵢ Aⱼ`.
* `Finsupp.sum_slot_mul_prod_erase` — for `B : V →₀ ℕ`, the sum over the slots `i` of
  `f(i)·Π_{j ≠ i} g(j)` is `Σ_{S ∈ supp B} B(S)·f(S)·Π_T g(T)^{B(T) − [T = S]}`;
  `Finsupp.sum_slot_form_eq_of_subset`, `Finsupp.sum_slot_form_single`,
  `Finsupp.sum_slot_form_single_add_single` — the support form over any superset of the support,
  and its value at `single a 1` and at `single a 1 + single b 1`.

## Modeling decisions

* Everything is in `[0, ∞]`, so no summability hypothesis appears and `⊤` is allowed on either
  side.
* The coordinate fibres `β i` are arbitrary types; only the index type is finite. Pairs of
  distinct coordinates are ordered pairs, `j ∈ univ.erase i`.

## Scope

* The slot identities are stated for `[0, ∞]`-valued functions only.
* Infinite index types are not treated.

## Tags

independent coordinates, product, series, extended nonnegative reals, off-diagonal, second moment
-/

@[expose] public section

open scoped ENNReal

namespace ENNReal

/-- **Coordinate sums under sub-unit masses.** Over a finite index type, if every coordinate
mass `a i` has total at most one, the series over tuples of the product of the masses times a sum
of coordinate statistics is at most the sum of the single-coordinate series. -/
theorem tsum_pi_prod_mul_sum_le {ι : Type*} [Fintype ι] {β : ι → Type*}
    (a b : ∀ i, β i → ℝ≥0∞) (ha : ∀ i, ∑' x, a i x ≤ 1) :
    ∑' f : ∀ i, β i, (∏ i, a i (f i)) * ∑ i, b i (f i) ≤ ∑ i, ∑' x, a i x * b i x := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_le_sum fun i _ => ?_
  have hrw : ∀ f : ∀ j, β j, (∏ j, a j (f j)) * b i (f i) =
      ∏ j, (if j = i then a j (f j) * b j (f j) else a j (f j)) := by
    intro f
    rw [← Finset.mul_prod_erase _ (fun j => a j (f j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => if j = i then a j (f j) * b j (f j) else a j (f j))
        (Finset.mem_univ i), if_pos rfl,
      Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
    ring
  simp only [hrw]
  rw [ENNReal.tsum_pi_prod (fun j x => if j = i then a j x * b j x else a j x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [if_true]
  refine mul_le_of_le_one_right' (Finset.prod_le_one' fun j hj => ?_)
  simp only [if_neg (Finset.ne_of_mem_erase hj)]
  exact ha j

/-- **Coordinate sums over a finite product, exactly.** Over a finite index type, the series over
tuples of the product of per-coordinate masses times a sum of coordinate statistics is the sum over
the coordinates `i` of the single-coordinate series times the masses of the other coordinates. -/
theorem tsum_pi_prod_mul_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    (a b : ∀ i, β i → ℝ≥0∞) :
    ∑' f : ∀ i, β i, (∏ i, a i (f i)) * ∑ i, b i (f i) =
      ∑ i, (∑' x, a i x * b i x) * ∏ j ∈ Finset.univ.erase i, ∑' x, a j x := by
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrw : ∀ f : ∀ j, β j, (∏ j, a j (f j)) * b i (f i) =
      ∏ j, (if j = i then a j (f j) * b j (f j) else a j (f j)) := by
    intro f
    rw [← Finset.mul_prod_erase _ (fun j => a j (f j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => if j = i then a j (f j) * b j (f j) else a j (f j))
        (Finset.mem_univ i), if_pos rfl,
      Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
    ring
  simp only [hrw]
  rw [ENNReal.tsum_pi_prod (fun j x => if j = i then a j x * b j x else a j x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [if_true]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by
    simp only [if_neg (Finset.ne_of_mem_erase hj)])

section Pairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}

/-- **A product law against two distinct coordinates**: for `i ≠ j`,
`Σ_F Πₖ aₖ(Fₖ) · fᵢ(Fᵢ) gⱼ(Fⱼ) = (Σ aᵢ fᵢ)(Σ aⱼ gⱼ) Π_{k ≠ i, j} Σ aₖ`. -/
theorem tsum_pi_prod_mul_mul_of_ne (a f g : (i : ι) → β i → ℝ≥0∞) {i j : ι} (hij : i ≠ j) :
    ∑' F : (k : ι) → β k, (∏ k, a k (F k)) * (f i (F i) * g j (F j)) =
      (∑' b, a i b * f i b) * (∑' b, a j b * g j b) *
        ∏ k ∈ (Finset.univ.erase i).erase j, ∑' b, a k b := by
  set c : (k : ι) → β k → ℝ≥0∞ := fun k b =>
    a k b * (if k = i then f k b else 1) * (if k = j then g k b else 1) with hc
  have hrw : ∀ F : (k : ι) → β k, (∏ k, a k (F k)) * (f i (F i) * g j (F j)) =
      ∏ k, c k (F k) := by
    intro F
    simp only [hc, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    ring
  simp_rw [hrw]
  rw [ENNReal.tsum_pi_prod c, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  have hci : ∑' b, c i b = ∑' b, a i b * f i b := tsum_congr fun b => by
    simp [hc, hij]
  have hcj : ∑' b, c j b = ∑' b, a j b * g j b := tsum_congr fun b => by
    simp [hc, hij.symm]
  have hck : ∀ k ∈ (Finset.univ.erase i).erase j, ∑' b, c k b = ∑' b, a k b := by
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    exact tsum_congr fun b => by simp [hc, hki, hkj]
  rw [hci, hcj, Finset.prod_congr rfl hck]
  ring

/-- **A product law against the off-diagonal pairs**: if every factor has total mass at most
one, `Σ_F Πₖ aₖ(Fₖ) Σ_{i ≠ j} fᵢ(Fᵢ) gⱼ(Fⱼ) ≤ Σ_{i ≠ j} (Σ aᵢ fᵢ)(Σ aⱼ gⱼ)`. -/
theorem tsum_pi_prod_mul_sum_offDiag_le (a f g : (i : ι) → β i → ℝ≥0∞)
    (ha : ∀ i, ∑' b, a i b ≤ 1) :
    ∑' F : (k : ι) → β k, (∏ k, a k (F k)) *
        ∑ i, ∑ j ∈ Finset.univ.erase i, f i (F i) * g j (F j) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, (∑' b, a i b * f i b) * (∑' b, a j b * g j b) := by
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [tsum_pi_prod_mul_mul_of_ne a f g (Finset.ne_of_mem_erase hj).symm]
  exact mul_le_of_le_one_right' (Finset.prod_le_one' fun k _ => ha k)

/-- **A product law against the off-diagonal pairs**, with total masses one:
`Σ_F Πₖ aₖ(Fₖ) Σ_{i ≠ j} fᵢ(Fᵢ) gⱼ(Fⱼ) = Σ_{i ≠ j} (Σ aᵢ fᵢ)(Σ aⱼ gⱼ)`. -/
theorem tsum_pi_prod_mul_sum_offDiag (a f g : (i : ι) → β i → ℝ≥0∞)
    (ha : ∀ i, ∑' b, a i b = 1) :
    ∑' F : (k : ι) → β k, (∏ k, a k (F k)) *
        ∑ i, ∑ j ∈ Finset.univ.erase i, f i (F i) * g j (F j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, (∑' b, a i b * f i b) * (∑' b, a j b * g j b) := by
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [tsum_pi_prod_mul_mul_of_ne a f g (Finset.ne_of_mem_erase hj).symm,
    Finset.prod_eq_one fun k _ => ha k, mul_one]

/-- The square of a sum plus a constant, split into the diagonal and the ordered off-diagonal
pairs. -/
theorem add_sum_sq_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (a : ℝ≥0∞) (A : κ → ℝ≥0∞) :
    (a + ∑ i, A i) ^ 2 = a ^ 2 + 2 * a * ∑ i, A i + ∑ i, A i ^ 2 +
      ∑ i, ∑ j ∈ Finset.univ.erase i, A i * A j := by
  have h : (∑ i, A i) ^ 2 = ∑ i, A i ^ 2 + ∑ i, ∑ j ∈ Finset.univ.erase i, A i * A j := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  rw [add_sq, h]
  ring

end Pairs

end ENNReal

namespace Finsupp

/-- **A sum over the slots of a finitely supported multiplicity vector** of a value at the slot
times the product of a second value over the other slots, in support form: each support point `S`
counted `B(S)` times, with `g(S)` raised to `B(S) − 1`. -/
theorem sum_slot_mul_prod_erase {V : Type*} [DecidableEq V] (B : V →₀ ℕ) (f g : V → ℝ≥0∞) :
    ∑ i : (Σ S : B.support, Fin (B S)), f i.1.1 * ∏ j ∈ Finset.univ.erase i, g j.1.1 =
      ∑ S ∈ B.support, (B S : ℝ≥0∞) * f S *
        ∏ T ∈ B.support, g T ^ (if T = S then B T - 1 else B T) := by
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort B.support]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hprod : ∀ k : Fin (B S), ∏ j ∈ Finset.univ.erase (⟨S, k⟩ : Σ S : B.support, Fin (B S)),
      g j.1.1 = ∏ T ∈ B.support, g T ^ (if T = S.1 then B T - 1 else B T) := by
    intro k
    set i : (Σ S : B.support, Fin (B S)) := ⟨S, k⟩
    have h1 : ∏ j ∈ Finset.univ.erase i, g j.1.1 =
        ∏ j, (if j = i then 1 else g j.1.1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl, one_mul]
      exact Finset.prod_congr rfl fun j hj => (if_neg (Finset.ne_of_mem_erase hj)).symm
    rw [h1, Fintype.prod_sigma, ← Finset.prod_coe_sort B.support]
    refine Finset.prod_congr rfl fun T _ => ?_
    by_cases hT : T = S
    · subst hT
      rw [if_pos rfl]
      have h2 : ∀ m : Fin (B T), (if (⟨T, m⟩ : Σ S : B.support, Fin (B S)) = i then 1
          else g T) = if m = k then 1 else g T := fun m => by
        congr 1
        simp [i]
      simp only [h2]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), if_pos rfl, one_mul,
        Finset.prod_congr rfl (fun m hm => if_neg (Finset.ne_of_mem_erase hm)),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin]
    · rw [if_neg (fun h => hT (Subtype.ext h))]
      have h2 : ∀ m : Fin (B T), (if (⟨T, m⟩ : Σ S : B.support, Fin (B S)) = i then 1
          else g T) = g T := fun m => if_neg fun h => hT (congrArg Sigma.fst h)
      simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The support form of the slot sum may be taken over any finite set containing the support. -/
theorem sum_slot_form_eq_of_subset {V : Type*} [DecidableEq V] (B : V →₀ ℕ) (f g : V → ℝ≥0∞)
    {s : Finset V}
    (hs : B.support ⊆ s) :
    ∑ S ∈ B.support, (B S : ℝ≥0∞) * f S *
        ∏ T ∈ B.support, g T ^ (if T = S then B T - 1 else B T) =
      ∑ S ∈ s, (B S : ℝ≥0∞) * f S * ∏ T ∈ s, g T ^ (if T = S then B T - 1 else B T) := by
  refine Finset.sum_subset hs (fun S _ hS => ?_) |>.trans (Finset.sum_congr rfl fun S _ => ?_)
  · rw [Finsupp.notMem_support_iff.mp hS]
    simp
  · congr 1
    refine Finset.prod_subset hs fun T _ hT => ?_
    rw [Finsupp.notMem_support_iff.mp hT]
    simp

/-- The slot sum of the multiplicity vector `single a 1` is the value at `a`. -/
theorem sum_slot_form_single {V : Type*} [DecidableEq V] (a : V) (f g : V → ℝ≥0∞) :
    ∑ S ∈ (Finsupp.single a 1).support, ((Finsupp.single a 1 : V →₀ ℕ) S : ℝ≥0∞) * f S *
        ∏ T ∈ (Finsupp.single a 1).support,
          g T ^ (if T = S then (Finsupp.single a 1 : V →₀ ℕ) T - 1
            else (Finsupp.single a 1 : V →₀ ℕ) T) = f a := by
  simp

/-- The slot sum of the multiplicity vector `single a 1 + single b 1` (`a = b` allowed) is
`f(a)·g(b) + g(a)·f(b)`. -/
theorem sum_slot_form_single_add_single {V : Type*} [DecidableEq V] (a b : V) (f g : V → ℝ≥0∞) :
    ∑ S ∈ (Finsupp.single a 1 + Finsupp.single b 1).support,
        ((Finsupp.single a 1 + Finsupp.single b 1 : V →₀ ℕ) S : ℝ≥0∞) * f S *
        ∏ T ∈ (Finsupp.single a 1 + Finsupp.single b 1).support,
          g T ^ (if T = S then (Finsupp.single a 1 + Finsupp.single b 1 : V →₀ ℕ) T - 1
            else (Finsupp.single a 1 + Finsupp.single b 1 : V →₀ ℕ) T) =
      f a * g b + g a * f b := by
  rw [sum_slot_form_eq_of_subset _ f g (s := {a, b}) (fun T hT => by
    rcases Finset.mem_union.mp (Finsupp.support_add hT) with h | h <;>
      simp at h <;> simp [h])]
  by_cases hab : a = b
  · subst hab
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self a), Finset.sum_singleton,
      Finset.prod_singleton, Finsupp.add_apply, Finsupp.single_eq_same]
    norm_num
    ring
  · rw [Finset.sum_pair hab, Finset.prod_pair hab, Finset.prod_pair hab]
    simp [hab, Ne.symm hab]
    ring

end Finsupp
