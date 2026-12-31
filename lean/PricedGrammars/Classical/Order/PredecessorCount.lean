/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat
import Mathlib.SetTheory.Cardinal.NatCard
import PricedGrammars.Classical.Order.RankRange

/-!
# Counting the predecessors in a strict total order with finite initial segments

Let `r` be a strict total order on a type `α` in which every element has only finitely many
predecessors. Counting the predecessors of `a`, `Nat.card {x // r x a}`, numbers the elements of
`α` along `r` without repeats and without gaps: it is strictly monotone, hence injective, and its
range is the initial segment `{0, …, |α| − 1}` of `ℕ` (all of `ℕ` when `α` is infinite).

The second half compares the count in all of `α` with the count inside a finite part `p` of `α`
(`Nat.card {x // p x ∧ r x a}`): when the first `k` elements of `p` come before everything outside
`p`, they are the first `k` elements of `α`; and when the first `k` elements of `α` all lie in `p`,
every element among the first `k` of `p` is among the first `k` of `α`.

## Main results

* `Order.natCard_lt_natCard` — a predecessor has strictly fewer predecessors.
* `Order.injective_natCard` — the predecessor count is injective.
* `Order.isLowerSet_range_natCard` — its range is closed downward.
* `Order.range_natCard_eq_Iio`, `Order.surjective_natCard` — its range is
  `Set.Iio (Nat.card α)` on a finite type and all of `ℕ` on an infinite one.
* `Order.exists_natCard_eq_of_lt` — every position below `ENat.card α` is taken.
* `Order.ncard_setOf_natCard_lt` — the first `k` elements are `k` in number, when every position
  below `k` is taken.
* `Order.setOf_natCard_lt_eq` — the first `k` elements of a finite part with at least `k` elements
  that come before everything outside it are the first `k` elements overall.
* `Order.natCard_lt_of_natCard_and_lt`, `Order.le_natCard_of_forall` — when every position below `k`
  is taken and the first `k` elements overall lie in a part, the first `k` of the part are among
  them, and the part, if finite, has at least `k` elements.

## Modeling decisions

* **The order is Mathlib's `IsStrictTotalOrder`**, and finiteness of the initial segments is the
  explicit hypothesis `∀ a, Finite {x // r x a}`; on a finite type it is automatic.
* **The count is `Nat.card` of a subtype**, with no `Fintype` instance required. A part of `α` is a
  predicate `p`, and the count inside it is `Nat.card {x // p x ∧ r x a}`.

## Scope

* Apart from `Order.natCard_and_eq_natCard` and `Order.exists_natCard_and_eq`, which ask no
  finiteness of the initial segments, nothing is said about orders with an infinite initial segment,
  where `Nat.card` takes its junk value `0`.
* The results are order-theoretic; no measure or probability appears here.

## Tags

strict total order, rank, predecessor count, initial segment, enumeration
-/

@[expose] public section

namespace Order

variable {α : Type*} {r : α → α → Prop}

/-! ### Counts inside a part -/

/-- **The count inside a part is at most the full count**, when the predecessors of `a` are
finitely many. -/
theorem natCard_and_le {p : α → Prop} {a : α} [Finite {x // r x a}] :
    Nat.card {x // p x ∧ r x a} ≤ Nat.card {x // r x a} :=
  Nat.card_le_card_of_injective (fun x => (⟨x.1, x.2.2⟩ : {x // r x a}))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- **The count inside a part is the full count** when every predecessor of `a` lies in the
part. -/
theorem natCard_and_eq_natCard {p : α → Prop} {a : α} (h : ∀ x, r x a → p x) :
    Nat.card {x // p x ∧ r x a} = Nat.card {x // r x a} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨And.right, fun hx => ⟨h x hx, hx⟩⟩)

variable [IsStrictTotalOrder α r]

/-! ### The predecessor count numbers the elements -/

/-- **A predecessor has strictly fewer predecessors**, when the initial segments are finite. Here
`r` is a strict total order. -/
theorem natCard_lt_natCard (hfin : ∀ a, Finite {x // r x a}) {a b : α} (h : r a b) :
    Nat.card {x // r x a} < Nat.card {x // r x b} := by
  have hsub : {x | r x a} ⊂ {x | r x b} :=
    ⟨fun x hx => trans_of r hx h, fun hba => irrefl_of r a (hba h)⟩
  have hlt := Set.ncard_lt_ncard hsub (Set.finite_coe_iff (s := {x | r x b}) |>.mp (hfin b))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hlt
  exact hlt

/-- **The predecessor count is injective** when the initial segments are finite. Here `r` is a
strict total order. -/
theorem injective_natCard (hfin : ∀ a, Finite {x // r x a}) :
    Function.Injective fun a => Nat.card {x // r x a} := by
  intro a b hab
  rcases trichotomous_of r a b with h | h | h
  · exact absurd hab (natCard_lt_natCard hfin h).ne
  · exact h
  · exact absurd hab (natCard_lt_natCard hfin h).ne'

/-- **The range of the predecessor count is closed downward**: below the count of `b`, every
position is the count of one of the predecessors of `b`. Here `r` is a strict total order in which
every element has finitely many predecessors. -/
theorem isLowerSet_range_natCard (hfin : ∀ a, Finite {x // r x a}) :
    IsLowerSet (Set.range fun a => Nat.card {x // r x a}) := by
  rw [isLowerSet_iff_forall_lt]
  rintro _ m hm ⟨b, rfl⟩
  have himg : (fun a => Nat.card {x // r x a}) '' {x | r x b} =
      Set.Iio (Nat.card {x // r x b}) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_lt_nat _)
    · rintro _ ⟨x, hx, rfl⟩
      exact natCard_lt_natCard hfin hx
    · rw [Set.ncard_Iio_nat, Set.ncard_image_of_injective _ (injective_natCard hfin),
        ← Nat.card_coe_set_eq]
      exact le_rfl
  have hmem : m ∈ (fun a => Nat.card {x // r x a}) '' {x | r x b} := by
    rw [himg]
    exact hm
  obtain ⟨x, -, hx⟩ := hmem
  exact ⟨x, hx⟩

/-- **On a finite type the predecessor count takes exactly the first `|α|` values.** Here `r` is a
strict total order. -/
theorem range_natCard_eq_Iio [Finite α] :
    Set.range (fun a => Nat.card {x // r x a}) = Set.Iio (Nat.card α) :=
  Order.range_eq_Iio_natCard (injective_natCard fun _ => inferInstance)
    (isLowerSet_range_natCard fun _ => inferInstance)

/-- **On an infinite type the predecessor count is onto `ℕ`**, when the initial segments are finite.
Here `r` is a strict total order. -/
theorem surjective_natCard [Infinite α] (hfin : ∀ a, Finite {x // r x a}) :
    Function.Surjective fun a => Nat.card {x // r x a} :=
  Order.surjective_of_isLowerSet_range (injective_natCard hfin) (isLowerSet_range_natCard hfin)

/-- **Every position below the cardinality is taken**: for `m < k ≤ |α|` (in `ℕ∞`) some element has
exactly `m` predecessors. Here `r` is a strict total order in which every element has finitely many
predecessors. -/
theorem exists_natCard_eq_of_lt (hfin : ∀ a, Finite {x // r x a}) {k : ℕ}
    (hk : (k : ℕ∞) ≤ ENat.card α) {m : ℕ} (hm : m < k) : ∃ a, Nat.card {x // r x a} = m := by
  rcases finite_or_infinite α with hα | hα
  · have hmem : m ∈ Set.range fun a => Nat.card {x // r x a} := by
      rw [range_natCard_eq_Iio]
      rw [ENat.card_eq_coe_natCard, Nat.cast_le] at hk
      exact lt_of_lt_of_le hm hk
    exact hmem
  · exact surjective_natCard hfin m

/-- **The first `k` elements are `k` in number**, when every position below `k` is taken. Here `r`
is a strict total order in which every element has finitely many predecessors. -/
theorem ncard_setOf_natCard_lt (hfin : ∀ a, Finite {x // r x a}) {k : ℕ}
    (hk : ∀ m < k, ∃ a, Nat.card {x // r x a} = m) :
    {a | Nat.card {x // r x a} < k}.ncard = k := by
  have h := Set.ncard_preimage_of_injective_subset_range (s := Set.Iio k)
    (injective_natCard hfin) fun m hm => hk m hm
  rw [Set.ncard_Iio_nat] at h
  exact h

/-! ### The first elements of a part -/

/-- **Inside a finite part every position below its size is taken**: for `m` below the number of
elements of `p`, some element of `p` has exactly `m` predecessors in `p`. Here `r` is a strict total
order. -/
theorem exists_natCard_and_eq {p : α → Prop} [Finite {x // p x}] {m : ℕ}
    (hm : m < Nat.card {x // p x}) : ∃ a, p a ∧ Nat.card {x // p x ∧ r x a} = m := by
  have : IsStrictTotalOrder {x // p x} (Subrel r p) :=
    (Subrel.relEmbedding r p).isStrictTotalOrder
  have hmem : m ∈ Set.range fun a : {x // p x} => Nat.card {y // Subrel r p y a} := by
    rw [range_natCard_eq_Iio]
    exact hm
  obtain ⟨a, ha⟩ := hmem
  refine ⟨a.1, a.2, ?_⟩
  rw [← ha]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p fun x => r x a.1).symm

/-- **The first `k` elements of a part that precede everything outside it are the first `k` elements
overall.** Let the part `p` be finite with at least `k` elements, and let every element of `p` with
fewer than `k` predecessors in `p` come before every element outside `p`. Then the elements with
fewer than `k` predecessors are exactly the elements of `p` with fewer than `k` predecessors in `p`.
Here `r` is a strict total order in which every element has finitely many predecessors. -/
theorem setOf_natCard_lt_eq (hfin : ∀ a, Finite {x // r x a}) {p : α → Prop} [Finite {x // p x}]
    {k : ℕ} (hk : k ≤ Nat.card {x // p x})
    (hsep : ∀ a, p a → Nat.card {x // p x ∧ r x a} < k → ∀ c, ¬ p c → r a c) :
    {a | Nat.card {x // r x a} < k} = {a | p a ∧ Nat.card {x // p x ∧ r x a} < k} := by
  have hA : ∀ a, p a → Nat.card {x // p x ∧ r x a} < k →
      Nat.card {x // r x a} = Nat.card {x // p x ∧ r x a} := fun a ha hka =>
    (natCard_and_eq_natCard fun x hx => by
      by_contra hpx
      exact asymm_of r hx (hsep a ha hka x hpx)).symm
  ext a
  constructor
  · intro (ha : Nat.card {x // r x a} < k)
    have hle : Nat.card {x // p x ∧ r x a} ≤ Nat.card {x // r x a} := by
      have := hfin a
      exact natCard_and_le
    refine ⟨?_, lt_of_le_of_lt hle ha⟩
    by_contra hpa
    obtain ⟨σ, hσ, hσk⟩ := exists_natCard_and_eq (r := r) (p := p) (m := k - 1) (by omega)
    have hσlt : Nat.card {x // p x ∧ r x σ} < k := by omega
    have hσa := natCard_lt_natCard hfin (hsep σ hσ hσlt a hpa)
    rw [hA σ hσ hσlt, hσk] at hσa
    omega
  · rintro ⟨hpa, hka⟩
    change Nat.card {x // r x a} < k
    rw [hA a hpa hka]
    exact hka

/-- **When the first `k` elements lie in a part, the first `k` of the part are among them**: if
every position below `k` is taken and every element with fewer than `k` predecessors satisfies `p`,
then an element with fewer than `k` predecessors in `p` has fewer than `k` predecessors. Here `r` is
a strict total order in which every element has finitely many predecessors. -/
theorem natCard_lt_of_natCard_and_lt (hfin : ∀ a, Finite {x // r x a}) {p : α → Prop} {k : ℕ}
    (hk : ∀ m < k, ∃ a, Nat.card {x // r x a} = m)
    (hsub : ∀ a, Nat.card {x // r x a} < k → p a) {a : α}
    (ha : Nat.card {x // p x ∧ r x a} < k) : Nat.card {x // r x a} < k := by
  by_contra hka
  rw [not_lt] at hka
  have hB : {b | Nat.card {x // r x b} < k} ⊆ {x | p x ∧ r x a} := by
    intro b hb
    refine ⟨hsub b hb, ?_⟩
    rcases trichotomous_of r b a with h | rfl | h
    · exact h
    · exact absurd hb (not_lt.mpr hka)
    · exact absurd (natCard_lt_natCard hfin h) (not_lt.mpr (hb.le.trans hka))
  have hfinA : {x | p x ∧ r x a}.Finite :=
    (Set.finite_coe_iff (s := {x | r x a}) |>.mp (hfin a)).subset fun x hx => hx.2
  have hle := Set.ncard_le_ncard hB hfinA
  rw [ncard_setOf_natCard_lt hfin hk, ← Nat.card_coe_set_eq] at hle
  exact absurd (lt_of_le_of_lt hle ha) (lt_irrefl k)

/-- **When the first `k` elements lie in a finite part, the part has at least `k` elements.** Here
`r` is a strict total order in which every element has finitely many predecessors, and every
position below `k` is taken. -/
theorem le_natCard_of_forall (hfin : ∀ a, Finite {x // r x a}) {p : α → Prop}
    [Finite {x // p x}] {k : ℕ} (hk : ∀ m < k, ∃ a, Nat.card {x // r x a} = m)
    (hsub : ∀ a, Nat.card {x // r x a} < k → p a) : k ≤ Nat.card {x // p x} := by
  have hle := Set.ncard_le_ncard (s := {b | Nat.card {x // r x b} < k}) (t := {x | p x}) hsub
    (Set.finite_coe_iff (s := {x | p x}) |>.mp ‹_›)
  rw [ncard_setOf_natCard_lt hfin hk, ← Nat.card_coe_set_eq] at hle
  exact hle

end Order
