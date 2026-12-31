/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.HeavyHeadMeasure

/-!
# The heavy head of a probability law at a threshold t > 0 has at most 1/t members

For a law `Q` with measurable points and a threshold `t > 0`, the heavy head
`{τ : t ≤ Q(τ)}` has at most `Q(univ)/t` members: `t` times their number is at most the mass
of the whole space. So for a finite law it is finite, and for a law of total mass at most one
(a probability law, or a sub-probability law) it has at most `1/t` members. Then the heavy head
as a finite set is the heavy head itself, and its junk value never fires.

## Main results

* `Ramp.ncard_heavyHead_mul_le` — `#ℋ_t(Q) · t ≤ Q(univ)` at every measure with measurable points
  and every threshold.
* `Ramp.heavyHead_finite` — at a finite measure and a positive threshold the heavy head is finite.
* `Ramp.ncard_heavyHead_le_inv` — at a law of total mass at most one, `#ℋ_t(Q) ≤ 1/t`.
* `Ramp.coe_heavyHeadFinset`, `Ramp.card_heavyHeadFinset_le_inv` — at a finite measure and a
  positive threshold the heavy head as a finite set is the heavy head; at a law of total mass at
  most one and a positive threshold it has at most `1/t` members.

## Modeling decisions

* Masses and thresholds are in `ℝ≥0∞`, as in `Ramp.heavyHead`; the count of the heavy head is
  `Set.ncard`, which is `0` on an infinite set, so the bound `#ℋ_t(Q) · t ≤ Q(univ)` says nothing
  by itself about finiteness; `Ramp.heavyHead_finite` says it.
* "A law" is read as a measure of total mass at most one (`Q univ ≤ 1`), which covers the
  probability laws and the sub-probability laws alike; finiteness needs only a finite measure.
* Points are measurable (`MeasurableSingletonClass`), so the mass of a finite set of points is
  the sum of their masses.

## Scope

How the members of the heavy head are found is not modelled here. Finiteness is proved at a
finite measure and a positive threshold only; nothing is claimed at `t = 0` or at an infinite
measure, and no witness shows either hypothesis of `Ramp.heavyHead_finite` needed.

## Tags

heavy head, finite, point masses, threshold
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace Ramp

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]

/-- For a measure `Q` and a threshold `t`, `t` times the number of points of a finite set inside the
heavy head is at most the total mass `Q(univ)`. -/
lemma card_mul_le_of_subset_heavyHead {Q : Measure T} {t : ℝ≥0∞} {S : Finset T}
    (hS : (S : Set T) ⊆ heavyHead Q t) : (S.card : ℝ≥0∞) * t ≤ Q Set.univ := by
  calc (S.card : ℝ≥0∞) * t = ∑ _τ ∈ S, t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ τ ∈ S, Q {τ} := Finset.sum_le_sum fun τ hτ => hS hτ
    _ = Q S := sum_measure_singleton
    _ ≤ Q Set.univ := measure_mono (Set.subset_univ _)

/-- **The heavy head is small**: `t` times the number of members of the heavy head of a measure `Q`
at a threshold `t` is at most the total mass `Q(univ)` (the count being `0` on an infinite heavy
head). -/
theorem ncard_heavyHead_mul_le (Q : Measure T) (t : ℝ≥0∞) :
    ((heavyHead Q t).ncard : ℝ≥0∞) * t ≤ Q Set.univ := by
  by_cases hfin : (heavyHead Q t).Finite
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact card_mul_le_of_subset_heavyHead (by simp)
  · simp [Set.Infinite.ncard hfin]

/-- **The heavy head of a finite law at a positive threshold is finite.** -/
theorem heavyHead_finite (Q : Measure T) [IsFiniteMeasure Q] {t : ℝ≥0∞} (ht : t ≠ 0) :
    (heavyHead Q t).Finite := by
  by_contra hinf
  have hlt : Q Set.univ / t ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top Q Set.univ) ht
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have h := card_mul_le_of_subset_heavyHead hSsub
  rw [hScard] at h
  exact absurd ((ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inr (measure_ne_top Q _))).2 h)
    (not_le.2 hn)

/-- **A law has at most `1/t` heavy members**: at a law of total mass at most one, the heavy head at
a threshold `t` has at most `t⁻¹` members. -/
theorem ncard_heavyHead_le_inv {Q : Measure T} (hQ : Q Set.univ ≤ 1) (t : ℝ≥0∞) :
    ((heavyHead Q t).ncard : ℝ≥0∞) ≤ t⁻¹ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t ⊤ with rfl | htop
  · have h := ncard_heavyHead_mul_le Q ⊤
    rcases Nat.eq_zero_or_pos (heavyHead Q ⊤).ncard with h0 | hpos
    · simp [h0]
    · exfalso
      rw [ENNReal.mul_top (by exact_mod_cast hpos.ne')] at h
      exact absurd (h.trans hQ) (by simp)
  · rw [ENNReal.le_inv_iff_mul_le]
    exact (ncard_heavyHead_mul_le Q t).trans hQ

/-- **The heavy head as a finite set is the heavy head**, at a finite law and a positive
threshold: its junk value is never taken. -/
theorem coe_heavyHeadFinset (Q : Measure T) [IsFiniteMeasure Q] {t : ℝ≥0∞} (ht : t ≠ 0) :
    (heavyHeadFinset Q t : Set T) = heavyHead Q t := by
  rw [heavyHeadFinset, dif_pos (heavyHead_finite Q ht), Set.Finite.coe_toFinset]

/-- **The heavy head as a finite set has at most `1/t` members**, at a law of total mass at most one
and a positive threshold `t`. -/
theorem card_heavyHeadFinset_le_inv {Q : Measure T} (hQ : Q Set.univ ≤ 1) {t : ℝ≥0∞}
    (ht : t ≠ 0) : ((heavyHeadFinset Q t).card : ℝ≥0∞) ≤ t⁻¹ := by
  have : IsFiniteMeasure Q := ⟨hQ.trans_lt ENNReal.one_lt_top⟩
  have hc : (heavyHeadFinset Q t).card = (heavyHead Q t).ncard := by
    rw [← coe_heavyHeadFinset Q ht, Set.ncard_coe_finset]
  rw [hc]
  exact ncard_heavyHead_le_inv hQ t

end Ramp

end PricedGrammars
