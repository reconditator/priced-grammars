/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.ChainPathLaw
public import PricedGrammars.Classical.NonnegKernel.Irreducible

/-!
# The path law of a chain that does not leave a set

A substochastic kernel `K` on a countable set, no step of which leaves a set `C` of states, and its
restriction to `C` run one chain from a state of `C`: read back in the whole set, the path law of
the restriction is the path law of `K`.

## Main results

* `NonnegKernel.map_pathLaw_restrict_of_noExit` — the image of the restriction's path law from a
  state of `C` under the inclusion, the cemetery kept, is the path law of `K` from that state.

## Modeling decisions

* Paths are sequences in `Option ι`, the cemetery `none`; the inclusion acts on each coordinate by
  `Option.map Subtype.val`.

## Scope

* The initial law is a point mass at a state of `C`.

## Tags

nonnegative kernel, substochastic, path law, restriction
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*} {K : NonnegKernel ι} {C : Set ι}

/-- The restriction of a substochastic kernel is substochastic. -/
theorem IsSubstochastic.restrict (hK : IsSubstochastic K) (C : Set ι) :
    IsSubstochastic (K.restrict C) := fun i =>
  (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans (hK i)

/-- The path law of a substochastic kernel depends on the kernel alone. -/
theorem pathLaw_congr {K' : NonnegKernel ι} (hK : IsSubstochastic K) (hK' : IsSubstochastic K')
    (h : K = K') (μ : Measure (Option ι)) : pathLaw K hK μ = pathLaw K' hK' μ := by
  subst h; rfl

/-- One step of the restriction is one step of the kernel. Here `K` is substochastic and no step of
`K` leaves `C`. -/
theorem stepKernel_restrict_apply (hK : IsSubstochastic K)
    (hC : ∀ a b, a ∈ C → b ∉ C → K a b = 0) (a b : Option C) :
    stepKernel (K.restrict C) (hK.restrict C) a {b} =
      stepKernel K hK (a.map Subtype.val) {b.map Subtype.val} := by
  cases a with
  | none =>
    cases b <;> simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  | some a =>
    cases b with
    | some b => simp [restrict_apply]
    | none =>
      simp only [Option.map_some, Option.map_none, stepKernel_some_apply_none]
      congr 1
      refine tsum_subtype_eq_of_support_subset (f := fun j => K a j) fun j hj => ?_
      by_contra hjC
      exact hj (hC a j a.2 hjC)

/-- A state off `C` has no mass after one step from `C` or from the cemetery. Here `K` is
substochastic and no step of `K` leaves `C`. -/
theorem stepKernel_apply_eq_zero (hK : IsSubstochastic K)
    (hC : ∀ a b, a ∈ C → b ∉ C → K a b = 0) (a : Option C) {j : ι} (hj : j ∉ C) :
    stepKernel K hK (a.map Subtype.val) {some j} = 0 := by
  cases a with
  | none => simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  | some a => simpa using hC a j a.2 hj

/-- **The path law on a set the chain does not leave**: read back in the whole set, the path law of
the restriction from a state of `C` is the path law of the kernel. Here the kernel is substochastic
and no step of it leaves `C`. -/
theorem map_pathLaw_restrict_of_noExit [Countable ι] (hK : IsSubstochastic K)
    (hC : ∀ a b, a ∈ C → b ∉ C → K a b = 0) (i : C) :
    (pathLaw (K.restrict C) (hK.restrict C) (Measure.dirac (some i))).map
        (fun ω n => (ω n).map Subtype.val) =
      pathLaw K hK (Measure.dirac (some (i : ι))) := by
  have hf : Measurable fun (ω : ℕ → Option C) (n : ℕ) => (ω n).map Subtype.val :=
    measurable_pi_lambda _ fun n =>
      (Measurable.of_discrete (f := Option.map (Subtype.val : C → ι))).comp (measurable_pi_apply n)
  have hinj : Function.Injective (Option.map (Subtype.val : C → ι)) :=
    Option.map_injective Subtype.val_injective
  have : IsFiniteMeasure ((pathLaw (K.restrict C) (hK.restrict C)
      (Measure.dirac (some i))).map (fun ω n => (ω n).map Subtype.val)) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_setOf_forall_le_eq fun m p => ?_
  rw [Measure.map_apply hf (measurableSet_setOf_forall_le_eq m p), pathLaw_setOf_forall_le_eq]
  by_cases hp : ∀ n ≤ m, ∃ a : Option C, a.map Subtype.val = p n
  · choose! q hq using hp
    have hset : (fun (ω : ℕ → Option C) (n : ℕ) => (ω n).map Subtype.val) ⁻¹'
        {ω | ∀ n ≤ m, ω n = p n} = {ω | ∀ n ≤ m, ω n = q n} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact forall₂_congr fun n hn => by rw [← hq n hn, hinj.eq_iff]
    rw [hset, pathLaw_setOf_forall_le_eq]
    congr 1
    · rw [← hq 0 (Nat.zero_le m), Measure.dirac_apply' _ (MeasurableSet.of_discrete),
        Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
      have h : (some i ∈ ({q 0} : Set (Option C))) ↔
          (some (i : ι) ∈ ({(q 0).map Subtype.val} : Set (Option ι))) := by
        rw [Set.mem_singleton_iff, Set.mem_singleton_iff, ← hinj.eq_iff, Option.map_some]
      by_cases hs : some i ∈ ({q 0} : Set (Option C))
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (h.mp hs)]; rfl
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun h' => hs (h.mpr h'))]
    · refine prod_congr rfl fun n hn => ?_
      have hn' := mem_range.mp hn
      rw [stepKernel_restrict_apply hK hC, hq n hn'.le, hq (n + 1) hn']
  · -- the path leaves `C`: neither chain follows it
    have hex : ∃ n, n ≤ m ∧ ¬ ∃ a : Option C, a.map Subtype.val = p n := by
      push Not at hp ⊢; exact hp
    classical
    obtain ⟨hnm, hn⟩ := Nat.find_spec hex
    set n := Nat.find hex with hndef
    obtain ⟨j, hj, hjC⟩ : ∃ j, p n = some j ∧ j ∉ C := by
      cases h : p n with
      | none => exact absurd ⟨none, by simp [h]⟩ hn
      | some j => exact ⟨j, rfl, fun hjC => hn ⟨some ⟨j, hjC⟩, by simp [h]⟩⟩
    have hl : (fun (ω : ℕ → Option C) (n : ℕ) => (ω n).map Subtype.val) ⁻¹'
        {ω | ∀ n ≤ m, ω n = p n} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hn ⟨ω n, h n hnm⟩
    rw [hl, measure_empty]
    symm
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hj
      rw [hj, Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator_of_notMem, zero_mul]
      rw [Set.mem_singleton_iff, Option.some.injEq]
      exact fun h => hjC (h ▸ i.2)
    · have hlt : n - 1 < n := Nat.sub_lt h0 one_pos
      have hprev := Nat.find_min hex (hndef ▸ hlt)
      rw [not_and_not_right] at hprev
      obtain ⟨a, ha⟩ := hprev (hlt.le.trans hnm)
      rw [mul_eq_zero]
      refine Or.inr (prod_eq_zero (mem_range.mpr (hlt.trans_le hnm)) ?_)
      rw [Nat.sub_add_cancel h0, hj, ← ha]
      exact stepKernel_apply_eq_zero hK hC a hjC

end NonnegKernel
