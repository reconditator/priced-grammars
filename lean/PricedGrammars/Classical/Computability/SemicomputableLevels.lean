/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Classical.Computability.Semicomputable
import Mathlib.Data.ENNReal.Inv
import PricedGrammars.Classical.Computability.PrimrecElementary

/-!
# Comparisons and finiteness of semicomputable families, as levels

A family of values in `[0, ∞]` that a machine approximates from below, compared with one that it
approximates from above: "the upper one is at most the lower one, at every index" says that no pair
of fractions separates the two in the wrong order, a `Π⁰₂` condition on the parameter. For a family
approximated from below, "the value is finite" says that some number is never passed, a `Σ⁰₂`
condition.

## Main results

* `ENNReal.IsUpperSemicomputable.isPi_two_forall_le` — for `y` upper semicomputable and `x` lower
  semicomputable, jointly in a parameter and an index, "`y ≤ x` at every index" is `Π⁰₂` in the
  parameter.
* `ENNReal.IsLowerSemicomputable.isSigma_two_ne_top` — for `x` lower semicomputable, "`x` is
  finite" is `Σ⁰₂` in the index.

## Modeling decisions

* Values are in `[0, ∞]` and are named by the fraction codes of `Semicomputable`; `∞` is a value,
  and the comparison is read in `[0, ∞]`.

## Scope

* Upper bounds on the level. Nothing is said here about a family for which the level is attained.
* For an upper semicomputable family "the value is finite" is already recursively enumerable
  (`ENNReal.IsUpperSemicomputable.rePred_ne_top`).

## Tags

arithmetical hierarchy, semicomputable, comparison, finiteness
-/

@[expose] public section

open ArithmeticalHierarchy
open scoped ENNReal

namespace ENNReal

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- **A value read from above lies below a value read from below, at every index**: a `Π⁰₂`
condition on the parameter. -/
theorem IsUpperSemicomputable.isPi_two_forall_le {x y : α × β → ℝ≥0∞}
    (hy : IsUpperSemicomputable y) (hx : IsLowerSemicomputable x) :
    IsPi 2 fun a ↦ ∀ b, y (a, b) ≤ x (a, b) := by
  obtain ⟨cy, hcy, hy⟩ := hy
  obtain ⟨cx, hcx, hx⟩ := hx
  let T : (α × β) × (FracCode × FracCode) → ℕ → Bool := fun z n ↦
    FracCode.ble z.2.2 z.2.1 || (FracCode.blt z.2.1 (cx z.1 n) || FracCode.blt (cy z.1 n) z.2.2)
  have hT : Computable₂ T := by
    have h1 : Computable fun w : ((α × β) × (FracCode × FracCode)) × ℕ ↦ w.1.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have h2 : Computable fun w : ((α × β) × (FracCode × FracCode)) × ℕ ↦ w.1.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    have h3 := hcx.comp (Computable.fst.comp Computable.fst :
      Computable fun w : ((α × β) × (FracCode × FracCode)) × ℕ ↦ w.1.1) Computable.snd
    have h4 := hcy.comp (Computable.fst.comp Computable.fst :
      Computable fun w : ((α × β) × (FracCode × FracCode)) × ℕ ↦ w.1.1) Computable.snd
    exact (Primrec.or.to_comp.comp (FracCode.primrec₂_ble.to_comp.comp h2 h1)
      (Primrec.or.to_comp.comp (FracCode.primrec₂_blt.to_comp.comp h1 h3)
        (FracCode.primrec₂_blt.to_comp.comp h4 h2))).to₂
  have hre : REPred fun w : α × (β × (FracCode × FracCode)) ↦
      ∃ n, T ((w.1, w.2.1), w.2.2) n = true :=
    rePred_iff_exists_computable₂.2 ⟨fun w n ↦ T ((w.1, w.2.1), w.2.2) n,
      (hT.comp (((Computable.fst.comp Computable.fst).pair (Computable.fst.comp
        (Computable.snd.comp Computable.fst))).pair (Computable.snd.comp
        (Computable.snd.comp Computable.fst))) Computable.snd).to₂, fun _ ↦ Iff.rfl⟩
  refine (IsSigma.forall (p := fun a (z : β × (FracCode × FracCode)) ↦
    ∃ n, T ((a, z.1), z.2) n = true) (isSigma_one_iff.2 hre)).of_eq fun a ↦
      ⟨fun h b ↦ ?_, fun h z ↦ ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨q, hq1, hq2⟩ := ENNReal.exists_ofFracCode_some_btwn hlt
    obtain ⟨q', hq1', hq2'⟩ := ENNReal.exists_ofFracCode_some_btwn hq2
    obtain ⟨n, hn⟩ := h (b, (some q, some q'))
    simp only [T, Bool.or_eq_true, FracCode.ble_iff, FracCode.blt_iff] at hn
    rcases hn with hn | hn | hn
    · exact absurd hq1' (not_lt.2 hn)
    · exact absurd (hn.trans_le ((le_iSup (fun n ↦ ENNReal.ofFracCode (cx (a, b) n)) n).trans_eq
        (hx (a, b)).symm)) (not_lt.2 hq1.le)
    · exact absurd (((hy (a, b)).trans_le
        (iInf_le (fun n ↦ ENNReal.ofFracCode (cy (a, b) n)) n)).trans_lt hn) (not_lt.2 hq2'.le)
  · obtain ⟨b, q, q'⟩ := z
    simp only [T, Bool.or_eq_true, FracCode.ble_iff, FracCode.blt_iff]
    by_cases hqq : ENNReal.ofFracCode q' ≤ ENNReal.ofFracCode q
    · exact ⟨0, Or.inl hqq⟩
    rw [not_le] at hqq
    by_cases hxq : ENNReal.ofFracCode q < x (a, b)
    · rw [hx, lt_iSup_iff] at hxq
      obtain ⟨n, hn⟩ := hxq
      exact ⟨n, Or.inr (Or.inl hn)⟩
    · have : y (a, b) < ENNReal.ofFracCode q' := ((h b).trans (not_lt.1 hxq)).trans_lt hqq
      rw [hy, iInf_lt_iff] at this
      obtain ⟨n, hn⟩ := this
      exact ⟨n, Or.inr (Or.inr hn)⟩

/-- **"The value is finite" is `Σ⁰₂`** for a family approximated from below. -/
theorem IsLowerSemicomputable.isSigma_two_ne_top {x : α → ℝ≥0∞} (hx : IsLowerSemicomputable x) :
    IsSigma 2 fun a ↦ x a ≠ ⊤ := by
  have h := ENNReal.isLowerSemicomputable_iff_rePred.1 hx
  refine (IsSigma.forall (p := fun a (q : ℕ × ℕ) ↦ ENNReal.ofFracCode (some q) < x a)
    (isSigma_one_iff.2 h)).of_eq
    fun a ↦ ?_
  constructor
  · intro h
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
    have := h (n, 0)
    simp at this
    exact absurd hn (not_lt.2 this.le)
  · intro h q
    rw [h]
    exact lt_top_iff_ne_top.2 (ENNReal.ofFracCode_some_ne_top q)

end ENNReal
