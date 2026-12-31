/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChainWitness

/-!
# The pass/stop chain: the harmonic cone is one ray

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` (`n ≥ 0`),
`CountableSkeleton.passStop`, the law `(1/2, 1/2)` priced at the solved charge
`2 + 2^n` has the harmonic part `2^n`. Its mean matrix halves along the chain, and its harmonic
functions are `2^n·h(0)` (`CountableSkeleton.InexactChainWitness.isHarmonic_halfLaw_iff`). Read as
a cone: a harmonic function is infinite everywhere or finite everywhere, the finite ones are exactly
the multiples `c·2^n`, `c ≥ 0`, with a unique `c`, and a harmonic function below `2^n` is `c·2^n`
with `0 ≤ c ≤ 1` — the cone is the single ray of the harmonic part, which is extreme.

## Main results

* `CountableSkeleton.InexactChainWitness.forall_eq_top_or_forall_ne_top_of_isHarmonic` — a
  harmonic function of the law's mean matrix is infinite everywhere or finite everywhere.
* `CountableSkeleton.InexactChainWitness.isHarmonic_halfLaw_iff_exists_eq_mul` — a finite function
  is harmonic iff it is `c·2^n` for some `c ≥ 0`; the multiple is unique
  (`CountableSkeleton.InexactChainWitness.existsUnique_mul_of_isHarmonic`).
* `CountableSkeleton.InexactChainWitness.eq_mul_two_pow_of_le` — a harmonic function below `2^n`
  is `c·2^n` with `0 ≤ c ≤ 1`.
* `CountableSkeleton.InexactChainWitness.isHarmonic_halfLaw_ray` — the packaged statement, with
  `2^n` the harmonic part at the solved charge.

## Modeling decisions

* The ray is written with its generator `n ↦ 2^n` in `[0, ∞]`, which is the harmonic part at the
  solved charge (`CountableSkeleton.InexactChainWitness.harmonicPart_eq`); multiples carry a real
  coefficient `c ≥ 0` read by `ENNReal.ofReal`, as the fibre points of the two-ray walk do.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules; nothing here is a
result about every admissible grammar. It reads the library's description of the harmonic functions
as a cone; it identifies no boundary point.

## Tags

witness, countable skeleton, chain grammar, harmonic function, harmonic cone, extreme ray
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

/-- **A harmonic function of the mean matrix of the law `(1/2, 1/2)` on the pass/stop chain is
infinite everywhere or finite everywhere**. -/
theorem forall_eq_top_or_forall_ne_top_of_isHarmonic {h : ℕ → ℝ≥0∞}
    (hh : (passStop.meanMatrix halfLaw.rows).IsHarmonic h) :
    (∀ n, h n = ⊤) ∨ ∀ n, h n ≠ ⊤ := by
  have he := (isHarmonic_halfLaw_iff h).1 hh
  by_cases h0 : h 0 = ⊤
  · exact Or.inl fun n => by
      rw [he n, h0, ENNReal.mul_top (pow_ne_zero n two_ne_zero)]
  · exact Or.inr fun n => by
      rw [he n]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) h0

/-- **The finite harmonic functions of the mean matrix of the law `(1/2, 1/2)` on the pass/stop
chain are the multiples of `2^n`**: for `h` finite at every rule, `h` is harmonic iff `h = c·2^n`
for some `c ≥ 0`. -/
theorem isHarmonic_halfLaw_iff_exists_eq_mul (h : ℕ → ℝ≥0∞) (hfin : ∀ n, h n ≠ ⊤) :
    (passStop.meanMatrix halfLaw.rows).IsHarmonic h ↔
      ∃ c : ℝ, 0 ≤ c ∧ h = fun n => ENNReal.ofReal c * 2 ^ n := by
  rw [isHarmonic_halfLaw_iff]
  constructor
  · intro he
    refine ⟨(h 0).toReal, ENNReal.toReal_nonneg, funext fun n => ?_⟩
    rw [he n, ENNReal.ofReal_toReal (hfin 0), mul_comm]
  · rintro ⟨c, -, rfl⟩ n
    simp only [pow_zero, mul_one]
    ring

/-- **The multiple is unique**: a harmonic function of the mean matrix of the law `(1/2, 1/2)` on
the pass/stop chain with a finite value at one rule is `c·2^n` for exactly one `c ≥ 0`. -/
theorem existsUnique_mul_of_isHarmonic {h : ℕ → ℝ≥0∞}
    (hh : (passStop.meanMatrix halfLaw.rows).IsHarmonic h) {s : ℕ} (hs : h s ≠ ⊤) :
    ∃! c : ℝ, 0 ≤ c ∧ h = fun n => ENNReal.ofReal c * 2 ^ n := by
  have hfin : ∀ n, h n ≠ ⊤ :=
    (forall_eq_top_or_forall_ne_top_of_isHarmonic hh).resolve_left fun h' => hs (h' s)
  obtain ⟨c, hc, rfl⟩ := (isHarmonic_halfLaw_iff_exists_eq_mul h hfin).1 hh
  refine ⟨c, ⟨hc, rfl⟩, fun c' ⟨hc', he⟩ => ?_⟩
  have e := congrFun he 0
  simp only [pow_zero, mul_one] at e
  exact (ENNReal.ofReal_eq_ofReal_iff hc' hc).1 e.symm

/-- **The ray of `2^n` is extreme**: a harmonic function of the mean matrix of the law `(1/2, 1/2)`
on the pass/stop chain below `2^n` is `c·2^n` with `0 ≤ c ≤ 1`. -/
theorem eq_mul_two_pow_of_le {g : ℕ → ℝ≥0∞}
    (hg : (passStop.meanMatrix halfLaw.rows).IsHarmonic g) (hle : ∀ n, g n ≤ 2 ^ n) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ g = fun n => ENNReal.ofReal c * 2 ^ n := by
  have hfin : ∀ n, g n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (hle n)
  obtain ⟨c, hc, rfl⟩ := (isHarmonic_halfLaw_iff_exists_eq_mul g hfin).1 hg
  refine ⟨c, hc, ?_, rfl⟩
  have h0 := hle 0
  simp only [pow_zero, mul_one] at h0
  exact ENNReal.ofReal_le_one.1 h0

/-- **The harmonic cone of the mean matrix of the law `(1/2, 1/2)` on the pass/stop chain is one
extreme ray**: `2^n` is the harmonic part at the solved charge, at the unit charge and the shares
`InexactChainWitness.shares`; a harmonic function of the law's mean matrix is infinite everywhere or
finite everywhere; the finite ones are exactly the multiples `c·2^n`, `c ≥ 0`, with a unique `c` as
soon as one value is finite; and a harmonic function below `2^n` is `c·2^n` with `0 ≤ c ≤ 1`. -/
theorem isHarmonic_halfLaw_ray :
    (∀ n, passStop.harmonicPart passStop.unitCharge shares solvedCharge n = 2 ^ n) ∧
    (∀ h : ℕ → ℝ≥0∞, (passStop.meanMatrix halfLaw.rows).IsHarmonic h →
      (∀ n, h n = ⊤) ∨ ∀ n, h n ≠ ⊤) ∧
    (∀ h : ℕ → ℝ≥0∞, (∀ n, h n ≠ ⊤) →
      ((passStop.meanMatrix halfLaw.rows).IsHarmonic h ↔
        ∃ c : ℝ, 0 ≤ c ∧ h = fun n => ENNReal.ofReal c * 2 ^ n)) ∧
    (∀ h : ℕ → ℝ≥0∞, (passStop.meanMatrix halfLaw.rows).IsHarmonic h → ∀ s, h s ≠ ⊤ →
      ∃! c : ℝ, 0 ≤ c ∧ h = fun n => ENNReal.ofReal c * 2 ^ n) ∧
    (∀ g : ℕ → ℝ≥0∞, (passStop.meanMatrix halfLaw.rows).IsHarmonic g → (∀ n, g n ≤ 2 ^ n) →
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ g = fun n => ENNReal.ofReal c * 2 ^ n) :=
  ⟨harmonicPart_eq, fun _ hh => forall_eq_top_or_forall_ne_top_of_isHarmonic hh,
    isHarmonic_halfLaw_iff_exists_eq_mul, fun _ hh _ hs => existsUnique_mul_of_isHarmonic hh hs,
    fun _ hg hle => eq_mul_two_pow_of_le hg hle⟩

end InexactChainWitness

end CountableSkeleton

end PricedGrammars

end
