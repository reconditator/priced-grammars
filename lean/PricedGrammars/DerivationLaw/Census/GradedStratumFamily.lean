/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.TiltedStratumCounting
public import PricedGrammars.DerivationLaw.Census.GradedCensusStratum

/-!
# The graded stratum as the counting layer's finite family

`PricedGrammars.DerivationLaw.Census.GradedCensusStratum` presents the size-`n` complete
derivations of
an arbitrary skeleton as a finite type `Stratum G n R`, with census
`censusCoeff L β n R : ℝ≥0∞` a `tsum` over it.
`PricedGrammars.Classical.Probability.TiltedStratumCounting`
works over a different object: a bare `Fintype`-indexed family `p : T → ℝ` with census
`QuasiPower.gradedSum p β : ℝ`.

This file joins the two. It exhibits the graded stratum *as* a family of the counting
layer's shape and, for a law with full support, identifies the two censuses:

  `QuasiPower.gradedSum (stratumProb L n R) β = (censusCoeff L β n R).toReal`.

It also compares the graded census of a stratum with its count and its peak mass.

## Main definitions

* `FullSupport L` — every production has positive offspring probability.
* `instFintypeStratum` — the `Fintype` the counting layer needs, produced from the
  `Finite` instance. It is noncomputable; the stratum is finite by an existence proof, not
  by an enumeration.
* `stratumProb L n R` — the masses of the size-`n` stratum's derivations, read in `ℝ`.
  This is the `p : T → ℝ` of the counting layer at `T := Stratum G n R`.

## Main results

* `FullSupport.gradedSum_stratumProb` — **the identification**, under `FullSupport L`, at
  every real order `β`: the counting layer's census of `stratumProb` is the graded census,
  transferred to `ℝ`.
* `toReal_gradedSum` — the same identification for a law with a production floor
  `qmin ≠ 0` (via `fullSupport_of_floor`, which shows such a law has full support).
* `FullSupport.stratumProb_pos` — under full support the stratum family is strictly positive,
  the counting layer's standing hypothesis.
* `gradedSum_eq_sum`, `gradedSum_zero_eq_card` — the graded census as the finite sum over the
  stratum's derivations, and its value at order zero: the number of derivations of size `n`.
* `stratumMax_le_one`, `gradedSum_le_gradedSum_zero_mul` — the peak mass is at most one, and
  the census at order `β ≥ 0` is at most the count times the `β`-th power of the peak.
* `gradedSum_ne_top` — the census at a nonnegative order is finite;
  `PressureWeightForm.gradedSum_ne_top_of_floor` — under a production floor it is finite at
  every real order.
* `PressureWeightForm.one_le_gradedSum_zero` — a nonempty stratum has census at least `1` at
  order zero.

## Modeling decisions

* **The one hypothesis this needs.** The counting layer requires strict positivity of the
  family, `∀ τ, 0 < p τ`, because it evaluates the census at orders on both sides of `γ`,
  including negative ones. On the branching side the mass of a derivation is a product of
  `PMF` values, and a `PMF` may assign probability zero, so positivity is **not** derivable
  from an `ProperLaw` alone. `FullSupport` is that assumption: every production
  carries positive probability; under it `FullSupport.weight_pos` gives every complete
  derivation positive mass.
* The other direction holds for every law: `weight_le_one` bounds the mass of every complete
  derivation by `1`, so `weight_ne_top` needs no hypothesis, and the `ℝ≥0∞ → ℝ` transfer of
  the census needs no summability side condition.
* **`stratumProb` is `toReal` of the mass, not a renormalized probability.** The counting
  layer's `p` is not required to sum to one — `gradedSum p β` is just `∑ (p τ)^β` — so no
  normalization is introduced here, and the identification with `censusCoeff` is exact
  rather than up to a factor.
* **`FullSupport` is a `Prop` on the law, taken as a hypothesis.** It is not proved here for
  any skeleton, except through a production floor (`fullSupport_of_floor`).
* **The real grade parameter is `(n : ℝ)`.** The counting layer takes the size as a bare
  real; here it is the stratum's own index, cast, so that the composed statement is about one
  size and not about two independent parameters.
* **Order versus size.** `n` is the size (number of productions applied); `β` is the real
  order to which each derivation's mass is raised. Order `0` counts derivations.

## Scope

* The identification needs `FullSupport L`; laws assigning probability zero to some production
  are not covered by it.
* No counting bound (a lower bound on the number of derivations of a size from quasi-power
  hypotheses on the census) is stated here; only the identification that such a bound would
  read, and the upper comparison of the census with count and peak.
* No lower comparison of the census with the peak mass is stated here.
* `gradedSum_ne_top` covers nonnegative orders only; negative orders are covered only under a
  production floor (`PressureWeightForm.gradedSum_ne_top_of_floor`).

## Tags

skeleton, graded stratum, census, counting bound, quasi-power,
full support
-/

@[expose] public section

open PricedGrammars
open scoped ENNReal

namespace PricedGrammars.DerivationLaw

open GradedCensusStratum

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace GradedStratumFamily

/-! ### Finiteness of the derivation weight -/

/-- The mass of every complete derivation is finite, for every offspring law. -/
theorem weight_ne_top (L : ProperLaw G) {R : V} (w : G.Derivation R) :
    derivMass L w ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (weight_le_one L w)

/-- The peak mass of a size-`n` stratum is at most one. -/
theorem stratumMax_le_one (L : ProperLaw G) (n : ℕ) (R : V) : stratumMax L n R ≤ 1 :=
  iSup_le fun w => weight_le_one L w.derivation

end GradedStratumFamily

namespace GradedStratumFamily

/-! ### Full support and strict positivity -/

/-- The offspring law has **full support**: every production carries positive
probability. It is what the counting layer's strict-positivity requirement needs on the
stratum, and it does not follow from `ProperLaw` alone. -/
def FullSupport (L : ProperLaw G) : Prop :=
  ∀ (R : V) (p : G.Production R), 0 < L.productionLaw R p

/-- Under full support every production weight is strictly positive. -/
theorem FullSupport.productionLaw_pos {L : ProperLaw G} (hL : FullSupport L) {R : V}
    (p : G.Production R) : 0 < L.productionLaw R p := by
  exact hL R p

/-- Under full support every complete derivation has positive weight. -/
theorem FullSupport.weight_pos {L : ProperLaw G} (hL : FullSupport L) {R : V}
    (w : G.Derivation R) : 0 < derivMass L w := by
  induction w with
  | @node R p ch ih =>
      rw [weight_node, pos_iff_ne_zero]
      exact mul_ne_zero (ne_of_gt (productionLaw_pos hL p))
        (Finset.prod_ne_zero_iff.mpr fun c _ => ne_of_gt (ih c.1 c.2))

/-- **A production floor gives full support**: if every production carries at least `qmin`
and `qmin` is not zero, the law satisfies `FullSupport`. -/
theorem fullSupport_of_floor (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q) (hq0 : qmin ≠ 0) :
    FullSupport L := by
  intro T p
  have hpos : 0 < L.productionLaw T p := lt_of_lt_of_le (pos_iff_ne_zero.mpr hq0) (hq T p)
  exact hpos

/-! ### The stratum as a finite family -/

/-- The `Fintype` the counting layer requires, produced from the `Finite`
instance. -/
noncomputable instance instFintypeStratum (G : Skeleton V) (n : ℕ) (R : V) :
    Fintype (Stratum G n R) :=
  Fintype.ofFinite _

/-! ### The graded census, its count and its peak -/

/-- The graded census of a grade is the finite sum over that grade's derivations. -/
theorem gradedSum_eq_sum (L : ProperLaw G) (β : ℝ) (n : ℕ) (R : V) :
    gradedSum L β n R = ∑ w : Stratum G n R, (derivMass L w.derivation) ^ β := by
  rw [gradedSum_eq_censusCoeff, censusCoeff_eq_sum]

/-- **At order zero the census counts the stratum.** -/
theorem gradedSum_zero_eq_card (L : ProperLaw G) (n : ℕ) (R : V) :
    gradedSum L 0 n R = (Fintype.card (Stratum G n R) : ℝ≥0∞) := by
  rw [gradedSum_eq_sum]
  simp

/-- **The census is at most the count times the power of its peak** — the upper comparison,
at a nonnegative order. -/
theorem gradedSum_le_gradedSum_zero_mul (L : ProperLaw G) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    (R : V) : gradedSum L β n R ≤ gradedSum L 0 n R * stratumMax L n R ^ β := by
  rw [gradedSum_eq_sum L β, gradedSum_zero_eq_card]
  calc ∑ w : Stratum G n R, (derivMass L w.derivation) ^ β
      ≤ ∑ _w : Stratum G n R, stratumMax L n R ^ β :=
        Finset.sum_le_sum fun w _ => ENNReal.rpow_le_rpow (le_stratumMax L w) hβ
    _ = (Fintype.card (Stratum G n R) : ℝ≥0∞) * stratumMax L n R ^ β := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A census at a nonnegative order is finite: it is a finite sum of powers of masses at most
one. -/
theorem gradedSum_ne_top (L : ProperLaw G) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (R : V) :
    gradedSum L β n R ≠ ⊤ := by
  have hle : gradedSum L β n R ≤ gradedSum L 0 n R := by
    refine (gradedSum_le_gradedSum_zero_mul L hβ n R).trans ?_
    calc gradedSum L 0 n R * stratumMax L n R ^ β ≤ gradedSum L 0 n R * 1 := by
          gcongr
          exact ENNReal.rpow_le_one (stratumMax_le_one L n R) hβ
      _ = gradedSum L 0 n R := mul_one _
  refine ne_top_of_le_ne_top ?_ hle
  rw [gradedSum_zero_eq_card]
  exact ENNReal.natCast_ne_top _

/-- The masses of the size-`n` stratum's derivations, read in `ℝ`: the counting layer's
family `p : T → ℝ` at `T := Stratum G n R`. -/
noncomputable def stratumProb (L : ProperLaw G) (n : ℕ) (R : V) :
    Stratum G n R → ℝ := fun τ => (derivMass L τ.derivation).toReal

/-- Under full support the stratum family is strictly positive, which is the
counting layer's standing hypothesis. -/
theorem FullSupport.stratumProb_pos {L : ProperLaw G} (hL : FullSupport L) (n : ℕ) (R : V) :
    ∀ τ : Stratum G n R, 0 < stratumProb L n R τ := fun _ =>
  ENNReal.toReal_pos (ne_of_gt (weight_pos hL _)) (weight_ne_top L _)

/-- **The identification.** The counting layer's census of the stratum family is the graded census
of the skeleton, transferred to `ℝ`. Here every production has positive probability under `L`. -/
theorem FullSupport.gradedSum_stratumProb {L : ProperLaw G} (hL : FullSupport L) (β : ℝ) (n : ℕ)
    (R : V) :
    ProbabilityTheory.QuasiPower.gradedSum (stratumProb L n R) β = (censusCoeff L β n R).toReal
        := by
  rw [censusCoeff_eq_sum, ProbabilityTheory.QuasiPower.gradedSum,
    ENNReal.toReal_sum fun _ _ =>
      ENNReal.rpow_ne_top_of_ne_zero (ne_of_gt (weight_pos hL _)) (weight_ne_top L _)]
  exact Finset.sum_congr rfl fun τ _ => by rw [stratumProb, ENNReal.toReal_rpow]

/-- Under a production floor `qmin ≠ 0`, the census read in `ℝ` is the counting layer's census
of the stratum family `stratumProb`. -/
theorem toReal_gradedSum (L : ProperLaw G) {qmin : ℝ≥0∞}
    (hq : ∀ (T : V) (q : G.Production T), qmin ≤ L.productionLaw T q) (hq0 : qmin ≠ 0)
    (β : ℝ) (n : ℕ) (R : V) : (gradedSum L β n R).toReal
      = ProbabilityTheory.QuasiPower.gradedSum (stratumProb L n R) β := by
  rw [gradedSum_eq_censusCoeff,
    (fullSupport_of_floor L hq hq0).gradedSum_stratumProb β n R]

end GradedStratumFamily
end PricedGrammars.DerivationLaw

namespace PricedGrammars.PressureWeightForm

open DerivationLaw GradedCensusStratum GradedStratumFamily

variable {V : Type*} [Fintype V] {G : Skeleton V}

variable (L : ProperLaw G) {qmin : ℝ≥0∞}

/-- **Every stratum's census is finite under a production floor**, at every real order: each
derivation of the stratum has mass neither zero nor infinite, and the stratum is a finite
family. -/
theorem gradedSum_ne_top_of_floor (hq : ∀ (T : V) (p : G.Production T), qmin ≤ L.productionLaw T p)
    (hq0 : qmin ≠ 0) (β : ℝ) (n : ℕ) (R : V) : gradedSum L β n R ≠ ⊤ := by
  have hL : FullSupport L := fullSupport_of_floor L hq hq0
  rw [gradedSum_eq_sum]
  exact ENNReal.sum_ne_top.2 fun w _ =>
    ENNReal.rpow_ne_top_of_ne_zero (ne_of_gt (FullSupport.weight_pos hL _)) (weight_ne_top L _)

/-- **A nonempty stratum counts at least one derivation** (the census at order zero is at
least `1`). -/
theorem one_le_gradedSum_zero {n : ℕ} {R : V} (hne : Nonempty (Stratum G n R)) :
    1 ≤ gradedSum L 0 n R := by
  rw [gradedSum_zero_eq_card]
  exact_mod_cast Fintype.card_pos_iff.2 hne

end PricedGrammars.PressureWeightForm
