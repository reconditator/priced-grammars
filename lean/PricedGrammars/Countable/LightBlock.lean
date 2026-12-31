/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Classical.NonnegKernel.LeftEigenvectorPotential
import PricedGrammars.Classical.NonnegKernel.LeftInvariantMeasure
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Classical.NonnegKernel.TabooGap
import PricedGrammars.Countable.ClassDStructure
import PricedGrammars.Countable.ComponentFirstReturnFinishing
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.GlobalRateFactorization
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.LeftEigenvectorPairing
import PricedGrammars.Countable.LocalSurvival

/-!
# The light-block class: one threshold, the cells, a summable left eigenvector, class D inside

A proper law `Q` on a countable skeleton is *light-block at `o`* (`CountableSkeleton.IsLightBlock`)
when the block growth rate `ρ_blk(o)` lies below the local rate `ρ_loc(o)` and the column of `o`
of the mean matrix `M_Q` is bounded. On a skeleton with finitely many productions per rule the
block means `g_m` (the taboo row sums of `M_Q` at `o`) are finite, and then:
* *one threshold*: the first-return series `frm_o` converges beyond `1/ρ_loc`, with
  `frm_o(1/ρ_loc) = 1` and `frm_o′(1/ρ_loc) < ∞`; `M_Q` is R-positive at `o`; the global rate at
  `o` is the local rate and is not attained;
* *the cells*: finite expected size at `o` iff `ρ_loc < 1`; at `ρ_loc ≤ 1` the law finishes (on a
  productive skeleton, at a strictly positive law with `M_Q` irreducible) and the constant `𝟙` is
  the only fixed point of the tree system in `[0, 1]^V`; only cells 1, 3 and 7 occur;
* *a summable left eigenvector*: the taboo measure `u` of `o` at `1/ρ_loc` satisfies
  `u M_Q = ρ_loc u`, `Σ_S u(S) = u(o) bg_o(1/ρ_loc) < ∞`, and
  `(𝔰 − ρ_loc) ⟨u, Γ̄^{γ,𝔰}_Q⟩ = ⟨u, d^γ⟩` at every share scale `𝔰 ∈ (ρ_loc, ∞)` and bounded charge;
* *class D lies inside*: a bounded Perron vector with a Doeblin condition and boundedly many
  references per production make the law light-block at every rule the Doeblin law charges, with
  `ρ_blk(o) ≤ ρ_pf (1 − c″)^{1/n} < ρ_pf = ρ_loc(o)`.

## Main results

* `CountableSkeleton.IsLightBlock.inv_localRate_lt_radiusENNReal_firstReturnSeries`,
  `.evalENNReal_firstReturnSeries_eq_one`, `.evalENNReal_derivative_firstReturnSeries_ne_top`,
  `.isRPositive`, `.globalRate_eq_localRate`, `.not_isGlobalRateAttained` — finitely many
  productions at every rule; at `o`.
* `CountableSkeleton.IsLightBlock.isRPositive_of_isIrreducible`,
  `.globalRate_eq_localRate_of_isIrreducible`, `.not_isGlobalRateAttained_of_isIrreducible` —
  finitely many productions at every rule and an irreducible mean matrix; at every rule.
* `CountableSkeleton.IsLightBlock.expectedSize_ne_top_iff` (finitely many productions at every rule;
  at `o`), `.hasFiniteExpectedSize_iff` (and irreducible) — finite expected size iff `ρ_loc < 1`.
* `CountableSkeleton.IsLightBlock.isFinishing_of_localRate_le_one`,
  `.eq_one_of_generatingMap_eq` — productive skeleton, strictly positive law, irreducible mean
  matrix, `ρ_loc ≤ 1`; without finitely many productions at every rule.
* `CountableSkeleton.IsLightBlock.isCell1_or_isCell3_or_isCell7` — finitely many productions at
  every rule, productive, strictly positive, irreducible.
* `CountableSkeleton.tsum_firstPassageVector_transpose_eq` — the total mass of the taboo measure, at
  every row function.
* `CountableSkeleton.IsLightBlock.transpose_smul_firstPassageVector_eq`,
  `.tsum_firstPassageVector_transpose_ne_top`,
  `.sub_mul_tsum_firstPassageVector_mul_discountedExpectedCharge` — finitely many productions at
  every rule (and a bounded charge for the pairing).
* `CountableSkeleton.isLightBlock_of_isDoeblin`, `CountableSkeleton.IsClassD.isLightBlock`,
  `CountableSkeleton.blockGrowthRate_le_of_isDoeblin`,
  `CountableSkeleton.blockGrowthRate_lt_radius_of_isDoeblin` — boundedly many references per
  production, a bounded Perron vector and a Doeblin condition; no irreducibility, no finishing
  floor.

## Modeling decisions

* The light-block predicate is `CountableSkeleton.IsLightBlock` (the taboo gap of the
  mean matrix at `o`). It does not carry finitely many productions per rule; every statement that
  needs finite block means takes `G.HasFiniteProductions` (which gives them,
  `CountableSkeleton.coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions`).
* `bg_o` is the taboo row-sum series `NonnegKernel.tabooRowSumSeries` of the mean matrix at `o`;
  `frm_o′` is `PowerSeries.derivative` evaluated by `PowerSeries.evalENNReal`.
* The left eigenvector is the taboo measure `NonnegKernel.firstPassageVector` of the transposed mean
  matrix at `o` and `1/ρ_loc`, equal to `1` at `o`.

## Scope

* Without finite block means the one-threshold and summability statements fail: a light-block
  law with one infinite block mean has `ρ_glob(o) ≠ ρ_loc(o)` and an infinite left measure
  (`CountableSkeleton.InfiniteBlockMeanWitness.globalRate_ne_localRate`,
  `CountableSkeleton.InfiniteBlockMeanWitness.tsum_firstPassageVector_transpose_eq_top`). The
  finishing and cell statements need a productive skeleton: the loop `R → ⟨R⟩` is light-block at
  local rate `1`, irreducible and strictly positive, and never finishes
  (`CountableSkeleton.LocalExtinctionCertificateWitness.loop_isLightBlock_not_isFinishing`).
* Strong local survival (cell 7s, even at the set `{o}`) and the wall limits of `(𝔰 − ρ_loc) Γ̄` are
  not treated here; a law light-block and outside class D is in
  `CountableSkeleton.HubClimbWitness.isLightBlock_and_not_isClassD`.

## Tags

countable skeleton, light-block, R-positive, local rate, global rate, cells, left eigenvector,
class D, Doeblin
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open PowerSeries

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Finite block means on rules with finitely many productions**: with finitely many productions
per rule, every taboo row sum of the mean matrix of a law is finite. -/
theorem coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions (hrow : G.HasFiniteProductions) (Q :
    G.ProperLaw)
    (o : V) (m : ℕ) : coeff m ((G.meanMatrix Q.rows).tabooRowSumSeries o) ≠ ⊤ :=
  ne_top_of_le_ne_top (pow_smul_one_ne_top_of_hasFiniteProductions hrow Q m o)
    (NonnegKernel.coeff_tabooRowSumSeries_le _ o m)

/-- **The total mass of the taboo measure `u` of `o` at `1/ρ_loc` is `u(o) bg_o(1/ρ_loc)`**, `bg_o`
the taboo row-sum series of the mean matrix at `o`, for every row function and rule. -/
theorem tsum_firstPassageVector_transpose_eq (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) :
    ∑' S, (NonnegKernel.transpose (G.meanMatrix Q)).firstPassageVector o
        (G.localRate Q o)⁻¹ S =
      (NonnegKernel.transpose (G.meanMatrix Q)).firstPassageVector o (G.localRate Q o)⁻¹ o *
        evalENNReal ((G.meanMatrix Q).tabooRowSumSeries o) (G.localRate Q o)⁻¹ := by
  rw [NonnegKernel.firstPassageVector_self, one_mul,
    NonnegKernel.tsum_firstPassageVector_transpose]

namespace IsLightBlock

variable {Q : G.ProperLaw} {o : V}

/-! ### One threshold -/

/-- **`frm_o` converges beyond `1/ρ_loc`.** Here every rule has finitely many productions and the
law `Q` is light-block at `o`. -/
theorem inv_localRate_lt_radiusENNReal_firstReturnSeries (hrow : G.HasFiniteProductions)
    (h : G.IsLightBlock Q.rows o) :
    (G.localRate Q.rows o)⁻¹ < radiusENNReal ((G.meanMatrix Q.rows).firstReturnSeries o) :=
  NonnegKernel.HasTabooGap.inv_convergenceNorm_lt_radiusENNReal_firstReturnSeries h
    (coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions hrow Q o)

/-- **`frm_o(1/ρ_loc) = 1`.** Here every rule has finitely many productions and the law `Q` is
light-block at `o`. -/
theorem evalENNReal_firstReturnSeries_eq_one (hrow : G.HasFiniteProductions)
    (h : G.IsLightBlock Q.rows o) :
    evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries o) (G.localRate Q.rows o)⁻¹ = 1 :=
  NonnegKernel.HasTabooGap.evalENNReal_firstReturnSeries_eq_one h
    (coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions hrow Q o)

/-- **`frm_o′(1/ρ_loc) < ∞`.** Here every rule has finitely many productions and the law `Q` is
light-block at `o`. -/
theorem evalENNReal_derivative_firstReturnSeries_ne_top (hrow : G.HasFiniteProductions)
    (h : G.IsLightBlock Q.rows o) :
    evalENNReal (derivative ℝ≥0∞ ((G.meanMatrix Q.rows).firstReturnSeries o))
      (G.localRate Q.rows o)⁻¹ ≠ ⊤ :=
  NonnegKernel.HasTabooGap.evalENNReal_derivative_firstReturnSeries_ne_top h
    (coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions hrow Q o)

/-- **The mean matrix is R-positive at `o`.** Here every rule has finitely many productions and the
law `Q` is light-block at `o`. -/
theorem isRPositive (hrow : G.HasFiniteProductions) (h : G.IsLightBlock Q.rows o) :
    (G.meanMatrix Q.rows).IsRPositive o :=
  NonnegKernel.HasTabooGap.isRPositive h (coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions
      hrow Q o)

/-- **The global rate at `o` is the local rate.** Here every rule has finitely many productions and
the law `Q` is light-block at `o`. -/
theorem globalRate_eq_localRate (hrow : G.HasFiniteProductions) (h : G.IsLightBlock Q.rows o) :
    G.globalRate Q.rows o = G.localRate Q.rows o :=
  NonnegKernel.HasTabooGap.rowGrowthRate_eq h
    (coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions hrow Q o)

/-- **The global rate at `o` is never attained.** Here every rule has finitely many productions and
the law `Q` is light-block at `o`. -/
theorem not_isGlobalRateAttained (hrow : G.HasFiniteProductions) (h : G.IsLightBlock Q.rows o) :
    ¬ G.IsGlobalRateAttained Q.rows o :=
  NonnegKernel.HasTabooGap.not_isRowGrowthRateAttained h
    (coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions hrow Q o)

/-- **The local rate at `o` is finite** at a law light-block at `o` on a skeleton with finitely many
productions at every rule. -/
theorem localRate_ne_top (hrow : G.HasFiniteProductions) (h : G.IsLightBlock Q.rows o) :
    G.localRate Q.rows o ≠ ⊤ :=
  NonnegKernel.HasTabooGap.convergenceNorm_ne_top h
    (coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions hrow Q o)

/-- **The local rate at `o` is positive** at a law light-block at `o`. -/
theorem localRate_ne_zero (h : G.IsLightBlock Q.rows o) : G.localRate Q.rows o ≠ 0 :=
  (zero_le.trans_lt h.1).ne'

/-- **R-positive at every rule**, at an irreducible mean matrix. Here every rule has finitely many
productions and the law `Q` is light-block at `o`. -/
theorem isRPositive_of_isIrreducible (hrow : G.HasFiniteProductions) (h : G.IsLightBlock Q.rows o)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (R : V) : (G.meanMatrix Q.rows).IsRPositive R :=
  (hK.isRPositive_iff o R).1 (h.isRPositive hrow)

/-- **One threshold at every rule**: at an irreducible mean matrix, the global rate at every rule is
the local rate at every rule. Here every rule has finitely many productions and the law `Q` is
light-block at `o`. -/
theorem globalRate_eq_localRate_of_isIrreducible (hrow : G.HasFiniteProductions)
    (h : G.IsLightBlock Q.rows o) (hK : (G.meanMatrix Q.rows).IsIrreducible) (R S : V) :
    G.globalRate Q.rows R = G.localRate Q.rows S := by
  rw [globalRate_eq, localRate_eq, hK.rowGrowthRate_eq R o, hK.convergenceNorm_eq S o]
  exact h.globalRate_eq_localRate hrow

/-- **Never attained at any rule**, at an irreducible mean matrix. Here every rule has finitely many
productions and the law `Q` is light-block at `o`. -/
theorem not_isGlobalRateAttained_of_isIrreducible (hrow : G.HasFiniteProductions)
    (h : G.IsLightBlock Q.rows o) (hK : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    ¬ G.IsGlobalRateAttained Q.rows R := fun hR =>
  h.not_isGlobalRateAttained hrow ((hK.isRowGrowthRateAttained_iff R o).1 hR)

/-! ### The cells -/

/-- **Finite expected size at `o` iff `ρ_loc < 1`**, at a law light-block at `o` with finitely many
productions at every rule. -/
theorem expectedSize_ne_top_iff (hrow : G.HasFiniteProductions) (h : G.IsLightBlock Q.rows o) :
    G.expectedSize Q.rows o ≠ ⊤ ↔ G.localRate Q.rows o < 1 := by
  have hF1 := h.evalENNReal_firstReturnSeries_eq_one hrow
  rw [CountableSkeleton.expectedSize_ne_top_iff]
  constructor
  · rintro ⟨hfrm, -⟩
    have hle := (firstReturnMass_le_one_iff_localRate_le_one Q.rows o).1 hfrm.le
    refine lt_of_le_of_ne hle fun heq => ?_
    have h1 : evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries o) 1 = 1 :=
      calc evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries o) 1
          = evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries o)
              (G.localRate Q.rows o)⁻¹ := by rw [heq, inv_one]
        _ = 1 := hF1
    rw [firstReturnMass_eq, h1] at hfrm
    exact lt_irrefl _ hfrm
  · intro hlt
    set ρ := G.localRate Q.rows o
    have hρ0 := h.localRate_ne_zero
    have hρt := h.localRate_ne_top hrow
    refine ⟨?_, ?_⟩
    · rw [firstReturnMass_eq]
      calc evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries o) 1
          = evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries o) (ρ * ρ⁻¹) := by
            rw [ENNReal.mul_inv_cancel hρ0 hρt]
        _ ≤ ρ * evalENNReal ((G.meanMatrix Q.rows).firstReturnSeries o) ρ⁻¹ :=
            evalENNReal_mul_le_of_coeff_zero
              (by simp [NonnegKernel.firstReturnSeries,
                NonnegKernel.coeff_zero_firstPassageSeries]) hlt.le _
        _ < 1 := by rw [hF1, mul_one]; exact hlt
    · refine evalENNReal_ne_top_of_lt_radiusENNReal
        (coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions hrow Q o) ?_
      refine lt_trans ?_
        (NonnegKernel.HasTabooGap.inv_convergenceNorm_lt_radiusENNReal_tabooRowSumSeries h)
      exact ENNReal.one_lt_inv.2 hlt

/-- **Finite expected size iff `ρ_loc < 1`**, at an irreducible mean matrix and a law light-block at
`o`, with finitely many productions at every rule. -/
theorem hasFiniteExpectedSize_iff (hrow : G.HasFiniteProductions) (h : G.IsLightBlock Q.rows o)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) :
    G.HasFiniteExpectedSize Q.rows ↔ G.localRate Q.rows o < 1 := by
  rw [← h.expectedSize_ne_top_iff hrow]
  exact ⟨fun hfs => hfs o, fun ho R => (expectedSize_ne_top_iff_of_isIrreducible hK o R).1 ho⟩

/-- **At `ρ_loc ≤ 1` the law finishes**: on a productive skeleton, at a strictly positive law
light-block at `o` with an irreducible mean matrix. -/
theorem isFinishing_of_localRate_le_one (hprod : G.Productive) (hpos : IsPositiveLaw Q)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (h : G.IsLightBlock Q.rows o)
    (h1 : G.localRate Q.rows o ≤ 1) : G.IsFinishing Q.rows := by
  have ho : G.extinctionVector Q.rows o = 1 := by
    rw [extinctionVector_eq_one_iff_unfinishedMass_eq_zero_and_firstReturnMass_le_one hprod hpos]
    refine ⟨?_, (firstReturnMass_le_one_iff_localRate_le_one Q.rows o).2 h1⟩
    by_contra hne
    have := one_le_blockGrowthRate Q hne
    rw [blockGrowthRate_eq] at this
    exact absurd (this.trans_lt (h.1.trans_le h1)) (lt_irrefl _)
  funext R
  obtain ⟨n, hn⟩ := hK.exists_pow_apply_ne_zero o R
  exact extinctionVector_eq_one_of_reach hpos (reach_of_meanMatrix_pow_ne_zero Q.rows hn) ho

/-- **At `ρ_loc ≤ 1` the constant `𝟙` is the only fixed point of the tree system in `[0, 1]^V`**: on
a productive skeleton, at a strictly positive law light-block at `o` with an irreducible mean
matrix. -/
theorem eq_one_of_generatingMap_eq (hprod : G.Productive) (hpos : IsPositiveLaw Q)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (h : G.IsLightBlock Q.rows o)
    (h1 : G.localRate Q.rows o ≤ 1) {s : V → ℝ≥0∞} (hs1 : s ≤ 1)
    (hs : G.generatingMap Q.rows s = s) : s = 1 := by
  refine le_antisymm hs1 ?_
  rw [← h.isFinishing_of_localRate_le_one hprod hpos hK h1]
  exact OrderHom.lfp_le_fixed _ hs

/-- **Only cells 1, 3 and 7 occur**: with finitely many productions per rule, on a productive
skeleton, at a strictly positive law light-block at `o` with an irreducible mean matrix. -/
theorem isCell1_or_isCell3_or_isCell7 (hrow : G.HasFiniteProductions) (hprod : G.Productive)
    (hpos : IsPositiveLaw Q) (hK : (G.meanMatrix Q.rows).IsIrreducible)
    (h : G.IsLightBlock Q.rows o) :
    G.IsCell1 Q.rows ∨ G.IsCell3 Q.rows ∨ G.IsCell7 Q.rows := by
  have hglob := h.globalRate_eq_localRate_of_isIrreducible hrow hK
  have hloc : ∀ R, G.localRate Q.rows R = G.localRate Q.rows o := fun R => by
    rw [localRate_eq, localRate_eq, hK.convergenceNorm_eq R o]
  rcases lt_trichotomy (G.localRate Q.rows o) 1 with hlt | heq | hgt
  · exact Or.inl fun R => by rw [hglob R o]; exact hlt
  · refine Or.inr (Or.inl ⟨fun R => ⟨by rw [hglob R o, heq],
      h.not_isGlobalRateAttained_of_isIrreducible hrow hK R⟩, ?_⟩)
    exact h.isFinishing_of_localRate_le_one hprod hpos hK heq.le
  · exact Or.inr (Or.inr fun R => by rw [hloc R]; exact hgt)

/-! ### A summable left eigenvector -/

/-- **The taboo measure of `o` is a left eigenvector of the mean matrix at `ρ_loc`.** Here every
rule has finitely many productions and the law `Q` is light-block at `o`. -/
theorem transpose_smul_firstPassageVector_eq (hrow : G.HasFiniteProductions)
    (h : G.IsLightBlock Q.rows o) :
    NonnegKernel.transpose (G.meanMatrix Q.rows) •
        (NonnegKernel.transpose (G.meanMatrix Q.rows)).firstPassageVector o
          (G.localRate Q.rows o)⁻¹ =
      G.localRate Q.rows o •
        (NonnegKernel.transpose (G.meanMatrix Q.rows)).firstPassageVector o
          (G.localRate Q.rows o)⁻¹ :=
  NonnegKernel.HasTabooGap.transpose_smul_firstPassageVector_eq h
    (coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions hrow Q o)

/-- **The left eigenvector is summable.** Here every rule has finitely many productions and the law
`Q` is light-block at `o`. -/
theorem tsum_firstPassageVector_transpose_ne_top (hrow : G.HasFiniteProductions)
    (h : G.IsLightBlock Q.rows o) :
    ∑' S, (NonnegKernel.transpose (G.meanMatrix Q.rows)).firstPassageVector o
        (G.localRate Q.rows o)⁻¹ S ≠ ⊤ :=
  NonnegKernel.HasTabooGap.tsum_firstPassageVector_transpose_ne_top h
    (coeff_tabooRowSumSeries_ne_top_of_hasFiniteProductions hrow Q o)

/-- **The pairing with the left eigenvector**: with finitely many productions per rule and a charge
at most `C`, at a law light-block at `o`, at every share scale `𝔰 ∈ (ρ_loc, ∞)`,
`(𝔰 − ρ_loc) ⟨u, Γ̄^{γ,𝔰}_Q⟩ = ⟨u, d^γ⟩` for the taboo measure `u` of `o`. -/
theorem sub_mul_tsum_firstPassageVector_mul_discountedExpectedCharge (hrow : G.HasFiniteProductions)
    (h : G.IsLightBlock Q.rows o) {γ : ∀ R, G.Production R → ℝ≥0} {C : ℝ≥0}
    (hγ : ∀ R p, γ R p ≤ C) {s : ℝ≥0∞} (hs : G.localRate Q.rows o < s) (hst : s ≠ ⊤) :
    (s - G.localRate Q.rows o) *
        ∑' R, (NonnegKernel.transpose (G.meanMatrix Q.rows)).firstPassageVector o
          (G.localRate Q.rows o)⁻¹ R * G.discountedExpectedCharge γ Q.rows s R =
      ∑' R, (NonnegKernel.transpose (G.meanMatrix Q.rows)).firstPassageVector o
          (G.localRate Q.rows o)⁻¹ R * G.chargePerNode γ Q.rows R := by
  set u := (NonnegKernel.transpose (G.meanMatrix Q.rows)).firstPassageVector o
    (G.localRate Q.rows o)⁻¹
  have hu := h.transpose_smul_firstPassageVector_eq hrow
  have hd : ∑' R, u R * G.chargePerNode γ Q.rows R ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C))
      (h.tsum_firstPassageVector_transpose_ne_top hrow)) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun R => ?_
    rw [mul_comm (C : ℝ≥0∞)]
    gcongr
    calc G.chargePerNode γ Q.rows R = ∑' p, Q.rows R p * γ R p := chargePerNode_apply _ _ _
      _ ≤ ∑' p, Q.rows R p * C := by gcongr with p; exact_mod_cast hγ R p
      _ = C := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
  have hfin : ∑' R, u R * G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ := by
    simp_rw [discountedExpectedCharge_apply]
    exact NonnegKernel.tsum_mul_discounted_ne_top_of_transpose_smul_eq hu hs hst hd
  exact sub_mul_tsum_mul_discountedExpectedCharge γ Q.rows hu
    (zero_le.trans_lt hs).ne' hst (h.localRate_ne_top hrow) hfin

end IsLightBlock

/-! ### Class D lies inside -/

/-- **A Doeblin point is light-block**: for a law with boundedly many references per production
whose mean matrix has a bounded Perron vector and a Doeblin condition `M_Q^n(R, S) ≥ c 𝔡(S)`, the
law is light-block at every rule `o` with `𝔡(o) > 0`. -/
theorem isLightBlock_of_isDoeblin (hbd : G.HasBoundedRefs) (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) {o : V} (ho : 𝔡 o ≠ 0) :
    G.IsLightBlock Q.rows o := by
  have : Nonempty V := ⟨o⟩
  exact P.hasTabooGap (radius_ne_top_of_hasBoundedRefs hbd Q P) (by have := hD.1; omega)
    (mul_ne_zero hD.2.1.ne' ho) fun i => hD.2.2 i o

/-- **The block growth rate lies strictly below the Perron value at a Doeblin point**. Here the
productions have boundedly many references, the mean matrix of `Q` has a bounded Perron vector, and
the law `𝔡` of the Doeblin condition gives the start `o` positive mass. -/
theorem blockGrowthRate_lt_radius_of_isDoeblin (hbd : G.HasBoundedRefs) (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) {o : V} (ho : 𝔡 o ≠ 0) :
    G.blockGrowthRate Q.rows o < P.radius := by
  exact P.coeffGrowthRate_tabooRowSumSeries_lt_radius
    (haveI : Nonempty V := ⟨o⟩; radius_ne_top_of_hasBoundedRefs hbd Q P)
    (by have := hD.1; omega) (mul_ne_zero hD.2.1.ne' ho) fun i => hD.2.2 i o

/-- **The block growth rate under the Doeblin condition at `n`, `c` and `𝔡`**: with `a ≤ v^pf ≤ b`,
`0 < a`, `b < ∞`, `ρ_blk(o) ≤ ρ_pf (1 − c″)^{1/n}` with `c″ = c 𝔡(o) a / (ρ_pf^n b)`. Here the
productions have boundedly many references and `v^pf`, with radius `ρ_pf`, is a bounded Perron
vector of the mean matrix of `Q`. -/
theorem blockGrowthRate_le_of_isDoeblin (hbd : G.HasBoundedRefs) (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) (o : V) {a b : ℝ≥0∞} (ha0 : a ≠ 0)
    (ha : ∀ R, a ≤ P.vec R) (hb : ∀ R, P.vec R ≤ b) (hbt : b ≠ ⊤) :
    G.blockGrowthRate Q.rows o ≤
      P.radius * (1 - c * 𝔡 o * a / (P.radius ^ n * b)) ^ (1 / (n : ℝ)) := by
  exact NonnegKernel.coeffGrowthRate_tabooRowSumSeries_le_of_le_pow_apply P.eq.le ha0 ha hb hbt
    (haveI : Nonempty V := ⟨o⟩; radius_ne_top_of_hasBoundedRefs hbd Q P)
    (by have := hD.1; omega)
    fun i => hD.2.2 i o

/-- **Class D lies inside the light-block class**: a law of class D is light-block at every rule
its Doeblin law charges. -/
theorem IsClassD.isLightBlock {Q : G.ProperLaw} (hD : G.IsClassD Q.rows) {n : ℕ} {c : ℝ≥0∞}
    {𝔡 : PMF V} (hDn : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) {o : V} (ho : 𝔡 o ≠ 0) :
    G.IsLightBlock Q.rows o :=
  isLightBlock_of_isDoeblin hD.2.2.1 Q hD.2.1.some hDn ho

end CountableSkeleton

end PricedGrammars
