/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LeastShareScale
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.PotentialGraded
import PricedGrammars.Countable.ExpectedSizeCertificates
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.ParkCertificates
import PricedGrammars.Countable.PhaseCells

/-!
# Certificates of the cells

For a strictly positive law with irreducible mean matrix on a skeleton with finitely many
productions at every rule, each cell (`CountableSkeleton.IsCell1`, …, `CountableSkeleton.IsCell7`)
is equivalent to the existence of certificates of three kinds:

* a *Park certificate*: one vector with a rule-local inequality at every rule — a dial vector
  `d^γ_Q + M_Q y ≤ 𝔰 y` (`CountableSkeleton.IsDialVector`) at a floored charge; a Park certificate
  of finite expected size (`CountableSkeleton.IsParkCertificate` at the unit charge); a
  supersolution `T_Q(x) ≤ x` of the tree system below one at a rule; a finite positive
  subinvariant vector, as a dial vector at share scale one;
* a *graded certificate*: a sequence `g 0 = 0`, `g (k + 1) ≤ Φ(g k)` under a monotone map `Φ`
  whose least fixed point is the quantity bounded below — the tree system `T_Q`, the expected-size
  map `y ↦ 𝟙 + M_Q y`, or the dial map at share scale `𝔰`, `y ↦ 𝔰⁻¹𝟙 + 𝔰⁻¹M_Q y` (whose least
  fixed point is the discounted expected size, `CountableSkeleton.discountedExpectedCharge` at
  the unit charge);
* a *finite certificate*: a finite rule set whose truncated mean matrix has convergence norm above
  one.

Cell 1: a dial vector at a share scale below one. Cell 2: a Park certificate of finite expected
size, and at every share scale below one an unbounded graded sequence of the dial map. Cell 3:
graded sequences reaching one for the tree system at every rule, an unbounded graded sequence of
the expected-size map, and a dial vector at every share scale above one. Cell 4: a supersolution
of the tree system below one, and a dial vector at every share scale above one. Cell 5: graded
sequences reaching one for the tree system, and an unbounded graded sequence of the dial map at
some share scale above one. Cell 6: a supersolution below one, an unbounded graded sequence of the
dial map above one, and a dial vector at share scale one. Cell 7: a finite certificate. Each
equivalence is soundness and completeness of the certificates for the cell.

## Main results

* `CountableSkeleton.isCell1_iff_certificate`, `CountableSkeleton.isCell2_iff_certificates`,
  `CountableSkeleton.isCell3_iff_certificates`, `CountableSkeleton.isCell4_iff_certificates`,
  `CountableSkeleton.isCell5_iff_certificates`, `CountableSkeleton.isCell6_iff_certificates`,
  `CountableSkeleton.isCell7_iff_certificate` — finitely many productions at every rule (not asked
  for cell 7), strictly positive, irreducible mean matrix; the rate certificates read at any one
  rule `R`.
* The readings used: `CountableSkeleton.globalRate_lt_one_iff_exists_isDialVector`,
  `CountableSkeleton.globalRate_le_one_iff_forall_isDialVector` (finitely many productions at every
  rule, irreducible); `CountableSkeleton.one_le_globalRate_iff_forall_exists_graded`,
  `CountableSkeleton.one_lt_globalRate_iff_exists_graded` (finitely many productions at every rule,
  per rule); `CountableSkeleton.hasFiniteExpectedSize_iff_globalRate` (finitely many productions at
  every rule, irreducible); `CountableSkeleton.isFinishing_iff_forall_exists_graded`,
  `CountableSkeleton.not_isFinishing_iff_exists_generatingMap_le` (any law);
  `CountableSkeleton.discountedExpectedCharge_unitCharge_eq_top_iff_exists_graded` (any law).

## Modeling decisions

* The dial vectors certifying the global rate are read at floored charges
  (`CountableSkeleton.HasChargeFloor`), the charge being part of the certificate; completeness uses
  the unit charge. The dial vector at share scale one in cell 6 asks no floor.
* The rate conditions are asked at one rule `R`; at an irreducible mean matrix the rates and the
  attainment are the same at every rule (`CountableSkeleton.isCell_iff_of_isIrreducible`).
* Cell 7 is certified as a whole; the split into cell 7s and cell 7n is not certified here.

## Scope

* A certificate system for the split cell 7s | cell 7n is not given here.
* "Rule-local" is a property of the shapes of the certificates (each inequality reads one row and
  the certificate at the rule and at the rules its productions reference); it is not a
  declaration here.

## Tags

countable skeleton, cells, certificates, Park certificate, graded certificate, dial vector,
finishing, global rate, local rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The readings -/

/-- **The global rate below one has a dial vector at a share scale below one**: where every rule has
finitely many productions, at an irreducible mean matrix, `ρ_glob(R) < 1` iff some `𝔰 ∈ (0, 1)` has
a dial vector at a floored charge. -/
theorem globalRate_lt_one_iff_exists_isDialVector (hfr : G.HasFiniteProductions) (Q : G.ProperLaw)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    G.globalRate Q.rows R < 1 ↔ ∃ s : ℝ≥0∞, 0 < s ∧ s < 1 ∧
      ∃ γ y, G.HasChargeFloor γ ∧ G.IsDialVector γ Q.rows s y := by
  constructor
  · intro h
    obtain ⟨s, hgs, hs1⟩ := exists_between h
    exact ⟨s, pos_of_gt hgs, hs1, G.unitCharge, _, hasChargeFloor_unitCharge,
      exists_unitCharge_isDialVector hfr Q hirr R hgs (hs1.trans ENNReal.one_lt_top).ne⟩
  · rintro ⟨s, hs0, hs1, γ, y, hγ, hy⟩
    exact (globalRate_le_of_isDialVector Q hγ hs0.ne' (hs1.trans ENNReal.one_lt_top).ne hy
      R).trans_lt hs1

/-- **The global rate at most one has a Park family**: where every rule has finitely many
productions, at an irreducible mean matrix, `ρ_glob(R) ≤ 1` iff every finite share scale above one
has a dial vector at a floored charge. -/
theorem globalRate_le_one_iff_forall_isDialVector (hfr : G.HasFiniteProductions) (Q : G.ProperLaw)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    G.globalRate Q.rows R ≤ 1 ↔ ∀ s : ℝ≥0∞, 1 < s → s ≠ ⊤ →
      ∃ γ y, G.HasChargeFloor γ ∧ G.IsDialVector γ Q.rows s y := by
  constructor
  · intro h s hs hst
    exact ⟨G.unitCharge, _, hasChargeFloor_unitCharge,
      exists_unitCharge_isDialVector hfr Q hirr R (h.trans_lt hs) hst⟩
  · intro h
    refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
    rcases eq_or_ne s ⊤ with rfl | hst
    · exact le_top
    obtain ⟨γ, y, hγ, hy⟩ := h s hs hst
    exact globalRate_le_of_isDialVector Q hγ (pos_of_gt hs).ne' hst hy R

/-- The discounted expected size of a law `Q` at share scale `𝔰` is the potential of `𝔰⁻¹ M_Q` at
`𝔰⁻¹ 𝟙`. -/
theorem discountedExpectedCharge_unitCharge_eq_potential (Q : G.ProperLaw) (s : ℝ≥0∞) :
    G.discountedExpectedCharge G.unitCharge Q.rows s =
      (s⁻¹ • G.meanMatrix Q.rows).potential (s⁻¹ • (1 : V → ℝ≥0∞)) := by
  funext R
  rw [discountedExpectedCharge_apply, NonnegKernel.potential_smul_smul, chargePerNode_unitCharge]

/-- **An infinite discounted expected size has a graded certificate**: at share scale `𝔰`, the
discounted expected size of a law `Q` at `R` is infinite iff some sequence with `g 0 = 0` and
`g (k + 1) ≤ 𝔰⁻¹𝟙 + 𝔰⁻¹ M_Q g k` is unbounded at `R`. -/
theorem discountedExpectedCharge_unitCharge_eq_top_iff_exists_graded (Q : G.ProperLaw)
    (s : ℝ≥0∞) (R : V) :
    G.discountedExpectedCharge G.unitCharge Q.rows s R = ⊤ ↔
      ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ s⁻¹ • (1 : V → ℝ≥0∞) + (s⁻¹ • G.meanMatrix Q.rows) • g k) ∧
        ⨆ k, g k R = ⊤ := by
  rw [discountedExpectedCharge_unitCharge_eq_potential]
  exact NonnegKernel.potential_apply_eq_top_iff_exists_graded _ _ R

/-- The unit charge is bounded. -/
theorem isBoundedCharge_unitCharge : G.IsBoundedCharge G.unitCharge :=
  ⟨1, fun _ _ => le_rfl⟩

/-- **`ρ_glob ≥ 1` has a graded certificate**: where every rule has finitely many productions,
`ρ_glob(R) ≥ 1` iff at every share scale `𝔰 ∈ (0, 1)` some graded sequence of the dial map `y ↦ 𝔰⁻¹𝟙
+ 𝔰⁻¹M_Q y` is unbounded at `R`. -/
theorem one_le_globalRate_iff_forall_exists_graded (hfr : G.HasFiniteProductions) (Q : G.ProperLaw)
    (R : V) :
    1 ≤ G.globalRate Q.rows R ↔ ∀ s : ℝ≥0∞, 0 < s → s < 1 →
      ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ s⁻¹ • (1 : V → ℝ≥0∞) + (s⁻¹ • G.meanMatrix Q.rows) • g k) ∧
        ⨆ k, g k R = ⊤ := by
  have key : ∀ s : ℝ≥0∞, 0 < s → s ≠ ⊤ →
      (G.discountedExpectedCharge G.unitCharge Q.rows s R = ⊤ ↔
        ¬ (G.globalRate Q.rows R < s ∨
          (G.globalRate Q.rows R = s ∧ G.IsGlobalRateAttained Q.rows R))) := fun s hs0 hst => by
    rw [← discountedExpectedCharge_ne_top_iff hfr Q hasChargeFloor_unitCharge
      isBoundedCharge_unitCharge hs0.ne' hst, not_not]
  constructor
  · intro h s hs0 hs1
    refine (discountedExpectedCharge_unitCharge_eq_top_iff_exists_graded Q s R).1
      ((key s hs0 (hs1.trans ENNReal.one_lt_top).ne).2 ?_)
    rintro (h' | ⟨h', -⟩)
    · exact (h'.trans_le' (hs1.le.trans h) |>.false)
    · exact (ne_of_lt (hs1.trans_le h)) h'.symm
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨s, hgs, hs1⟩ := exists_between hlt
    have hs0 : 0 < s := pos_of_gt hgs
    exact (key s hs0 (hs1.trans ENNReal.one_lt_top).ne).1
      ((discountedExpectedCharge_unitCharge_eq_top_iff_exists_graded Q s R).2 (h s hs0 hs1))
      (Or.inl hgs)

/-- **`ρ_glob > 1` has a graded certificate**: where every rule has finitely many productions,
`ρ_glob(R) > 1` iff at some finite share scale `𝔰 > 1` some graded sequence of the dial map `y ↦
𝔰⁻¹𝟙 + 𝔰⁻¹M_Q y` is unbounded at `R`. -/
theorem one_lt_globalRate_iff_exists_graded (hfr : G.HasFiniteProductions) (Q : G.ProperLaw) (R : V)
    :
    1 < G.globalRate Q.rows R ↔ ∃ s : ℝ≥0∞, 1 < s ∧ s ≠ ⊤ ∧
      ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ s⁻¹ • (1 : V → ℝ≥0∞) + (s⁻¹ • G.meanMatrix Q.rows) • g k) ∧
        ⨆ k, g k R = ⊤ := by
  have key : ∀ s : ℝ≥0∞, 0 < s → s ≠ ⊤ →
      (G.discountedExpectedCharge G.unitCharge Q.rows s R = ⊤ ↔
        ¬ (G.globalRate Q.rows R < s ∨
          (G.globalRate Q.rows R = s ∧ G.IsGlobalRateAttained Q.rows R))) := fun s hs0 hst => by
    rw [← discountedExpectedCharge_ne_top_iff hfr Q hasChargeFloor_unitCharge
      isBoundedCharge_unitCharge hs0.ne' hst, not_not]
  constructor
  · intro h
    obtain ⟨s, h1s, hsg⟩ := exists_between h
    have hst : s ≠ ⊤ := ne_top_of_lt hsg
    refine ⟨s, h1s, hst, (discountedExpectedCharge_unitCharge_eq_top_iff_exists_graded Q s R).1
      ((key s (zero_lt_one.trans h1s) hst).2 ?_)⟩
    rintro (h' | ⟨h', -⟩)
    · exact (h'.trans hsg).false
    · exact (ne_of_lt hsg) h'.symm
  · rintro ⟨s, h1s, hst, hg⟩
    have h := (key s (zero_lt_one.trans h1s) hst).1
      ((discountedExpectedCharge_unitCharge_eq_top_iff_exists_graded Q s R).2 hg)
    exact h1s.trans_le (not_lt.1 fun h' => h (Or.inl h'))

/-- **Finite expected size read on the global rate**: where every rule has finitely many
productions, at an irreducible mean matrix, the law has finite expected size iff `ρ_glob(R) < 1` or
`ρ_glob(R) = 1` attained. -/
theorem hasFiniteExpectedSize_iff_globalRate (hfr : G.HasFiniteProductions) (Q : G.ProperLaw)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    G.HasFiniteExpectedSize Q.rows ↔ G.globalRate Q.rows R < 1 ∨
      (G.globalRate Q.rows R = 1 ∧ G.IsGlobalRateAttained Q.rows R) := by
  have hS : ∀ S, G.expectedSize Q.rows S ≠ ⊤ ↔ G.globalRate Q.rows R < 1 ∨
      (G.globalRate Q.rows R = 1 ∧ G.IsGlobalRateAttained Q.rows R) := fun S => by
    rw [expectedSize_ne_top_iff_globalRate hfr Q S, globalRate_eq, globalRate_eq,
      hirr.rowGrowthRate_eq S R, isGlobalRateAttained_iff, isGlobalRateAttained_iff,
      hirr.isRowGrowthRateAttained_iff S R]
  exact ⟨fun h => (hS R).1 (h R), fun h S => (hS S).2 h⟩

/-- **Finishing has graded certificates at every rule**: for a law, `Q` finishes iff at every rule
`S` some sequence with `g 0 = 0` and `g (k + 1) ≤ T_Q(g k)` has `1 ≤ ⨆ k, g k S`. -/
theorem isFinishing_iff_forall_exists_graded (Q : G.ProperLaw) :
    G.IsFinishing Q.rows ↔ ∀ S, ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
      (∀ k, g (k + 1) ≤ G.generatingMap Q.rows (g k)) ∧ 1 ≤ ⨆ k, g k S := by
  constructor
  · intro h S
    exact (le_extinctionVector_iff_exists_graded Q.rows S 1).1 (by rw [h]; exact le_rfl)
  · intro h
    funext S
    exact le_antisymm (extinctionVector_le_one Q S)
      ((le_extinctionVector_iff_exists_graded Q.rows S 1).2 (h S))

/-- **Not finishing has a Park certificate**: for a law, `Q` does not finish iff some
supersolution `T_Q(x) ≤ x` of the tree system is below one at some rule. -/
theorem not_isFinishing_iff_exists_generatingMap_le (Q : G.ProperLaw) :
    ¬ G.IsFinishing Q.rows ↔
      ∃ (S : V) (x : V → ℝ≥0∞), G.generatingMap Q.rows x ≤ x ∧ x S < 1 := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ : ∃ S, G.extinctionVector Q.rows S ≠ 1 := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    exact ⟨S, G.extinctionVector Q.rows, (generatingMap_extinctionVector Q.rows).le,
      lt_of_le_of_ne (extinctionVector_le_one Q S) hS⟩
  · rintro ⟨S, x, hx, hS⟩ hF
    have h := extinctionVector_le_of_generatingMap_le hx S
    rw [hF] at h
    exact (h.trans_lt hS).false

/-! ### The cells by their certificates -/

/-- **Cell 1 is certified by a dial vector at a share scale below one**: on a skeleton with finitely
many productions at every rule, for a strictly positive law with irreducible mean
matrix, the law is in cell 1 iff some share scale `𝔰 ∈ (0, 1)` has a dial vector at a floored
charge. -/
theorem isCell1_iff_certificate (hfr : G.HasFiniteProductions) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    G.IsCell1 Q.rows ↔ ∃ s : ℝ≥0∞, 0 < s ∧ s < 1 ∧
      ∃ γ y, G.HasChargeFloor γ ∧ G.IsDialVector γ Q.rows s y := by
  rw [(hpos.isCell_iff_rates hirr R).1, globalRate_lt_one_iff_exists_isDialVector hfr Q hirr R]

/-- **Cell 2 is certified by a Park certificate of finite expected size and graded certificates of
`ρ_glob ≥ 1`**: for a law on a skeleton with finitely many productions at every rule: the law is in
cell 2 iff it has a Park certificate at the unit charge and, at every share scale `𝔰 ∈ (0, 1)`, an
unbounded graded sequence of the dial map at `R`. Here `Q` is strictly positive and `G.meanMatrix
Q.rows` irreducible. -/
theorem isCell2_iff_certificates (hfr : G.HasFiniteProductions) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    G.IsCell2 Q.rows ↔ (∃ y, G.IsParkCertificate G.unitCharge Q.rows y) ∧
      ∀ s : ℝ≥0∞, 0 < s → s < 1 → ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ s⁻¹ • (1 : V → ℝ≥0∞) + (s⁻¹ • G.meanMatrix Q.rows) • g k) ∧
        ⨆ k, g k R = ⊤ := by
  rw [(hpos.isCell_iff_rates hirr R).2.1, exists_isParkCertificate_unitCharge_iff,
    hasFiniteExpectedSize_iff_globalRate hfr Q hirr R,
    ← one_le_globalRate_iff_forall_exists_graded hfr Q R]
  constructor
  · rintro ⟨h1, hD⟩
    exact ⟨Or.inr ⟨h1, hD⟩, h1.ge⟩
  · rintro ⟨h | h, hge⟩
    · exact absurd hge (not_le.2 h)
    · exact h

/-- **Cell 3 is certified by graded certificates of finishing and of infinite expected size, and a
Park family**: for a law on a skeleton with finitely many productions at every rule: the law is in
cell 3 iff at every rule a graded sequence of the tree system reaches one, some graded sequence of
the expected-size map is unbounded, and every finite share scale above one has a dial vector at a
floored charge. Here `Q` is strictly positive with an irreducible mean matrix. -/
theorem isCell3_iff_certificates (hfr : G.HasFiniteProductions) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    G.IsCell3 Q.rows ↔ (∀ S, ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ G.generatingMap Q.rows (g k)) ∧ 1 ≤ ⨆ k, g k S) ∧
      (∃ S, ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ 1 + G.meanMatrix Q.rows • g k) ∧ ⨆ k, g k S = ⊤) ∧
      ∀ s : ℝ≥0∞, 1 < s → s ≠ ⊤ → ∃ γ y, G.HasChargeFloor γ ∧ G.IsDialVector γ Q.rows s y := by
  rw [(hpos.isCell_iff_finishing_and_rates hirr R).2.2.1,
    ← isFinishing_iff_forall_exists_graded, ← not_hasFiniteExpectedSize_iff_exists_graded,
    hasFiniteExpectedSize_iff_globalRate hfr Q hirr R,
    ← globalRate_le_one_iff_forall_isDialVector hfr Q hirr R]
  constructor
  · rintro ⟨hF, h1, hD⟩
    exact ⟨hF, fun h => h.elim (fun h' => (ne_of_lt h') h1) fun h' => hD h'.2, h1.le⟩
  · rintro ⟨hF, hFS, hle⟩
    have h1 : G.globalRate Q.rows R = 1 :=
      le_antisymm hle (not_lt.1 fun h => hFS (Or.inl h))
    exact ⟨hF, h1, fun hD => hFS (Or.inr ⟨h1, hD⟩)⟩

/-- **Cell 4 is certified by a Park certificate of not finishing and a Park family**: for a law on a
skeleton with finitely many productions at every rule: the law is in cell 4 iff some supersolution
of the tree system is below one at a rule and every finite share scale above one has a dial vector
at a floored charge. Here `Q` is strictly positive and `G.meanMatrix Q.rows` irreducible. -/
theorem isCell4_iff_certificates (hfr : G.HasFiniteProductions) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    G.IsCell4 Q.rows ↔ (∃ (S : V) (x : V → ℝ≥0∞), G.generatingMap Q.rows x ≤ x ∧ x S < 1) ∧
      ∀ s : ℝ≥0∞, 1 < s → s ≠ ⊤ → ∃ γ y, G.HasChargeFloor γ ∧ G.IsDialVector γ Q.rows s y := by
  obtain ⟨-, -, -, j4, -, -, -, e1, e2, -, -⟩ := hpos.isCell_iff_finishing_and_rates hirr R
  rw [j4, ← not_isFinishing_iff_exists_generatingMap_le,
    ← globalRate_le_one_iff_forall_isDialVector hfr Q hirr R]
  constructor
  · rintro ⟨hF, h1, -⟩
    exact ⟨hF, h1.le⟩
  · rintro ⟨hF, hle⟩
    have h1 : G.globalRate Q.rows R = 1 := le_antisymm hle (not_lt.1 fun h => e1 ⟨hF, h⟩)
    exact ⟨hF, h1, fun hD => e2 ⟨hF, h1, hD⟩⟩

/-- **Cell 5 is certified by graded certificates of finishing and of `ρ_glob > 1`**: for a law on a
skeleton with finitely many productions at every rule: the law is in cell 5 iff at every rule a
graded sequence of the tree system reaches one, and at some finite share scale above one a graded
sequence of the dial map is unbounded at `R`. Here `Q` is strictly positive with an irreducible mean
matrix. -/
theorem isCell5_iff_certificates (hfr : G.HasFiniteProductions) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    G.IsCell5 Q.rows ↔ (∀ S, ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ G.generatingMap Q.rows (g k)) ∧ 1 ≤ ⨆ k, g k S) ∧
      ∃ s : ℝ≥0∞, 1 < s ∧ s ≠ ⊤ ∧ ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ s⁻¹ • (1 : V → ℝ≥0∞) + (s⁻¹ • G.meanMatrix Q.rows) • g k) ∧
        ⨆ k, g k R = ⊤ := by
  rw [(hpos.isCell_iff_finishing_and_rates hirr R).2.2.2.2.1,
    ← isFinishing_iff_forall_exists_graded, ← one_lt_globalRate_iff_exists_graded hfr Q R]

/-- **Cell 6 is certified by a Park certificate of not finishing, a graded certificate of `ρ_glob >
1` and a Park certificate of `ρ_loc ≤ 1`**: for a law on a skeleton with finitely many productions
at every rule: the law is in cell 6 iff some supersolution of the tree system is below one at a
rule, at some finite share scale above one a graded sequence of the dial map is unbounded at `R`,
and some charge has a dial vector at share scale one. Here `Q` is strictly positive and
`G.meanMatrix Q.rows` irreducible. -/
theorem isCell6_iff_certificates (hfr : G.HasFiniteProductions) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    G.IsCell6 Q.rows ↔ (∃ (S : V) (x : V → ℝ≥0∞), G.generatingMap Q.rows x ≤ x ∧ x S < 1) ∧
      (∃ s : ℝ≥0∞, 1 < s ∧ s ≠ ⊤ ∧ ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ s⁻¹ • (1 : V → ℝ≥0∞) + (s⁻¹ • G.meanMatrix Q.rows) • g k) ∧
        ⨆ k, g k R = ⊤) ∧
      ∃ γ y, G.IsDialVector γ Q.rows 1 y := by
  rw [(hpos.isCell_iff_finishing_and_rates hirr R).2.2.2.2.2.1,
    ← not_isFinishing_iff_exists_generatingMap_le, ← one_lt_globalRate_iff_exists_graded hfr Q R,
    ← localRate_le_one_iff_exists_isDialVector hirr R]

/-- **Cell 7 is certified by a finite rule set**: on any skeleton, for a strictly positive law with
irreducible mean matrix, the law is in cell 7 iff some finite rule set has a truncated mean matrix
of convergence norm above one at some rule. -/
theorem isCell7_iff_certificate {Q : G.ProperLaw} (hpos : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (R : V) :
    G.IsCell7 Q.rows ↔
      ∃ (F : Finset V) (S : V), 1 < ((G.meanMatrix Q.rows).truncation F).convergenceNorm S := by
  rw [(hpos.isCell_iff_rates hirr R).2.2.2.2, one_lt_localRate_iff_exists_finset hirr R]

end CountableSkeleton

end PricedGrammars
