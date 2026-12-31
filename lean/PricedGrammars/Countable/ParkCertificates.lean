/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.Law
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Park certificates: the points of a law's family at share scale at most one

Let `Q` be a law on a countable skeleton and `γ` a charge. A *Park certificate of finite expected
charge* is a vector `y`, finite and positive at every rule, with `d^γ_Q + M_Q y ≤ y`. Along the
family `sp^y_p = Q(p|R)·γ_y(p)/y(R)` these are exactly the points of share scale at most one at
every rule; they lie above the expected charge `Γ̄^γ_Q`, and at a positive charge they exist exactly
when `Γ̄^γ_Q` is finite, `Γ̄^γ_Q` being then the least of them. Under a charge floor each of them is
the only solved charge of its family, which prices the law. Dropping the charge per node, a vector
`y` on the communicating class of a rule `o` with `M_Q|_C y ≤ y` and `0 < y(o) < ∞` bounds the
return means `M_Q^n(o, o)` by one.

## Main results

* `CountableSkeleton.isParkCertificate_iff_shareScale_lawFamily_le_one` — any charge, any law:
  the Park certificates are the `y ∈ (0, ∞)^V` whose family has share scale at most one at every
  rule.
* `CountableSkeleton.exists_isParkCertificate_iff`,
  `CountableSkeleton.isLeast_expectedCharge_isParkCertificate` — at a positive charge, a Park
  certificate exists iff the law has finite expected charge, and `Γ̄^γ_Q` is then the least one;
  every Park certificate lies above `Γ̄^γ_Q`
  (`CountableSkeleton.IsParkCertificate.expectedCharge_le`).
* `CountableSkeleton.exists_isParkCertificate_unitCharge_iff` — at the unit charge: a Park
  certificate exists iff the law has finite expected size.
* `CountableSkeleton.IsParkCertificate.isSolvedCharge_lawFamily_iff`,
  `CountableSkeleton.IsParkCertificate.chargedLfp_lawFamily` — under a charge floor, at a
  Park certificate `y`, `y` is the only solved charge of the pricing at `sp^y` and its least fixed
  point; the pricing output there is the law (`CountableSkeleton.pricingOutput_lawFamily`).
* `CountableSkeleton.IsSolvedCharge.isParkCertificate_pricingOutput` — at a positive charge, a
  solved charge of shares of share scale at most one at every rule is a Park certificate of its
  pricing output.
* `CountableSkeleton.meanMatrix_smul_add_eq_of_shareScale_lawFamily_le_one` — at
  `y(R) ∈ (0, ∞)` with share scale at most one at `R`: `(M_Q y)(R) + ((1 − ms_R)·y(R) + d(R)) =
  y(R)`, the expected fall of `y` when an `R`-node is expanded.
* `CountableSkeleton.pow_meanMatrix_apply_self_le_one`,
  `CountableSkeleton.convergenceNorm_meanMatrix_le_one` — any row function: a `y` on the
  communicating class `C` of `o` with `M_Q|_C y ≤ y` and `0 < y(o) < ∞` gives `M_Q^n(o, o) ≤ 1`
  for every `n`, so the convergence norm of `M_Q` at `o` is at most one.

## Modeling decisions

* **Park certificates are `IsParkCertificate`**: finite and positive at every rule, with the
  supersolution inequality in `[0, ∞]`.
* **The communicating class** of `o` is the skeleton's `component o` (rules reaching `o` and reached
  from it along references); for a strictly positive law it is the communicating class of `M_Q`.
  The restriction of the mean matrix to it is `NonnegKernel.restrict`.
* **Local extinction is read through the local rate**: the conclusion is the bound
  `M_Q^n(o, o) ≤ 1` on the return means and the convergence norm `NonnegKernel.convergenceNorm`;
  no law on infinite derivations is built.
* **The ranking reading is read one expansion at a time**: the expected fall of `y` when an
  `R`-node is expanded, `y(R) − (M_Q y)(R)`, is the first-moment identity proved here.

## Scope

* The sum of `y` over the open nodes of a partial derivation, as a supermartingale, is not
  formalised: no object for partial derivations is built; only its one-step expected fall is.
* The bound on the return means needs `y` positive and finite only at `o`; a single finite positive
  `y` on all indices with `K y ≤ y` may fail to exist while every return mean is at most one
  (`NonnegKernel.jordanBlockTwo_witness`, the kernel `[[1, 1], [0, 1]]`).
* That finishing has no such certificate is not proved here; two laws on infinitely many rules with
  one mean matrix and one charge per node, one finishing and one not, are given in another module
  (`CountableSkeleton.TwoFatesClimbWitness.oneMeanMatrix_twoFates`).

## References

* D. Park, *Fixpoint induction and proofs of program properties* (1969).
* D. Vere-Jones, *Ergodic properties of nonnegative matrices I* (1967).

## Tags

countable skeleton, Park certificate, expected charge, share scale, supersolution, local
extinction, convergence norm
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-! ### Park certificates of finite expected charge -/

/-- **The Park certificates are the points of share scale at most one**: a vector is a Park
certificate of finite expected charge of a law exactly when it is finite and positive at every
rule and the law's family at it has share scale at most one at every rule. -/
theorem isParkCertificate_iff_shareScale_lawFamily_le_one (Q : G.ProperLaw) {y : V → ℝ≥0∞} :
    G.IsParkCertificate γ Q.rows y ↔
      (∀ R, 0 < y R ∧ y R ≠ ⊤) ∧ ∀ R, G.shareScale (G.lawFamily γ Q y) R ≤ 1 := by
  constructor
  · intro hy
    refine ⟨fun R => ⟨hy.pos R, hy.ne_top R⟩, ?_⟩
    rw [shareScale_lawFamily_le_iff Q hy.pos hy.ne_top, one_smul]
    exact hy.le
  · rintro ⟨hy, h⟩
    refine ⟨fun R => (hy R).1, fun R => (hy R).2, ?_⟩
    rw [shareScale_lawFamily_le_iff Q (fun R => (hy R).1) (fun R => (hy R).2), one_smul] at h
    exact h

/-- **A Park certificate exists exactly when the law has finite expected charge**, at a positive
charge. -/
theorem exists_isParkCertificate_iff (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) :
    (∃ y, G.IsParkCertificate γ Q.rows y) ↔ G.HasFiniteExpectedCharge γ Q.rows :=
  ⟨fun ⟨_, hy⟩ R => ne_top_of_le_ne_top (hy.ne_top R) (hy.expectedCharge_le R),
    fun hΓ => ⟨_, isParkCertificate_expectedCharge_rows hγ hΓ⟩⟩

/-- **The expected charge is the least Park certificate**: at a positive charge, for a law of
finite expected charge. -/
theorem isLeast_expectedCharge_isParkCertificate (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hΓ : G.HasFiniteExpectedCharge γ Q.rows) :
    IsLeast {y | G.IsParkCertificate γ Q.rows y} (G.expectedCharge γ Q.rows) :=
  ⟨isParkCertificate_expectedCharge_rows hγ hΓ, fun _ hy => hy.expectedCharge_le⟩

/-- **At the unit charge the Park certificates certify finite expected size**: one exists exactly
when the law has finite expected size. -/
theorem exists_isParkCertificate_unitCharge_iff (Q : G.ProperLaw) :
    (∃ y, G.IsParkCertificate G.unitCharge Q.rows y) ↔ G.HasFiniteExpectedSize Q.rows := by
  rw [exists_isParkCertificate_iff isPositiveCharge_unitCharge, HasFiniteExpectedCharge,
    expectedCharge_unitCharge]
  rfl

/-! ### Under a charge floor each Park certificate is a pricing -/

/-- At a positive charge, a Park certificate is a solved charge of the pricing at the family. -/
theorem IsParkCertificate.isSolvedCharge_lawFamily (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    {y : V → ℝ≥0∞} (hy : G.IsParkCertificate γ Q.rows y) :
    G.IsSolvedCharge γ (G.lawFamily γ Q y) y :=
  ⟨hy.pos, hy.ne_top, chargedPhiAtShares_lawFamily hγ Q hy.ne_top⟩

/-- **Under a charge floor a Park certificate is the least fixed point at its family**: the
pricing at `sp^y` has least fixed point `y`. -/
theorem IsParkCertificate.chargedLfp_lawFamily (hfl : G.HasChargeFloor γ)
    {Q : G.ProperLaw} {y : V → ℝ≥0∞} (hy : G.IsParkCertificate γ Q.rows y) :
    G.chargedLfp γ (G.lawFamily γ Q y) = y :=
  (eq_chargedLfp_of_hasChargeFloor hfl
    ((isParkCertificate_iff_shareScale_lawFamily_le_one Q).mp hy).2
    (hy.isSolvedCharge_lawFamily hfl.hasPerRuleChargeFloor.isPositiveCharge)).symm

/-- **Under a charge floor a Park certificate is the only solved charge at its family**: a vector
is a solved charge of the pricing at `sp^y` exactly when it is `y`. -/
theorem IsParkCertificate.isSolvedCharge_lawFamily_iff (hfl : G.HasChargeFloor γ)
    {Q : G.ProperLaw} {y : V → ℝ≥0∞} (hy : G.IsParkCertificate γ Q.rows y) {z : V → ℝ≥0∞} :
    G.IsSolvedCharge γ (G.lawFamily γ Q y) z ↔ z = y := by
  refine ⟨fun hz => ?_, fun hz => hz ▸ hy.isSolvedCharge_lawFamily
    hfl.hasPerRuleChargeFloor.isPositiveCharge⟩
  rw [← hy.chargedLfp_lawFamily hfl]
  exact eq_chargedLfp_of_hasChargeFloor hfl
    ((isParkCertificate_iff_shareScale_lawFamily_le_one Q).mp hy).2 hz

/-- **A solved charge at share scale at most one is a Park certificate of its output**: at a
positive charge, a solved charge `y` of shares `m` with `ms_R(m) ≤ 1` at every rule satisfies
`d + M y ≤ y` for the pricing output at `y`. -/
theorem IsSolvedCharge.isParkCertificate_pricingOutput (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} {y : V → ℝ≥0∞} (h : G.IsSolvedCharge γ m y)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    G.IsParkCertificate γ (G.pricingOutput γ m y) y :=
  ⟨h.pos, h.ne_top, fun R => by
    rw [chargePerNode_add_meanMatrix_smul_pricingOutput hγ h.ne_top R]
    exact (mul_le_of_le_one_left zero_le (hms R))⟩

/-! ### The ranking reading, one expansion at a time -/

/-- **The expected fall of `y` at an expansion**: at `y(R) ∈ (0, ∞)` with the family's share scale
at most one at `R`, `(M_Q y)(R) + ((1 − ms_R(sp^y))·y(R) + d^γ_Q(R)) = y(R)`. -/
theorem meanMatrix_smul_add_eq_of_shareScale_lawFamily_le_one (Q : G.ProperLaw) {y : V → ℝ≥0∞}
    {R : V} (hpos : 0 < y R) (hfin : y R ≠ ⊤) (hms : G.shareScale (G.lawFamily γ Q y) R ≤ 1) :
    (G.meanMatrix Q.rows • y) R +
        ((1 - G.shareScale (G.lawFamily γ Q y) R) * y R + G.chargePerNode γ Q.rows R) = y R := by
  have hid : G.shareScale (G.lawFamily γ Q y) R * y R =
      G.chargePerNode γ Q.rows R + (G.meanMatrix Q.rows • y) R := by
    rw [shareScale_lawFamily, ENNReal.div_mul_cancel hpos.ne' hfin, Pi.add_apply]
  calc (G.meanMatrix Q.rows • y) R +
        ((1 - G.shareScale (G.lawFamily γ Q y) R) * y R + G.chargePerNode γ Q.rows R)
      = G.shareScale (G.lawFamily γ Q y) R * y R +
          (1 - G.shareScale (G.lawFamily γ Q y) R) * y R := by
        rw [hid]
        ring
    _ = y R := by
        rw [← add_mul, add_tsub_cancel_of_le hms, one_mul]

/-! ### Local extinction on a communicating class -/

open Classical in
/-- Extending an excessive vector of the mean matrix restricted to the communicating class of `o`
by `⊤` on the rules that reach `o` from outside the class and by `0` elsewhere gives an excessive
vector of the whole mean matrix. -/
theorem isExcessive_meanMatrix_extend (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V}
    {y : G.component o → ℝ≥0∞} (hy : ((G.meanMatrix Q).restrict (G.component o)).IsExcessive y) :
    (G.meanMatrix Q).IsExcessive
      fun R => if h : R ∈ G.component o then y ⟨R, h⟩ else if G.Reach R o then ⊤ else 0 := by
  set x : V → ℝ≥0∞ := fun R =>
    if h : R ∈ G.component o then y ⟨R, h⟩ else if G.Reach R o then ⊤ else 0 with hx
  have hrefs : ∀ {R S : V}, G.meanMatrix Q R S ≠ 0 → G.Refs R S := fun h => by
    obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q _ _).mp h
    exact ⟨p, hp⟩
  have hzero : ∀ {S : V}, S ∉ G.component o → ¬ G.Reach S o → x S = 0 := fun h1 h2 => by
    simp [hx, h1, h2]
  intro R
  change (G.meanMatrix Q • x) R ≤ x R
  by_cases hR : R ∈ G.component o
  · have hterm : ∀ S, G.meanMatrix Q R S * x S =
        (G.component o).indicator (fun S => G.meanMatrix Q R S * x S) S := by
      intro S
      by_cases hS : S ∈ G.component o
      · rw [Set.indicator_of_mem hS]
      · rw [Set.indicator_of_notMem hS]
        by_cases hM : G.meanMatrix Q R S = 0
        · rw [hM, zero_mul]
        · refine mul_eq_zero_of_right _ (hzero hS fun hSo => hS ⟨?_, hSo⟩)
          exact hR.1.tail (hrefs hM)
    rw [NonnegKernel.smul_apply, tsum_congr hterm, ← tsum_subtype]
    have h := hy ⟨R, hR⟩
    rw [NonnegKernel.smul_apply] at h
    simp only [hx, dif_pos hR]
    refine le_of_eq_of_le (tsum_congr fun S => ?_) h
    rw [NonnegKernel.restrict_apply, dif_pos S.2]
  · by_cases hRo : G.Reach R o
    · simp [hx, hR, hRo]
    · have h0 : ∀ S, G.meanMatrix Q R S * x S = 0 := by
        intro S
        by_cases hM : G.meanMatrix Q R S = 0
        · rw [hM, zero_mul]
        · have hSo : ¬ G.Reach S o := fun hSo => hRo (Relation.ReflTransGen.head (hrefs hM) hSo)
          exact mul_eq_zero_of_right _ (hzero (fun hS => hSo hS.2) hSo)
      rw [NonnegKernel.smul_apply, tsum_congr h0, tsum_zero]
      exact zero_le

/-- **A certificate on the communicating class bounds the return means**: for any row function `Q`,
a vector `y` on the communicating class `C` of `o` with `M_Q|_C y ≤ y` and `0 < y(o) < ∞` gives
`M_Q^n(o, o) ≤ 1` for every `n` (the kernel statement is
`NonnegKernel.pow_apply_self_le_one_of_isExcessive`; at a solved charge and share scale at most one,
`CountableSkeleton.IsSolvedCharge.pow_meanMatrix_apply_self_le_one`). -/
theorem pow_meanMatrix_apply_self_le_one (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V}
    {y : G.component o → ℝ≥0∞} (hy : ((G.meanMatrix Q).restrict (G.component o)).IsExcessive y)
    (h0 : y ⟨o, G.self_mem_component o⟩ ≠ 0) (htop : y ⟨o, G.self_mem_component o⟩ ≠ ⊤)
    (n : ℕ) : (G.meanMatrix Q ^ n) o o ≤ 1 := by
  classical
  refine NonnegKernel.pow_apply_self_le_one_of_isExcessive (isExcessive_meanMatrix_extend Q hy)
    ?_ ?_ n <;> simpa [dif_pos (G.self_mem_component o)]

/-- **A certificate on the communicating class bounds the local rate**: for any row function `Q`, if
a vector `y` on the communicating class `C` of `o` has `M_Q|_C y ≤ y` and `0 < y(o) < ∞`, then the
convergence norm of `M_Q` at `o` is at most one. -/
theorem convergenceNorm_meanMatrix_le_one (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V}
    {y : G.component o → ℝ≥0∞} (hy : ((G.meanMatrix Q).restrict (G.component o)).IsExcessive y)
    (h0 : y ⟨o, G.self_mem_component o⟩ ≠ 0) (htop : y ⟨o, G.self_mem_component o⟩ ≠ ⊤) :
    (G.meanMatrix Q).convergenceNorm o ≤ 1 :=
  NonnegKernel.convergenceNorm_le_one (pow_meanMatrix_apply_self_le_one Q hy h0 htop)

end CountableSkeleton

end PricedGrammars

end
