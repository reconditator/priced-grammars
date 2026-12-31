/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Skeleton.Masks
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Diversity.DiversityBaseInvariance
import PricedGrammars.Diversity.DiversityComponentLedger
import PricedGrammars.Diversity.DiversityLevelFairnessWitness
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# A witness: a mask that lowers a Diversity charge

On a productive skeleton, masking a terminal rule `S` with at least two productions down to one
lowers the diversity of `S` and raises the charge of a kept production that references `S` from
outside its component and whose other references from outside the component do not reach `S`
(`Skeleton.diversityCharge_lt_maskSub_of_terminal`). A reference to a further rule that reaches `S`
can turn the comparison round. On `T → ⟨S⟩⟨U⟩`, `U → ⟨S⟩⟨X⟩⟨X⟩⟨X⟩ | ⟨U⟩⟨X⟩⟨X⟩⟨X⟩ | ⟨U⟩⟨X⟩⟨X⟩⟨X⟩`,
`S → s₁ | s₂`, `X → x₁ | … | x₆` the export of `U` is `23328 = 6⁶/2`, so the charge of `T → ⟨S⟩⟨U⟩`
is `6⁻⁶`. With `S` masked to `s₁` the exit of `U` commits to half as much, `U` stays longer, and its
export rises above `6⁶`: the charge of `T → ⟨S⟩⟨U⟩` falls although the export of `S` fell from `2`
to `1`.

## Main definitions

* `MaskChargeLowerWitness.skeleton k` — the four-rule skeleton with `k + 1` terminal productions at
  `S` (rules `0`, `1`, `2`, `3` are `T`, `U`, `S`, `X`).
* `MaskChargeLowerWitness.mask` — on `skeleton 1`, keep the first production of `S` and every
  production of the other rules.

## Main results

* `MaskChargeLowerWitness.log_export_mul_exit` — the entropy ledger of `U` at the base, solved for
  its export: `72(k + 1)Γ · ln eff(U) = ln(3/Γ) + 2r·ln(1 + 216Γ)`, `r = Γ/(3(1/216 + Γ))`, with
  `Γ` the solved charge of `U`.
* `MaskChargeLowerWitness.export_two` — `eff(U) = 23328` at two productions of `S`.
* `MaskChargeLowerWitness.export_one` — at one production of `S`,
  `eff(U) = exp(√3·(3 ln 2 + (7/2) ln 3) + (√3 − 1)·ln(1 + √3))`.
* `MaskChargeLowerWitness.maskSub_diversityCharge_lt` — the masked skeleton charges `T → ⟨S⟩⟨U⟩`
  strictly less than `6⁻⁶`, its charge before the mask.

## Modeling decisions

* **Pricing coordinates only.** Everything is read off the Diversity base: the exports, the charges
  and the solved charges at equal shares. No probability is edited; the mask is a change of skeleton
  with a base of its own.
* The masked skeleton `(skeleton 1).maskSub mask` has the productions of `skeleton 0` up to a
  relabelling that keeps every multiplicity, and the base reads nothing else
  (`Skeleton.diversityBase_relabel`).

## Scope

This is one concrete skeleton, a labelled witness. It shows that the hypothesis on the other
references of a production is needed for the charge to rise under a mask; it does not say when the
charge falls.

## Tags

witness, Diversity base, mask, export vector
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace MaskChargeLowerWitness

open Skeleton

/-- The skeleton `T → ⟨S⟩⟨U⟩`, `U → ⟨S⟩⟨X⟩⟨X⟩⟨X⟩ | ⟨U⟩⟨X⟩⟨X⟩⟨X⟩ | ⟨U⟩⟨X⟩⟨X⟩⟨X⟩`, `S` with `k + 1`
terminal productions, `X` with six: rules `0`, `1`, `2`, `3` are `T`, `U`, `S`, `X`. -/
abbrev skeleton (k : ℕ) : Skeleton (Fin 4) where
  Production := fun R => Fin (if R = 0 then 1 else if R = 1 then 3 else if R = 2 then k + 1 else 6)
  eFin := fun _ => inferInstance
  nonempty := fun R => ⟨⟨0, by split_ifs <;> omega⟩⟩
  mult := fun R p S =>
    if R = 0 then (if S = 1 ∨ S = 2 then 1 else 0)
    else if R = 1 then (if S = 3 then 3 else if p.val = 0 then (if S = 2 then 1 else 0)
      else if S = 1 then 1 else 0)
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

variable (k : ℕ)

/-- The witness skeleton is productive. -/
theorem productive : (skeleton k).Productive := by
  have h23 : ∀ R : Fin 4, R ≠ 0 → R ≠ 1 → (skeleton k).IsProductive R := fun R h0 h1 =>
    .step ⟨0, by split_ifs <;> omega⟩ fun _ h => absurd ((if_neg h0).trans (if_neg h1)) h
  have h1 : (skeleton k).IsProductive 1 := by
    refine .step (0 : Fin 3) fun T hT => h23 T ?_ ?_ <;> rintro rfl <;> simp at hT
  intro R
  by_cases hR1 : R = 1
  · exact hR1 ▸ h1
  by_cases hR0 : R = 0
  · subst hR0
    refine .step (0 : Fin 1) fun T hT => ?_
    by_cases hT1 : T = 1
    · exact hT1 ▸ h1
    · refine h23 T ?_ hT1
      rintro rfl
      simp at hT
  · exact h23 R hR0 hR1

/-- In the witness skeleton only the rules `0` and `1` reach any rule, and the rule reached is `1`,
`2` or `3`. -/
theorem reach_cases {R S : Fin 4} (h : Condensation.ReachByStep (skeleton k) R S) :
    S ≠ 0 ∧ (R = 0 ∨ R = 1) := by
  have href : ∀ {A B : Fin 4}, Condensation.Refs (skeleton k) A B →
      B ≠ 0 ∧ (A = 0 ∨ A = 1) := by
    rintro A B ⟨p, hp⟩
    fin_cases A <;> fin_cases B <;> simp_all
  induction h with
  | single h => exact href h
  | tail _ h ih => exact ⟨(href h).1, ih.2⟩

/-- The component of every rule of the witness skeleton is the rule alone. -/
theorem component_eq (R : Fin 4) : Condensation.component (skeleton k) R = {R} := by
  ext S
  rw [Condensation.mem_component_iff, Finset.mem_singleton]
  refine ⟨fun h => h.elim id fun ⟨hRS, hSR⟩ => ?_, Or.inl⟩
  have h1 := reach_cases k hRS
  have h2 := reach_cases k hSR
  rcases h1.2 with rfl | rfl
  · exact absurd rfl h2.1
  · rcases h2.2 with rfl | rfl
    · exact absurd rfl h1.1
    · rfl

/-- The exports of the terminal rules of the witness skeleton with `k + 1` productions at `S`:
`eff(S) = k + 1`, `eff(X) = 6`. -/
theorem export_terminal : (skeleton k).diversityExportVector 2 = k + 1 ∧
    (skeleton k).diversityExportVector 3 = 6 := by
  constructor
  · rw [(skeleton k).diversityExportVector_eq_n_of_forall_mult_eq_zero (productive k)
      fun _ _ => by simp]
    simp [Skeleton.n]
  · rw [(skeleton k).diversityExportVector_eq_n_of_forall_mult_eq_zero (productive k)
      fun _ _ => by simp]
    simp [Skeleton.n]

/-- The Diversity charges of `U` in the witness skeleton with `k + 1` productions at `S`:
`1/(216(k + 1))` on the exit, `1/216` on the stays. -/
theorem diversityCharge_one (p : (skeleton k).Production 1) :
    (skeleton k).diversityCharge 1 p = if p.val = 0 then (216 * (k + 1 : ℝ))⁻¹ else 216⁻¹ := by
  have he : Finset.univ.filter
      (fun S : Fin 4 => S ∉ Condensation.component (skeleton k) 1) = {0, 2, 3} := by
    rw [component_eq]; decide
  rw [diversityCharge_eq, Condensation.charge, Condensation.below, he,
    Finset.prod_insert (by decide), Finset.prod_pair (by decide), (export_terminal k).1,
    (export_terminal k).2]
  have hm : ∀ p : Fin 3, (skeleton k).mult 1 p 0 = 0 ∧
      (skeleton k).mult 1 p 2 = (if p.val = 0 then 1 else 0) ∧ (skeleton k).mult 1 p 3 = 3 := by
    intro p
    fin_cases p <;> exact ⟨rfl, rfl, rfl⟩
  rw [(hm p).1, (hm p).2.1, (hm p).2.2]
  split_ifs <;> norm_num [mul_comm]

/-- The solved charges through the productions of `U` at the Diversity base of the witness skeleton:
the charge on the exit, `1/216 + Γ̄_D(U)` on the stays. -/
theorem prodSolvedCharge_one (p : (skeleton k).Production 1) :
    (skeleton k).diversityBase.prodSolvedCharge 1 p = if p.val = 0 then (216 * (k + 1 : ℝ))⁻¹
      else 216⁻¹ + (skeleton k).diversityBase.solvedCharge 1 := by
  have hc := diversityCharge_one k p
  rw [diversityCharge_eq] at hc
  have hm : ∀ p : Fin 3, (skeleton k).mult 1 p 1 = if p.val = 0 then 0 else 1 := by
    intro p
    fin_cases p <;> rfl
  rw [diversityBase_prodSolvedCharge, diversityProdCharge_eq_charge_add_inSum,
    diversityInSum_apply, component_eq, Finset.sum_singleton, hc, hm p,
    diversityBase_solvedCharge]
  by_cases hp : p.val = 0
  · rw [if_pos hp, if_pos hp, if_pos hp, Nat.cast_zero, zero_mul, add_zero]
  · rw [if_neg hp, if_neg hp, if_neg hp, Nat.cast_one, one_mul]

/-- The solved charge of `U` at the Diversity base of the witness skeleton is positive. -/
theorem solvedCharge_pos : 0 < (skeleton k).diversityBase.solvedCharge 1 := by
  have h := ((skeleton k).diversityChargedLfp_isNonnegFixedPoint_and_pos (productive k)
    (skeleton k).diversityExportVector_pos (skeleton k).isShareVector_equalShares.1).2 1
  rwa [← diversityBase_solvedCharge] at h

/-- The harmonic-mean equation of `U` at the Diversity base of the witness skeleton with `k + 1`
productions at `S`, with `Γ` its solved charge: `Γ·(216(k + 1) + 2/(1/216 + Γ)) = 3`. -/
theorem solvedCharge_eq : (skeleton k).diversityBase.solvedCharge 1 *
    (216 * (k + 1 : ℝ) + 2 * (216⁻¹ + (skeleton k).diversityBase.solvedCharge 1)⁻¹) = 3 := by
  have h := (skeleton k).diversityBase_solvedCharge_mul_sum_inv (productive k) 1
  change _ * ∑ p : Fin 3, _ = _ at h
  simp only [Fin.sum_univ_three, prodSolvedCharge_one] at h
  have hn : ((skeleton k).n 1 : ℝ) = 3 := by simp [Skeleton.n]
  rw [hn] at h
  norm_num at h
  norm_num
  linarith

/-- **The entropy ledger of `U` at the Diversity base of the witness skeleton, solved for its
export.** -/
theorem log_export_mul_exit :
    72 * (k + 1 : ℝ) * (skeleton k).diversityBase.solvedCharge 1 *
        Real.log ((skeleton k).diversityExportVector 1) =
      Real.log (3 / (skeleton k).diversityBase.solvedCharge 1) +
        2 * ((skeleton k).diversityBase.solvedCharge 1 /
            (3 * (216⁻¹ + (skeleton k).diversityBase.solvedCharge 1))) *
          Real.log (1 + 216 * (skeleton k).diversityBase.solvedCharge 1) := by
  have hexp : (skeleton k).IsDiversityExportVector (skeleton k).equalShares
      (skeleton k).diversityExportVector :=
    (diversityExportVectorAt_ticket (productive k) _ (skeleton k).isShareVector_equalShares).2.1
  have hcyc : ¬ Condensation.IsAcyclicComponent (skeleton k) 1 := fun h =>
    h.2 ⟨(1 : Fin 3), by simp⟩
  have h := (exportVector_cyclic_ledger (skeleton k) (productive k) _ hexp 1 hcyc).1
  have hn : ((skeleton k).n 1 : ℝ) = 3 := by simp [Skeleton.n]
  have hΓ := solvedCharge_pos k
  have hrow : ∀ p : (skeleton k).Production 1, (skeleton k).diversityBase.rows 1 p =
      (skeleton k).diversityBase.solvedCharge 1 /
        (3 * (skeleton k).diversityBase.prodSolvedCharge 1 p) := fun p => by
    rw [diversityBase_rows, diversityRows_apply, hn]
    change 1 * _ / _ = _
    rw [one_mul]
    rfl
  have hgain : ∀ p : (skeleton k).Production 1,
      (skeleton k).stayGain (skeleton k).diversityExportVector (skeleton k).equalShares 1 p =
        Real.log ((skeleton k).diversityBase.prodSolvedCharge 1 p /
          (skeleton k).diversityCharge 1 p) := fun p => by
    rw [stayGain_apply, ← diversityCharge_eq, ← diversityBase_prodSolvedCharge]
  rw [hexp.2, Condensation.walkCount, ← diversityBase_solvedCharge, hn, component_eq,
    Finset.sum_singleton, diversityMean_apply] at h
  rw [← diversityBase_rows] at h
  change _ = ∑ p : Fin 3, _ + (∑ p : Fin 3, _) * _ at h
  have hm : (skeleton k).mult 1 (0 : Fin 3) 1 = 0 ∧ (skeleton k).mult 1 (1 : Fin 3) 1 = 1 ∧
      (skeleton k).mult 1 (2 : Fin 3) 1 = 1 := ⟨rfl, rfl, rfl⟩
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hm.1, hm.2.1, hm.2.2] at h
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hsol := solvedCharge_eq k
  set Γ := (skeleton k).diversityBase.solvedCharge 1
  set E := Real.log ((skeleton k).diversityExportVector 1)
  set r := Γ / (3 * (216⁻¹ + Γ)) with hr
  have g0 : (skeleton k).stayGain (skeleton k).diversityExportVector (skeleton k).equalShares 1
      (0 : Fin 3) = 0 := by
    rw [hgain, prodSolvedCharge_one, diversityCharge_one]
    simp only [Fin.val_zero, if_true]
    rw [div_self (by positivity), Real.log_one]
  have hstay : ∀ p : Fin 3, p ≠ 0 → (skeleton k).diversityBase.rows 1 p = r ∧
      (skeleton k).stayGain (skeleton k).diversityExportVector (skeleton k).equalShares 1 p =
        Real.log (1 + 216 * Γ) := by
    intro p hp
    have hp' : p.val ≠ 0 := fun h0 => hp (Fin.ext h0)
    refine ⟨by rw [hrow, prodSolvedCharge_one, if_neg hp'], ?_⟩
    rw [hgain, prodSolvedCharge_one, diversityCharge_one, if_neg hp', if_neg hp']
    congr 1
    field_simp
    rfl
  have h1 := hstay 1 (by decide)
  have h2 := hstay 2 (by decide)
  rw [g0, h1.1, h1.2, h2.1, h2.2] at h
  have hexit : 72 * (k + 1 : ℝ) * Γ = 1 - 2 * r := by
    have : r = Γ * (216⁻¹ + Γ)⁻¹ / 3 := by rw [hr]; field_simp
    rw [this]
    linear_combination (1 / 3 : ℝ) * hsol
  rw [hexit]
  push_cast at h
  linear_combination h

/-- **`eff(U) = 23328` at two productions of `S`** in the witness skeleton: there the solved charge
of `U` is `1/216`. -/
theorem export_two : (skeleton 1).diversityExportVector 1 = 23328 := by
  have hΓ := solvedCharge_pos 1
  have hsol := solvedCharge_eq 1
  have h := log_export_mul_exit 1
  have hE := (skeleton 1).diversityExportVector_pos 1
  set Γ := (skeleton 1).diversityBase.solvedCharge 1
  have hval : Γ = 216⁻¹ := by
    have hw : (216⁻¹ + Γ) ≠ 0 := by positivity
    have e : (Γ - 216⁻¹) * (432 * Γ + 3) = 0 := by
      field_simp at hsol
      push_cast at hsol
      nlinarith
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith
  rw [hval] at h
  norm_num at h
  have h2 : 2 * Real.log ((skeleton 1).diversityExportVector 1) = 2 * Real.log 23328 := by
    have e648 : (2 : ℝ) * Real.log 23328 = 3 * Real.log 648 + Real.log 2 := by
      rw [← Real.log_rpow (by norm_num) 2, ← Real.log_rpow (by norm_num) 3,
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  exact Real.log_injOn_pos hE (by norm_num) (by linarith)

/-- **The export of `U` at one production of `S`** in the witness skeleton: there `216Γ̄_D(U) = √3`.
-/
theorem export_one : (skeleton 0).diversityExportVector 1 =
    Real.exp (√3 * (3 * Real.log 2 + 7 / 2 * Real.log 3) + (√3 - 1) * Real.log (1 + √3)) := by
  have hΓ := solvedCharge_pos 0
  have hsol := solvedCharge_eq 0
  have h := log_export_mul_exit 0
  have hE := (skeleton 0).diversityExportVector_pos 1
  set Γ := (skeleton 0).diversityBase.solvedCharge 1
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hval : Γ = √3 / 216 := by
    have hw : (216⁻¹ + Γ) ≠ 0 := by positivity
    have e : (216 * Γ - √3) * (216 * Γ + √3) = 0 := by
      field_simp at hsol
      push_cast at hsol
      nlinarith
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith
  have hl : Real.log (3 / Γ) = 3 * Real.log 2 + 7 / 2 * Real.log 3 := by
    have e1 : 3 / Γ = 2 ^ 3 * 3 ^ 4 / √3 := by rw [hval]; field_simp; norm_num
    rw [e1, Real.log_div (by positivity) h30.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_sqrt (by norm_num)]
    push_cast
    ring
  have hr : 2 * (Γ / (3 * (216⁻¹ + Γ))) * √3 = √3 - 1 := by
    rw [hval]
    have : (1 + √3) ≠ 0 := by positivity
    field_simp
    nlinarith
  have h216 : 1 + 216 * Γ = 1 + √3 := by rw [hval]; ring
  rw [hl, h216] at h
  have hc : 72 * ((0 : ℕ) + 1 : ℝ) * Γ * √3 = 1 := by
    rw [hval]; push_cast; linear_combination (1 / 3 : ℝ) * h3
  rw [← Real.exp_log hE]
  congr 1
  linear_combination √3 * h - Real.log ((skeleton 0).diversityExportVector 1) * hc +
    Real.log (1 + √3) * hr

/-- **The export of `U` at one production of `S` in the witness skeleton exceeds `6⁶ = 46656`**,
twice its value at two productions of `S`. -/
theorem lt_export_one : (46656 : ℝ) < (skeleton 0).diversityExportVector 1 := by
  rw [export_one, ← Real.log_lt_iff_lt_exp (by norm_num)]
  have h3 : (1.73 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 3 * Real.log 2 < 2 * Real.log 3 := by
    rw [← Real.log_rpow (by norm_num) 3, ← Real.log_rpow (by norm_num) 2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hc : Real.log 2 ≤ Real.log (1 + √3) := Real.log_le_log (by norm_num) (by linarith)
  have hd : Real.log 46656 = 6 * Real.log 2 + 6 * Real.log 3 := by
    rw [← Real.log_rpow (by norm_num) 6, ← Real.log_rpow (by norm_num) 6,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hd]
  have h1 : 1.73 * (3 * Real.log 2 + 7 / 2 * Real.log 3) ≤
      √3 * (3 * Real.log 2 + 7 / 2 * Real.log 3) :=
    mul_le_mul_of_nonneg_right h3.le (by linarith)
  have h2 : 0.73 * Real.log 2 ≤ (√3 - 1) * Real.log (1 + √3) :=
    mul_le_mul (by linarith) hc ha.le (by linarith)
  linarith

/-- The mask on `skeleton 1` that keeps one production of `S` and every production of the other
rules. -/
def mask : ∀ R, Finset ((skeleton 1).Production R) :=
  fun R => if h : R = 2 then {⟨0, by subst h; simp⟩} else Finset.univ

/-- The mask `mask` of the witness skeleton keeps a production at every rule. -/
theorem isKeptSet_mask : (skeleton 1).IsKeptSet mask := by
  intro R
  by_cases h : R = 2
  · subst h
    exact ⟨⟨0, by simp⟩, by simp [mask]⟩
  · have := (skeleton 1).nonempty R
    rw [mask, dif_neg h]
    exact Finset.univ_nonempty

/-- A number of a production of `skeleton 0` numbers a production of `skeleton 1`, and at `S` it is
`0`. -/
theorem lt_card (R : Fin 4) (n : ℕ)
    (h : n < if R = 0 then 1 else if R = 1 then 3 else if R = 2 then 0 + 1 else 6) :
    (n < if R = 0 then 1 else if R = 1 then 3 else if R = 2 then 1 + 1 else 6) ∧
      (R = 2 → n = 0) := by
  fin_cases R <;> simp_all

/-- The production of the masked skeleton with the number of a production of `skeleton 0`. -/
def toMasked (R : Fin 4) (p : (skeleton 0).Production R) :
    ((skeleton 1).maskSub ⟨mask, isKeptSet_mask⟩).Production R :=
  ⟨⟨p.val, (lt_card R p.val p.isLt).1⟩, by
    change _ ∈ mask R
    by_cases h : R = 2
    · subst h
      simp only [mask, dif_pos, Finset.mem_singleton]
      exact Fin.ext ((lt_card 2 p.val p.isLt).2 rfl)
    · rw [mask, dif_neg h]
      exact Finset.mem_univ _⟩

/-- The numbering `toMasked` of the productions of `skeleton 0` by those of the masked skeleton is a
bijection at every rule. -/
theorem bijective_toMasked (R : Fin 4) : Function.Bijective (toMasked R) := by
  constructor
  · intro p q h
    have := congrArg (fun x => x.1.val) h
    exact Fin.ext this
  · rintro ⟨q, hq⟩
    refine ⟨⟨q.val, ?_⟩, Subtype.ext (Fin.ext rfl)⟩
    have hlt := q.isLt
    change q ∈ mask R at hq
    by_cases h : R = 2
    · subst h
      simp only [mask, dif_pos, Finset.mem_singleton] at hq
      rw [hq]
      simp
    · split_ifs at * <;> omega

/-- **A mask can lower a Diversity charge.** On `T → ⟨S⟩⟨U⟩`,
`U → ⟨S⟩⟨X⟩⟨X⟩⟨X⟩ | ⟨U⟩⟨X⟩⟨X⟩⟨X⟩ | ⟨U⟩⟨X⟩⟨X⟩⟨X⟩`, `S → s₁ | s₂`, `X → x₁ | … | x₆`, the charge of
the production of `T` is `6⁻⁶`; masking `S` to one production drops the export of `S` from `2` to
`1` and still lowers that charge, since the export of `U` rises from `23328` above `46656`. -/
theorem maskSub_diversityCharge_lt :
    (skeleton 1).diversityExportVector 2 = 2 ∧
    ((skeleton 1).maskSub ⟨mask, isKeptSet_mask⟩).diversityExportVector 2 = 1 ∧
    (skeleton 1).diversityExportVector 1 = 23328 ∧
    ((skeleton 1).maskSub ⟨mask, isKeptSet_mask⟩).diversityExportVector 1 =
      Real.exp (√3 * (3 * Real.log 2 + 7 / 2 * Real.log 3) + (√3 - 1) * Real.log (1 + √3)) ∧
    (46656 : ℝ) < ((skeleton 1).maskSub ⟨mask, isKeptSet_mask⟩).diversityExportVector 1 ∧
    (skeleton 1).diversityCharge 0 (0 : Fin 1) = (6 : ℝ)⁻¹ ^ 6 ∧
    ∀ p, ((skeleton 1).maskSub ⟨mask, isKeptSet_mask⟩).diversityCharge 0 p < (6 : ℝ)⁻¹ ^ 6 := by
  obtain ⟨-, hexp, hch, -⟩ := diversityBase_relabel (skeleton 0)
    ((skeleton 1).maskSub ⟨mask, isKeptSet_mask⟩) (productive 0)
    (fun R => Equiv.ofBijective _ (bijective_toMasked R)) (fun _ _ _ => rfl)
  have h2 := (export_terminal 0).1
  have h2' := (export_terminal 1).1
  norm_num at h2 h2'
  have hc0 : ∀ k, (skeleton k).diversityCharge 0 (0 : Fin 1) =
      ((skeleton k).diversityExportVector 1 * (skeleton k).diversityExportVector 2)⁻¹ := by
    intro k
    have he : Finset.univ.filter
        (fun S : Fin 4 => S ∉ Condensation.component (skeleton k) 0) = {1, 2, 3} := by
      rw [component_eq]; decide
    rw [diversityCharge_eq, Condensation.charge, Condensation.below, he,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    have hm : (skeleton k).mult 0 (0 : Fin 1) 1 = 1 ∧ (skeleton k).mult 0 (0 : Fin 1) 2 = 1 ∧
        (skeleton k).mult 0 (0 : Fin 1) 3 = 0 := ⟨rfl, rfl, rfl⟩
    rw [hm.1, hm.2.1, hm.2.2, pow_one, pow_one, pow_zero, mul_one]
  refine ⟨h2', by rw [hexp, h2], export_two, by rw [hexp]; exact export_one,
    by rw [hexp]; exact lt_export_one, ?_, fun p => ?_⟩
  · rw [hc0, export_two, h2']
    norm_num
  · obtain ⟨q, rfl⟩ := (bijective_toMasked 0).2 p
    have hq : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) q 0
    subst hq
    refine (hch 0 (0 : Fin 1)).trans_lt ?_
    rw [hc0, h2, mul_one, inv_pow]
    refine inv_strictAnti₀ (by norm_num) ?_
    norm_num
    exact lt_export_one

end MaskChargeLowerWitness

end PricedGrammars
