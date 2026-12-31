/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Classical.NonnegMatrix.SubharmonicVanishing
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.MaskGatePricing

/-!
# Which shares the law of complete derivations identifies

At an admissible charge, on either arm, the law of complete derivations from the start determines
the shares exactly on the rules that the law visits with positive probability. Two closed share
vectors whose support is productive on the priced skeleton give the same law if and only if they
agree on every rule the first one visits with positive probability; at a strictly positive share
vector every rule is visited with positive probability.

## Main results

* `Skeleton.chargedLfp_congr_on`, `Skeleton.chart_congr_on` — the from-zero
  solve and the chart on a set closed under the references of the support read only the shares on
  that set.
* `Skeleton.shares_eq_of_chart_eq_on` — at a positive charge, at closed shares whose from-zero
  solves are fixed points, rows that agree on a set closed under the references of positive rows
  force equal shares there, when the rows of the first are subcritical.
* `Skeleton.shareLaw_identifiability` — the identifiability statement.
* `Skeleton.eq_of_cutIf_repricedOutput_eq` — a gated closed share vector is determined by its
  re-priced output (either arm, admissible grammar).
* `Skeleton.isProbabilityMeasure_shareLaw_of_gated` — the priced law at a closed share vector with
  productive support on the priced skeleton (either arm, admissible grammar) is a probability law.

## Modeling decisions

* **The two arms.** The priced skeleton is `G` itself or its cut skeleton (`cutIf cut`, the cut
  skeleton when `cut` holds); the drawn rows `drawnChart cut γ m` are the pricing output of the
  priced skeleton at the shares, read on the productions of `G`.
* **Everything is read in pricing coordinates.** The rows are the pricing output of the shares at
  the from-zero solves; the shares are recovered from the rows and the solved charges
  by `m_p = n_R·P(p|R)·Γ̄(p)/Γ̄(R)`, and the solved charges on a visited set solve the linear
  system `Γ̄(R) = Σ_p P(p|R)·Γ̄(p)`, whose uniqueness is subcriticality.
* **The visited set is closed under positive rows.** It contains the start, and the visitation
  equation carries positive expected visits along every reference of a positive row. On the cut
  arm the priced skeleton only deletes references, so the set is closed under its references too.
* **Three law-level facts are other modules' lemmas, used here.** Under proper subcritical rows a
  rule is visited with positive probability exactly when its expected number of visits is positive,
  and equal laws have equal rows at every such rule (`Skeleton.measure_visit_pos_iff`,
  `Skeleton.rows_eq_of_derivationMeasure_eq`, of `VisitationNeumann`); rows agreeing on a set
  containing the start and closed under the references of positive rows give the same law
  (`Skeleton.derivationMeasure_congr_of_closed` of `PricedLaw`).

## Scope

* The identification is of shares, not of rows alone: productive support on the priced skeleton is
  what makes the rows proper and subcritical at a closed share vector.
* Rules not visited are not identified; nothing is claimed about them.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### Visits and laws -/

/-! ### Locality of the from-zero solve and the chart -/

section Locality

variable {G : Skeleton V}

/-- The iterates of the charged operator from zero, on a set closed under the references of the
support, read only the shares on that set. -/
theorem iterate_chargedPhiAtShares_congr_on {D : V → Prop} {γ m m' : G.ProdFun}
    (hD : ∀ R, D R → ∀ p : G.Production R, m R p ≠ 0 → ∀ S, G.mult R p S ≠ 0 → D S)
    (hm : ∀ R, D R → ∀ p : G.Production R, m R p = m' R p) (k : ℕ) :
    ∀ R, D R → ((G.chargedPhiAtShares γ m)^[k] 0) R = ((G.chargedPhiAtShares γ m')^[k] 0) R := by
  induction k with
  | zero => intro R _; rfl
  | succ k ih =>
    intro R hR
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact chargedPhiAtShares_congr_on (hm R hR) (hD R hR) ih

/-- **The from-zero solve reads only a closed set.** On a set closed under the references of the
support of `m`, the from-zero solves of two share families that agree there agree. -/
theorem chargedLfp_congr_on {D : V → Prop} {γ m m' : G.ProdFun}
    (hD : ∀ R, D R → ∀ p : G.Production R, m R p ≠ 0 → ∀ S, G.mult R p S ≠ 0 → D S)
    (hm : ∀ R, D R → ∀ p : G.Production R, m R p = m' R p) :
    ∀ R, D R → G.chargedLfp γ m R = G.chargedLfp γ m' R := by
  intro R hR
  rw [chargedLfp_apply, chargedLfp_apply]
  exact iSup_congr fun k => iterate_chargedPhiAtShares_congr_on hD hm k R hR

/-- **The chart reads only a closed set.** On a set closed under the references of the support of
`m`, the charts of two share families that agree there agree. -/
theorem chart_congr_on {D : V → Prop} {γ m m' : G.ProdFun}
    (hD : ∀ R, D R → ∀ p : G.Production R, m R p ≠ 0 → ∀ S, G.mult R p S ≠ 0 → D S)
    (hm : ∀ R, D R → ∀ p : G.Production R, m R p = m' R p) :
    ∀ R, D R → ∀ p : G.Production R, G.chart γ m R p = G.chart γ m' R p := by
  intro R hR p
  have hW := chargedLfp_congr_on (γ := γ) hD hm
  rw [chart_eq, chart_eq, pricingOutput_apply, pricingOutput_apply, ← hm R hR p]
  by_cases hp : m R p = 0
  · rw [hp, zero_mul, zero_div, zero_mul, zero_div]
  · rw [hW R hR]
    congr 2
    simp only [prodCharge]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : G.mult R p S = 0
    · rw [hS, Nat.cast_zero, zero_mul, zero_mul]
    · rw [hW S (hD R hR p hp S hS)]

end Locality

/-! ### Recovering shares from rows and solved charges -/

section Recovery

variable {G : Skeleton V}

/-- At a closed share vector whose from-zero solve is a nonnegative fixed point, at a positive
charge, the from-zero solve is positive at every rule. -/
theorem chargedLfp_pos_of_fixedPoint {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m)
    (hfix : G.IsNonnegFixedPoint γ m (G.chargedLfp γ m)) (R : V) :
    0 < G.chargedLfp γ m R := by
  have hw : ∀ p : G.Production R, 0 < G.prodCharge γ (G.chargedLfp γ m) p := fun p =>
    G.prodChargeFun_pos_of_nonneg hγ (fun S => hfix.1 S) R p
  have hn : G.n R ≠ 0 := G.n_ne_zero R
  have hnpos : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum : ∑ p : G.Production R, m R p = (G.n R : ℝ) := hm.2 R
  have hex : ∃ p : G.Production R, 0 < m R p := by
    by_contra h
    push Not at h
    have : ∑ p : G.Production R, m R p ≤ 0 := Finset.sum_nonpos fun p _ => h p
    linarith
  obtain ⟨p, hp⟩ := hex
  have hden : 0 < ∑ q : G.Production R, m R q * (G.prodCharge γ (G.chargedLfp γ m) q)⁻¹ :=
    Finset.sum_pos' (fun q _ => mul_nonneg (hm.1 R q) (inv_nonneg.mpr (hw q).le))
      ⟨p, Finset.mem_univ p, mul_pos hp (inv_pos.mpr (hw p))⟩
  rw [← hfix.2 R, chargedPhiAtShares]
  exact div_pos hnpos hden

/-- **The solved-charge equation of the rows.** At a closed share vector with a nonnegative fixed
point, the solved charge of a rule is the row-average of the solved charges through its productions,
`Γ̄(R) = Σ_p P(p|R)·Γ̄(p)`. Here `γ` is a positive charge. -/
theorem chargedLfp_eq_sum_chart_mul {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m)
    (hfix : G.IsNonnegFixedPoint γ m (G.chargedLfp γ m)) (R : V) :
    G.chargedLfp γ m R =
      ∑ p : G.Production R, G.chart γ m R p * G.prodCharge γ (G.chargedLfp γ m) p := by
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  have hterm : ∀ p : G.Production R, G.chart γ m R p * G.prodCharge γ (G.chargedLfp γ m) p
      =
      m R p * (G.chargedLfp γ m R / G.n R) := by
    intro p
    have hw : G.prodCharge γ (G.chargedLfp γ m) p ≠ 0 :=
      (G.prodChargeFun_pos_of_nonneg hγ (fun S => hfix.1 S) R p).ne'
    rw [chart_eq, pricingOutput_apply]
    field_simp
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.sum_mul, hm.2 R]
  field_simp

/-- **Shares from rows and solved charges.** At a closed share vector with a nonnegative fixed
point, the share of a production is `n_R·P(p|R)·Γ̄(p)/Γ̄(R)`. Here `γ` is a positive charge. -/
theorem share_eq_of_chart {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m)
    (hfix : G.IsNonnegFixedPoint γ m (G.chargedLfp γ m)) (R : V) (p : G.Production
        R) :
    m R p = G.n R * G.chart γ m R p * G.prodCharge γ (G.chargedLfp γ m) p /
      G.chargedLfp γ m R := by
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  have hW := (chargedLfp_pos_of_fixedPoint hγ hm hfix R).ne'
  have hw : G.prodCharge γ (G.chargedLfp γ m) p ≠ 0 :=
    (G.prodChargeFun_pos_of_nonneg hγ (fun S => hfix.1 S) R p).ne'
  rw [chart_eq, pricingOutput_apply]
  field_simp

/-- **Rows that agree on a closed set force equal shares there.** At two closed share vectors whose
from-zero solves are nonnegative fixed points, at a positive charge, if the charts agree on a set
`D` closed under the references of the productions of positive row, and the chart of the first is
subcritical, then the shares agree on `D`: the solved charges on `D` solve the same linear system,
whose solution is unique by subcriticality, and the shares are read off the rows and the solved
charges. -/
theorem shares_eq_of_chart_eq_on [DecidableEq V] {γ m m' : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) (hm' : G.IsClosedShare m')
    (hfix : G.IsNonnegFixedPoint γ m (G.chargedLfp γ m))
    (hfix' : G.IsNonnegFixedPoint γ m' (G.chargedLfp γ m'))
    (hsub : G.IsSubcriticalLaw (G.chart γ m)) {D : V → Prop}
    (hD : ∀ T, D T → ∀ p : G.Production T, G.chart γ m T p ≠ 0 → ∀ S, G.mult T p S ≠ 0 → D S)
    (hQQ : ∀ T, D T → ∀ p : G.Production T, G.chart γ m T p = G.chart γ m' T p) :
    ∀ R, D R → ∀ p : G.Production R, m R p = m' R p := by
  classical
  set Γ := G.chargedLfp γ m with hΓdef
  set Γ' := G.chargedLfp γ m' with hΓdef'
  have hQ0 : ∀ T (p : G.Production T), 0 ≤ G.chart γ m T p := by
    intro T p
    rw [chart_eq, pricingOutput_apply]
    exact div_nonneg (mul_nonneg (hm.1 T p) (hfix.1 T))
      (mul_nonneg (Nat.cast_nonneg _) (G.prodChargeFun_pos_of_nonneg hγ (fun S =>
          hfix.1 S) T p).le)
  -- the solved charges agree on `D`
  let x : V → ℝ := fun R => if D R then |Γ R - Γ' R| else 0
  have hxD : ∀ R, D R → x R = |Γ R - Γ' R| := fun R hR => if_pos hR
  have hxnD : ∀ R, ¬ D R → x R = 0 := fun R hR => if_neg hR
  have hx0 : ∀ R, 0 ≤ x R := by
    intro R
    by_cases hR : D R
    · rw [hxD R hR]
      exact abs_nonneg _
    · rw [hxnD R hR]
  have hxle : ∀ R, x R ≤ (G.meanMatrix (G.chart γ m)).mulVec x R := by
    intro R
    have hrhs : 0 ≤ (G.meanMatrix (G.chart γ m)).mulVec x R := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun S _ => mul_nonneg (G.meanMatrix_nonneg hQ0 R S) (hx0 S)
    by_cases hR : D R
    · rw [hxD R hR]
      have hdiff : Γ R - Γ' R = ∑ p : G.Production R, G.chart γ m R p *
          ∑ S, (G.mult R p S : ℝ) * (Γ S - Γ' S) := by
        rw [hΓdef, hΓdef', chargedLfp_eq_sum_chart_mul hγ hm hfix R,
          chargedLfp_eq_sum_chart_mul hγ hm' hfix' R, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← hQQ R hR p, ← mul_sub]
        congr 1
        exact prodCharge_sub_prodCharge_eq_sum Γ Γ' p
      rw [hdiff]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hexp : (G.meanMatrix (G.chart γ m)).mulVec x R =
          ∑ p : G.Production R, G.chart γ m R p * ∑ S, (G.mult R p S : ℝ) * x S := by
        simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => ?_
        ring
      rw [hexp]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [abs_mul, abs_of_nonneg (hQ0 R p)]
      by_cases hp : G.chart γ m R p = 0
      · rw [hp, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (hQ0 R p)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (Finset.sum_congr rfl ?_))
        intro S _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        by_cases hS : G.mult R p S = 0
        · rw [hS, Nat.cast_zero, zero_mul, zero_mul]
        · rw [hxD S (hD R hR p hp S hS)]
    · rw [hxnD R hR]
      exact hrhs
  have hzero := Matrix.eq_zero_of_le_mulVec (G.meanMatrix_nonneg hQ0) hsub hx0 hxle
  have hΓW : ∀ R, D R → Γ R = Γ' R := by
    intro R hR
    have h0 := hzero R
    rw [hxD R hR] at h0
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  -- the shares agree on `D`
  intro R hR p
  rw [share_eq_of_chart hγ hm hfix R p, share_eq_of_chart hγ hm' hfix' R p,
    ← hQQ R hR p, ← hΓdef, ← hΓdef', hΓW R hR]
  by_cases hp : G.chart γ m R p = 0
  · rw [hp, mul_zero, zero_mul, zero_mul]
  · congr 2
    simp only [prodCharge]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : G.mult R p S = 0
    · rw [hS, Nat.cast_zero, zero_mul, zero_mul]
    · rw [hΓW S (hD R hR p hp S hS)]

end Recovery

/-! ### The priced skeleton -/

variable [DecidableEq V]

/-- **The drawn rows at a gated closed share are proper, subcritical and positive on the
support.** At an admissible charge, on either arm, at
a closed share vector whose support is productive on the priced skeleton: the drawn rows are a
proper law on the grammar, positive on the support, subcritical on the grammar and on the priced
skeleton, and the from-zero solves of the priced skeleton are a fixed point. -/
theorem drawnChart_gated_safe {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : (G.cutIf cut).IsGatedClosedShare m) :
    G.IsProperLaw (G.drawnChart cut γ m) ∧
      (∀ R (p : G.Production R), 0 < m R p → 0 < G.drawnChart cut γ m R p) ∧
      G.IsSubcriticalLaw (G.drawnChart cut γ m) ∧
      (G.cutIf cut).IsSubcriticalLaw ((G.cutIf cut).chart γ m) ∧
      (G.cutIf cut).IsNonnegFixedPoint γ m ((G.cutIf
          cut).chargedLfp γ m) := by
  have hcl : (G.cutIf cut).IsClosedShare m := ⟨hm.nonneg, hm.share⟩
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have heq : (G.cutIf cut).repricedOutput γ m = (G.cutIf cut).chart γ m :=
    (G.cutIf cut).repricedOutput_eq γ m
  obtain ⟨-, -, hprop, hpos, hsub⟩ := G.cutIf_repricedOutput_pricing cut
    hadm.charge_pos ⟨hm.nonneg, hm.share⟩ hm.productive
  obtain ⟨-, -, -, hsubH⟩ := (G.cutIf cut).repricedOutput_pricing hγ hcl hm.productive
  rw [heq] at hprop hpos hsub hsubH
  exact ⟨hprop, hpos, hsub, hsubH,
    (G.cutIf cut).isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ m hcl
      hm.productive⟩

/-- **Identifiability of shares from complete derivations.** At an admissible charge, on either arm:
two closed share vectors whose support is productive on the priced skeleton give the same law from
the start if and only if they agree on every rule the first visits with positive probability; and at
a share vector every rule is visited with positive probability. -/
theorem shareLaw_identifiability (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    (∀ m m' : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      (G.cutIf cut).IsGatedClosedShare m' →
      (G.shareLaw cut γ m s = G.shareLaw cut γ m' s ↔
        ∀ R, 0 < G.shareLaw cut γ m s {τ | 0 < τ.visitCount R} →
          ∀ p : G.Production R, m R p = m' R p)) ∧
    (∀ m : G.ProdFun, G.IsShareVector m → ∀ R,
      0 < G.shareLaw cut γ m s {τ | 0 < τ.visitCount R}) := by
  refine ⟨fun m m' hm hm' => ?_, fun m hm R => ?_⟩
  · obtain ⟨hQ, hpos, hsub, hsubH, hfix⟩ := drawnChart_gated_safe hadm cut hm
    obtain ⟨hQ', -, hsub', -, hfix'⟩ := drawnChart_gated_safe hadm cut hm'
    rw [G.shareLaw_of_isProperLaw cut γ m s hQ, G.shareLaw_of_isProperLaw cut γ m' s hQ']
    let D : V → Prop := fun R => 0 < G.expectedVisits (G.drawnChart cut γ m) hQ s R
    have hvis : ∀ R, 0 < G.derivationMeasure _ hQ s {τ | 0 < τ.visitCount R} ↔ D R :=
      fun R => measure_visit_pos_iff hQ hsub s R
    have hDclosed : ∀ T, D T → ∀ p : G.Production T, G.drawnChart cut γ m T p ≠ 0 → ∀ S,
        G.mult T p S ≠ 0 → D S :=
      fun T hT p hp S hS =>
        expectedVisits_pos_of_row hQ hsub hT (lt_of_le_of_ne (hQ.1 T p) (Ne.symm hp)) hS
    have hDclosedH : ∀ T, D T → ∀ p : (G.cutIf cut).Production T,
        (G.cutIf cut).chart γ m T p ≠ 0 → ∀ S,
        (G.cutIf cut).mult T p S ≠ 0 → D S :=
      fun T hT p hp S hS => hDclosed T hT p hp S
        (fun h0 => hS (Nat.eq_zero_of_le_zero (h0 ▸ G.cutIf_mult_le cut p S)))
    constructor
    · intro h R hR
      have hQQ : ∀ T, D T → ∀ p : G.Production T,
          G.drawnChart cut γ m T p = G.drawnChart cut γ m' T p :=
        fun T hT p => rows_eq_of_derivationMeasure_eq hQ hsub hQ' hsub' h hT p
      exact shares_eq_of_chart_eq_on (G := G.cutIf cut) hadm.charge_pos
        ⟨hm.nonneg, hm.share⟩ ⟨hm'.nonneg, hm'.share⟩ hfix hfix' hsubH hDclosedH hQQ R
        ((hvis R).mp hR)
    · intro h
      have hmD : ∀ T, D T → ∀ p : (G.cutIf cut).Production T, m T p = m' T p :=
        fun T hT => h T ((hvis T).mpr hT)
      have hsuppD : ∀ T, D T → ∀ p : (G.cutIf cut).Production T, m T p ≠ 0 → ∀ S,
          (G.cutIf cut).mult T p S ≠ 0 → D S :=
        fun T hT p hp S hS => hDclosedH T hT p
          (hpos T p (lt_of_le_of_ne (hm.nonneg T p) (Ne.symm hp))).ne' S hS
      exact derivationMeasure_congr_of_closed hQ hsub hQ' hsub' hDclosed
        (chart_congr_on (G := G.cutIf cut) (γ := γ) hsuppD hmD)
        (expectedVisits_start_pos hQ hsub s)
  · obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm cut hm
    rw [G.shareLaw_of_isProperLaw cut γ m s hQ, measure_visit_pos_iff hQ hsub s R]
    have hreach : G.Reach s R := hadm.preconditioned R
    induction hreach with
    | refl => exact expectedVisits_start_pos hQ hsub s
    | step _ q _ hmS ih => exact expectedVisits_pos_of_row hQ hsub ih (hpos _ q) hmS

section Identifiability

variable {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **A gated closed share vector is determined by its re-priced output**, on either arm, at an
admissible grammar. -/
theorem eq_of_cutIf_repricedOutput_eq (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m m' : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m)
    (hm' : (G.cutIf cut).IsGatedClosedShare m')
    (h : (G.cutIf cut).repricedOutput γ m = (G.cutIf cut).repricedOutput γ m') : m = m' := by
  obtain ⟨-, -, -, hsub, hfix⟩ := drawnChart_gated_safe hadm cut hm
  obtain ⟨-, -, -, -, hfix'⟩ := drawnChart_gated_safe hadm cut hm'
  have hc : ∀ {x : G.ProdFun}, (G.cutIf cut).IsGatedClosedShare x →
      (G.cutIf cut).repricedOutput γ x = (G.cutIf cut).chart γ x := fun _ =>
    repricedOutput_eq (G.cutIf cut) γ _
  funext R p
  exact shares_eq_of_chart_eq_on (G := G.cutIf cut) (fun T q => hadm.charge_pos T q)
    ⟨hm.nonneg, hm.share⟩ ⟨hm'.nonneg, hm'.share⟩ hfix hfix' hsub (D := fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun T _ q => by rw [← hc hm, ← hc hm', h]) R trivial p

open ProbabilityTheory InformationTheory in
/-- At an admissible charge, on either arm, the priced law at a closed share vector whose support is
productive on the priced skeleton is a probability law. -/
theorem isProbabilityMeasure_shareLaw_of_gated {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (s : V) {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m) :
    MeasureTheory.IsProbabilityMeasure (G.shareLaw cut γ m s) := by
  obtain ⟨hP, -, hsub, -⟩ := drawnChart_gated_safe hadm cut hm
  rw [shareLaw_of_isProperLaw G cut γ m s hP]
  exact isProbabilityMeasure_derivationMeasure hP hsub s

end Identifiability

end Skeleton

end PricedGrammars
