/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.HeightStartRowGraphWitness
public import PricedGrammars.Pricing.MeanShape
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Pricing.RungForcing
import PricedGrammars.Pricing.MeanShapeForcing
import PricedGrammars.Pricing.RungMonotone

/-!
# The rung axis: forcing, the harmonic dividing line, and branching against the arithmetic rung

The rung operator `Skeleton.rungOp` at equal shares is the mean-shape operator at the
power shape `φ(u) = u^r`; on a rule with positive production charges it is the Lehmer average
`lehmerOf r` of the production charges `γ_x(p)`, and the charged operator
`Skeleton.chargedPhiAtShares` at equal shares is the rung `r = −1`. This file proves, at a
general charge positive on every production:

* which rungs are monotone in the state and which stay bounded when one production charge is held
  and the others grow, quantified over every skeleton on a finite rule type in `Type`;
* that a nonnegative rung fixed point lies above every harmonic fixed point when `r ≥ −1` and
  below it when `r ≤ −1`;
* that on the branching witness `R → t | ⟨R⟩⟨R⟩` (one rule forming a branching cyclic
  component) no rung `r ≥ 0` has a nonnegative fixed point.

## Main results

* `Skeleton.rungOp_equalShares_eq_lehmerOf`, `Skeleton.chargedPhiAtShares_equalShares_eq_lehmerOf` —
  the rung operator at positive production charges, and the charged operator at a rule, as Lehmer
  averages.
* `Skeleton.rungOp_mono_bounded_iff` — monotone on every skeleton at every positive charge iff
  `r ∈ [−1, 0]`; bounded under one held production charge iff `r ≤ −1`; both iff `r = −1`.
* `Skeleton.rungOp_fixedPoint_harmonic_bracket` — on a skeleton at a positive
  charge, a nonnegative rung fixed point is a harmonic supersolution above every harmonic fixed
  point when `r ≥ −1`, and a harmonic subsolution below every harmonic fixed point when
  `r ≤ −1`.
* `Skeleton.branchingSelfLoop_rungOp_no_fixedPoint` — on the branching witness
  `HeightStartWitness.graph 2`, at every positive charge, the grammar is admissible and no rung
  `r ≥ 0` has a nonnegative fixed point.

## Modeling decisions

* The forward directions of the forcing results read the hypotheses on the production charge
  skeletons `Skeleton.prodChargeGraph`, which realise any positive production charge
  vector as a positive charge
  plus a nonnegative state, and then use the scalar results `isMonotoneRung_iff` and
  `isWitnessBounded_iff`.
* "Bounded under one production charge sent to infinity" is stated as: with one production's
  production charge at most `B`, the operator value is bounded by a constant depending on `B`,
  uniformly in the state.
* A harmonic fixed point is read through `Skeleton.IsNonnegFixedPoint`; no
  existence or productivity is assumed for the bracket.

## Scope

* Existence of rung fixed points is not treated here; on every productive skeleton at a positive
  charge one exists at every `r < 0` (`Skeleton.exists_rungOp_fixedPoint_of_neg_shares`). The
  bracket is conditional on a fixed point being given.
* The non-existence result is on one witness skeleton (the branching witness `R → t | ⟨R⟩⟨R⟩`), for
  `r ≥ 0` only.
* The forcing results quantify over all skeletons in `Type`; nothing is claimed about the rungs
  that are monotone or bounded on one fixed skeleton.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- At a rule whose production charges are positive, the equal-share rung-`r` operator is the Lehmer
average of the production charges. -/
theorem rungOp_equalShares_eq_lehmerOf {γ : G.ProdFun} (r : ℝ) {x : V → ℝ} {R : V}
    (hu : ∀ p : G.Production R, 0 < G.prodCharge γ x p) :
    G.rungOp γ G.equalShares r x R = lehmerOf r fun p : G.Production R => G.prodCharge γ x p := by
  rw [rungOp_apply, lehmerOf]
  simp only [equalShares, unitCharge, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [Real.rpow_add_one (hu p).ne', mul_comm]

/-- At a rule, the equal-share charged operator is the Lehmer average of the production charges at
the rung `−1`. -/
theorem chargedPhiAtShares_equalShares_eq_lehmerOf (γ : G.ProdFun) (x : V → ℝ) {R : V}
    :
    G.chargedPhiAtShares γ G.equalShares x R =
      lehmerOf (-1) fun p : G.Production R => G.prodCharge γ x p := by
  rw [chargedPhiAtShares, lehmerOf]
  simp [equalShares, unitCharge, Real.rpow_neg_one, Skeleton.n]

/-- On a positive vector, the average under the power shape `u^r` is the Lehmer average. -/
theorem shapeMean_rpow_eq_lehmerOf {ι : Type*} [Fintype ι] (r : ℝ) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    (∑ i, v i * v i ^ r) / ∑ i, v i ^ r = lehmerOf r v := by
  rw [lehmerOf]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Real.rpow_add_one (hv i).ne', mul_comm]

/-- **Boundedness on every skeleton reaches every pair.** If the equal-share mean-shape operator
stays bounded on every skeleton at every positive charge whenever one production's
production charge is bounded, then the two-production charge average
`(a·φ(a) + T·φ(T)) / (φ(a) + φ(T))` is bounded in `T ≥ a`, for every `a > 0`. -/
theorem shapeMean_pair_bounded_of_forall {φ : ℝ → ℝ}
    (H : ∀ (V : Type) (_ : Fintype V) (G : Skeleton V) (γ : G.ProdFun),
        G.IsPositiveCharge γ → ∀ (R : V) (q : G.Production R) (B : ℝ), ∃ C : ℝ,
          ∀ x : V → ℝ, 0 ≤ x → G.prodChargeFun γ x R q ≤ B →
            G.meanShapeOp γ G.equalShares φ x R ≤ C)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ T : ℝ, a ≤ T → (a * φ a + T * φ T) / (φ a + φ T) ≤ C := by
  obtain ⟨C, hC⟩ := H (Fin 2) inferInstance (prodChargeGraph 2) (fun _ _ => a / 2)
    (fun _ _ => half_pos ha) 0 0 a
  refine ⟨C, fun T hT => ?_⟩
  have h := hC ![a / 2, T - a / 2]
    (fun i => by fin_cases i <;> simp <;> linarith)
    (by simp [prodChargeFun_apply])
  simp only [meanShapeOp_apply, prodCharge, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, equalShares, unitCharge,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_halves] at h
  convert h using 3 <;> ring_nf

/-- **What forces the harmonic rung.** Over every skeleton at every positive
charge, the equal-share rung operator is monotone in the nonnegative state iff `r ∈ [−1, 0]`,
and stays bounded when one production's production charge is bounded iff `r ≤ −1`; both hold iff
`r = −1`. -/
theorem rungOp_mono_bounded_iff (r : ℝ) :
    ((∀ (V : Type) (_ : Fintype V) (G : Skeleton V) (γ : G.ProdFun),
        G.IsPositiveCharge γ → ∀ x y : V → ℝ, 0 ≤ x → x ≤ y →
          G.rungOp γ G.equalShares r x ≤ G.rungOp γ G.equalShares r y) ↔
      (-1 ≤ r ∧ r ≤ 0)) ∧
    ((∀ (V : Type) (_ : Fintype V) (G : Skeleton V) (γ : G.ProdFun),
        G.IsPositiveCharge γ → ∀ (R : V) (q : G.Production R) (B : ℝ), ∃ C : ℝ,
          ∀ x : V → ℝ, 0 ≤ x → G.prodChargeFun γ x R q ≤ B →
            G.rungOp γ G.equalShares r x R ≤ C) ↔ r ≤ -1) ∧
    (((-1 ≤ r ∧ r ≤ 0) ∧ r ≤ -1) ↔ r = -1) := by
  have hφ : ∀ u : ℝ, 0 < u → 0 < u ^ r := fun u hu => Real.rpow_pos_of_pos hu r
  refine ⟨⟨fun H => ?_, fun ⟨h1, h0⟩ => ?_⟩, ⟨fun H => ?_, fun hr => ?_⟩,
    ⟨fun h => le_antisymm h.2 h.1.1, fun h => ⟨⟨h.ge, by linarith⟩, h.le⟩⟩⟩
  · have hm : IsMonotoneRung r := fun n v w hv hvw => by
      have h := shapeMean_mono_of_forall (φ := fun u => u ^ r)
        (fun V i G γ hγ => H V i G γ hγ) n v w hv hvw
      beta_reduce at h
      rwa [shapeMean_rpow_eq_lehmerOf r hv,
        shapeMean_rpow_eq_lehmerOf r fun i => (hv i).trans_le (hvw i)] at h
    exact isMonotoneRung_iff.mp hm
  · have hanti : AntitoneOn (fun u : ℝ => u ^ r) (Set.Ioi 0) := fun u hu v _ huv =>
      Real.rpow_le_rpow_of_nonpos hu huv h0
    have hmono : MonotoneOn (fun u : ℝ => u * u ^ r) (Set.Ioi 0) := fun u hu v hv huv => by
      have hu' : (0 : ℝ) < u := hu
      have hv' : (0 : ℝ) < v := hv
      simp only
      rw [mul_comm u, mul_comm v, ← Real.rpow_add_one hu'.ne', ← Real.rpow_add_one hv'.ne']
      exact Real.rpow_le_rpow hu'.le huv (by linarith)
    exact fun V _ G γ hγ x y hx hxy =>
      G.meanShapeOp_mono_of_antitoneOn hγ isShareVector_equalShares.1 hφ hanti hmono hx hxy
  · have hb : IsWitnessBounded r := fun a ha => by
      obtain ⟨C, hC⟩ := shapeMean_pair_bounded_of_forall (φ := fun u => u ^ r)
        (fun V i G γ hγ => H V i G γ hγ) ha
      refine ⟨C, fun T hT => ?_⟩
      have h := hC T hT
      beta_reduce at h
      rwa [lehmerOf_pair, Real.rpow_add_one ha.ne', Real.rpow_add_one (ha.trans_le hT).ne',
        mul_comm (a ^ r), mul_comm (T ^ r)]
    exact isWitnessBounded_iff.mp hb
  · intro V _ G γ hγ R q B
    refine ⟨(∑ p, γ R p ^ (r + 1)) / B ^ r, fun x hx hB => ?_⟩
    have hu : ∀ p : G.Production R, 0 < G.prodCharge γ x p := G.prodChargeFun_pos_of_nonneg hγ
        hx
        R
    have hγu : ∀ p : G.Production R, γ R p ≤ G.prodCharge γ x p := fun p => by
      have : 0 ≤ ∑ S, (G.mult R p S : ℝ) * x S :=
        Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S)
      simp only [prodCharge]
      linarith
    have hB' : G.prodCharge γ x q ≤ B := hB
    have hBpos : 0 < B := (hu q).trans_le hB'
    rw [rungOp_apply]
    simp only [equalShares, unitCharge, one_mul]
    apply div_le_div₀
    · exact Finset.sum_nonneg fun p _ => Real.rpow_nonneg (hγ R p).le _
    · refine Finset.sum_le_sum fun p _ => ?_
      rw [mul_comm, ← Real.rpow_add_one (hu p).ne']
      exact Real.rpow_le_rpow_of_nonpos (hγ R p) (hγu p) (by linarith)
    · exact Real.rpow_pos_of_pos hBpos r
    · exact (Real.rpow_le_rpow_of_nonpos (hu q) hB' (by linarith)).trans
        (Finset.single_le_sum (fun p _ => (Real.rpow_pos_of_pos (hu p) r).le)
          (Finset.mem_univ q))

/-- **The harmonic fixed point is the dividing line of the rung axis.** On a skeleton
at a positive charge, a nonnegative fixed point of the equal-share rung operator is a
supersolution of the charged operator lying above every harmonic fixed point when `r ≥ −1`,
and a subsolution lying below every harmonic fixed point when `r ≤ −1`. -/
theorem rungOp_fixedPoint_harmonic_bracket (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (r : ℝ) (x : V → ℝ) (hx : 0 ≤ x)
    (hfix : G.rungOp γ G.equalShares r x = x) :
    (-1 ≤ r → G.IsSupersolution γ G.equalShares x ∧
      ∀ Γ : V → ℝ, G.IsNonnegFixedPoint γ G.equalShares Γ → Γ ≤ x) ∧
    (r ≤ -1 → G.IsSubsolution γ G.equalShares x ∧
      ∀ Γ : V → ℝ, G.IsNonnegFixedPoint γ G.equalShares Γ → x ≤ Γ) := by
  have hm : G.IsUnnormalizedShares G.equalShares := isShareVector_equalShares.1
  have hu : ∀ R (p : G.Production R), 0 < G.prodCharge γ x p := G.prodChargeFun_pos_of_nonneg
      hγ
      hx
  have hL : ∀ R, G.chargedPhiAtShares γ G.equalShares x R =
      lehmerOf (-1) fun p : G.Production R => G.prodCharge γ x p := fun R =>
    G.chargedPhiAtShares_equalShares_eq_lehmerOf γ x
  have hR : ∀ R, x R = lehmerOf r fun p : G.Production R => G.prodCharge γ x p := fun R => by
    rw [← G.rungOp_equalShares_eq_lehmerOf r (hu R), hfix]
  have hne : ∀ R, Nonempty (G.Production R) := fun R =>
    Fintype.card_pos_iff.mp (G.n_pos R)
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have hsup : G.IsSupersolution γ G.equalShares x := ⟨fun R => hx R, fun R => by
      have := hne R
      rw [hL R, hR R]
      exact lehmerOf_mono_index (hu R) hr⟩
    exact ⟨hsup, fun Γ hΓ => ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm
      hΓ.isSubsolution hsup⟩
  · have hsub : G.IsSubsolution γ G.equalShares x := ⟨fun R => hx R, fun R => by
      have := hne R
      rw [hL R]
      conv_lhs => rw [hR R]
      exact lehmerOf_mono_index (hu R) hr⟩
    exact ⟨hsub, fun Γ hΓ => ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm
      hsub hΓ.isSupersolution⟩

/-- **Branching recursion defeats the rungs at and above the arithmetic mean.** On the
branching witness `R → t | ⟨R⟩⟨R⟩`, at every positive charge, the grammar is admissible at its
rule, and for every `r ≥ 0` the equal-share rung operator has no nonnegative fixed point: its
value is at least the arithmetic mean of the production charges, which exceeds the state. -/
theorem branchingSelfLoop_rungOp_no_fixedPoint :
    ∀ γ : (HeightStartWitness.graph 2).ProdFun, (HeightStartWitness.graph 2).IsPositiveCharge γ →
      (HeightStartWitness.graph 2).IsAdmissibleGrammar 0 γ ∧
      ∀ r : ℝ, 0 ≤ r → ¬ ∃ x : Fin 1 → ℝ, 0 ≤ x ∧
        (HeightStartWitness.graph 2).rungOp γ (HeightStartWitness.graph 2).equalShares r x = x := by
  intro γ hγ
  refine ⟨⟨fun R => ?_, fun R => ?_, hγ.isActiveCharge 0⟩, ?_⟩
  · rw [Subsingleton.elim R 0]
    exact CountFlow.UsedReaches.refl
  · exact IsProductive.step (0 : Fin 2) fun S hS => (hS (by simp)).elim
  · rintro r hr ⟨x, hx, hfix⟩
    have hu : ∀ p : Fin 2, 0 < (HeightStartWitness.graph 2).prodCharge γ x (R := 0) p :=
      (HeightStartWitness.graph 2).prodChargeFun_pos_of_nonneg hγ hx 0
    have h := congrFun hfix 0
    rw [rungOp_equalShares_eq_lehmerOf _ r hu] at h
    have hmono := lehmerOf_mono_index hu hr
    have h0 : (lehmerOf 0 fun p : Fin 2 => (HeightStartWitness.graph 2).prodCharge γ x (R := 0) p)
        = (γ 0 0 + (γ 0 1 + 2 * x 0)) / 2 := by
      simp [lehmerOf, Fin.sum_univ_two, prodCharge]
    have := hγ 0 0
    have := hγ 0 1
    have := hx 0
    linarith

end Skeleton

end PricedGrammars
