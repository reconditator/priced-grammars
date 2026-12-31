/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.ChartCoordinates
public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.Estimation.SolvedChargeTargets
import PricedGrammars.Pricing.ClosedFaceLimits
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Pricing.ShareMixing
import PricedGrammars.Pricing.WallDirectionLimits
import PricedGrammars.Pricing.WallShareSizeBiased

/-!
# Wall limit pairs: what a limit table and its charge direction satisfy at a wall point

Let `G` be an admissible grammar at a start `s` and a charge `γ`, read on either arm (the priced
skeleton `G.cutIf cut`). Along share vectors `m_t` the drawn rows `P_t = G.drawnChart cut γ m_t`
and the directions `Γ̄_t/|Γ̄_t|` of the from-zero solves of the priced skeleton
(`|Γ| = Σ_R Γ(R)`) always have a joint limit point. When the share vectors converge to a closed
share vector `m^cl` (a wall point) whose support mask on the priced skeleton is not productive, the
solved charges diverge, and every limit point `(Q, y)` is a **wall limit pair**: `y ≥ 0`,
`Σ y = 1`, `M_Q y = y` (on the priced skeleton), and at every rule with `y(R) > 0` the wall point
is the wall share `m^cl_p = n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`. Conversely, at such a rule the
rows of `Q` at every production that references a rule where `y` is positive are fixed by
`m^cl` and `y`, and when `y` is a Perron vector of a block of strictly positive `Q` the wall
point there is the size-biased share vector.

## Main results

* `Skeleton.exists_mapClusterPt_drawnChart_direction` — the pairs (drawn rows, direction of the
  solved charges) of every sequence of share vectors have a limit point.
* `Skeleton.wallLimit_identity` — at an unproductive wall point, every limit point `(Q, y)`
  satisfies `y ≥ 0`, `Σ y = 1` and `m^cl_p/n_R·y(R) = Q(p|R)·Σ_S c_p(S)·y(S)` at every production.
* `Skeleton.isWallLimitPair_of_mapClusterPt` — every such limit point is a wall limit pair, and
  `m^cl` vanishes at every production of a rule with `y(R) > 0` that references no rule where
  `y` is positive.
* `Skeleton.eq_div_of_mapClusterPt_wall` — at every rule `R`, at every production of `R`
  referencing a rule where `y` is positive, `Q(p|R) = m^cl_p·y(R)/(n_R·Σ_S c_p(S)·y(S))`.
* `Skeleton.eq_sizeBiasedShares_of_mapClusterPt_wall` — if `Q` is strictly positive and `y` is a
  right Perron vector of the block of `M_Q` on a cyclic component `C` of the priced skeleton and
  vanishes off `C`, then `m^cl = m^sb_C(Q)` at the rules of `C`.

## Modeling decisions

* **Limit points are cluster points** of the pair sequence in `G.ProdFun × (V → ℝ)`; the
  direction of `Γ` is written out as `R ↦ Γ(R)/Σ_S Γ(S)`.
* **The priced skeleton.** The solved charges, the mean matrix `M_Q` and the numbers of references
  `c_p(S)` in the wall share are those of `G.cutIf cut`, the skeleton on which the share map
  `m_p = n_R·P_t(p|R)·Γ̄_t(p)/Γ̄_t(R)` and the fixed point of the approach hold.
* **The wall share** `n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)` is written out; it is read only at rules
  with `y(R) > 0`.

## Scope

* The existence of limit points holds along every sequence of share vectors; the wall-pair
  statements need the approach to a closed share vector whose support mask on the priced skeleton
  is not productive, at an admissible grammar.
* No uniqueness of the limit point is claimed; reducible limit tables are included.
* The size-biased reading asks `Q` strictly positive and `y` a Perron vector of one block that
  vanishes off it.
-/

@[expose] public section

open Filter Topology

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **The pairs have limit points.** At an admissible grammar, on either arm, the pairs (drawn
rows, direction of the from-zero solves of the priced skeleton) of every sequence of
share vectors have a limit point: the rows lie in `[0, 1]` and so do the directions. -/
theorem exists_mapClusterPt_drawnChart_direction (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsShareVector (m t)) :
    ∃ Qy : G.ProdFun × (V → ℝ), MapClusterPt Qy atTop (fun t => (G.drawnChart cut γ (m t),
      fun R => (G.cutIf cut).chargedLfp γ (m t) R /
        ∑ S, (G.cutIf cut).chargedLfp γ (m t) S)) := by
  have hbox : IsCompact ((Set.univ.pi fun R : V => Set.univ.pi fun _ : G.Production R =>
      Set.Icc (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun R => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨Qy, -, hQy⟩ := hbox.exists_mapClusterPt_of_frequently (l := atTop)
    (f := fun t => (G.drawnChart cut γ (m t),
      fun R => (G.cutIf cut).chargedLfp γ (m t) R /
        ∑ S, (G.cutIf cut).chargedLfp γ (m t) S))
    (Frequently.of_forall fun t => by
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_pi, Set.mem_univ, true_implies]
        exact mem_Icc_of_isProperLaw (drawnChart_safe hadm cut (hm t)).1
      · simp only [Set.mem_pi, Set.mem_univ, true_implies]
        intro R
        have hpos : ∀ S, 0 < (G.cutIf cut).chargedLfp γ (m t) S :=
          chargedLfp_pos_of_fixedPoint
            (fun R p => hadm.charge_pos R p) (hm t).isClosedShare
            (G.cutIf_isNonnegFixedPoint_of_chargedLfp_eq s hadm cut (hm t) rfl)
        have hle := Finset.single_le_sum (fun S _ => (hpos S).le) (Finset.mem_univ R)
        exact ⟨div_nonneg (hpos R).le (Finset.sum_nonneg fun S _ => (hpos S).le),
          div_le_one_of_le₀ hle (Finset.sum_nonneg fun S _ => (hpos S).le)⟩)
  exact ⟨Qy, hQy⟩

/-- **The limit identity at an unproductive wall point.** At an admissible grammar, on either
arm, let share vectors converge to a closed share vector `m^cl` whose support mask on the priced
skeleton is not productive. At every limit point `(Q, y)` of the pairs (drawn rows, direction of
the solved charges): `y ≥ 0`, `Σ y = 1`, and `m^cl_p/n_R·y(R) = Q(p|R)·Σ_S c_p(S)·y(S)` at
every production, the numbers of references read on the priced skeleton. -/
theorem wallLimit_identity (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mbar : G.ProdFun}
    (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    {Q : G.ProdFun} {y : V → ℝ}
    (hQy : MapClusterPt (Q, y) atTop (fun t => (G.drawnChart cut γ (m t),
      fun R => (G.cutIf cut).chargedLfp γ (m t) R /
        ∑ S, (G.cutIf cut).chargedLfp γ (m t) S))) :
    (∀ R, 0 ≤ y R) ∧ ∑ R, y R = 1 ∧
      ∀ R (p : G.Production R),
        mbar R p / G.n R * y R = Q R p * ∑ S, ((G.cutIf cut).mult R p S : ℝ) * y S := by
  have : Nonempty V := ⟨s⟩
  set Γ : ℕ → V → ℝ := fun t => (G.cutIf cut).chargedLfp γ (m t) with hΓ
  have hpos : ∀ t R, 0 < Γ t R := fun t =>
    chargedLfp_pos_of_fixedPoint
      (fun R p => hadm.charge_pos R p) (hm t).isClosedShare
      (G.cutIf_isNonnegFixedPoint_of_chargedLfp_eq s hadm cut (hm t) rfl)
  have hsum1 : ∀ t, ∑ R, Γ t R / ∑ S, Γ t S = 1 := fun t => by
    rw [← Finset.sum_div, div_self (Finset.sum_pos (fun S _ => hpos t S)
      ⟨s, Finset.mem_univ s⟩).ne']
  obtain ⟨U, hU, hUlim⟩ := mapClusterPt_iff_ultrafilter.1 hQy
  have hPU : Tendsto (fun t => G.drawnChart cut γ (m t)) (U : Filter ℕ) (𝓝 Q) :=
    (continuous_fst.tendsto _).comp hUlim
  have hyU : Tendsto (fun t R => Γ t R / ∑ S, Γ t S) (U : Filter ℕ) (𝓝 y) :=
    (continuous_snd.tendsto _).comp hUlim
  have hdiv : Tendsto (fun t => ∑ S, Γ t S) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ciSup_le fun R => ?_)
      ((G.cutIf cut).tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub
        (G.cutIf_productive cut hadm.productive) γ
        (fun R p => hadm.charge_pos R p) mbar hmbar (fun t => (hm t).1) hlim hface)
    exact Finset.single_le_sum (f := Γ t) (fun S _ => (hpos t S).le) (Finset.mem_univ R)
  have hres := tendsto_div_n_mul_direction (G := G.cutIf cut) (γ := γ) hPU hyU (hdiv.mono_left hU)
    (Eventually.of_forall hpos)
    (Eventually.of_forall fun t => ((G.shareApportionment s γ hadm cut).1 (m t) (hm t)))
  have hy0 : ∀ R, 0 ≤ y R := fun R =>
    ge_of_tendsto (tendsto_pi_nhds.1 hyU R) (Eventually.of_forall fun t =>
      div_nonneg (hpos t R).le (Finset.sum_nonneg fun S _ => (hpos t S).le))
  refine ⟨hy0, ?_, fun R p => ?_⟩
  · have h := tendsto_finsetSum (s := Finset.univ) fun R _ => tendsto_pi_nhds.1 hyU R
    simp only [hsum1] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  · have h1 : Tendsto (fun t => m t R p / G.n R * (Γ t R / ∑ S, Γ t S)) (U : Filter ℕ)
        (𝓝 (mbar R p / G.n R * y R)) :=
      ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hlim.mono_left hU) R) p).div_const _).mul
        (tendsto_pi_nhds.1 hyU R)
    exact tendsto_nhds_unique h1 (hres R p)

/-- **Every limit point at an unproductive wall point is a wall limit pair.** At an admissible
grammar, on either arm, let share vectors converge to a closed share vector `m^cl` whose support
mask on the priced skeleton is not productive. At every limit point `(Q, y)` of the pairs (drawn
rows, direction of the solved charges): `y ≥ 0`, `Σ y = 1`, `M_Q y = y` on the priced skeleton, and
at every rule with `y(R) > 0` the wall point is the wall share
`m^cl_p = n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`; and `m^cl` vanishes at every production of such a rule
that references no rule where `y` is positive. -/
theorem isWallLimitPair_of_mapClusterPt (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mbar : G.ProdFun} (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    {Q : G.ProdFun} {y : V → ℝ}
    (hQy : MapClusterPt (Q, y) atTop (fun t => (G.drawnChart cut γ (m t),
      fun R => (G.cutIf cut).chargedLfp γ (m t) R /
        ∑ S, (G.cutIf cut).chargedLfp γ (m t) S))) :
    ((∀ R, 0 ≤ y R) ∧ ∑ R, y R = 1 ∧ (G.cutIf cut).meanMatrix Q *ᵥ y = y ∧
      ∀ R, 0 < y R → ∀ p : (G.cutIf cut).Production R,
        mbar R p = (G.cutIf cut).n R * Q R p * (∑ S, ((G.cutIf cut).mult R p S : ℝ) * y S) / y R) ∧
    ∀ R, 0 < y R → ∀ p : G.Production R, (∀ S, (G.cutIf cut).mult R p S ≠ 0 → y S = 0) →
      mbar R p = 0 := by
  obtain ⟨hy0, hy1, hid⟩ := wallLimit_identity hadm cut hmbar hface hm hlim hQy
  have hn : ∀ R, (G.n R : ℝ) ≠ 0 := fun R => Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hwall : ∀ R, 0 < y R → ∀ p : G.Production R,
      mbar R p = (G.cutIf cut).n R * Q R p * (∑ S, ((G.cutIf cut).mult R p S : ℝ) * y S) / y R :=
    fun R hR p => by
      have h := hid R p
      have hn' := hn R
      have hy' := hR.ne'
      change mbar R p = G.n R * Q R p * (∑ S, ((G.cutIf cut).mult R p S : ℝ) * y S) / y R
      rw [mul_assoc, ← h]
      field_simp
  refine ⟨⟨hy0, hy1, ?_, hwall⟩, fun R hR p hp => ?_⟩
  · funext R
    have hsum : ∑ p : G.Production R, mbar R p = G.n R := hmbar.2 R
    change ∑ S, (∑ p : G.Production R, Q R p * ((G.cutIf cut).mult R p S : ℝ)) * y S = y R
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← hid R]
    rw [← Finset.sum_mul, ← Finset.sum_div, hsum, div_self (hn R), one_mul]
  · rw [hwall R hR p, Finset.sum_eq_zero fun S _ => ?_, mul_zero, zero_div]
    by_cases hS : (G.cutIf cut).mult R p S = 0
    · rw [hS, Nat.cast_zero, zero_mul]
    · rw [hp S hS, mul_zero]

/-- **What a wall point and a direction fix.** At an admissible grammar, on either arm, let share
vectors converge to a closed share vector `m^cl` whose support mask on the priced skeleton is not
productive. At a limit point `(Q, y)` of the pairs (drawn rows, direction of the solved charges),
at every rule `R` and every production `p` of it referencing (on the priced skeleton) a rule
where `y` is positive: `Q(p|R) = m^cl_p·y(R)/(n_R·Σ_S c_p(S)·y(S))`. -/
theorem eq_div_of_mapClusterPt_wall (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mbar : G.ProdFun} (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    {Q : G.ProdFun} {y : V → ℝ}
    (hQy : MapClusterPt (Q, y) atTop (fun t => (G.drawnChart cut γ (m t),
      fun R => (G.cutIf cut).chargedLfp γ (m t) R /
        ∑ S, (G.cutIf cut).chargedLfp γ (m t) S))) :
    ∀ R, ∀ p : G.Production R, (∃ S, (G.cutIf cut).mult R p S ≠ 0 ∧ 0 < y S) →
      Q R p = mbar R p * y R / (G.n R * ∑ S, ((G.cutIf cut).mult R p S : ℝ) * y S) := by
  obtain ⟨hy0, -, hid⟩ := wallLimit_identity hadm cut hmbar hface hm hlim hQy
  intro R p ⟨S, hS, hyS⟩
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hpos : 0 < ∑ S, ((G.cutIf cut).mult R p S : ℝ) * y S :=
    Finset.sum_pos' (fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S))
      ⟨S, Finset.mem_univ S, mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hS)) hyS⟩
  have h := hid R p
  rw [eq_div_iff (mul_ne_zero hn hpos.ne')]
  field_simp at h
  linarith

/-- **The size-biased reading of a wall point.** At an admissible grammar, on either arm, let share
vectors converge to a closed share vector `m^cl` whose support mask on the priced skeleton is not
productive. Take a limit point `(Q, y)` of the pairs (drawn rows, direction of the solved charges)
with `Q` strictly positive and `y` a right Perron vector of the block of `M_Q` on a cyclic component
`C` of the priced skeleton that vanishes off `C`. At the rules of `C` the wall point is the
size-biased share vector, `m^cl = m^sb_C(Q)`. -/
theorem eq_sizeBiasedShares_of_mapClusterPt_wall (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mbar : G.ProdFun} (hmbar : G.IsClosedShare mbar)
    (hface : ¬ ((G.cutIf cut).maskSub
      ((G.cutIf cut).supportOf mbar hmbar.2.isKeptSet_supportMask)).Productive)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 mbar))
    {Q : G.ProdFun} {y : V → ℝ}
    (hQy : MapClusterPt (Q, y) atTop (fun t => (G.drawnChart cut γ (m t),
      fun R => (G.cutIf cut).chargedLfp γ (m t) R /
        ∑ S, (G.cutIf cut).chargedLfp γ (m t) S)))
    (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents (G.cutIf cut))
    (hy : (G.cutIf cut).IsRightPerronVectorOn Q C y) (hyC : ∀ R, R ∉ C → y R = 0) :
    ∀ R ∈ C, ∀ p : G.Production R, mbar R p = (G.cutIf cut).sizeBiasedShares Q C R p := by
  obtain ⟨⟨-, -, hMy, hwall⟩, -⟩ := isWallLimitPair_of_mapClusterPt hadm cut hmbar hface hm hlim hQy
  intro R hR p
  rw [hwall R (hy.1 R hR) p]
  exact wallShare_eq_sizeBiasedShares (G := G.cutIf cut) hQ hC hy hyC hMy hR p

end Skeleton

end PricedGrammars
