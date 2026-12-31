/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DominantComponentPressure
public import PricedGrammars.DerivationLaw.Census.ReturnRateCeiling
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.ExpGrowth
import PricedGrammars.DerivationLaw.Census.ComponentPressureRuleFree
import PricedGrammars.DerivationLaw.Census.NonRigidReturnStrict
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.Estimation.CountDivergenceProjection

/-!
# The order-one gap fails only through rigid components

At proper, strictly positive, subcritical rows `P` on a productive grammar, read the
per-node rate `ln(u)/ν` of a completed return (the product of the rows over its production nodes,
over its size). Three facts tie it to the pressure `𝒫` and to the order-one gap
`gap₁ = 𝒫_s(1) − lim_{β→∞} 𝒫_s(β)/β`:

* **a ceiling on the slope**: the asymptotic slope from `s` is at most the largest per-node rate
  of the short completed returns of the components reached from `s` — a maximum over finitely many
  rates, attained;
* **a non-rigid component is strictly faster than its returns**: at a cyclic component that is not
  rigid, the component pressure at order one is strictly above the supremum of the per-node rates of
  its completed returns;
* **the floor** (`PricedGrammars.DerivationLaw.Census.PerNodeRateFloor`): every reachable
  per-node rate is at
  most `𝒫_s(1)` and at most the slope.

Together: the gap is `0` exactly when some completed return of positive size of a reachable
*rigid* component turns at the rate `𝒫_s(1)`; otherwise it is positive — in particular whenever no
reachable cyclic component is rigid.

## Main definitions

* `Skeleton.hangingComponents` — a cyclic component together with the components of the rules
  reached from its hanging targets.

## Main results

* `Skeleton.heaviestPerNodeRate_lt_componentPressure` — at a non-rigid cyclic component `C`,
  `sup_ρ ln(u_ρ)/|ρ| < 𝒫_C(1)`, the supremum over the completed returns of positive size at the
  rules of `C`, inside `C`. Proper, strictly positive rows, every rule productive.
* `Skeleton.asymptoticSlope_le_of_shortRate` — the asymptotic slope is at most any bound on
  the short per-node rates of the reached components.
* `Skeleton.orderOneGap_eq_zero_iff` — under a cyclic reach, `gap₁ = 0` exactly when some
  reachable rigid component has a completed return of positive size with per-node rate `𝒫_s(1)`.
* `Skeleton.orderOneGap_pos_of_forall_perNodeRate_ne`,
  `Skeleton.orderOneGap_pos_of_forall_not_isRigid` — the gap is positive when no reachable
  rigid component turns at the rate `𝒫_s(1)`, and in particular when no reachable cyclic component
  is rigid.

## Modeling decisions

* **Pricing coordinates.** Rows are the caller's proper, strictly positive, subcritical laws; the
  statements read pressures, the asymptotic slope and per-node rates of completed returns, all
  computed from the given rows.
* **The supremum is compared**: the non-rigid statement bounds the supremum of the per-node
  rates, not each one separately, so the inequality is strict even where no return attains the
  supremum.
* **A cyclic reach** (`¬ IsAcyclicBelow G s`) is assumed wherever the gap is read: without it the
  gap is a junk value.

## Scope

Where the gap is zero, a rigid component attaining `𝒫_s(1)` is shown to exist, not identified. No
rate of convergence and no quantitative size of the gap is given. The statements are about the
order-one gap at a fixed base; nothing is claimed about families of bases.

## Tags

order-one gap, rigid component, per-node rate, completed return, pressure, asymptotic slope
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open BlockLift Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The components hanging below a component -/

/-- **The components hanging below a component**: the component itself and the components of the
rules reached from a hanging target of it. -/
def hangingComponents (G : Skeleton V) (C : Finset V) : Set (Finset V) :=
  {D | D = C ∨ ∃ T', G.IsHangingTarget C T' ∧ ∃ Y, Relation.ReflTransGen (Refs G) T' Y ∧
    component G Y = D}

/-- Each component hanging below a cyclic component is the component of each of its members. -/
theorem component_eq_of_mem_hangingComponents {C : Finset V} (hC : C ∈ cycComponents G) :
    ∀ D ∈ G.hangingComponents C, ∀ Y ∈ D, component G Y = D := by
  rintro D (rfl | ⟨T', -, Y₀, -, rfl⟩) Y hY
  · exact CensusShape.component_eq_of_mem_cycComponents hC hY
  · exact component_eq_of_mem G hY

/-- The components hanging below a component are closed under the components reached from their own
hanging targets. -/
theorem component_mem_hangingComponents {C : Finset V} :
    ∀ D ∈ G.hangingComponents C, ∀ T'', G.IsHangingTarget D T'' →
      ∀ Y, Relation.ReflTransGen (Refs G) T'' Y → component G Y ∈ G.hangingComponents C := by
  rintro D (rfl | ⟨T', hT', Y₀, hY₀, rfl⟩) T'' hT'' Y hY
  · exact Or.inr ⟨T'', hT'', Y, hY, rfl⟩
  · obtain ⟨W, hW, p, -, -, i'', -, -⟩ := hT''
    have hWT : Refs G W T'' := ⟨p, (Fin.pos i'').ne'⟩
    exact Or.inr ⟨T', hT', Y, hY₀.trans ((CensusShape.reflTransGen_of_mem_comp' hW).trans
      ((Relation.ReflTransGen.single hWT).trans hY)), rfl⟩

/-! ### Nonemptiness of the short rates -/

omit [DecidableEq V] in
/-- **A short rate exists** once the family has a completed return of positive size and the ceiling
holds: whenever `M` bounds the short rates of the family, every completed return `ρ` of it has
`ln u_ρ ≤ M |ρ|`. With no short rate that ceiling would hold at every `M`, which no completed return
of positive size allows. -/
theorem shortRateSet_nonempty_of_ceiling {Q : G.ProdFun}
    {𝒟 : Set (Finset V)} {B : ℕ}
    (hceil : ∀ M : ℝ, (∀ r ∈ G.shortRateSet Q 𝒟 B, r ≤ M) →
      ∀ D ∈ 𝒟, ∀ Y ∈ D, ∀ ρ : G.CompletedReturn D Y,
        Real.log (Fragment.nodeProd Q ρ.toFragment) ≤ M * ρ.size)
    {D : Finset V} (hD : D ∈ 𝒟) {Y : V} (hY : Y ∈ D) (ρ : G.CompletedReturn D Y)
    (hρ : 0 < ρ.size) : (G.shortRateSet Q 𝒟 B).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hν : (0 : ℝ) < ρ.size := by exact_mod_cast hρ
  set M := (Real.log (Fragment.nodeProd Q ρ.toFragment) - 1) / ρ.size
  have h := hceil M (by rw [hemp]; simp) D hD Y hY ρ
  have : M * ρ.size = Real.log (Fragment.nodeProd Q ρ.toFragment) - 1 := by
    simp only [M]
    field_simp
  linarith

/-- A cyclic component carries a completed return of positive size at each of its rules, once every
rule is productive. -/
theorem exists_pos_completedReturn_of_mem_cycComponents (hG : G.Productive) {C : Finset V}
    (hC : C ∈ cycComponents G) {R : V} (hR : R ∈ C) : ∃ ρ : G.CompletedReturn C R, 0 < ρ.size := by
  obtain ⟨l, hl⟩ := exists_completedRun_of_transGen (someDeriv hG)
    (transGen_stepsWithin_self hC hR)
  exact ⟨l.toCompletedReturn, hl⟩

/-! ### A non-rigid component is strictly faster than its returns -/

/-- **A non-rigid component is strictly faster than its returns.** At proper, strictly positive rows
on a productive grammar, at a cyclic component `C` that is not rigid, the supremum of the
per-node rates of the completed returns of positive size at the rules of `C`, inside `C`, is
strictly below the component pressure `𝒫_C(1)`. -/
theorem heaviestPerNodeRate_lt_componentPressure (hG : G.Productive)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (C : G.CycComponent)
    (hnr : ¬ IsRigid G C.1) : G.heaviestPerNodeRate Q C.1 < G.componentPressure Q C 1 := by
  obtain ⟨C, hC⟩ := C
  simp only at hnr ⊢
  set B := Fintype.card V * runStepBound G
  set 𝒟 := G.hangingComponents C
  have hceil := fun (M : ℝ) (hM : ∀ r ∈ G.shortRateSet Q 𝒟 B, r ≤ M) =>
    log_nodeProd_le_of_shortRate hG hQ 𝒟 (component_eq_of_mem_hangingComponents hC)
      component_mem_hangingComponents hM
  have hfin := shortRateSet_finite (G := G) Q 𝒟 B
  obtain ⟨R₀, hR₀⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC
  obtain ⟨ρ₀, hρ₀⟩ := exists_pos_completedReturn_of_mem_cycComponents hG hC hR₀
  have hne := shortRateSet_nonempty_of_ceiling hceil (Or.inl rfl) hR₀ ρ₀ hρ₀
  set M := sSup (G.shortRateSet Q 𝒟 B)
  have hM : ∀ r ∈ G.shortRateSet Q 𝒟 B, r ≤ M := fun r hr => le_csSup hfin.bddAbove hr
  have hcl := hceil M hM
  -- the supremum of the rates is at most the ceiling
  have hsup : G.heaviestPerNodeRate Q C ≤ (M : EReal) := by
    refine iSup₂_le fun R hR => iSup_le fun ρ => iSup_le fun hρ => ?_
    have h := hcl C (Or.inl rfl) R hR ρ
    have hν : (0 : ℝ) < ρ.size := by exact_mod_cast hρ
    refine EReal.coe_le_coe_iff.2 ?_
    rw [CompletedReturn.perNodeRate, div_le_iff₀ hν]
    linarith
  -- the ceiling is attained by a short return
  obtain ⟨D, hD, X, hX, σ, hσ, -, hσM⟩ := hne.csSup_mem hfin
  have hpW : ∀ W ∈ C, G.pressure Q W 1 = G.componentPressure Q ⟨C, hC⟩ 1 := fun W hW =>
    (pressure_eq_componentPressure hQ ((absorbing_iff_productive G).2 hG) ⟨C, hC⟩ 1 hW)
  refine lt_of_le_of_lt hsup ?_
  change ((sSup (G.shortRateSet Q 𝒟 B) : ℝ) : EReal) < _
  rw [← hσM]
  by_cases hE : G.EntersTwice C
  · -- a branching component
    obtain ⟨W, hW, hWX⟩ : ∃ W ∈ C, Relation.ReflTransGen (Refs G) W X := by
      rcases hD with rfl | ⟨T', ⟨W, hW, p, -, -, i', -, -⟩, Y, hY, rfl⟩
      · exact ⟨X, hX, .refl⟩
      · exact ⟨W, hW, (Relation.ReflTransGen.single (⟨p, (Fin.pos i').ne'⟩ : Refs G W T')).trans
          (hY.trans (CensusShape.reflTransGen_of_mem_comp' hX))⟩
    rw [← hpW W hW]
    exact perNodeRate_lt_pressure_of_entersTwice hG hQp hQ hC hE hW hWX σ hσ
  · rcases hD with rfl | ⟨T', hT', Y, hY, rfl⟩
    · rw [← hpW X hX]
      exact perNodeRate_lt_pressure_of_not_isRigid hG hQp hQ hC hnr hE hX σ hσ
    · obtain ⟨W, hW, h⟩ := perNodeRate_lt_pressure_of_isHangingTarget hG hQp hQ hC hE hT'
        (hY.trans (CensusShape.reflTransGen_of_mem_comp' hX)) σ hσ
      rw [← hpW W hW]
      exact h

/-! ### A ceiling on the asymptotic slope -/

/-- **The asymptotic slope is at most any bound on the short rates of the reached components.** At
proper, strictly positive, subcritical rows on a productive grammar with a cyclic reach
from `s`, if every completed return of positive size at most `card V · runStepBound G` at a rule
of a component reached from `s`, inside it, turns at a rate at most `M`, the asymptotic slope from
`s` is at most `M`. -/
theorem asymptoticSlope_le_of_shortRate (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hcyc : ¬ IsAcyclicBelow G s) {M : ℝ}
    (hM : ∀ r ∈ G.shortRateSet Q (G.reachedComponents s) (Fintype.card V * runStepBound G),
      r ≤ M) : G.asymptoticSlope Q s ≤ M := by
  have : Nonempty ((R : V) × G.Production R) := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))
    exact ⟨⟨s, p⟩⟩
  have hdr := isDrawnRows_of_laws hQp hQ hQsub
  set K := |M| * (repeatFreeBound G (Fintype.card V) : ℝ)
  have hτ := log_prob_le_of_shortRate hG hQp hQ s hM
  -- the pressure at order `β ≥ 1` is at most `(β − 1) M`
  have hP : ∀ β : ℝ, 1 ≤ β → G.realPressure Q s β ≤ (β - 1) * M := by
    intro β hβ
    have hle : G.pressure Q s β ≤ (((β - 1) * M : ℝ) : EReal) := by
      rw [pressure_eq]
      refine ExpGrowth.expGrowthSup_le_of_le_const_mul_exp
        (C := ENNReal.ofReal (Real.exp ((β - 1) * K))) ENNReal.ofReal_ne_top
        (Eventually.of_forall fun n => ?_)
      rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_mul, EReal.exp_coe,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      set c := ENNReal.ofReal (Real.exp ((β - 1) * K + (β - 1) * M * n))
      calc G.strataSum Q s n β
          = ∑' τ : G.Derivation s,
              if DerivationLaw.nodeCount τ = n then ENNReal.ofReal (τ.prob Q) ^ β
              else 0 := G.strataSum_eq Q s n β
        _ ≤ ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) * c := by
            refine ENNReal.tsum_le_tsum fun τ => ?_
            split_ifs with hn
            · have hp0 := RootConditioning.prob_pos hQ τ
              have hlog := hτ τ
              rw [hn] at hlog
              rw [ENNReal.ofReal_rpow_of_pos hp0, ← ENNReal.ofReal_mul hp0.le]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpb : τ.prob Q ^ β = τ.prob Q * τ.prob Q ^ (β - 1) := by
                rw [← Real.rpow_one_add' hp0.le (by linarith)]
                ring_nf
              rw [hpb]
              refine mul_le_mul_of_nonneg_left ?_ hp0.le
              rw [Real.rpow_def_of_pos hp0]
              refine Real.exp_le_exp.2 ?_
              have h1 : 0 ≤ β - 1 := by linarith
              nlinarith
            · exact bot_le
        _ = (∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q)) * c := ENNReal.tsum_mul_right
        _ ≤ 1 * c := by gcongr; exact tsum_ofReal_prob_le_one hQp s
        _ = c := one_mul _
    have hbot := pressure_ne_bot_of_not_isAcyclicBelow hdr hcyc β
    rw [realPressure_apply]
    have hne := pressure_ne_top_of_isDrawnRows hdr s β
    lift G.pressure Q s β to ℝ using ⟨hne, hbot⟩ with x hx
    exact EReal.coe_le_coe_iff.1 hle
  have hlim := tendsto_asymptoticSlope_of_isProperLaw hQp hQ hQsub hcyc
  have hbound : Tendsto (fun β : ℝ => M - M / β) atTop (𝓝 M) := by
    have h := (tendsto_const_nhds (x := M)).sub ((tendsto_const_nhds (x := M)).div_atTop
      (tendsto_id (α := ℝ)))
    rwa [sub_zero] at h
  refine le_of_tendsto_of_tendsto hlim hbound ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
  have hβ0 : 0 < β := by linarith
  rw [div_le_iff₀ hβ0]
  have := hP β hβ
  have : (M - M / β) * β = (β - 1) * M := by field_simp
  linarith

/-! ### The zero-gap criterion -/

/-- A completed return of positive size inside the component of its rule makes the component
cyclic. -/
theorem mem_cycComponents_of_pos {X : V} {D : Finset V} (hD : component G X = D)
    (σ : G.CompletedReturn D X) (hσ : 0 < σ.size) : D ∈ cycComponents G := by
  subst hD
  refine (mem_cycComponents G _).2 ⟨X, ?_, rfl⟩
  rintro ⟨hsing, hnref⟩
  obtain ⟨β, u, hs, hpm⟩ := σ
  cases β with
  | hole _ => exact absurd hσ (by simp [CompletedReturn.size])
  | node p ch =>
      obtain ⟨T, i, u'⟩ := u
      have hT : T ∈ component G X := hpm T (List.mem_cons_of_mem _ (Fragment.root_mem_pathRules _
          _))
      rw [hsing, Finset.mem_singleton] at hT
      subst hT
      exact hnref ⟨p, (Fin.pos i).ne'⟩

/-- **The zero-gap criterion.** At proper, strictly positive, subcritical rows on a
productive grammar with a cyclic reach from `s`, the order-one gap vanishes exactly when some rigid
component reached from `s` has a completed return of positive size, inside it, whose per-node rate
is `𝒫_s(1)`. -/
theorem orderOneGap_eq_zero_iff (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hcyc : ¬ IsAcyclicBelow G s) :
    G.orderOneGap Q s = 0 ↔
      ∃ C : Finset V, IsRigid G C ∧ (∃ R' ∈ C, R' ∈ Condensation.downClosure G s) ∧
        ∃ R ∈ C, ∃ ρ : G.CompletedReturn C R, 0 < ρ.size ∧
          (ρ.perNodeRate Q : EReal) = G.pressure Q s 1 := by
  constructor
  · intro hgap
    have : Nonempty ((R : V) × G.Production R) := by
      obtain ⟨p⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero s))
      exact ⟨⟨s, p⟩⟩
    have hdr := isDrawnRows_of_laws hQp hQ hQsub
    have hfin := shortRateSet_finite (G := G) Q (G.reachedComponents s)
      (Fintype.card V * runStepBound G)
    have hne :
        (G.shortRateSet Q (G.reachedComponents s) (Fintype.card V * runStepBound G)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h := asymptoticSlope_le_of_shortRate hG hQp hQ hQsub hcyc
        (M := G.asymptoticSlope Q s - 1) (fun r hr => by rw [hemp] at hr; exact absurd hr id)
      linarith
    have hM : ∀ r ∈ G.shortRateSet Q (G.reachedComponents s) (Fintype.card V * runStepBound G),
        r ≤ sSup (G.shortRateSet Q (G.reachedComponents s) (Fintype.card V * runStepBound G)) :=
      fun r hr => le_csSup hfin.bddAbove hr
    have hslope := asymptoticSlope_le_of_shortRate hG hQp hQ hQsub hcyc hM
    obtain ⟨D, ⟨Y, hYs, rfl⟩, X, hX, σ, hσ, -, hσM⟩ := hne.csSup_mem hfin
    have hDc := mem_cycComponents_of_pos (component_eq_of_mem G hX) σ hσ
    have hreach : ∃ R' ∈ component G Y, R' ∈ Condensation.downClosure G s := ⟨Y, mem_component_self
        G Y, hYs⟩
    have hfloor := perNodeRate_le_pressure_of_reach hG hQ hDc hreach hX σ hσ
    have hbot := pressure_ne_bot_of_not_isAcyclicBelow hdr hcyc 1
    have htop := pressure_ne_top_of_isDrawnRows hdr s 1
    have hgap' : G.realPressure Q s 1 = G.asymptoticSlope Q s := by
      rw [orderOneGap_eq] at hgap
      linarith
    have heq : (σ.perNodeRate Q : EReal) = G.pressure Q s 1 := by
      have hr : G.realPressure Q s 1 ≤ σ.perNodeRate Q := by
        rw [hgap', hσM]
        exact hslope
      rw [realPressure_apply] at hr
      lift G.pressure Q s 1 to ℝ using ⟨htop, hbot⟩ with x hx
      have := EReal.coe_le_coe_iff.1 hfloor
      simp only [EReal.toReal_coe] at hr
      exact_mod_cast le_antisymm this hr
    by_cases hrig : IsRigid G (component G Y)
    · exact ⟨component G Y, hrig, hreach, X, hX, σ, hσ, heq⟩
    · exfalso
      have hlt := heaviestPerNodeRate_lt_componentPressure hG hQp hQ ⟨component G Y, hDc⟩ hrig
      have hle1 : (σ.perNodeRate Q : EReal) ≤ G.heaviestPerNodeRate Q (component G Y) :=
        le_iSup₂_of_le X hX (le_iSup_of_le σ (le_iSup_of_le hσ le_rfl))
      have hle2 := componentPressure_le_pressure hQ ((absorbing_iff_productive G).2 hG)
        (C := ⟨component G Y, hDc⟩) hreach 1
      exact absurd heq (ne_of_lt ((hle1.trans_lt hlt).trans_le hle2))
  · rintro ⟨C, hrig, hreach, R, hR, ρ, hρ, heq⟩
    exact orderOneGap_eq_zero_of_perNodeRate_eq hG hQp hQ hQsub hcyc hrig.1 hreach hR ρ hρ heq

/-- **A positive gap.** At proper, strictly positive, subcritical rows on a productive
grammar with a cyclic reach from `s`: if no completed return of positive size of a rigid component
reached from `s` turns at the rate `𝒫_s(1)`, the order-one gap is positive. -/
theorem orderOneGap_pos_of_forall_perNodeRate_ne (hG : G.Productive)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) {s : V} (hcyc : ¬ IsAcyclicBelow G s)
    (h : ∀ C : Finset V, IsRigid G C → (∃ R' ∈ C, R' ∈ Condensation.downClosure G s) →
      ∀ R ∈ C, ∀ ρ : G.CompletedReturn C R, 0 < ρ.size →
        (ρ.perNodeRate Q : EReal) ≠ G.pressure Q s 1) :
    0 < G.orderOneGap Q s := by
  have hnn := orderOneGap_nonneg hQp hQ hQsub hcyc
  refine lt_of_le_of_ne hnn fun h0 => ?_
  obtain ⟨C, hrig, hreach, R, hR, ρ, hρ, heq⟩ :=
    (orderOneGap_eq_zero_iff hG hQp hQ hQsub hcyc).1 h0.symm
  exact h C hrig hreach R hR ρ hρ heq

/-- **A positive gap without rigid components.** At proper, strictly positive, subcritical rows on a
productive grammar with a cyclic reach from `s`, the order-one gap is positive when no
cyclic component reached from `s` is rigid. -/
theorem orderOneGap_pos_of_forall_not_isRigid (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hcyc : ¬ IsAcyclicBelow G s)
    (h : ∀ C ∈ cycComponents G, (∃ R' ∈ C, R' ∈ Condensation.downClosure G s) → ¬ IsRigid G C) :
    0 < G.orderOneGap Q s :=
  orderOneGap_pos_of_forall_perNodeRate_ne hG hQp hQ hQsub hcyc
    fun C hrig hreach => absurd hrig (h C hrig.1 hreach)

end Skeleton

end PricedGrammars
