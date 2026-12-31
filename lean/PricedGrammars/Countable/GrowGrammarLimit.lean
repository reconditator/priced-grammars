/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammar
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LeastFixedPoint
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Order.Filter.ENNReal
import PricedGrammars.Classical.Analysis.ENNRealLimitSeries
import PricedGrammars.Classical.NonnegKernel.ConvergenceNormSemicontinuity
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.ProductiveRestrictionDerivations
import PricedGrammars.Countable.SolvedChargeComparison

/-!
# The limit of the grow grammars is the solved charge

On a productive countable skeleton (finitely or countably many productions at every rule) with a
charge floor, at a share profile `sp`, the least fixed point of the grow grammar `G^{≤K}` under KEEP
at its start copy `(s, 0)` tends to the least fixed point `x(s) = Γ̄_sp(s)` of `G` as the cap `K`
grows. Equivalently (`chargedLfp_growGrammar`) the grow values `z_n` tend to `x` at every rule.

## Main results

* `CountableSkeleton.exists_forall_isGrowKept_of_finite`,
  `CountableSkeleton.exists_not_isGrowKept_of_unbounded` — on a productive skeleton a rule with
  finitely many productions is full from some level on; a rule whose children have unbounded
  productive depth is full at no level.
* `CountableSkeleton.growValue_le_structuralBound` — `z_n(R) ≤ bnd_sp(R)` once `n` is at least
  the productive depth of `R`; any charge, unnormalised shares summing to at most one.
* `CountableSkeleton.isSupersolution_liminf_growValue`,
  `CountableSkeleton.isSubsolution_limsup_growValue` — on a productive skeleton at a share profile,
  `limsup z_n` is a subsolution of the charged operator at `sp` at every charge, and `liminf z_n`
  a supersolution under a positive rule floor.
* `CountableSkeleton.chargedLfp_le_liminf_growValue`,
  `CountableSkeleton.chargedPhiAtShares_eq_of_tendsto_growValue` — so under a positive rule floor
  `Γ̄_sp ≤ liminf z_n`, and where the grow values converge at every rule their limit is a fixed
  point.
* `CountableSkeleton.tendsto_growValue` — `z_n(R) → Γ̄_sp(R)` at every rule. This bullet and the
  three below assume a productive skeleton, a charge floor and a share profile.
* `CountableSkeleton.tendsto_chargedLfp_growGrammar` — the least fixed point of the grow
  grammar at `(s, 0)` tends to `Γ̄_sp(s)` as the cap grows.
* `CountableSkeleton.tendsto_growRow` — the grow grammar's rows tend to the priced law's.
* `CountableSkeleton.growGrammar_limit` — the three limits together. With the escape equation
  `x = y + 𝔥` (`𝔥` the harmonic part) the limit of the grow grammars is the limit of the exact
  depth limits plus the escape.

## Modeling decisions

* **The start copy as a function of the cap.** The start copy `(s, 0)` of `G^{≤K}` exists once
  `K` is at least the productive depth of `s`; the limit is read along those caps (eventually in
  `K`).
* **Fatou in both directions.** The kept shares rescaled to share scale one are at least the
  shares on the kept productions, which gives the subsolution by Fatou's lemma; they are at most
  `sp / S_n` with `S_n → 1`, and `sp_p/γ_p` is summable under the floor, which gives the
  supersolution by the reverse Fatou lemma.

## Scope

The charge floor and productivity are hypotheses. Without productivity the limit can differ from the
least fixed point (a phantom production referencing a rule that is not productive is never kept;
`CountableSkeleton.chargedLfp_renormalizedRestrictedShares_lt`); without a floor the grow values
need not converge (`CountableSkeleton.OscillatingGrowWitness.not_tendsto_growValue_zero`). On the
pass/stop chain `CountableSkeleton.SolvedChargeContinuumWitness.passChain` at the shares
`halfShares`, with `bs ≥ 1` references in the passing production and that of `R_n` charged `c^{−n}`,
`c > 0`, the limit of the grow grammars is the greatest fixed point
(`CountableSkeleton.SolvedChargeContinuumWitness.growGrammar_limit_gfp`), strictly above the least
fixed point for `c > 2·bs` (`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_lt_gfp`). The
rows converge copy by copy; the convergence of the grow grammar's law on derivations (in total
variation) is not stated here, nor that the grow grammar's priced law has expected charge equal to
its least fixed point.

## Tags

countable skeleton, grow grammar, depth limit, KEEP, least fixed point, Fatou
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- Kept at a level means kept at every higher level. -/
theorem IsGrowKept.mono {n n' : ℕ} (h : n ≤ n') {R : V} {p : G.Production R}
    (hp : G.IsGrowKept n p) : G.IsGrowKept n' p :=
  fun S hS => ⟨(hp S hS).1, (hp S hS).2.trans_le h⟩

/-- On a productive skeleton every production is kept from some level on. -/
theorem exists_isGrowKept (hG : G.Productive) {R : V} (p : G.Production R) :
    ∃ n, G.IsGrowKept n p :=
  ⟨(G.mult R p).support.sup G.depth + 1, fun _ hS =>
    ⟨hG _, Nat.lt_succ_of_le (Finset.le_sup (Finsupp.mem_support_iff.mpr hS))⟩⟩

/-- At shares of share scale at most one the kept share mass is at most one. -/
theorem keptMass_le_one {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : ∀ R, G.shareScale sp R ≤ 1)
    (n : ℕ) (R : V) :
    G.shareScale (G.keptShares sp fun _ => {p | G.IsGrowKept n p}) R ≤ 1 :=
  (shareScale_keptShares_le sp _ R).trans (hsp R)

/-- On a productive skeleton the kept share mass tends to one at a share profile. -/
theorem tendsto_keptMass (hG : G.Productive) {sp : ∀ R, G.Production R → ℝ≥0∞}
    (hsp : G.IsShareProfile sp) (R : V) :
    Tendsto (fun n => G.shareScale (G.keptShares sp fun _ => {p | G.IsGrowKept n p}) R) atTop
      (𝓝 1) := by
  have := tendsto_shareScale_keptShares sp (A := fun n _ => {p | G.IsGrowKept n p})
    (fun _ _ hNN' _ _ hp => IsGrowKept.mono hNN' hp) (fun _ p => exists_isGrowKept hG p) R
  rwa [hsp.2 R] at this

/-- **A rule with finitely many productions is eventually full**: on a productive skeleton, at a
rule with finitely many productions, every production is kept from some level on. -/
theorem exists_forall_isGrowKept_of_finite (hG : G.Productive) (R : V)
    [Finite (G.Production R)] : ∃ N, ∀ n, N ≤ n → ∀ p : G.Production R, G.IsGrowKept n p := by
  choose N hN using fun p : G.Production R => exists_isGrowKept hG p
  have := Fintype.ofFinite (G.Production R)
  exact ⟨Finset.univ.sup N, fun n hn p =>
    (hN p).mono ((Finset.le_sup (Finset.mem_univ p)).trans hn)⟩

/-- **A row whose children have unbounded productive depth is never full**: at every level some
production of the row is not kept. -/
theorem exists_not_isGrowKept_of_unbounded {R : V}
    (h : ∀ N, ∃ (p : G.Production R) (S : V), G.mult R p S ≠ 0 ∧ N ≤ G.depth S) (n : ℕ) :
    ∃ p : G.Production R, ¬ G.IsGrowKept n p := by
  obtain ⟨p, S, hS, hN⟩ := h n
  exact ⟨p, fun hp => absurd (hp S hS).2 (not_lt.mpr hN)⟩

/-- The rescaled kept shares are at least the shares on the kept productions, at shares of share
scale at most one. -/
theorem keptShares_le_growKeptShares {sp : ∀ R, G.Production R → ℝ≥0∞}
    (hsp : ∀ R, G.shareScale sp R ≤ 1) (n : ℕ) (R : V) (p : G.Production R) :
    G.keptShares sp (fun _ => {p | G.IsGrowKept n p}) R p ≤ G.growKeptShares sp n R p := by
  rw [growKeptShares, div_eq_mul_inv]
  exact le_mul_of_one_le_right' (ENNReal.one_le_inv.mpr (keptMass_le_one hsp n R))

/-- The rescaled kept shares are at most the shares over the kept mass. -/
theorem growKeptShares_le (sp : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (R : V)
    (p : G.Production R) :
    G.growKeptShares sp n R p ≤
      sp R p / G.shareScale (G.keptShares sp fun _ => {p | G.IsGrowKept n p}) R :=
  ENNReal.div_le_div_right (keptShares_le sp _ R p) _

/-- **The grow values stay below the structural bound**: `z_n(R) ≤ bnd_sp(R)` once `n` is at least
the productive depth of the productive rule `R`; any charge, unnormalised shares of share scale at
most one. -/
theorem growValue_le_structuralBound (γ : ∀ R, G.Production R → ℝ≥0)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hu : G.IsUnnormalizedShares sp)
    (hsp : ∀ R, G.shareScale sp R ≤ 1) :
    ∀ n (R : V), G.IsProductive R → G.depth R ≤ n →
      G.growValue γ sp n R ≤ G.structuralBound γ sp R
  | 0, R, hR, hd => absurd (G.depth_pos hR) (by omega)
  | n + 1, R, hR, hd => by
    set w := G.witnessProduction hR
    have hw : G.IsGrowKept (n + 1) w := isGrowKept_witnessProduction hR hd
    have hgw : sp R w ≤ G.growKeptShares sp (n + 1) R w := by
      have := keptShares_le_growKeptShares hsp (n + 1) R w
      rwa [keptShares_apply, Set.indicator_of_mem (show w ∈ {p | G.IsGrowKept (n + 1) p}
        from hw)] at this
    have hgw0 : G.growKeptShares sp (n + 1) R w ≠ 0 :=
      ((hu R w).1.trans_le hgw).ne'
    have hgwT : G.growKeptShares sp (n + 1) R w ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (growKeptShares_le sp (n + 1) R w)
      refine ENNReal.div_ne_top (hu R w).2 ?_
      refine ((hu R w).1.trans_le ?_).ne'
      have := ENNReal.le_tsum (f := G.keptShares sp (fun _ => {p | G.IsGrowKept (n + 1) p}) R) w
      rwa [keptShares_apply, Set.indicator_of_mem (show w ∈ {p | G.IsGrowKept (n + 1) p}
        from hw)] at this
    have hpc : G.prodCharge γ (G.growValue γ sp n) w ≤
        G.prodCharge γ (G.structuralBound γ sp) w := by
      unfold prodCharge
      gcongr with S hS
      have := G.witnessProduction_spec hR (Finsupp.mem_support_iff.mp hS)
      exact growValue_le_structuralBound γ hu hsp n S this.1 (by omega)
    rw [growValue_succ, chargedPhiAtShares_apply, structuralBound_of_isProductive γ sp hR]
    calc (∑' p, G.growKeptShares sp (n + 1) R p / G.prodCharge γ (G.growValue γ sp n) p)⁻¹
        ≤ (G.growKeptShares sp (n + 1) R w / G.prodCharge γ (G.growValue γ sp n) w)⁻¹ :=
          ENNReal.inv_le_inv.mpr (ENNReal.le_tsum w)
      _ = G.prodCharge γ (G.growValue γ sp n) w / G.growKeptShares sp (n + 1) R w :=
          ENNReal.inv_div (Or.inr hgwT) (Or.inr hgw0)
      _ ≤ G.prodCharge γ (G.structuralBound γ sp) w / sp R w := ENNReal.div_le_div hpc hgw

/-- The limit superior of the production charges along a sequence of vectors
is at most the production charge at the limit superior. -/
theorem limsup_prodCharge_le (γ : ∀ R, G.Production R → ℝ≥0) (z : ℕ → V → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    limsup (fun n => G.prodCharge γ (z n) p) atTop ≤
      G.prodCharge γ (fun S => limsup (fun n => z n S) atTop) p := by
  unfold prodCharge
  refine (ENNReal.limsup_add_le_nat (fun _ => (γ R p : ℝ≥0∞)) _).trans ?_
  rw [limsup_const]
  gcongr
  refine (ENNReal.limsup_sum_le_sum_limsup _ fun S n => (G.mult R p S : ℝ≥0∞) * z n S).trans ?_
  gcongr with S
  rw [ENNReal.limsup_const_mul_of_ne_top (ENNReal.natCast_ne_top _)]

/-- The production charge at the limit inferior of a sequence of vectors is
at most the limit inferior of the production charges. -/
theorem prodCharge_liminf_le (γ : ∀ R, G.Production R → ℝ≥0) (z : ℕ → V → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    G.prodCharge γ (fun S => liminf (fun n => z n S) atTop) p ≤
      liminf (fun n => G.prodCharge γ (z n) p) atTop := by
  unfold prodCharge
  refine le_trans ?_ (ENNReal.liminf_add_liminf_le (fun _ => (γ R p : ℝ≥0∞)) _)
  rw [liminf_const]
  gcongr
  refine le_trans ?_ (ENNReal.sum_liminf_le_liminf_sum _ fun S n =>
    (G.mult R p S : ℝ≥0∞) * z n S)
  gcongr with S
  exact ENNReal.const_mul_liminf_le _ _

/-- **The limit superior of the grow values is a subsolution** of the charged operator at the share
profile, on a productive skeleton; any charge. -/
theorem isSubsolution_limsup_growValue (hG : G.Productive) (γ : ∀ R, G.Production R → ℝ≥0)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) :
    G.IsSubsolution γ sp fun R => limsup (fun n => G.growValue γ sp n R) atTop := by
  intro R
  change limsup (fun n => G.growValue γ sp n R) atTop ≤ _
  conv_lhs => rw [← limsup_nat_add _ 1]
  simp only [growValue_succ, chargedPhiAtShares_apply]
  rw [← ENNReal.inv_liminf]
  refine ENNReal.inv_le_inv.mpr (le_trans ?_ (ENNReal.tsum_liminf_le_liminf_tsum _))
  refine ENNReal.tsum_le_tsum fun p => ?_
  obtain ⟨N, hN⟩ := exists_isGrowKept hG p
  calc sp R p / G.prodCharge γ (fun S => limsup (fun n => G.growValue γ sp n S) atTop) p
      ≤ sp R p * (limsup (fun n => G.prodCharge γ (G.growValue γ sp n) p) atTop)⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr
        exact limsup_prodCharge_le γ _ p
    _ = sp R p * liminf (fun n => (G.prodCharge γ (G.growValue γ sp n) p)⁻¹) atTop := by
        rw [ENNReal.inv_limsup]
    _ ≤ liminf (fun n => sp R p * (G.prodCharge γ (G.growValue γ sp n) p)⁻¹) atTop :=
        ENNReal.const_mul_liminf_le _ _
    _ ≤ liminf (fun n => G.growKeptShares sp (n + 1) R p /
          G.prodCharge γ (G.growValue γ sp n) p) atTop := by
        refine liminf_le_liminf (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
        rw [div_eq_mul_inv]
        gcongr
        have := keptShares_le_growKeptShares (fun R => (hsp.2 R).le) (n + 1) R p
        rwa [keptShares_apply, Set.indicator_of_mem (show p ∈ {p | G.IsGrowKept (n + 1) p}
          from hN.mono (by omega))] at this

/-- **The limit inferior of the grow values is a supersolution** of the charged operator at the
share profile, on a productive skeleton under a positive rule floor. -/
theorem isSupersolution_liminf_growValue (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0}
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hpos : G.HasPositiveRuleFloor γ sp)
    (hsp : G.IsShareProfile sp) :
    G.IsSupersolution γ sp fun R => liminf (fun n => G.growValue γ sp n R) atTop := by
  intro R
  change G.chargedPhiAtShares γ sp _ R ≤ liminf (fun n => G.growValue γ sp n R) atTop
  conv_rhs => rw [← liminf_nat_add _ 1]
  simp only [growValue_succ, chargedPhiAtShares_apply]
  rw [← ENNReal.inv_limsup]
  refine ENNReal.inv_le_inv.mpr ?_
  set M : ℕ → ℝ≥0∞ := fun n =>
    G.shareScale (G.keptShares sp fun _ => {p | G.IsGrowKept (n + 1) p}) R
  have hM : Tendsto (fun n => (M n)⁻¹) atTop (𝓝 1) := by
    have := ((tendsto_keptMass hG hsp R).comp (tendsto_add_atTop_nat 1)).inv
    rwa [inv_one] at this
  calc limsup (fun n => ∑' p, G.growKeptShares sp (n + 1) R p /
        G.prodCharge γ (G.growValue γ sp n) p) atTop
      ≤ limsup (fun n => (M n)⁻¹ *
          ∑' p, sp R p / G.prodCharge γ (G.growValue γ sp n) p) atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
        simp only
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun p => ?_
        calc G.growKeptShares sp (n + 1) R p / G.prodCharge γ (G.growValue γ sp n) p
            ≤ sp R p / M n / G.prodCharge γ (G.growValue γ sp n) p :=
              ENNReal.div_le_div_right (growKeptShares_le sp (n + 1) R p) _
          _ = (M n)⁻¹ * (sp R p / G.prodCharge γ (G.growValue γ sp n) p) := by
              simp only [div_eq_mul_inv]
              ring
    _ ≤ limsup (fun n => (M n)⁻¹) atTop *
          limsup (fun n => ∑' p, sp R p / G.prodCharge γ (G.growValue γ sp n) p) atTop :=
        ENNReal.limsup_mul_le' (by rw [hM.limsup_eq]; simp) (by rw [hM.limsup_eq]; simp)
    _ = limsup (fun n => ∑' p, sp R p / G.prodCharge γ (G.growValue γ sp n) p) atTop := by
        rw [hM.limsup_eq, one_mul]
    _ ≤ ∑' p, limsup (fun n => sp R p / G.prodCharge γ (G.growValue γ sp n) p) atTop :=
        ENNReal.limsup_tsum_le_tsum_limsup _ (fun p => sp R p / γ R p)
          (fun n p => ENNReal.div_le_div_left (le_prodCharge γ _ p) _) (hpos R)
    _ ≤ ∑' p, sp R p / G.prodCharge γ (fun S => liminf (fun n => G.growValue γ sp n S) atTop) p
        := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        simp only [div_eq_mul_inv]
        rw [ENNReal.limsup_const_mul_of_ne_top (hsp.1 R p).2, ← ENNReal.inv_liminf]
        gcongr
        exact prodCharge_liminf_le γ _ p

/-- **Under a positive rule floor the grow values stay above the least fixed point in the limit**,
on a productive skeleton at a share profile: `Γ̄_sp ≤ liminf z_n` at every rule. -/
theorem chargedLfp_le_liminf_growValue (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0}
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hpos : G.HasPositiveRuleFloor γ sp)
    (hsp : G.IsShareProfile sp) (R : V) :
    G.chargedLfp γ sp R ≤ liminf (fun n => G.growValue γ sp n R) atTop :=
  chargedLfp_le_of_isSupersolution (isSupersolution_liminf_growValue hG hpos hsp) R

/-- **Where the grow values converge their limit is a fixed point**: on a productive skeleton under
a positive rule floor, at a share profile, if `z_n(R) → z(R)` at every rule then `Φ_sp(z) = z`. -/
theorem chargedPhiAtShares_eq_of_tendsto_growValue (hG : G.Productive)
    {γ : ∀ R, G.Production R → ℝ≥0} {sp : ∀ R, G.Production R → ℝ≥0∞}
    (hpos : G.HasPositiveRuleFloor γ sp) (hsp : G.IsShareProfile sp) {z : V → ℝ≥0∞}
    (hz : ∀ R, Tendsto (fun n => G.growValue γ sp n R) atTop (𝓝 (z R))) :
    G.chargedPhiAtShares γ sp z = z := by
  have h1 := isSupersolution_liminf_growValue hG hpos hsp
  have h2 := isSubsolution_limsup_growValue hG γ hsp
  simp only [(hz _).liminf_eq] at h1
  simp only [(hz _).limsup_eq] at h2
  exact le_antisymm h1 h2

/-- **The grow values tend to the solved charge**: on a productive countable skeleton with a
charge floor, at a share profile, `z_n(R) → Γ̄_sp(R)` at every rule. -/
theorem tendsto_growValue (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0}
    (hF : G.HasChargeFloor γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    (R : V) :
    Tendsto (fun n => G.growValue γ sp n R) atTop (𝓝 (G.chargedLfp γ sp R)) := by
  set L : V → ℝ≥0∞ := fun R => liminf (fun n => G.growValue γ sp n R) atTop
  set U : V → ℝ≥0∞ := fun R => limsup (fun n => G.growValue γ sp n R) atTop
  have hxL : G.chargedLfp γ sp ≤ L :=
    chargedLfp_le_liminf_growValue hG
      (hF.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile hsp) hsp
  have hLU : L ≤ U := fun _ => liminf_le_limsup
  have hpos := hF.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile hsp
  have hUb : U ≤ G.structuralBound γ sp := fun S =>
    limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨G.depth S, fun n hn =>
      growValue_le_structuralBound γ hsp.1 (fun R => (hsp.2 R).le) n S (hG S) hn⟩)
  have hUx : U ≤ G.chargedLfp γ sp :=
    le_chargedLfp_of_isSubsolution hF (fun R => (hsp.2 R).le)
      (isSubsolution_limsup_growValue hG γ hsp)
      (fun S => (chargedLfp_pos hpos S).trans_le ((hxL S).trans (hLU S)))
      (isSupersolution_structuralBound γ hsp.1) hUb
      (fun S => (structuralBound_lt_top γ hsp.1 (hG S)).ne)
  exact tendsto_of_liminf_eq_limsup (le_antisymm ((hLU R).trans (hUx R)) (hxL R))
    (le_antisymm (hUx R) ((hxL R).trans (hLU R)))

/-- **The limit of the grow grammars is the solved charge**: on a productive countable skeleton
with a charge floor, at a share profile `sp`, the least fixed point of the grow grammar under KEEP
at its start copy `(s, 0)` tends to `Γ̄_sp(s)` as the cap grows (read at the caps
`depth s + K`, where the start copy exists). -/
theorem tendsto_chargedLfp_growGrammar (hG : G.Productive)
    {γ : ∀ R, G.Production R → ℝ≥0} (hF : G.HasChargeFloor γ) {sp : ∀ R, G.Production R → ℝ≥0∞}
    (hsp : G.IsShareProfile sp) (s : V) :
    Tendsto (fun K => (G.growGrammar (G.depth s + K)).chargedLfp
      (G.growCharge (G.depth s + K) γ) (G.growShares (G.depth s + K) sp)
        ⟨(s, 0), hG s, by simp⟩) atTop (𝓝 (G.chargedLfp γ sp s)) := by
  refine ((tendsto_growValue hG hF hsp s).comp
    (tendsto_atTop_mono (fun K => Nat.le_add_left K (G.depth s)) tendsto_id)).congr fun K => ?_
  rw [chargedLfp_growGrammar]
  rfl

/-- **The rescaled kept shares tend to the shares**: on a productive skeleton, at a share profile,
`sp'_n(p) → sp_p` for every production. -/
theorem tendsto_growKeptShares (hG : G.Productive) {sp : ∀ R, G.Production R → ℝ≥0∞}
    (hsp : G.IsShareProfile sp) (R : V) (p : G.Production R) :
    Tendsto (fun n => G.growKeptShares sp n R p) atTop (𝓝 (sp R p)) := by
  obtain ⟨N, hN⟩ := exists_isGrowKept hG p
  have h := ENNReal.Tendsto.div (tendsto_const_nhds (x := sp R p)) (Or.inr one_ne_zero)
    (tendsto_keptMass hG hsp R) (Or.inl ENNReal.one_ne_top)
  rw [div_one] at h
  refine h.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
  simp only [growKeptShares, keptShares_apply,
    Set.indicator_of_mem (show p ∈ {p | G.IsGrowKept n p} from hN.mono hn)]

/-- The production charges of a production at the grow values tend to the solved charge through
that production, on a productive skeleton with a charge floor, at a share profile. -/
theorem tendsto_prodCharge_growValue (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0}
    (hF : G.HasChargeFloor γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    {R : V} (p : G.Production R) :
    Tendsto (fun n => G.prodCharge γ (G.growValue γ sp n) p) atTop
      (𝓝 (G.prodCharge γ (G.chargedLfp γ sp) p)) := by
  unfold prodCharge
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ =>
    ENNReal.Tendsto.const_mul (tendsto_growValue hG hF hsp S)
      (Or.inr (ENNReal.natCast_ne_top _)))

/-- **The rows of the grow grammar tend to the priced law**: on a productive skeleton with a charge
floor, at a share profile, the probability `sp'_{n+1}(p)·z_{n+1}(R)/γ_{z_n}(p)` that the grow
grammar gives the copy of `p` at a copy of `R` with `n + 1` levels left
(`CountableSkeleton.growGrammar_pricingOutput`) tends to `P_sp(p|R)` as `n` grows. -/
theorem tendsto_growRow (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0}
    (hF : G.HasChargeFloor γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    (R : V) (p : G.Production R) :
    Tendsto (fun n => G.growKeptShares sp (n + 1) R p * G.growValue γ sp (n + 1) R /
        G.prodCharge γ (G.growValue γ sp n) p) atTop
      (𝓝 (G.pricingOutput γ sp (G.chargedLfp γ sp) R p)) := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hsp hF
  obtain ⟨c, hc, hcγ⟩ := hF
  have hpc0 : G.prodCharge γ (G.chargedLfp γ sp) p ≠ 0 :=
    (prodCharge_pos _ (hc.trans_le (hcγ R p))).ne'
  have hpcT : G.prodCharge γ (G.chargedLfp γ sp) p ≠ ⊤ :=
    prodCharge_ne_top γ hx.ne_top p
  have hmul := ENNReal.Tendsto.mul
    ((tendsto_growKeptShares hG hsp R p).comp (tendsto_add_atTop_nat 1))
    (Or.inr (hx.ne_top R))
    ((tendsto_growValue hG ⟨c, hc, hcγ⟩ hsp R).comp (tendsto_add_atTop_nat 1))
    (Or.inr (hsp.1 R p).2)
  exact ENNReal.Tendsto.div hmul (Or.inr hpc0)
    (tendsto_prodCharge_growValue hG ⟨c, hc, hcγ⟩ hsp p) (Or.inl hpcT)

/-- **The limit of the grow grammars is the solved charge; the limit of the exact depth limits is
the priced law's expected charge**. On a productive countable skeleton with a charge floor, at a
share profile `sp`, with `x = Γ̄_sp`: the least fixed point of the grow grammar under KEEP at
`(s, 0)` tends to `x(s)`; its rows tend to those of the priced law `P_sp`; and the expected charge
of `P_sp` conditioned on height at most `K` tends to `y(s) = Γ̄^γ_{P_sp}(s)`. -/
theorem growGrammar_limit (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0}
    (hF : G.HasChargeFloor γ) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    (s : V) :
    Tendsto (fun K => (G.growGrammar (G.depth s + K)).chargedLfp
      (G.growCharge (G.depth s + K) γ) (G.growShares (G.depth s + K) sp)
        ⟨(s, 0), hG s, by simp⟩) atTop (𝓝 (G.chargedLfp γ sp s)) ∧
    (∀ (R : V) (p : G.Production R),
      Tendsto (fun n => G.growKeptShares sp (n + 1) R p * G.growValue γ sp (n + 1) R /
        G.prodCharge γ (G.growValue γ sp n) p) atTop
        (𝓝 (G.pricingOutput γ sp (G.chargedLfp γ sp) R p))) ∧
    Tendsto (fun K => ∑' τ : G.Derivation s,
        (if τ.height ≤ K then G.derivMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) τ
          else 0) / G.heightMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) K s *
          τ.accumulatedCharge γ) atTop
      (𝓝 (G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) s)) :=
  ⟨tendsto_chargedLfp_growGrammar hG hF hsp s, tendsto_growRow hG hF hsp,
    tendsto_heightConditioned_expectedCharge_of_isShareProfile hF hsp s⟩

end CountableSkeleton

end PricedGrammars

end
