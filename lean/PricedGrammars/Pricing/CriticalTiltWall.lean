/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.Estimation.ShrinkMargins
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.LocalReadOffLimits
import PricedGrammars.Pricing.PoleLimit
import PricedGrammars.Pricing.ReducibleWallHull
import PricedGrammars.Pricing.ShareBox
import PricedGrammars.Pricing.SizeBiasedSupport
import PricedGrammars.Pricing.WallDirectionLimits
import PricedGrammars.Pricing.WallDirections
import PricedGrammars.Sweep.CutSkeletonLaw

/-!
# Critical tables on the wall: the size tilts from below

Let `Q` be a proper, strictly positive table of spectral radius one on an admissible grammar. Its
size-tilt rows `Q^{(x)} = sizeTiltRows Q x`, `0 < x < 1`, are safe (proper, strictly positive,
subcritical) and converge to `Q` as `x ↑ 1`; this module follows the share vectors that the chart
reads off `Q^{(x)}` at any positive charge, on either arm (the skeleton chosen by the cut flag), and
records the wall points the size-biased share vectors define.

## Main results

* `Skeleton.exists_sizeBiasedShares_pos`, `Skeleton.isKeptSet_ite_supportMask_sizeBiasedShares` —
  at a strictly positive table and a cyclic component `C`, every rule of `C` has a production of
  positive size-biased share, so the support of `m^sb_C(Q)` at the rules of `C`, with every
  production elsewhere, is a kept set.
* `Skeleton.not_productive_maskSub_ite_supportMask_sizeBiasedShares` — at a strictly positive
  table and a cyclic component `C`, keeping the support of `m^sb_C(Q)` at the rules of `C` and
  every production elsewhere leaves a skeleton that is not productive.
* `Skeleton.cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical` — at a rule from which no
  critical component is reachable, the reachable blocks are subcritical and the share vectors of
  the tilts converge to the read-off of `Q`.
* `Skeleton.cutIf_wallDirection_limits` — at a rule with exactly one maximal critical component
  `C`: a wall direction exists, the share vectors converge to the wall share in every wall
  direction, and to `m^sb_C(Q)` at the rules of `C`.
* `Skeleton.cutIf_critical_component_root_choice` — at a rule of a critical component the read-off
  at share scale `𝔰` tends to `m^sb_C(Q)` as `𝔰 ↓ 1`, and the share vectors of the tilts divided
  by `n_R` tend to the size-biased production law.
* `Skeleton.isClosedShare_of_mapClusterPt_chartInv` — every limit point of read-off share vectors
  of safe rows is a closed share vector.
* `Skeleton.mem_closure_safe_iff_and_supercritical_nhds` — among proper strictly positive tables,
  the closure of the safe ones is the set of tables of spectral radius at most one, and spectral
  radius above one is an open condition.
* `Skeleton.realRadius_meanMatrix_cutIf` — the cut does not change the spectral radius.

## Modeling decisions

* Critical is `Matrix.realRadius (G.meanMatrix Q) = 1`; a critical component is a cyclic component
  of the skeleton chosen by the cut flag with block radius one; `x ↑ 1` is the filter `𝓝[<] 1`.
* The size tilt is `Skeleton.sizeTiltRows`, read as the law it names; its share vector at the
  charge `γ` is `Skeleton.chartInv γ` of the skeleton chosen by the cut flag. Nothing here forms
  or edits a row.
* The hypotheses on maximal critical components are written out (cyclic component, block radius
  one, reachable, no other such component reaching it).

## Scope

* At a rule for which two or more critical components are maximal the share vectors of the tilts
  are not treated here.
* The tables are strictly positive throughout; the admissible grammar supplies
  productivity and the positive charge.
-/

@[expose] public section

open Filter Topology

open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The support of the size-biased share vector at a rule of its component is nonempty.** At a
strictly positive law and a cyclic component `C`, every rule of `C` has a production of positive
size-biased share: the size-biased production law sums to one there. -/
theorem exists_sizeBiasedShares_pos {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V} (hR : R ∈ C) :
    ∃ p : G.Production R, 0 < G.sizeBiasedShares Q C R p := by
  obtain ⟨p, hp⟩ : ∃ p : G.Production R, G.sizeBiasedLaw Q C R p ≠ 0 := by
    by_contra hall
    push Not at hall
    have := sum_sizeBiasedLaw hQ hC hR
    simp [hall] at this
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨p⟩)
  exact ⟨p, mul_pos hn (lt_of_le_of_ne (sizeBiasedLaw_nonneg hQ hC hR p) (Ne.symm hp))⟩

/-- **The support of the size-biased share vector, kept on its component, is a kept set.** At a
strictly positive law and a cyclic component `C`, the family that keeps the productions of
positive size-biased share at the rules of `C` and every production elsewhere keeps a production
at every rule. -/
theorem isKeptSet_ite_supportMask_sizeBiasedShares {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    G.IsKeptSet fun R => if R ∈ C then G.supportMask (G.sizeBiasedShares Q C) R
      else Finset.univ := by
  intro R
  by_cases hRC : R ∈ C
  · obtain ⟨p, hp⟩ := exists_sizeBiasedShares_pos hQ hC hRC
    exact ⟨p, by simp only [if_pos hRC]; exact (G.mem_supportMask _ p).2 hp⟩
  · obtain ⟨p⟩ := Fintype.card_pos_iff.1
      (Nat.pos_of_ne_zero (Fintype.card_ne_zero (α := G.Production R)))
    exact ⟨p, by simp only [if_neg hRC]; exact Finset.mem_univ p⟩

/-- **The support of the size-biased share vector, kept on its component, is not productive.**
At a strictly positive law and a cyclic component `C`, the restriction of `G` that keeps the
productions of positive size-biased share at the rules of `C` and every production elsewhere (a
kept set, `Skeleton.isKeptSet_ite_supportMask_sizeBiasedShares`) has an unproductive rule: no
rule of `C` finishes. -/
theorem not_productive_maskSub_ite_supportMask_sizeBiasedShares {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    ¬ (G.maskSub ⟨fun R => if R ∈ C then G.supportMask (G.sizeBiasedShares Q C) R
      else Finset.univ, isKeptSet_ite_supportMask_sizeBiasedShares hQ hC⟩).Productive := by
  obtain ⟨R₀, hR₀⟩ := PoweredComponent.nonempty_of_mem_cycComponents hC
  intro hprod
  have h := hprod R₀
  have hR : R₀ ∈ C := hR₀
  clear hprod hR₀
  induction h with
  | @step R p _ ih =>
    have hp : p.1 ∈ (if R ∈ C then G.supportMask (G.sizeBiasedShares Q C) R
      else Finset.univ) := p.2
    rw [if_pos hR] at hp
    have hpos : 0 < G.sizeBiasedShares Q C R p.1 := (G.mem_supportMask _ p.1).1 hp
    have hne : G.sizeBiasedLaw Q C R p.1 ≠ 0 := fun h0 => by
      simp [sizeBiasedShares, h0] at hpos
    have hstay := (not_congr (sizeBiasedLaw_eq_zero_iff_isExit hQ hC hR p.1)).1 hne
    obtain ⟨S, hS, hm⟩ : ∃ S ∈ Condensation.component G R, G.mult R p.1 S ≠ 0 := by
      by_contra hno
      exact hstay fun h' => hno h'
    rw [CensusShape.component_eq_of_mem_cycComponents hC hR] at hS
    exact ih S hm hS

/-- **Limit points of read-off share vectors of safe laws are closed share vectors.** On a
skeleton, at a positive charge, along any filter on which the rows are eventually
proper, strictly positive and subcritical, every cluster point of the read-off share vectors
`chartInv γ (P t)` is a closed share vector. -/
theorem isClosedShare_of_mapClusterPt_chartInv {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {ι : Type*} {l : Filter ι} {P : ι → G.ProdFun}
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsPositiveLaw (P t) ∧
      G.IsSubcriticalLaw (P t))
    {mbar : G.ProdFun} (h : MapClusterPt mbar l (fun t => G.chartInv γ (P t))) :
    G.IsClosedShare mbar :=
  (G.isClosed_setOf_isClosedShare).mem_of_mapClusterPt h (hsafe.mono fun _ ht =>
    (ChargedChartBijection.isShareVector_chartInv hγ ht.1 ht.2.1 ht.2.2).isClosedShare)

/-- **The size tilts of a proper, strictly positive law of spectral radius at most one are safe on
either arm**, eventually as `x ↑ 1`: proper, strictly positive and subcritical on the skeleton
chosen by the cut flag. Here the grammar is admissible from a start rule `s` at a charge `γ`. -/
theorem eventually_cutIf_sizeTiltRows_safe {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1) :
    ∀ᶠ x in 𝓝[<] (1 : ℝ), (G.cutIf cut).IsProperLaw (G.sizeTiltRows Q x) ∧
      (G.cutIf cut).IsPositiveLaw (G.sizeTiltRows Q x) ∧
      (G.cutIf cut).IsSubcriticalLaw (G.sizeTiltRows Q x) := by
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  obtain ⟨h1, h2, h3⟩ := sizeTiltRows_safe_of_realRadius_le_one hadm.productive hQp hQ
    hρ hx.1 hx.2
  exact ⟨h1, h2, isSubcriticalLaw_cutIf G cut h1.1 h3⟩

/-- **The closure of the safe laws.** On an admissible grammar, a proper strictly positive law
lies in the closure (row by row) of the proper, strictly positive, subcritical laws exactly when
its mean matrix has spectral radius at most one; and a law of spectral radius above one has a
neighbourhood of laws all of spectral radius above one. -/
theorem mem_closure_safe_iff_and_supercritical_nhds {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) :
    (∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsPositiveLaw Q →
      (Q ∈ closure {P : G.ProdFun | G.IsProperLaw P ∧ G.IsPositiveLaw P ∧
          G.IsSubcriticalLaw P} ↔ (G.meanMatrix Q).realRadius ≤ 1)) ∧
    ∀ Q : G.ProdFun, 1 < (G.meanMatrix Q).realRadius →
      ∃ U ∈ 𝓝 Q, ∀ P ∈ U, 1 < (G.meanMatrix P).realRadius := by
  have : Nonempty V := ⟨s⟩
  have hcont : Continuous fun Q : G.ProdFun => (G.meanMatrix Q).realRadius :=
    Matrix.continuous_toReal_spectralRadius_real.comp continuous_meanMatrix
  refine ⟨fun Q hQp hQ => ⟨fun hcl => ?_, fun hρ => ?_⟩, fun Q hQ => ?_⟩
  · have hsub : {P : G.ProdFun | G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P} ⊆
        {P : G.ProdFun | (G.meanMatrix P).realRadius ≤ 1} := fun P hP =>
      ((Matrix.realRadius_lt_one_iff _).2 hP.2.2).le
    exact closure_minimal hsub (isClosed_le hcont continuous_const) hcl
  · refine mem_closure_of_tendsto
      (tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hρ) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact sizeTiltRows_safe_of_realRadius_le_one hadm.productive hQp hQ hρ hx.1 hx.2
  · exact ⟨_, (isOpen_lt continuous_const hcont).mem_nhds hQ, fun P hP => hP⟩

/-- **The skeleton chosen by the cut flag has the spectral radius of `G`** at nonnegative rows:
deleting the references that leave a component does not change the spectral radius. -/
theorem realRadius_meanMatrix_cutIf (cut : Bool) {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) :
    ((G.cutIf cut).meanMatrix Q).realRadius = (G.meanMatrix Q).realRadius := by
  unfold Matrix.realRadius
  rw [ShrinkMargins.spectralRadius_meanMatrix_cutIf G cut hQ]

/-- **No critical component below, at a rule of a critical table: the reachable blocks are
subcritical.** At a strictly positive table `Q` of spectral radius
one, at a rule `R` from which no cyclic component of block radius one of the skeleton chosen by
the cut flag is reachable, every component reachable from `R` there has block radius below one. -/
theorem componentRadius_lt_one_of_not_reach_critical (cut : Bool) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius = 1) {R : V}
    (hR : ∀ C, C ∈ Condensation.cycComponents (G.cutIf cut) ∧
        ((G.cutIf cut).meanMatrix Q).componentRadius C = 1 →
      ¬ ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T)
    (T : V) (hT : Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T) :
    ((G.cutIf cut).meanMatrix Q).componentRadius (Condensation.component (G.cutIf cut) T) < 1 := by
  have hnn : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQ R p).le
  by_cases hac : Condensation.IsAcyclicComponent (G.cutIf cut) T
  · rw [componentRadius_component_eq_zero_of_isAcyclicComponent (G := G.cutIf cut) hnn hac]
    exact one_pos
  · have hle : ((G.cutIf cut).meanMatrix Q).componentRadius
        (Condensation.component (G.cutIf cut) T) ≤ 1 := by
      rw [← hcrit, ← realRadius_meanMatrix_cutIf cut hnn]
      exact Matrix.componentRadius_le_realRadius ((G.cutIf cut).meanMatrix_nonneg hnn) _
    refine lt_of_le_of_ne hle fun h1 => hR _ ⟨(Condensation.mem_cycComponents _ _).2
      ⟨T, hac, rfl⟩, h1⟩ ⟨T, (Condensation.mem_component_iff _ _ _).2 (Or.inl rfl), hT⟩

/-- **No critical component below: the share vectors of the size tilts converge to the read-off.**
On an admissible grammar, at a proper strictly positive table `Q` of spectral radius one, on
either arm, at a rule `R` from which no cyclic component of block radius one is reachable (on the
skeleton chosen by the cut flag): every reachable block is subcritical, and as `x ↑ 1` the
read-off share vectors of the size tilts converge at `R` to the read-off of `Q`. -/
theorem cutIf_tendsto_chartInv_sizeTiltRows_of_not_reach_critical {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1) {R : V}
    (hR : ∀ C, C ∈ Condensation.cycComponents (G.cutIf cut) ∧
        ((G.cutIf cut).meanMatrix Q).componentRadius C = 1 →
      ¬ ∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T) :
    (∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
      ((G.cutIf cut).meanMatrix Q).componentRadius (Condensation.component (G.cutIf cut) T) < 1) ∧
    ∀ p : G.Production R, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p)
      (𝓝[<] 1) (𝓝 ((G.cutIf cut).chartInv γ Q R p)) := by
  have h1 := componentRadius_lt_one_of_not_reach_critical cut hQ hcrit hR
  refine ⟨h1, fun p => ?_⟩
  have hreach : ∀ T ∈ Condensation.downClosure (G.cutIf cut) R,
      Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T := fun T hT => by
    rcases (Condensation.mem_downClosure _ _ _).1 hT with h | h
    · exact h ▸ Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  have hlim := tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hcrit.le
  exact tendsto_chartInv_of_componentRadius_lt_one (G := G.cutIf cut)
    hadm.charge_pos (fun T _ q => hQ T q) (fun T hT => h1 T (hreach T hT))
    (fun T _ q => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim T) q) p

/-- **The size tilts approach the wall at a rule of a critical component**, on either arm: at a
proper strictly positive table `Q` of spectral radius one on an admissible grammar, at every rule of
a cyclic component of block radius one of the skeleton chosen by the cut flag, the read-off share
vectors of the size tilts converge, as `x ↑ 1`, to the size-biased share vector `m^sb_C(Q)` of that
skeleton. -/
theorem cutIf_tendsto_chartInv_sizeTiltRows_sizeBiasedShares {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents (G.cutIf cut))
    (hrad : ((G.cutIf cut).meanMatrix Q).componentRadius C = 1) {R : V} (hR : R ∈ C)
    (p : G.Production R) :
    Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
      (𝓝 ((G.cutIf cut).sizeBiasedShares Q C R p)) := by
  have hlim := tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hρ
  exact tendsto_chartInv_sizeBiasedShares_of_mem (G := G.cutIf cut)
    hadm.charge_pos hC (fun T _ q => hQ T q) hrad
    (fun T _ q => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim T) q)
    ((eventually_cutIf_sizeTiltRows_safe hadm cut hQp hQ hρ).mono fun _ h => ⟨h.1, h.2.2⟩) hR p

/-- **The root choice at a critical component**, on either arm: at a proper strictly positive
table `Q` of spectral radius one on an admissible grammar, at every rule `R` of a cyclic component
`C` of block radius one of the skeleton chosen by the cut flag, the read-off at share scale `𝔰`
tends to `m^sb_C(Q)` as `𝔰 ↓ 1`, and the read-off share vectors of the size tilts, divided by
`n_R`, tend to the size-biased production law `Q^sb_C(·|R)` as `x ↑ 1`. -/
theorem cutIf_critical_component_root_choice {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents (G.cutIf cut) ∧
      ((G.cutIf cut).meanMatrix Q).componentRadius C = 1) :
    ∀ R ∈ C, ∀ p : G.Production R,
      Tendsto (fun σ => (G.cutIf cut).shareScaleReadOff γ σ Q R p) (𝓝[>] 1)
        (𝓝 ((G.cutIf cut).sizeBiasedShares Q C R p)) ∧
      Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p / G.n R) (𝓝[<] 1)
        (𝓝 ((G.cutIf cut).sizeBiasedLaw Q C R p)) := by
  intro R hR p
  have hnn : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQ R p).le
  have hH : ((G.cutIf cut).meanMatrix Q).realRadius = 1 := by
    rw [realRadius_meanMatrix_cutIf cut hnn, hcrit]
  refine ⟨?_, ?_⟩
  · have h := tendsto_shareScaleReadOff_sizeBiasedShares (G.cutIf cut) γ
      hadm.charge_pos Q hQp hQ C hC.1 (by rw [hC.2, hH]) R hR p
    rwa [hH] at h
  · have hn : ((G.cutIf cut).n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ((G.cutIf cut).n_ne_zero R)
    have h := (cutIf_tendsto_chartInv_sizeTiltRows_sizeBiasedShares hadm cut hQp hQ hcrit.le
      hC.1 hC.2 hR p).div_const (G.n R : ℝ)
    have hn' : (G.n R : ℝ) ≠ 0 := hn
    convert h using 2
    rw [show (G.cutIf cut).sizeBiasedShares Q C R p =
      (G.n R : ℝ) * (G.cutIf cut).sizeBiasedLaw Q C R p from rfl]
    field_simp

/-- **One maximal critical component: the wall direction and the wall limit**, on either arm. At a
proper strictly positive table `Q` of spectral radius one on an admissible grammar, at a rule `R`
for which exactly one critical component `C` of the skeleton chosen by the cut flag is maximal: a
wall direction `y` exists (a Perron vector of the block on `C`, zero at the reachable rules that do
not reach `C`, fixed by `M_Q` at the other reachable rules that reach `C`); for every such `y` the
read-off share vectors of the size tilts converge at `R`, as `x ↑ 1`, to the wall share
`n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`; and at the rules of `C` the limit is `m^sb_C(Q)`.

Kept, though the proof does not read it: that `C` is itself maximal. The hypothesis says that `C` is
the maximal critical component `R` reaches, and there is no other; that `C` is maximal follows from
there being no other. -/
theorem cutIf_wallDirection_limits {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius = 1) {R : V} {C : Finset V}
    (hC : ((C ∈ Condensation.cycComponents (G.cutIf cut) ∧
        ((G.cutIf cut).meanMatrix Q).componentRadius C = 1) ∧
      (∃ T ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T) ∧
      ∀ C', (C' ∈ Condensation.cycComponents (G.cutIf cut) ∧
          ((G.cutIf cut).meanMatrix Q).componentRadius C' = 1) →
        (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T) → C' ≠ C →
        ¬ ∃ T ∈ C', ∃ T' ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T T') ∧
      ∀ C', ((C' ∈ Condensation.cycComponents (G.cutIf cut) ∧
          ((G.cutIf cut).meanMatrix Q).componentRadius C' = 1) ∧
        (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T) ∧
        ∀ C'', (C'' ∈ Condensation.cycComponents (G.cutIf cut) ∧
            ((G.cutIf cut).meanMatrix Q).componentRadius C'' = 1) →
          (∃ T ∈ C'', Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T) → C'' ≠ C' →
          ¬ ∃ T ∈ C'', ∃ T' ∈ C',
            Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T T') → C' = C) :
    (∃ y : V → ℝ, (G.cutIf cut).IsRightPerronVectorOn Q C y ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T S) → y T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T S) → T ∉ C →
          y T = ((G.cutIf cut).meanMatrix Q *ᵥ y) T) ∧
    (∀ y : V → ℝ, ((G.cutIf cut).IsRightPerronVectorOn Q C y ∧
      (∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
        ¬ (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T S) → y T = 0) ∧
      ∀ T, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) R T →
        (∃ S ∈ C, Relation.ReflTransGen (Condensation.Refs (G.cutIf cut)) T S) → T ∉ C →
          y T = ((G.cutIf cut).meanMatrix Q *ᵥ y) T) → ∀ p : G.Production R,
      Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
        (𝓝 ((G.cutIf cut).n R * Q R p * (∑ S, ((G.cutIf cut).mult R p S : ℝ) * y S) / y R))) ∧
    (R ∈ C → ∀ p : G.Production R,
      Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
        (𝓝 ((G.cutIf cut).sizeBiasedShares Q C R p))) := by
  have hnn : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQ R p).le
  have hH : ((G.cutIf cut).meanMatrix Q).realRadius = 1 := by
    rw [realRadius_meanMatrix_cutIf cut hnn, hcrit]
  have hle : ∀ T ∈ Condensation.downClosure (G.cutIf cut) R,
      Matrix.componentRadius ((G.cutIf cut).meanMatrix Q)
        (Condensation.component (G.cutIf cut) T) ≤ 1 := fun T _ => by
    rw [← hH]
    exact Matrix.componentRadius_le_realRadius ((G.cutIf cut).meanMatrix_nonneg hnn) _
  have hsub := componentRadius_lt_one_of_unique_maximal (G := G.cutIf cut) hnn hC.2 hle
  have hlim := tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hcrit.le
  refine ⟨exists_wallDirection (G := G.cutIf cut) hC.1.1.1 hC.1.2.1 (fun T _ q => hQ T q) hsub,
    fun y hy p => ?_, fun hR p => cutIf_tendsto_chartInv_sizeTiltRows_sizeBiasedShares hadm cut
      hQp hQ hcrit.le hC.1.1.1 hC.1.1.2 hR p⟩
  exact tendsto_chartInv_wallShare (G := G.cutIf cut) hadm.charge_pos
    hC.1.1.1 hC.1.2.1 (fun T _ q => hQ T q) hC.1.1.2 hsub
    (fun T _ q => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim T) q)
    ((eventually_cutIf_sizeTiltRows_safe hadm cut hQp hQ hcrit.le).mono fun _ h => ⟨h.1, h.2.2⟩)
    hy p

end Skeleton

end PricedGrammars
