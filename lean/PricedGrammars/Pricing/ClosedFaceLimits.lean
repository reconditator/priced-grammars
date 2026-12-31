/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.Pricing.MaskShares
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.MaskGatePricing

/-!
# Closed faces of the share simplex at a general charge: the two limit branches and the continuous
  extension

The share vectors of a skeleton form, rule by rule, a simplex `∑_{p ∈ out(R)} m_p = n_R` whose
interior carries the weighted fixed-point theory at a general charge: every statement there needs
`0 < m_p`. This module reads sequences approaching the **boundary** of that simplex at a general
charge `γ`. A boundary point `m^cl ≥ 0` with `∑_p m^cl_p = n_R` kills the productions outside its
support `A = supp(m^cl)`, and the question is what the solutions and the pricing outputs do along an
approach to it.

The answer is governed entirely by the surviving support, through the reduction of the boundary
point to its face (`PricedGrammars.Pricing.MaskGatePricing`): if the face `maskSub hm.support` (the
support as a kept set) is productive, the solutions and pricing outputs along an approach by
positive unnormalised shares converge to the face's own; if it is not, then on a productive skeleton
the largest solved charge diverges along such an approach. On the set of closed share vectors whose
support keeps every rule productive, the face's from-zero solve and the face's pricing extended by
zero are a *continuous extension* of the solution `Γ̄_{γ,m}` and the pricing output `P_{γ,m}`: they
agree with the two on the share vectors and are continuous there (read on that set as a subtype, the
face being formed only where the support is a kept set), the approach being by boundary points as
well as by interior ones.

## Main results

### The two limit branches

* `Skeleton.exists_forall_isSupersolution_of_tendsto_mult` — at a positive charge, above a
  productive face one nonnegative vector is eventually a supersolution of every approaching system,
  a ceiling free of the approach parameter.
* `Skeleton.tendsto_chargedLfp_of_productive_maskSub` — **the continuity branch**,
  stated for any approach whose solutions are fixed points and least supersolutions.
* `Skeleton.tendsto_chart_of_tendsto_chargedLfp` — on a skeleton, the
  pricing output follows the solution.
* `Skeleton.tendsto_chargedLfp_and_chart_of_productive_maskSub` — the branch for an
  approach by unnormalised shares: both the solutions and the pricing outputs converge to the
  face's.
* `Skeleton.tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub` — **the blow-up
  branch**: on a productive skeleton, at a positive charge, along positive unnormalised
  shares converging to a closed share vector whose face is not productive, the largest solved
  charge diverges.
* `Skeleton.exists_tendsto_iSup_chargedLfp_atTop_iff_not_productive_maskSub` — on a productive
  skeleton, at a positive charge, a closed share vector is the limit of share vectors whose largest
  solved charge diverges exactly when its face is not productive.

### The continuous extension

* `Skeleton.tendsto_chargedLfp_and_chart_of_eventually_isClosedShare` — at a
  positive charge, a sequence of closed share vectors with productive
  support, converging to such a point, carries the solutions and the pricing outputs to the limit
  point's.
* `Skeleton.continuousOn_chargedLfp_closedFace`,
  `Skeleton.continuousOn_chart_closedFace` — the from-zero solve and the chart are
  continuous on the set of closed share vectors with productive support.
* `Skeleton.continuousOn_maskChargedLfp_closedFace`,
  `Skeleton.continuousOn_maskLaw_closedFace` — the same for the face's from-zero solve and the
  face's pricing extended by zero, which is how the extension is written: stated as continuity on
  the gated closed share vectors as a subtype (`IsGatedClosedShare`), where the face is formed.
* `Skeleton.extends_continuously_closedFace` — the extension property in one statement: the
  face objects agree with the solution and the chart at every share vector, and both are continuous
  on the closed share vectors with productive support.

## Modeling decisions

* **A general charge, not the step charge.** Every statement is at an arbitrary positive charge
  `γ : G.ProdFun`; the production charge is `prodCharge γ x p = γ_p + ∑_S c_p(S)·x(S)` and the
  operator is `chargedPhiAtShares γ m`. The step charge `1 + cost` is one instance and is never
  assumed.
* **The face's objects are the ones.** The support is `supportMask m^cl`, a kept set at a closed
  share vector (`hm.support`, by `supportOf`), the face is `maskSub hm.support` with charge
  `maskCharge γ hm.support`, the face's share vector is
  `faceMult m^cl = maskSubShares hm.support (faceShares m^cl)`, its from-zero solve is
  `maskChargedLfp` and its pricing output extended by zero is `maskLaw`.
* **The extension is the face's objects.** The extending maps are
  `m^cl ↦ maskChargedLfp γ (supp m^cl) (faceShares m^cl)` and
  `m^cl ↦ maskLaw γ (supp m^cl) (faceShares m^cl)`. Their identification with
  `chargedLfp γ m^cl` and `chart γ m^cl` is the face reduction, and is what makes them
  continuous.
* **Solutions are read through the from-zero solve.** `chargedLfp γ m` is defined at
  every family `m`, including boundary points; the reduction is what turns its junk value there into
  the face's genuine fixed point.
* **The approaching family is not assumed normalized.** In the ceiling and the continuity branch
  the approaching families are only required to be nonnegative and to converge production by
  production (the continuity branch also asks that each from-zero solve be a fixed point and a
  least supersolution), so they cover more sequences than the ones inside the simplex; the branch
  for an approach by unnormalised shares and the blow-up branch take positive unnormalised shares.
  The blow-up branch is stated as divergence of `⨆ R Γ̄(R)` rather than of a single coordinate,
  because the rule carrying the large solved charge may move along the sequence.
* **Continuity is `ContinuousOn` on the set of closed share vectors with productive support**
  (`IsGatedClosedShare`); for the face's objects, which are formed only on that set, it is
  continuity on the set as a subtype, the same statement. The set is not open — the support can
  drop in the limit — so nothing stronger is claimed. The ambient topology is the product topology
  on `∀ R, G.Production R → ℝ`; the production type is finite over a finite rule type, so the
  space is first countable and continuity within the set is tested along sequences.
* **No probability is edited.** Every law appearing here is an output: `chart` and `maskLaw` are
  the pricing of a state, never an input row.

## Scope

* On a productive skeleton, at the boundary points whose support fails to keep every rule productive
  the solution blows up along positive unnormalised shares, and the extension has no value there;
  nothing else is claimed about them.
* No rate of convergence, no modulus of continuity and no differentiability is given; the
  extension is not claimed to be the unique continuous one.
* Nothing is stated at a nonpositive charge, and the probabilistic reading of the face's fixed
  point as an expected charge is not proved here. The continuity statements assume a
  positive charge.
* The general continuity branch assumes the approaching families have their from-zero solves as
  fixed points and least supersolutions; that hypothesis is proved here only in two cases:
  unnormalised shares on a productive skeleton, and closed share vectors with productive support.

## Tags

skeleton, share simplex, closed face, general charge, weighted harmonic mean, fixed point,
continuity, continuous extension, blow-up, pricing

-/

@[expose] public section
section ClosedFaceLimitBranches

open Filter Topology

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### A ceiling free of the approach parameter -/

/-- **A ceiling free of the approach parameter.** Above a productive face one nonnegative vector is
eventually a supersolution of every approaching system: the face's own solve at half the face's
share vector, which the approaching shares eventually dominate on the support. Here `γ` is a
positive charge, the limit `mbar` is a closed share and the approaching shares `m t` are
nonnegative. -/
theorem exists_forall_isSupersolution_of_tendsto_mult (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ)
    (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar)
    (hface : (G.maskSub hmbar.support).Productive) {m : ℕ → G.ProdFun}
    (hm : ∀ t R (p : G.Production R), 0 ≤ m t R p)
    (hmlim : ∀ R (p : G.Production R), Tendsto (fun t => m t R p) atTop (𝓝 (mbar R p))) :
    ∃ (B : V → ℝ) (t₀ : ℕ), (∀ R, 0 ≤ B R) ∧ ∀ t, t₀ ≤ t → G.IsSupersolution γ (m t) B := by
  classical
  have hγ' := G.isPositiveCharge_maskCharge γ hγ hmbar.support
  have hpos : ∀ R (p : (G.maskSub hmbar.support).Production R),
      0 < G.maskSubShares hmbar.support
        (G.maskRestrict hmbar.support fun S q => mbar S q / 2) R p := by
    intro R p
    have hrw : G.maskSubShares hmbar.support
        (G.maskRestrict hmbar.support fun S q => mbar S q / 2) R p
        = G.faceMult mbar hmbar.2.isKeptSet_supportMask R p / 2 := (mul_div_assoc _ _ _).symm
    rw [hrw]
    exact half_pos (G.faceMult_pos mbar _ R p)
  have hBfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hpos hface
  have hev : ∀ᶠ t in atTop,
      ∀ R (p : G.Production R), p ∈ G.supportMask mbar R → mbar R p / 2 ≤ m t R p := by
    rw [eventually_all]
    intro R
    rw [eventually_all]
    intro p
    by_cases hp : p ∈ G.supportMask mbar R
    · have h0 : 0 < mbar R p := (G.mem_supportMask mbar p).mp hp
      have hhalf : mbar R p / 2 < mbar R p := by linarith
      filter_upwards [(hmlim R p).eventually_const_lt hhalf] with t ht using fun _ => ht.le
    · exact Eventually.of_forall fun _ hp' => absurd hp' hp
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hev
  refine ⟨_, t₀, hBfix.1, fun t ht => ⟨hBfix.1, fun S => ?_⟩⟩
  refine le_trans (G.chargedPhiAtShares_le_productionCountKeptPhi γ hγ hmbar.support (hm t)
    (fun R p _ => by have := hmbar.1 R p; linarith) (fun R p hp => ht₀ t ht R p hp)
    (fun R => ?_) hBfix.1 S) ?_
  · obtain ⟨p₀, hp₀⟩ := IsClosedShare.supportMask_nonempty G hmbar
    exact ⟨p₀, hp₀, by have := (G.mem_supportMask mbar p₀).mp hp₀; linarith⟩
  · rw [← G.chargedPhiAtShares_maskSub_maskSubShares_maskRestrict hmbar.support γ
      fun S q => mbar S q / 2]
    exact le_of_eq (hBfix.2 S)

/-! ### The continuity branch -/

/-- **Continuity at a productive face.** If the surviving support keeps every rule productive, the
solutions of the approaching systems converge to the solution at the boundary point — the same limit
along every approach, which is the value a continuous extension to that face takes. The approach is
only required to be nonnegative, to converge production by production, and to have its from-zero
solve as a fixed point and a least supersolution. Here `γ` is a positive charge and the limit `mbar`
is a closed share. -/
theorem tendsto_chargedLfp_of_productive_maskSub (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar)
    (hface : (G.maskSub hmbar.support).Productive) {m : ℕ → G.ProdFun}
    (hm : ∀ t R (p : G.Production R), 0 ≤ m t R p)
    (hfix : ∀ t, G.IsNonnegFixedPoint γ (m t) (G.chargedLfp γ (m t)))
    (hmin : ∀ t (y : V → ℝ), G.IsSupersolution γ (m t) y →
      ∀ R, G.chargedLfp γ (m t) R ≤ y R)
    (hmlim : ∀ R (p : G.Production R), Tendsto (fun t => m t R p) atTop (𝓝 (mbar R p))) :
    Tendsto (fun t => G.chargedLfp γ (m t)) atTop (𝓝 (G.chargedLfp γ mbar)) := by
  obtain ⟨B, t₀, _, hBsup⟩ :=
    G.exists_forall_isSupersolution_of_tendsto_mult γ hγ mbar hmbar hface hm hmlim
  have hkey : Tendsto (fun t =>
      G.chargedLfp γ (m (t + t₀))) atTop (𝓝 (G.chargedLfp γ mbar)) := by
    refine tendsto_of_subseq_tendsto fun ns hns' => ?_
    have hns2 : Tendsto (fun n => ns n + t₀) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right (ns n) t₀) hns'
    obtain ⟨y, ms, hms, hy0, hyfix, hylim⟩ :=
      G.exists_subseq_tendsto_isNonnegFixedPoint γ hγ mbar hmbar
        (m := fun n => m (ns n + t₀)) (Γ := fun n =>
            G.chargedLfp γ (m (ns n + t₀))) (B := B)
        (fun n S => (hfix _).1 S)
        (fun n S => hmin _ B (hBsup _ (Nat.le_add_left t₀ (ns n))) S)
        (fun n R => (hfix _).2 R) (fun R p => (hmlim R p).comp hns2)
    exact ⟨ms,
        (G.chargedLfp_eq_of_isNonnegFixedPoint_of_isClosedShare γ hγ
            mbar hmbar hface
      ⟨hy0, hyfix⟩) ▸ hylim⟩
  exact (Filter.tendsto_add_atTop_iff_nat (f := fun t => G.chargedLfp γ (m t)) t₀).mp hkey

/-- **The continuity branch for an approach by unnormalised shares.** On a skeleton, above a
productive face, the solutions of strictly positive approaching share families converge to the
face's own from-zero solve. Here `γ` is a positive charge and the limit `mbar` is a closed share. -/
theorem tendsto_chargedLfp_maskChargedLfp_of_productive_maskSub
    (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsUnnormalizedShares (m t))
    (hmlim : ∀ R (p : G.Production R), Tendsto (fun t => m t R p) atTop (𝓝 (mbar R p)))
    (hface : (G.maskSub hmbar.support).Productive) :
    Tendsto (fun t => G.chargedLfp γ (m t)) atTop
      (𝓝 (G.maskChargedLfp γ hmbar.support (G.faceShares mbar hmbar.2.isKeptSet_supportMask))) := by
  have hG := G.productive_of_productive_maskSub mbar hmbar hface
  have hfix : ∀ t, G.IsNonnegFixedPoint γ (m t) (G.chargedLfp γ (m t)) := fun t =>
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ (hm t) hG
  rw [G.maskChargedLfp_faceShares_eq_chargedLfp γ mbar _ hmbar.1]
  exact G.tendsto_chargedLfp_of_productive_maskSub γ hγ mbar hmbar hface
    (fun t R p => (hm t R p).le) hfix
    (fun t y hy => ChargedSolveDynamics.le_of_isSupersolution hγ (hm t) (hfix t) hy) hmlim

/-- **The pricing output follows the solution.** If the approaching share families converge to a
nonnegative boundary point and their solutions converge to the solution there, then their pricing
outputs converge to the pricing output there. Here `γ` is a positive charge. -/
theorem tendsto_chart_of_tendsto_chargedLfp (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun) (hmbar : ∀ R (p : G.Production R), 0 ≤ mbar R p)
    {m : ℕ → G.ProdFun}
    (hmlim : ∀ R (p : G.Production R), Tendsto (fun t => m t R p) atTop (𝓝 (mbar R p)))
    (hW : Tendsto (fun t =>
        G.chargedLfp γ (m t)) atTop (𝓝 (G.chargedLfp γ mbar))) :
    Tendsto (fun t => G.chart γ (m t)) atTop (𝓝 (G.chart γ mbar)) := by
  have hWR : ∀ S, Tendsto (fun t => G.chargedLfp γ (m t) S) atTop
      (𝓝 (G.chargedLfp γ mbar S)) := fun S => tendsto_pi_nhds.mp hW S
  have hW0 : ∀ S, 0 ≤ G.chargedLfp γ mbar S :=
    ChargedLfp.chargedLfp_nonneg (fun R p => (hγ R p).le) hmbar
  rw [tendsto_pi_nhds]
  intro R
  rw [tendsto_pi_nhds]
  intro p
  have hc : Tendsto (fun t => G.prodCharge γ (G.chargedLfp γ (m t)) p) atTop
      (𝓝 (G.prodCharge γ (G.chargedLfp γ mbar) p)) := by
    simp only [prodCharge]
    exact Filter.Tendsto.const_add _ (tendsto_finsetSum _ fun S _ => (hWR S).const_mul _)
  have hn : (0 : ℝ) < (G.n R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hden : ((G.n R : ℝ) * G.prodCharge γ (G.chargedLfp γ mbar) p) ≠ 0 :=
    (mul_pos hn (ChargedSolveDynamics.prodCharge_pos hγ hW0 p)).ne'
  have hnum : Tendsto (fun t => m t R p * G.chargedLfp γ (m t) R) atTop
      (𝓝 (mbar R p * G.chargedLfp γ mbar R)) := (hmlim R p).mul (hWR R)
  have hd : Tendsto (fun t => (G.n R : ℝ) * G.prodCharge γ (G.chargedLfp γ (m t)) p) atTop
      (𝓝 ((G.n R : ℝ) * G.prodCharge γ (G.chargedLfp γ mbar) p)) := tendsto_const_nhds.mul
          hc
  exact hnum.div hd hden

/-- **The pricing outputs converge too.** Above a productive face, the pricing of the approaching
systems converges to the face's pricing extended by zero. Here `γ` is a positive charge, every `m t`
is a vector of unnormalised shares, and the limit is a closed share. -/
theorem tendsto_chart_maskLaw_of_productive_maskSub (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsUnnormalizedShares (m t))
    (hmlim : ∀ R (p : G.Production R), Tendsto (fun t => m t R p) atTop (𝓝 (mbar R p)))
    (hface : (G.maskSub hmbar.support).Productive) :
    Tendsto (fun t => G.chart γ (m t)) atTop
      (𝓝 (G.maskLaw γ hmbar.support (G.faceShares mbar hmbar.2.isKeptSet_supportMask))) := by
  have hW :=
      G.tendsto_chargedLfp_maskChargedLfp_of_productive_maskSub γ hγ
          mbar hmbar hm
    hmlim hface
  rw [G.maskChargedLfp_faceShares_eq_chargedLfp γ mbar _ hmbar.1] at hW
  rw [G.maskLaw_faceShares_eq_chart γ mbar _ hmbar.1]
  exact G.tendsto_chart_of_tendsto_chargedLfp γ hγ mbar hmbar.1 hmlim hW

/-- **Both branches of the limit at a productive face**, for an approach by unnormalised shares: the
solutions converge to the face's from-zero solve and the pricing outputs to the face's pricing
extended by zero. Here `γ` is a positive charge and the limit `mbar` is a closed share. -/
theorem tendsto_chargedLfp_and_chart_of_productive_maskSub (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar)
    {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsUnnormalizedShares (m t))
    (hmlim : Tendsto m atTop (𝓝 mbar))
    (hface : (G.maskSub hmbar.support).Productive) :
    Tendsto (fun t => G.chargedLfp γ (m t)) atTop
      (𝓝 (G.maskChargedLfp γ hmbar.support (G.faceShares mbar hmbar.2.isKeptSet_supportMask))) ∧
    Tendsto (fun t => G.chart γ (m t)) atTop
      (𝓝 (G.maskLaw γ hmbar.support (G.faceShares mbar hmbar.2.isKeptSet_supportMask))) := by
  have hpt : ∀ R (p : G.Production R), Tendsto (fun t => m t R p) atTop (𝓝 (mbar R p)) := fun R p =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmlim R) p
  exact ⟨G.tendsto_chargedLfp_maskChargedLfp_of_productive_maskSub γ hγ mbar
      hmbar hm hpt
      hface,
    G.tendsto_chart_maskLaw_of_productive_maskSub γ hγ mbar hmbar hm hpt hface⟩

/-! ### The blow-up branch -/

/-- **Blow-up off a productive face.** On a productive skeleton, along positive unnormalised shares
converging to a closed share vector: if the surviving support fails to keep every rule productive,
the largest solved charge of the approaching systems diverges: no subsequence can stay bounded,
since a bounded one would hand the boundary operator a nonnegative fixed point and so make the face
productive. Here `γ` is a positive charge. -/
theorem tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub
    (hG : G.Productive) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun)
    (hmbar : G.IsClosedShare mbar) {m : ℕ → G.ProdFun} (hm : ∀ t, G.IsUnnormalizedShares (m t))
    (hmlim : Tendsto m atTop (𝓝 mbar))
    (hnp : ¬ (G.maskSub hmbar.support).Productive) :
    Tendsto (fun t => ⨆ R, G.chargedLfp γ (m t) R) atTop atTop := by
  have hpt : ∀ R (p : G.Production R), Tendsto (fun t => m t R p) atTop (𝓝 (mbar R p)) := fun R p =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmlim R) p
  have hfix : ∀ t, G.IsNonnegFixedPoint γ (m t) (G.chargedLfp γ (m t)) := fun t =>
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ (hm t) hG
  rw [tendsto_atTop]
  intro b
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ns, hns', hns''⟩ := extraction_of_frequently_atTop hcon
  have hbd : ∀ n S, G.chargedLfp γ (m (ns n)) S ≤ b := by
    intro n S
    refine le_trans (le_ciSup ?_ S) (le_of_not_ge (hns'' n))
    exact (Set.finite_range fun T => G.chargedLfp γ (m (ns n)) T).bddAbove
  obtain ⟨y, _, _, hy0, hyfix, _⟩ :=
    G.exists_subseq_tendsto_isNonnegFixedPoint γ hγ mbar hmbar
      (m := fun n => m (ns n)) (Γ := fun n => G.chargedLfp γ (m (ns n))) (B := fun _ => b)
      (fun n S => (hfix _).1 S) hbd (fun n R => (hfix _).2 R)
      (fun R p => (hpt R p).comp hns'.tendsto_atTop)
  exact hnp (G.productive_maskSub_of_isNonnegFixedPoint γ hγ mbar hmbar ⟨hy0, hyfix⟩)

/-- **A wall point is a closed share vector whose support is not productive.** On a productive
skeleton, at a positive charge, some sequence of share vectors tends to the closed share vector
`m^cl` with `max_R Γ̄_{γ,m}(R)` leaving every bound exactly when the face of `m^cl` is not
productive. The sequence that shows it is the segment from the equal shares to `m^cl`. -/
theorem exists_tendsto_iSup_chargedLfp_atTop_iff_not_productive_maskSub
    (hG : G.Productive) (γ : G.ProdFun) (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun)
    (hmbar : G.IsClosedShare mbar) :
    (∃ mt : ℕ → G.ProdFun, (∀ t, G.IsShareVector (mt t)) ∧ Tendsto mt atTop (𝓝 mbar) ∧
        Tendsto (fun t => ⨆ R, G.chargedLfp γ (mt t) R) atTop atTop) ↔
      ¬ (G.maskSub hmbar.support).Productive := by
  have hall : ¬ (G.maskSub hmbar.support).Productive →
      ∀ mt : ℕ → G.ProdFun, (∀ t, G.IsUnnormalizedShares (mt t)) → Tendsto mt atTop (𝓝 mbar) →
        Tendsto (fun t => ⨆ R, G.chargedLfp γ (mt t) R) atTop atTop := fun hnp mt hmt hlim =>
    G.tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub hG γ hγ mbar hmbar hmt hlim hnp
  refine ⟨?_, fun hnp => ?_⟩
  · rintro ⟨mt, hmt, hlim, htop⟩ hface
    have hΓ := (G.tendsto_chargedLfp_and_chart_of_productive_maskSub γ hγ mbar hmbar
      (fun t => (hmt t).1) hlim hface).1
    set L := G.maskChargedLfp γ hmbar.support
      (G.faceShares mbar hmbar.2.isKeptSet_supportMask) with hL
    have h1 : ∀ᶠ t in atTop, ∀ R, G.chargedLfp γ (mt t) R < |L R| + 1 := by
      rw [eventually_all]
      intro R
      exact (tendsto_pi_nhds.1 hΓ R).eventually_lt_const
        (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))
    have h2 := htop.eventually_gt_atTop (∑ R, (|L R| + 1))
    obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
    have h0 : ∀ R ∈ (Finset.univ : Finset V), 0 ≤ |L R| + 1 := fun R _ => by positivity
    refine absurd ht2 (not_lt.2 (Real.iSup_le (fun R => ?_) (Finset.sum_nonneg h0)))
    exact (ht1 R).le.trans (Finset.single_le_sum (f := fun R => |L R| + 1) h0 (Finset.mem_univ R))
  · set mt : ℕ → G.ProdFun := fun t R p =>
      mbar R p + (1 / (((t + 1 : ℕ) : ℝ) + 1)) * (1 - mbar R p) with hmtdef
    have hmt : ∀ t, G.IsShareVector (mt t) := fun t => by
      refine ⟨fun R p => ?_, fun R => ?_⟩
      · have hp : (1 : ℝ) < ((t + 1 : ℕ) : ℝ) + 1 := by
          have : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.2 t.succ_pos
          linarith
        have hle : (1 : ℝ) / (((t + 1 : ℕ) : ℝ) + 1) < 1 := (div_lt_one (by linarith)).2 hp
        have h3 : 0 < (1 : ℝ) / (((t + 1 : ℕ) : ℝ) + 1) := by positivity
        have h4 := hmbar.1 R p
        change 0 < mbar R p + _ * (1 - mbar R p)
        nlinarith [mul_nonneg h4 (sub_nonneg.2 hle.le)]
      · have h5 := hmbar.2 R
        have h6 := G.isShareNormalized_one R
        change ∑ p, (mbar R p + _ * (1 - mbar R p)) = _
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h5, h6, sub_self,
          mul_zero, add_zero]
    have hlim : Tendsto mt atTop (𝓝 mbar) := by
      have hs := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
      simpa [hmtdef] using (hs.mul_const (1 - mbar R p)).const_add (mbar R p)
    exact ⟨mt, hmt, hlim, hall hnp mt (fun t => (hmt t).1) hlim⟩

end Skeleton

end PricedGrammars

end ClosedFaceLimitBranches

section ClosedFaceContinuity

open Filter Topology

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **Limits along closed share vectors.** If the approaching families are eventually closed share
vectors with productive support and converge to a closed share vector with productive support, then
both the solutions and the pricing outputs converge to the limit point's. Here `γ` is a positive
charge. -/
theorem tendsto_chargedLfp_and_chart_of_eventually_isClosedShare (γ
    : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (mbar : G.ProdFun) (hmbar : G.IsClosedShare mbar)
    (hface : (G.maskSub hmbar.support).Productive) {m : ℕ → G.ProdFun}
    (hmem : ∀ᶠ t in atTop, G.IsGatedClosedShare (m t))
    (hmlim : ∀ R (p : G.Production R), Tendsto (fun t => m t R p) atTop (𝓝 (mbar R p))) :
    Tendsto (fun t => G.chargedLfp γ (m t)) atTop (𝓝 (G.chargedLfp γ mbar)) ∧
      Tendsto (fun t => G.chart γ (m t)) atTop (𝓝 (G.chart γ mbar)) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hmem
  have hat : ∀ t : ℕ, G.IsGatedClosedShare (m (t + t₀)) :=
    fun t => ht₀ _ (Nat.le_add_left t₀ t)
  have hkey : Tendsto (fun t => G.chargedLfp γ (m (t + t₀))) atTop
      (𝓝 (G.chargedLfp γ mbar)) :=
    G.tendsto_chargedLfp_of_productive_maskSub γ hγ mbar hmbar hface
      (fun t R p => (hat t).nonneg R p)
      (fun t =>
          G.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ _
            ⟨(hat t).nonneg, (hat t).share⟩ (hat t).productive)
      (fun t y hy =>
          G.chargedLfp_le_of_isSupersolution_of_isClosedShare γ hγ _
            ⟨(hat t).nonneg, (hat t).share⟩ (hat t).productive hy)
      (fun R p => (hmlim R p).comp (Filter.tendsto_add_atTop_nat t₀))
  have hW : Tendsto (fun t =>
      G.chargedLfp γ (m t)) atTop (𝓝 (G.chargedLfp γ mbar)) :=
    (Filter.tendsto_add_atTop_iff_nat (f := fun t => G.chargedLfp γ (m t)) t₀).mp hkey
  exact ⟨hW, G.tendsto_chart_of_tendsto_chargedLfp γ hγ mbar hmbar.1 hmlim hW⟩

/-- **The from-zero solve is continuous on the closed share vectors with productive support.** Here
`γ` is a positive charge. -/
theorem continuousOn_chargedLfp_closedFace (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) :
    ContinuousOn (fun mbar : G.ProdFun => G.chargedLfp γ mbar)
      {mbar : G.ProdFun | G.IsGatedClosedShare mbar} := by
  intro mbar hmbar
  have hcg := TopologicalSpace.isCountablyGenerated_nhdsWithin mbar
    {mbar : G.ProdFun | G.IsGatedClosedShare mbar}
  refine Filter.tendsto_iff_seq_tendsto.2 fun u hu => ?_
  rw [tendsto_nhdsWithin_iff] at hu
  exact (G.tendsto_chargedLfp_and_chart_of_eventually_isClosedShare γ hγ mbar
    ⟨hmbar.nonneg, hmbar.share⟩ hmbar.productive hu.2
    fun R p => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu.1 R) p).1

/-- **The chart is continuous on the closed share vectors with productive support.** Here `γ` is a
positive charge. -/
theorem continuousOn_chart_closedFace (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) :
    ContinuousOn (fun mbar : G.ProdFun => G.chart γ mbar)
      {mbar : G.ProdFun | G.IsGatedClosedShare mbar} := by
  intro mbar hmbar
  have hcg := TopologicalSpace.isCountablyGenerated_nhdsWithin mbar
    {mbar : G.ProdFun | G.IsGatedClosedShare mbar}
  refine Filter.tendsto_iff_seq_tendsto.2 fun u hu => ?_
  rw [tendsto_nhdsWithin_iff] at hu
  exact (G.tendsto_chargedLfp_and_chart_of_eventually_isClosedShare γ hγ mbar
    ⟨hmbar.nonneg, hmbar.share⟩ hmbar.productive hu.2
    fun R p => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu.1 R) p).2

/-- **The face's from-zero solve is continuous on the gated closed share vectors** (closed share
vectors with productive support), read on them as a subtype: the face is formed only where the
support is a kept set. Here `γ` is a positive charge. -/
theorem continuousOn_maskChargedLfp_closedFace (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) :
    Continuous (fun mbar : {mbar : G.ProdFun // G.IsGatedClosedShare mbar} =>
        G.maskChargedLfp γ (G.supportOf mbar.1 mbar.2.share.isKeptSet_supportMask)
          (G.faceShares mbar.1 mbar.2.share.isKeptSet_supportMask)) :=
  (continuousOn_iff_continuous_domRestrict.1
    (G.continuousOn_chargedLfp_closedFace γ hγ)).congr
    fun mbar => (G.maskChargedLfp_faceShares_eq_chargedLfp γ mbar.1 _ mbar.2.nonneg).symm

/-- **The face's pricing extended by zero is continuous on the gated closed share vectors** (closed
share vectors with productive support), read on them as a subtype. Here `γ` is a positive charge. -/
theorem continuousOn_maskLaw_closedFace (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) :
    Continuous (fun mbar : {mbar : G.ProdFun // G.IsGatedClosedShare mbar} =>
        G.maskLaw γ (G.supportOf mbar.1 mbar.2.share.isKeptSet_supportMask)
          (G.faceShares mbar.1 mbar.2.share.isKeptSet_supportMask)) :=
  (continuousOn_iff_continuous_domRestrict.1 (G.continuousOn_chart_closedFace γ hγ)).congr
    fun mbar => (G.maskLaw_faceShares_eq_chart γ mbar.1 _ mbar.2.nonneg).symm

/-- **The continuous extension.** The face's from-zero solve and the face's pricing extended by zero
agree with the solution and the chart at every share vector, and both are continuous on the gated
closed share vectors (closed share vectors whose support keeps every rule productive), read on them
as a subtype. Here `γ` is a positive charge. -/
theorem extends_continuously_closedFace (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) :
    (∀ (m : G.ProdFun) (hm : G.IsShareVector m),
      G.maskChargedLfp γ hm.support (G.faceShares m hm.2.isKeptSet_supportMask)
          = G.chargedLfp γ m ∧
      G.maskLaw γ hm.support (G.faceShares m hm.2.isKeptSet_supportMask) = G.chart γ m) ∧
    Continuous (fun mbar : {mbar : G.ProdFun // G.IsGatedClosedShare mbar} =>
        G.maskChargedLfp γ (G.supportOf mbar.1 mbar.2.share.isKeptSet_supportMask)
          (G.faceShares mbar.1 mbar.2.share.isKeptSet_supportMask)) ∧
    Continuous (fun mbar : {mbar : G.ProdFun // G.IsGatedClosedShare mbar} =>
        G.maskLaw γ (G.supportOf mbar.1 mbar.2.share.isKeptSet_supportMask)
          (G.faceShares mbar.1 mbar.2.share.isKeptSet_supportMask)) :=
  ⟨fun m hm => ⟨G.maskChargedLfp_faceShares_eq_chargedLfp γ m _ hm.isClosedShare.1,
      G.maskLaw_faceShares_eq_chart γ m _ hm.isClosedShare.1⟩,
    G.continuousOn_maskChargedLfp_closedFace γ hγ,
    G.continuousOn_maskLaw_closedFace γ hγ⟩

end Skeleton

end PricedGrammars

end ClosedFaceContinuity
