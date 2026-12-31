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
import PricedGrammars.Pricing.CriticalTiltWall
import PricedGrammars.Pricing.WallAnyApproach
import PricedGrammars.Pricing.WallDirectionLimits

/-!
# The wall along the dial and along the size tilt

On a finite skeleton, at a positive charge,
`Skeleton.discountedExpectedCharge_wall_of_tendsto` reads the wall along every sequence of proper
laws `Q_t → Q` and share scales `𝔰_t → 𝔰 > 0` with `ρ(M_{Q_t}) < 𝔰_t`. This module reads it
along two continuous approaches.

* The dial: a fixed proper law `Q` and the share scale coming down to the radius,
  `𝔰 ↓ ρ(M_Q) > 0`. The total discounted expected charge leaves every bound, and every cluster
  point `y` of the normalised discounted expected charge is a nonnegative vector of sum one with
  `M_Q y = ρ·y`, along a sequence of share scales of which the read-offs tend, at every rule with
  `y(R) > 0`, to `n_R·Q(p|R)·(Σ_S c_p(S)·y(S)) / (ρ·y(R))`.
* The size tilt: on an admissible grammar, a proper, strictly positive law `Q` of radius one and
  its size tilts `Q^{(x)}`, `x ↑ 1`, at share scale one, read on either arm (the skeleton chosen
  by the cut flag). The total expected charge leaves every bound, and every cluster point `y` of
  the normalised expected charge satisfies `M_Q y = y` with the share vectors of the tilts tending,
  along a sequence, to `n_R·Q(p|R)·(Σ_S c_p(S)·y(S)) / y(R)` at every rule with `y(R) > 0`.

Both rest on one passage from sequences to a countably generated filter.

## Main results

* `Skeleton.tendsto_sum_discountedExpectedCharge_atTop_iff_of_filter`: along a nontrivial countably
  generated filter on which the laws are eventually proper with radius below the share scale, for a
  positive limit of the share scales, the total leaves every bound iff the limit law's radius is
  that limit.
* `Skeleton.wallLimit_of_mapClusterPt_discountedExpectedCharge_of_filter`: at the wall, the
  cluster points of the normalised charge along such a filter and the limits of the read-offs.
* `Skeleton.tendsto_sum_discountedExpectedCharge_nhdsGT_realRadius`,
  `Skeleton.wallLimit_of_mapClusterPt_discountedExpectedCharge_nhdsGT`: the dial at a proper law
  of positive radius (no positivity of the law).
* `Skeleton.cutIf_tendsto_sum_expectedCharge_sizeTiltRows_nhdsLT_one`,
  `Skeleton.cutIf_wallLimit_of_mapClusterPt_expectedCharge_sizeTiltRows`: the size tilt toward a
  proper, strictly positive law of radius one on an admissible grammar, at a general positive
  charge, on either arm.

## Modeling decisions

The dial is the filter `𝓝[>] ρ(M_Q)` on the share scale; the size tilt is the filter `𝓝[<] 1` on
the tilt parameter, with the law `Skeleton.sizeTiltRows Q x` at share scale one, where the
discounted expected charge is the expected charge (`Skeleton.discountedExpectedCharge_one`) and
the read-off is the inverse chart (`Skeleton.shareScaleReadOff_one`). A cluster point along a
filter is `MapClusterPt`; the sequence along which the read-offs converge is returned as a map
`ℕ → ℝ` tending to the filter.

## Scope

The limit clauses hold at the rules where the cluster point is positive and do not say which
nonnegative eigenvector an approach selects. The dial is treated at a radius above zero only; the
size tilt at a strictly positive law of radius exactly one only. Finitely many rules.
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The wall along a filter, the bound half**: on a skeleton, at a positive charge, along a
nontrivial countably generated filter on which the laws `Q_i` are eventually proper with the share
scale `𝔰_i` above the radius of `M_{Q_i}`, `Q_i → Q`, `𝔰_i → 𝔰 > 0`: the total discounted expected
charge leaves every bound exactly when the radius of `M_Q` is `𝔰`. -/
theorem tendsto_sum_discountedExpectedCharge_atTop_iff_of_filter
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {Q : ι → G.ProdFun} {s : ι → ℝ}
    (hQ : ∀ᶠ i in l, G.IsProperLaw (Q i) ∧ (G.meanMatrix (Q i)).realRadius < s i)
    {Qlim : G.ProdFun} {slim : ℝ} (hQl : Tendsto Q l (𝓝 Qlim)) (hsl : Tendsto s l (𝓝 slim))
    (hs0 : 0 < slim) :
    Tendsto (fun i => ∑ R, G.discountedExpectedCharge γ (Q i) (s i) R) l atTop ↔
      (G.meanMatrix Qlim).realRadius = slim := by
  have key : ∀ u : ℕ → ι, Tendsto u atTop l →
      (Tendsto (fun t => ∑ R, G.discountedExpectedCharge γ (Q (u t)) (s (u t)) R) atTop atTop ↔
        (G.meanMatrix Qlim).realRadius = slim) := fun u hu => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hQ)
    have hv : Tendsto (fun t => u (t + N)) atTop l := hu.comp (tendsto_add_atTop_nat N)
    rw [← tendsto_add_atTop_iff_nat N]
    exact tendsto_sum_discountedExpectedCharge_atTop_iff hγ
      (fun t => (hN _ (Nat.le_add_left N t)).1) (fun t => (hN _ (Nat.le_add_left N t)).2)
      (hQl.comp hv) (hsl.comp hv) hs0
  refine ⟨fun h => ?_, fun h => tendsto_iff_seq_tendsto.2 fun u hu => (key u hu).2 h⟩
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  exact (key u hu).1 (h.comp hu)

/-- **The wall along a filter, the limit half**: on a skeleton, at a positive charge, along a
countably generated filter on which the laws `Q_i` are eventually proper with the share scale `𝔰_i`
above the radius of `M_{Q_i}`, `Q_i → Q`, `𝔰_i → 𝔰 > 0`: when the radius of `M_Q` is `𝔰`, every
cluster point `y` of the normalised discounted expected charge along the filter is a nonnegative
vector of sum one with `M_Q y = 𝔰·y`; and along a sequence tending to the filter on which the
normalised charge tends to `y`, the read-offs at share scale `𝔰_i` tend, at every rule with
`y(R) > 0`, to `n_R·Q(p|R)·(Σ_S c_p(S)·y(S)) / (𝔰·y(R))`. -/
theorem wallLimit_of_mapClusterPt_discountedExpectedCharge_of_filter
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Q : ι → G.ProdFun} {s : ι → ℝ}
    (hQ : ∀ᶠ i in l, G.IsProperLaw (Q i) ∧ (G.meanMatrix (Q i)).realRadius < s i)
    {Qlim : G.ProdFun} {slim : ℝ} (hQl : Tendsto Q l (𝓝 Qlim)) (hsl : Tendsto s l (𝓝 slim))
    (hs0 : 0 < slim) (hwall : (G.meanMatrix Qlim).realRadius = slim) {y : V → ℝ}
    (hy : MapClusterPt y l fun i R => G.discountedExpectedCharge γ (Q i) (s i) R /
      ∑ S, G.discountedExpectedCharge γ (Q i) (s i) S) :
    (∀ R, 0 ≤ y R) ∧ ∑ R, y R = 1 ∧ G.meanMatrix Qlim *ᵥ y = slim • y ∧
      ∃ u : ℕ → ι, Tendsto u atTop l ∧
        Tendsto (fun k R => G.discountedExpectedCharge γ (Q (u k)) (s (u k)) R /
          ∑ S, G.discountedExpectedCharge γ (Q (u k)) (s (u k)) S) atTop (𝓝 y) ∧
        ∀ R, 0 < y R → ∀ p, Tendsto (fun k => G.shareScaleReadOff γ (s (u k)) (Q (u k)) R p)
          atTop (𝓝 ((G.n R : ℝ) * Qlim R p * (∑ S, (G.mult R p S : ℝ) * y S) /
            (slim * y R))) := by
  obtain ⟨ψ, hψy, hψ⟩ := hy.exists_seq_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hψ.eventually hQ)
  have hv : Tendsto (fun t => ψ (t + N)) atTop l := hψ.comp (tendsto_add_atTop_nat N)
  obtain ⟨h0, h1, heig, φ, hφ, hyφ, hread⟩ :=
    wallLimit_of_mapClusterPt_discountedExpectedCharge hγ (Q := fun t => Q (ψ (t + N)))
      (s := fun t => s (ψ (t + N))) (fun t => (hN _ (Nat.le_add_left N t)).1)
      (fun t => (hN _ (Nat.le_add_left N t)).2) (hQl.comp hv) (hsl.comp hv) hs0 hwall
      (hψy.comp (tendsto_add_atTop_nat N)).mapClusterPt
  exact ⟨h0, h1, heig, fun k => ψ (φ k + N), hv.comp hφ.tendsto_atTop, hyφ, hread⟩

/-- **The dial reaches the wall**: on a skeleton, at a positive charge and a proper
law `Q` of positive radius `ρ`, the total discounted expected charge leaves every bound as the
share scale comes down to `ρ`. -/
theorem tendsto_sum_discountedExpectedCharge_nhdsGT_realRadius {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hρ : 0 < (G.meanMatrix Q).realRadius) :
    Tendsto (fun 𝔰 => ∑ R, G.discountedExpectedCharge γ Q 𝔰 R)
      (𝓝[>] (G.meanMatrix Q).realRadius) atTop :=
  (tendsto_sum_discountedExpectedCharge_atTop_iff_of_filter hγ (Q := fun _ => Q) (s := id)
    (l := 𝓝[>] (G.meanMatrix Q).realRadius)
    (eventually_nhdsWithin_of_forall fun _ hx => ⟨hQ, hx⟩) tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hρ).2 rfl

/-- **The dial at the wall**: on a skeleton, at a positive charge and a proper law
`Q` of positive radius `ρ`, every cluster point `y`, as the share scale comes down to `ρ`, of the
normalised discounted expected charge is a nonnegative vector of sum one with `M_Q y = ρ·y`; and
along a sequence of share scales tending down to `ρ` on which the normalised charge tends to `y`,
the read-offs tend, at every rule with `y(R) > 0`, to `n_R·Q(p|R)·(Σ_S c_p(S)·y(S)) / (ρ·y(R))`. -/
theorem wallLimit_of_mapClusterPt_discountedExpectedCharge_nhdsGT
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hρ : 0 < (G.meanMatrix Q).realRadius) {y : V → ℝ}
    (hy : MapClusterPt y (𝓝[>] (G.meanMatrix Q).realRadius) fun 𝔰 R =>
      G.discountedExpectedCharge γ Q 𝔰 R / ∑ S, G.discountedExpectedCharge γ Q 𝔰 S) :
    (∀ R, 0 ≤ y R) ∧ ∑ R, y R = 1 ∧ G.meanMatrix Q *ᵥ y = (G.meanMatrix Q).realRadius • y ∧
      ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] (G.meanMatrix Q).realRadius) ∧
        Tendsto (fun k R => G.discountedExpectedCharge γ Q (u k) R /
          ∑ S, G.discountedExpectedCharge γ Q (u k) S) atTop (𝓝 y) ∧
        ∀ R, 0 < y R → ∀ p, Tendsto (fun k => G.shareScaleReadOff γ (u k) Q R p)
          atTop (𝓝 ((G.n R : ℝ) * Q R p * (∑ S, (G.mult R p S : ℝ) * y S) /
            ((G.meanMatrix Q).realRadius * y R))) :=
  wallLimit_of_mapClusterPt_discountedExpectedCharge_of_filter hγ (Q := fun _ => Q)
    (s := id) (l := 𝓝[>] (G.meanMatrix Q).realRadius)
    (eventually_nhdsWithin_of_forall fun _ hx => ⟨hQ, hx⟩) tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hρ rfl hy

section SizeTilt

variable {s : V} {γ : G.ProdFun}

/-- On an admissible grammar, on either arm, the size tilts of a proper, strictly positive law of
radius at most one are eventually, as `x ↑ 1`, proper with radius below one on the skeleton chosen
by the cut flag. -/
theorem eventually_cutIf_sizeTiltRows_proper_realRadius_lt_one
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1) :
    ∀ᶠ x in 𝓝[<] (1 : ℝ), (G.cutIf cut).IsProperLaw (G.sizeTiltRows Q x) ∧
      ((G.cutIf cut).meanMatrix (G.sizeTiltRows Q x)).realRadius < 1 :=
  (eventually_cutIf_sizeTiltRows_safe hadm cut hQp hQ hρ).mono fun _ h =>
    ⟨h.1, (Matrix.realRadius_lt_one_iff _).2 h.2.2⟩

/-- **The size tilt reaches the wall**: on an admissible grammar, on either arm, at a proper,
strictly positive law `Q` of radius one, the total expected charge of the size tilts `Q^{(x)}`
leaves every bound as `x ↑ 1`. -/
theorem cutIf_tendsto_sum_expectedCharge_sizeTiltRows_nhdsLT_one
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1) :
    Tendsto (fun x => ∑ R, (G.cutIf cut).expectedCharge γ (G.sizeTiltRows Q x) R)
      (𝓝[<] 1) atTop := by
  have e : ∀ (Q' : G.ProdFun) R, (G.cutIf cut).discountedExpectedCharge γ Q' 1 R =
      (G.cutIf cut).expectedCharge γ Q' R := fun Q' =>
    congrFun (discountedExpectedCharge_one (G.cutIf cut) γ Q')
  have h := (tendsto_sum_discountedExpectedCharge_atTop_iff_of_filter (G := G.cutIf cut)
    hadm.charge_pos (Q := G.sizeTiltRows Q) (s := fun _ => 1)
    (eventually_cutIf_sizeTiltRows_proper_realRadius_lt_one hadm cut hQp hQ hcrit.le)
    (tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hcrit.le)
    tendsto_const_nhds one_pos).2 ((realRadius_meanMatrix_cutIf cut hQp.1).trans hcrit)
  simpa only [e] using h

/-- **The size tilt at the wall**: on an admissible grammar, on either arm, at a proper, strictly
positive law `Q` of radius one, every cluster point `y`, as `x ↑ 1`, of the normalised expected
charge of the size tilts `Q^{(x)}` is a nonnegative vector of sum one with `M_Q y = y` on the
skeleton chosen by the cut flag; and along a sequence of tilt parameters tending up to one on
which the normalised charge tends to `y`, the share vectors of the tilts tend, at every rule with
`y(R) > 0`, to `n_R·Q(p|R)·(Σ_S c_p(S)·y(S)) / y(R)`. -/
theorem cutIf_wallLimit_of_mapClusterPt_expectedCharge_sizeTiltRows
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1) {y : V → ℝ}
    (hy : MapClusterPt y (𝓝[<] 1) fun x R =>
      (G.cutIf cut).expectedCharge γ (G.sizeTiltRows Q x) R /
        ∑ S, (G.cutIf cut).expectedCharge γ (G.sizeTiltRows Q x) S) :
    (∀ R, 0 ≤ y R) ∧ ∑ R, y R = 1 ∧ (G.cutIf cut).meanMatrix Q *ᵥ y = y ∧
      ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[<] 1) ∧
        Tendsto (fun k R => (G.cutIf cut).expectedCharge γ (G.sizeTiltRows Q (u k)) R /
          ∑ S, (G.cutIf cut).expectedCharge γ (G.sizeTiltRows Q (u k)) S) atTop (𝓝 y) ∧
        ∀ R, 0 < y R → ∀ p : G.Production R,
          Tendsto (fun k => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q (u k)) R p) atTop
            (𝓝 (((G.cutIf cut).n R : ℝ) * Q R p *
              (∑ S, ((G.cutIf cut).mult R p S : ℝ) * y S) / y R)) := by
  have e : ∀ (Q' : G.ProdFun) R, (G.cutIf cut).discountedExpectedCharge γ Q' 1 R =
      (G.cutIf cut).expectedCharge γ Q' R := fun Q' =>
    congrFun (discountedExpectedCharge_one (G.cutIf cut) γ Q')
  have e' : ∀ (Q' : G.ProdFun) R p, (G.cutIf cut).shareScaleReadOff γ 1 Q' R p =
      (G.cutIf cut).chartInv γ Q' R p := fun Q' R =>
    congrFun (congrFun (shareScaleReadOff_one (G.cutIf cut) γ Q') R)
  have h := wallLimit_of_mapClusterPt_discountedExpectedCharge_of_filter (G := G.cutIf cut)
    hadm.charge_pos (Q := G.sizeTiltRows Q) (s := fun _ => 1)
    (eventually_cutIf_sizeTiltRows_proper_realRadius_lt_one hadm cut hQp hQ hcrit.le)
    (tendsto_sizeTiltRows_nhdsLT_one hadm.productive hQp hQ hcrit.le)
    tendsto_const_nhds one_pos ((realRadius_meanMatrix_cutIf cut hQp.1).trans hcrit)
    (y := y) (by simpa only [e] using hy)
  simp only [e, e', one_smul, one_mul] at h
  exact h

end SizeTilt

end Skeleton

end PricedGrammars
