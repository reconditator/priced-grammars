/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.DecayScale
public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
public import PricedGrammars.DerivationLaw.DepthTail.HeightOneSystem
import PricedGrammars.DerivationLaw.DepthTail.NearOrbitLimits

/-!
# The limit of the transform along the critical heights

A probabilistic polynomial system is iterated from the start `exp(-t w / n)`, and the scaled
distance of the iterates from one is followed rule by rule. This module defines what the limit at
each critical height is: at critical height one by the entrance vectors, at the greater ones by a
square root on each critical class and a mean-matrix equation at the other rules. It proves that
such a limit exists and is unique.

## Main results

* `IsTransformLimit` — the vectors `K j` are the limits of `(n + 1) ^ (2 ^ (-j))` times
  `1 - 𝔉^n(exp(-t w / n))` at the rules of critical height at most `j + 1`, with the equations that
  determine them.
* `IsTransformLimit.unique` — two such families for the same `t` and `w` are equal.
* `exists_isTransformLimit` — a family exists, for a probabilistic system of spectral radius at most
  one with branching critical classes and at least one critical class, `w ≥ 0` whose means converge
  on each critical class of height one, and `t ≥ 0`.

## Modeling decisions

* The index `j` of `K j` belongs to critical height `j + 1`.
* The scaling is `Real.decayScale (2 ^ (-j)) n`, a power of `n + 1`.
* At critical height one the limit is written with the system `heightOneSystem F`, its Perron pairs
  and its entrance vectors, which the clause takes as arguments.

## Scope

* Finite systems. The values `K j S` at rules of critical height above `j + 1` are set to zero; no
  limit is claimed there.

## Tags

critical branching, exponential start, critical height
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

/-- **The transform limit of the start `exp(-t w / n)` at each critical height.** `K j S` is
nonnegative, is the limit of `(n + 1) ^ (2 ^ (-j)) (1 - 𝔉^n(exp(-t w / n))_S)` at every rule `S` of
critical height at most `j + 1`, and is zero at the rules of greater critical height. The clauses
say how the limits are computed:

* `bottom`: at critical height at most one, the sum over the critical classes `C` of the height-one
  system of `B_C⁻¹ (t λ_C / (1 + t λ_C)) ṽ^C`, `λ_C` the class mean of `w`, `B_C` the class constant
  and `ṽ^C` the right entrance vector of `C`;
* `crit`: on a critical class of height `j + 2` with a branching production, with Perron vectors
  `u`, `v` and constant `B = ⟨u, 𝔉″(𝟙)[v, v]⟩ / 2`, `K (j + 1) = √(⟨u, M K j⟩ / B) v`, `M` the mean
  matrix;
* `harmonic`: at the rules of critical height at most `j + 2` that lie in no critical class,
  `M K (j + 1) = K (j + 1)`;
* `zero_below`: `K (j + 1) = 0` at critical height at most `j + 1`. -/
structure IsTransformLimit (F : MonotonePolySystem V) (t : ℝ) (w : V → ℝ) (K : ℕ → V → ℝ) :
    Prop where
  nonneg : ∀ j S, 0 ≤ K j S
  zero_above : ∀ j S, j + 2 ≤ ruleHeight F.meanMatrix S → K j S = 0
  zero_below : ∀ j S, ruleHeight F.meanMatrix S ≤ j + 1 → K (j + 1) S = 0
  tendsto : ∀ j S, ruleHeight F.meanMatrix S ≤ j + 1 → Tendsto (fun n : ℕ =>
    (1 - F.evalReal^[n] (expStart t w n) S) / Real.decayScale ((1 / 2 : ℝ) ^ j) n) atTop (𝓝 (K j S))
  bottom : ∀ (u v : Set V → V → ℝ) (κ : V → ℝ) (vt ut : Set V → V → ℝ),
    (∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C →
      IsClassPerronPair (heightOneSystem F).meanMatrix C (u C) (v C)) →
    IsDepthTailVector (heightOneSystem F) u v κ →
    (∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C →
      IsEntranceRight (heightOneSystem F) C (v C) (vt C)) →
    (∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C →
      IsEntranceLeft (heightOneSystem F) C (u C) (ut C)) →
    ∀ S, ruleHeight F.meanMatrix S ≤ 1 → K 0 S =
      (∑ C ∈ criticalClasses (heightOneSystem F),
        ((classConstant (heightOneSystem F) (u C) (v C))⁻¹ *
          (t * classMixMean (heightOneSystem F) u v ut w C /
            (1 + t * classMixMean (heightOneSystem F) u v ut w C))) • vt C) S
  crit : ∀ j C u v, IsCriticalClass F.meanMatrix C → IsBranchingPerronPair F C u v →
    (∀ c ∈ C, j + 2 ≤ ruleHeight F.meanMatrix c ∧ ruleHeight F.meanMatrix c ≤ j + 2) → ∀ c ∈ C,
      K (j + 1) c = Real.sqrt (u ⬝ᵥ (F.meanMatrix *ᵥ K j) / (u ⬝ᵥ F.hessianOne v / 2)) * v c
  harmonic : ∀ j R, ruleHeight F.meanMatrix R ≤ j + 2 →
    (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) → (F.meanMatrix *ᵥ K (j + 1)) R = K (j + 1) R

/-- Two transform limits for the same `t` and weighting `w` are equal. -/
theorem IsTransformLimit.unique {t : ℝ} {w : V → ℝ} {K K' : ℕ → V → ℝ}
    (hK : IsTransformLimit F t w K)
    (hK' : IsTransformLimit F t w K') : K = K' := by
  funext j S
  by_cases hS : j + 2 ≤ ruleHeight F.meanMatrix S
  · rw [hK.zero_above j S hS, hK'.zero_above j S hS]
  · exact tendsto_nhds_unique (hK.tendsto j S (by omega)) (hK'.tendsto j S (by omega))

open scoped Classical in
/-- **A transform limit exists** for every probabilistic system of spectral radius at most one
with branching critical classes and at least one critical class, every weighting `w ≥ 0` whose
means `M ^ k w` converge on each critical class of height one, and every `t ≥ 0`. -/
theorem exists_isTransformLimit (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C₀ : Set V} (hC₀ : IsCriticalClass F.meanMatrix C₀)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) →
      ∃ Lim : V → ℝ, ∀ R ∈ C,
        Tendsto (fun k : ℕ => (F.meanMatrix ^ k *ᵥ w) R) atTop (𝓝 (Lim R)))
    {t : ℝ} (ht : 0 ≤ t) : ∃ K, IsTransformLimit F t w K := by
  obtain ⟨K₀, hK₀0, hK₀d, hK₀⟩ :=
    exists_tendsto_mul_one_sub_iterate_expStart F hF hrad hBR hC₀ hw hconv ht
  obtain ⟨K, hK0, hnn, hza, hzb, hlim, hcl, hharm⟩ :=
    exists_expStartDiagonal_limits hF hrad hBR hw ht hK₀0 hK₀d hK₀
  refine ⟨K, hnn, hza, hzb, hlim, ?_, hcl, hharm⟩
  intro u v κ vt ut huv hκ hvt hut S hS
  rw [hK0]
  exact tendsto_nhds_unique (hK₀ S hS)
    (tendsto_mul_one_sub_iterate_expStart_height_one F hF hrad hBR hC₀ hw hconv ht huv vt ut hvt
      hut hS)

end PricedGrammars.DepthTail
