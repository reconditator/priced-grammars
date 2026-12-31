/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PricedGrammars.DerivationLaw.Census.SizeLawResidueClasses
public import PricedGrammars.DerivationLaw.SizeLaw.SizeConstant
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.Classical.SingularityAnalysis.DeltaTransferPower
import PricedGrammars.Classical.SingularityAnalysis.ResidueDeltaPower
import PricedGrammars.DerivationLaw.SizeLaw.TreeSystemCircleContinuation
import PricedGrammars.DerivationLaw.SizeLaw.TreeSystemSizeTail

/-!
# The size law on one residue, for a polynomial system

Let `𝔉` be a polynomial system that finishes, `D ≥ 1`, and suppose that every critical class has a
rule whose size period divides `D`. Let the sizes of a rule `R` of height `k ≥ 1` all be `≡ r`
modulo `D`, `0 ≤ r < D`. Then along `n = r + D l`
`a_n(R) ~ D c_R · 2^{−k} / Γ(1 − 2^{−k}) · n^{−1−2^{−k}}`, `c` the size constant. The constant is
read at `z = 1` alone: the `D`-th roots of unity all go to the one point `w = 1` of the series in
`w = z ^ D`.

## Main results

* `MonotonePolySystem.isEquivalent_treeCoeff_of_residue` — the size law on one residue, for a system
  that finishes (`leastSolution = 1`), with a Perron pair at every critical class and `c` the size
  constant, under the hypotheses on the size periods and on the one residue of `R`.
* `Real.isEquivalent_rpow_add_mul_rpow` — `(r + d m)ˢ ~ dˢ mˢ` for every real `s` and `d ≥ 1`.
* `Asymptotics.isEquivalent_of_forall_residue` — an equivalence along every residue class modulo
  `D ≥ 1` is an equivalence along all `n`.

## Modeling decisions

* The residue of `R` is a natural number `r`; it is below `D` because some coefficient of `R` is
  positive.
* "Along `n ≡ r (mod D)`" is the sequence `l ↦ r + D * l`.
* The exponent `2^{−k}` is written `((2 : ℝ) ^ k)⁻¹`.

## Scope

* A rule whose sizes lie in several residue classes modulo `D` is not covered; the residue copy of a
  system separates them.
* At height zero the statement does not apply; the coefficients are geometrically small there
  (`MonotonePolySystem.exists_geometric_treeCoeff_of_ruleHeight_eq_zero`).

## Tags

tree function, size law, residue class, critical class, height, singularity analysis
-/

@[expose] public section

open Asymptotics Filter Matrix Metric Set PricedGrammars PricedGrammars.DepthTail
open scoped Topology

noncomputable section

/-- `(r + d m)ˢ ~ dˢ mˢ` as `m → ∞`, for every real `s` and `d ≥ 1`. -/
theorem Real.isEquivalent_rpow_add_mul_rpow (s : ℝ) (r : ℕ) {d : ℕ} (hd : 0 < d) :
    IsEquivalent atTop (fun m : ℕ => ((r + d * m : ℕ) : ℝ) ^ s)
      (fun m : ℕ => (d : ℝ) ^ s * (m : ℝ) ^ s) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : Tendsto (fun m : ℕ => (d : ℝ) * m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd'
  have h1 : IsEquivalent atTop (fun m : ℕ => ((r + d * m : ℕ) : ℝ)) (fun m : ℕ => (d : ℝ) * m) := by
    refine (IsLittleO.congr_left (f₁ := fun _ : ℕ => (r : ℝ)) ?_ fun m => ?_)
    · exact isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp h0))
    · simp
  refine (h1.rpow (r := s) fun m => by positivity).congr_right (.of_forall fun m => ?_)
  exact Real.mul_rpow hd'.le m.cast_nonneg

/-- **From the residue classes to all `n`.** If `u(r + D l) ~ v(r + D l)` as `l → ∞` for every
`r < D`, `D ≥ 1`, then `u(n) ~ v(n)` as `n → ∞`. -/
theorem Asymptotics.isEquivalent_of_forall_residue {u v : ℕ → ℝ} {D : ℕ} (hD : 0 < D)
    (h : ∀ r < D, IsEquivalent atTop (fun l => u (r + D * l)) (fun l => v (r + D * l))) :
    IsEquivalent atTop u v := by
  refine IsLittleO.of_bound fun e he => ?_
  have h1 : ∀ᶠ l : ℕ in atTop, ∀ r ∈ Finset.range D,
      ‖u (r + D * l) - v (r + D * l)‖ ≤ e * ‖v (r + D * l)‖ :=
    (Finset.eventually_all _).2 fun r hr => (h r (Finset.mem_range.1 hr)).def he
  filter_upwards [(Nat.tendsto_div_const_atTop hD.ne').eventually h1] with n hn
  simpa only [Nat.mod_add_div] using! hn (n % D) (Finset.mem_range.2 (n.mod_lt hD))

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}
  (hF : F.leastSolution = 1) {u v : Set V → V → ℝ} (huv : IsPerronFamily F.meanMatrix u v)
  {c : V → ℝ} (hc : IsSizeConstant F u v c)
include hF huv hc

/-- **The size law on one residue.** In a system that finishes, with a Perron pair at every critical
class and `c` the size constant, let `D ≥ 1`, let every critical class have a rule whose size period
divides `D`, and let the sizes of `R` all be `≡ r` modulo `D`, `0 ≤ r < D`. If the height `k` of `R`
is positive, then along `n = r + D l`
`a_n(R) ~ D c_R · 2^{−k} / Γ(1 − 2^{−k}) · n^{−(1 + 2^{−k})}`. -/
theorem isEquivalent_treeCoeff_of_residue {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, sizePeriod (F.sizes R) ∣ D) {R : V}
    {r : ℕ} (hr : ∀ n, F.treeCoeff R n ≠ 0 → n % D = r) (hR : 1 ≤ ruleHeight F.meanMatrix R) :
    IsEquivalent atTop (fun l : ℕ => F.treeCoeff R (r + D * l))
      (fun l : ℕ => D * c R * (((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹ /
        Real.Gamma (1 - ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹)) *
          ((r + D * l : ℕ) : ℝ) ^ (-(1 + ((2 : ℝ) ^ ruleHeight F.meanMatrix R)⁻¹))) := by
  set k := ruleHeight F.meanMatrix R with hk
  set a : ℝ := ((2 : ℝ) ^ k)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha2 : a ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (le_self_pow₀ one_le_two (by omega))
  have hcR := hc.pos hF huv R
  have hs := summable_treeCoeff (isProbabilistic_of_leastSolution_eq_one F hF) R
  obtain ⟨g, hg, hg0, ε, hε, h1⟩ := hasSeriesAtOne hF huv hc R
  have hDa : (0 : ℝ) < (D : ℝ) ^ (-a) := Real.rpow_pos_of_pos (by exact_mod_cast hD0) _
  obtain ⟨R₂, hR₂, G, hG, hGf, hO⟩ := Complex.exists_analyticOnNhd_deltaDomain_rpow hD0 ha0 ha2
    (c := (c R : ℂ)) (f := Complex.residueSeries (F.treeCoeff R) D r)
    (Y := fun z => F.treeFunction z R)
    (fun z _ => Complex.tsum_mul_pow_eq_pow_mul_residueSeries hD0 hr z) hg hg0 hε
    (fun z hz hz1 => h1 z hz.le hz1)
    (by simpa only [Metric.eball_ofReal] using (Complex.hasFPowerSeriesOnBall_residueSeries r hD0
      (F.treeCoeff_nonneg R) hs).analyticOnNhd)
    (fun z₀ hz₀ hz₀D => exists_analyticOnNhd_eqOn_treeFunction_apply hF hD hz₀ hz₀D R)
    (θ := Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])
  have h2 := Complex.isEquivalent_seriesCoeff_of_isBigO_rpow hR₂ (by positivity)
    (by linarith [Real.pi_pos]) ha0 (by linarith : a < 2 * a) (by linarith)
    (Complex.ofReal_ne_zero.2 (mul_pos hcR hDa).ne') hG
    (by simpa only [Complex.ofReal_mul] using hO)
  have h3 : IsEquivalent atTop (fun l : ℕ => F.treeCoeff R (r + D * l))
      (fun l : ℕ => c R * (D : ℝ) ^ (-a) * (a / Real.Gamma (1 - a) * (l : ℝ) ^ (-(1 + a)))) := by
    have h4 : IsEquivalent atTop (fun l : ℕ => (F.treeCoeff R (r + D * l) : ℂ))
        (fun l : ℕ => ((c R * (D : ℝ) ^ (-a) *
          (a / Real.Gamma (1 - a) * (l : ℝ) ^ (-(1 + a))) : ℝ) : ℂ)) :=
      (h2.congr_left (.of_forall fun l => Complex.seriesCoeff_residueSeries r hD0
        (F.treeCoeff_nonneg R) hs hGf l)).congr_right (.of_forall fun l => by push_cast; rfl)
    rw [IsEquivalent, ← isLittleO_norm_norm] at h4 ⊢
    refine h4.congr (fun l => ?_) fun l => ?_
    · simp only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real]
    · simp only [Complex.norm_real]
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have h5 := (Real.isEquivalent_rpow_add_mul_rpow (-(1 + a)) r hD0).symm
  have h6 := (IsEquivalent.refl (u := fun _ : ℕ => D * c R * (a / Real.Gamma (1 - a)))).mul h5
  refine (h3.congr_right (.of_forall fun l => ?_)).trans h6
  simp only [Pi.mul_apply]
  have h7 : (D : ℝ) * (D : ℝ) ^ (-(1 + a)) = (D : ℝ) ^ (-a) := by
    nth_rewrite 1 [← Real.rpow_one (D : ℝ)]
    rw [← Real.rpow_add hDr]
    congr 1
    ring
  rw [← h7]
  ring

end MonotonePolySystem
