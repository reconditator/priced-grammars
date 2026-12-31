/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.StopOutside
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailDeepGeneration
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedAssembly
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.PolynomialSystem.UnionBound
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationResidues

/-!
# The system of the rules of critical height at most one

The rules of critical height at most one keep their productions and the others stop. No critical
class of the resulting system reaches another, so the depth tail of a reducible critical system
of the library applies to it. This gives the limit of `n (1 - 𝔉^n(exp(-t w / n))_R)` at the
rules of critical height at most one, for a weighting `w`, with its formula.

## Main results

* `PricedGrammars.DepthTail.reducibleCritical_heightOneSystem` — the height-one system is a
  reducible critical system.
* `PricedGrammars.DepthTail.tendsto_mul_one_sub_iterate_expStart_height_one` — the limit at a
  rule of critical height at most one, as a sum over the critical classes of critical height one.
* `PricedGrammars.DepthTail.exists_tendsto_mul_one_sub_iterate_expStart` — the limit exists, with
  one nonnegative vector for all such rules.

## Modeling decisions

* The height-one system is `stopOutside F` of the rules of critical height at most one.
* The start is `expStart t w n`, the vector `exp(-t w / n)`.
* The means `M ^ k w` are assumed to converge on each critical class of critical height one.

## Scope

* Finite probabilistic systems of spectral radius at most one with a branching production in
  every critical class, and at least one critical class; `w ≥ 0` and `t ≥ 0`.
* Rules of critical height at least two are not treated here.
-/

@[expose] public section

open Filter MonotonePolySystem
open scoped Matrix Topology

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

/-- **The height-one system**: the rules of critical height at most one keep their productions,
the others stop. -/
noncomputable abbrev heightOneSystem (F : MonotonePolySystem V) : MonotonePolySystem V :=
  stopOutside F {S | ruleHeight F.meanMatrix S ≤ 1}

end

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]
variable (F)

/-- When `L` is closed under references, the critical classes of the system stopped outside `L`
are the critical classes of the system inside `L`. -/
theorem isCriticalClass_stopOutside_iff {L : Set V}
    (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L)
    {C : Set V} :
    IsCriticalClass (stopOutside F L).meanMatrix C ↔ IsCriticalClass F.meanMatrix C ∧ C ⊆ L := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hC, hsub⟩ := (isClass_stopOutside_iff F hL).1 h1
    rw [blockOn_meanMatrix_stopOutside F hsub] at h2
    exact ⟨⟨hC, h2⟩, hsub⟩
  · rintro ⟨⟨hC, h2⟩, hsub⟩
    exact ⟨(isClass_stopOutside_iff F hL).2 ⟨hC, hsub⟩, by
      rw [blockOn_meanMatrix_stopOutside F hsub]; exact h2⟩

/-- The rules of critical height below `k` are closed under references. -/
theorem ruleHeight_lt_closed (k : ℕ) : ∀ R ∈ {S : V | ruleHeight F.meanMatrix S < k}, ∀ S,
    F.meanMatrix R S ≠ 0 → S ∈ {S : V | ruleHeight F.meanMatrix S < k} :=
  fun R hR S hM => (ruleHeight_le_of_reachable F.meanMatrix_nonneg
    (Matrix.reachable_of_apply_pos
      (lt_of_le_of_ne (F.meanMatrix_nonneg R S) (Ne.symm hM)))).trans_lt hR

/-- If there is a critical class, there is one all of whose rules have critical height at most
one. -/
theorem IsCriticalClass.exists_forall_ruleHeight_le_one {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) :
    ∃ C₀, IsCriticalClass F.meanMatrix C₀ ∧ ∀ c ∈ C₀, ruleHeight F.meanMatrix c ≤ 1 := by
  classical
  have hMnn := F.meanMatrix_nonneg
  obtain ⟨c, hc⟩ := hC.1.nonempty
  obtain ⟨c₀, hc₀, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun c => ∃ C, IsCriticalClass F.meanMatrix C ∧ c ∈ C)
    (ruleHeight F.meanMatrix) ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ c, C, hC, hc⟩⟩
  obtain ⟨C₀, hC₀, hc₀C⟩ := (Finset.mem_filter.1 hc₀).2
  have hnd : ruleHeight F.meanMatrix c₀ ≤ 1 := by
    by_contra h2
    obtain ⟨C₁, hC₁, c₁, hc₁, hr1, hex⟩ :=
      (add_one_le_ruleHeight_iff hMnn (k := 1) (R := c₀)).1 (by omega)
    rcases hex with h0 | ⟨S, hS, hcS, hS1⟩
    · exact absurd h0 one_ne_zero
    · obtain ⟨C₂, hC₂, c₂, hc₂, hSc₂⟩ := (one_le_ruleHeight_iff hMnn).1 hS1
      have hd2 : ruleHeight F.meanMatrix c₀ ≤ ruleHeight F.meanMatrix c₂ :=
        hmin c₂ (Finset.mem_filter.2 ⟨Finset.mem_univ c₂, C₂, hC₂, hc₂⟩)
      have hdS : ruleHeight F.meanMatrix c₀ ≤ ruleHeight F.meanMatrix S :=
        hd2.trans (ruleHeight_le_of_reachable hMnn hSc₂)
      have hd1 : ruleHeight F.meanMatrix c₀ + 1 ≤ ruleHeight F.meanMatrix c₁ :=
        (add_one_le_ruleHeight_iff hMnn).2 ⟨C₁, hC₁, c₁, hc₁, hC₁.1.connected c₁ hc₁ c₁ hc₁,
          Or.inr ⟨S, hS, hcS, hdS⟩⟩
      have := hd1.trans (ruleHeight_le_of_reachable hMnn hr1)
      omega
  exact ⟨C₀, hC₀, fun c hc =>
    (ruleHeight_le_of_reachable hMnn (hC₀.1.connected c₀ hc₀C c hc)).trans hnd⟩

open scoped Classical in
/-- **The height-one system is a reducible critical system** (`ReducibleCritical`), when the
system is probabilistic with spectral radius at most one, every critical class has a branching
production and some critical class has all its rules of critical height at most one. -/
theorem reducibleCritical_heightOneSystem (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C₀ : Set V} (hC₀ : IsCriticalClass F.meanMatrix C₀)
    (hC₀L : ∀ c ∈ C₀, ruleHeight F.meanMatrix c ≤ 1) : ReducibleCritical (heightOneSystem F) := by
  have hMnn := F.meanMatrix_nonneg
  have hL : ∀ R ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  obtain ⟨c₀, hc₀⟩ := hC₀.1.nonempty
  have hne : Nonempty V := ⟨c₀⟩
  refine ⟨isProbabilistic_stopOutside F _ hF, le_antisymm ?_ ?_, ?_, ?_⟩
  · rw [meanMatrix_stopOutside_eq_blockOn F hL]
    exact (Matrix.spectralRadius_blockOn_le hMnn _).trans hrad
  · have h1 := Matrix.spectralRadius_blockOn_le (heightOneSystem F).meanMatrix_nonneg C₀
    have e : Matrix.blockOn (heightOneSystem F).meanMatrix C₀ = Matrix.blockOn F.meanMatrix C₀ :=
      blockOn_meanMatrix_stopOutside F (fun c hc => hC₀L c hc)
    rw [e, hC₀.2] at h1
    exact h1
  · intro C C' hC hC' hne' c hc c' hc' hreach
    obtain ⟨hCM, hsub⟩ := (isCriticalClass_stopOutside_iff F hL).1 hC
    obtain ⟨hCM', -⟩ := (isCriticalClass_stopOutside_iff F hL).1 hC'
    have hr := ((reachable_stopOutside_iff F hL).1 hreach).2
    have hc'C : c' ∉ C := fun h => hne' (IsClass.eq_of_mem hCM.1 hCM'.1 h hc')
    have h1 : ruleHeight F.meanMatrix c ≤ 1 := hsub hc
    have h2 : 1 + 1 ≤ ruleHeight F.meanMatrix c :=
      (add_one_le_ruleHeight_iff hMnn).2 ⟨C, hCM, c, hc,
      hCM.1.connected c hc c hc, Or.inr ⟨c', hc'C, hr,
        (one_le_ruleHeight_iff hMnn).2 ⟨C', hCM', c', hc', hCM'.1.connected c' hc' c' hc'⟩⟩⟩
    omega
  · intro C hC
    obtain ⟨hCM, hsub⟩ := (isCriticalClass_stopOutside_iff F hL).1 hC
    obtain ⟨R, hR, k, hk, h2⟩ := hBR C hCM
    refine ⟨R, hR, k, hk, ?_⟩
    have e : ∀ S, (heightOneSystem F).exponent R k S = F.exponent R k S := fun S =>
      if_pos (hsub hR)
    simp only [e]
    exact h2

open scoped Classical in
/-- **The limit at critical height one, with its formula.** At a rule of critical height at most
one, `n (1 - 𝔉^n(exp(-t w / n)))` tends to the sum over the critical classes `C` of the height-one
system of `B_C⁻¹ (t λ_C / (1 + t λ_C)) ṽ^C`, `λ_C` the class mean of `w` and `ṽ^C` the right
entrance vector. The means `M ^ k w` are assumed to converge on each critical class of critical
height one. Here the system is probabilistic of spectral radius at most one, has a critical class
and has a branching production in every critical class; `w ≥ 0` and `t ≥ 0`, and `B_C`, `λ_C`, `ṽ^C`
are read at the Perron pairs and the entrance vectors of the height-one system. -/
theorem tendsto_mul_one_sub_iterate_expStart_height_one (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C₀ : Set V} (hC₀ : IsCriticalClass F.meanMatrix C₀)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) →
      ∃ Lim : V → ℝ, ∀ R ∈ C,
        Tendsto (fun k : ℕ => (F.meanMatrix ^ k *ᵥ w) R) atTop (𝓝 (Lim R)))
    {t : ℝ} (ht : 0 ≤ t) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C →
      IsClassPerronPair (heightOneSystem F).meanMatrix C (u C) (v C))
    (vt ut : Set V → V → ℝ)
    (hvt : ∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C →
        IsEntranceRight (heightOneSystem F) C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C →
      IsEntranceLeft (heightOneSystem F) C
        (u C) (ut C))
    {S : V} (hS : ruleHeight F.meanMatrix S ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - F.evalReal^[n] (expStart t w n) S)) atTop
      (𝓝 ((∑ C ∈ criticalClasses (heightOneSystem F),
        ((classConstant (heightOneSystem F) (u C) (v C))⁻¹ *
        (t * classMixMean (heightOneSystem F) u v ut w C /
            (1 + t * classMixMean (heightOneSystem F) u v ut w C))) •
          vt C) S)) := by
  have hL : ∀ R ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  obtain ⟨C₁, hC₁, hC₁L⟩ := IsCriticalClass.exists_forall_ruleHeight_le_one F hC₀
  have hRC := reducibleCritical_heightOneSystem F hF hrad hBR hC₁ hC₁L
  have hconv' : ∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C → ∃ Lim : V → ℝ, ∀ R ∈ C,
      Tendsto (fun k : ℕ => ((heightOneSystem F).meanMatrix ^ k *ᵥ w) R) atTop (𝓝 (Lim R)) := by
    intro C hC
    obtain ⟨hCM, hsub⟩ := (isCriticalClass_stopOutside_iff F hL).1 hC
    obtain ⟨Lim, hLim⟩ := hconv C hCM (fun c hc => hsub hc)
    refine ⟨Lim, fun R hR => (hLim R hR).congr fun k => ?_⟩
    refine Finset.sum_congr rfl fun T _ => ?_
    change (F.meanMatrix ^ k) R T * w T = ((heightOneSystem F).meanMatrix ^ k) R T * w T
    rw [meanMatrix_stopOutside_pow_apply F hL k R (hsub hR) T]
  have h := tendsto_mul_one_sub_iterate_exp_reducible hRC huv vt ut hvt hut hw hconv' ht
  refine (tendsto_pi_nhds.1 h S).congr fun n => ?_
  change (n : ℝ) * (1 - (heightOneSystem F).evalReal^[n] (fun S => Real.exp (-(t * w S) / n)) S) = _
  rw [iterate_evalReal_stopOutside F hL _ n S hS]
  rfl

open scoped Classical in
/-- **The limit at critical height one exists.** There is `K₀ ≥ 0`, zero at the rules of critical
height at least two, with `n (1 - 𝔉^n(exp(-t w / n))_S) → K₀ S` at the rules of critical height at
most one, when the means `M ^ k w` converge on each critical class of critical height one. Here the
system is probabilistic of spectral radius at most one, has a critical class and has a branching
production in every critical class; `w ≥ 0` and `t ≥ 0`. -/
theorem exists_tendsto_mul_one_sub_iterate_expStart (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C₀ : Set V} (hC₀ : IsCriticalClass F.meanMatrix C₀)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) →
      ∃ Lim : V → ℝ, ∀ R ∈ C,
        Tendsto (fun k : ℕ => (F.meanMatrix ^ k *ᵥ w) R) atTop (𝓝 (Lim R)))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ K₀ : V → ℝ, (∀ S, 0 ≤ K₀ S) ∧ (∀ S, 2 ≤ ruleHeight F.meanMatrix S → K₀ S = 0) ∧
      ∀ S, ruleHeight F.meanMatrix S ≤ 1 → Tendsto (fun n : ℕ => (n : ℝ) *
        (1 - F.evalReal^[n] (expStart t w n) S)) atTop (𝓝 (K₀ S)) := by
  obtain ⟨C₁, hC₁, hC₁L⟩ := IsCriticalClass.exists_forall_ruleHeight_le_one F hC₀
  have hRC := reducibleCritical_heightOneSystem F hF hrad hBR hC₁ hC₁L
  obtain ⟨u, v, κ, vt, ut, huv, hκ, -, hvt, hut⟩ := exists_perron_depthTail_entrance_vectors hRC
  obtain ⟨A, hA⟩ : ∃ A : V → ℝ, A = ∑ C ∈ criticalClasses (heightOneSystem F),
      ((classConstant (heightOneSystem F) (u C) (v C))⁻¹ *
          (t * classMixMean (heightOneSystem F) u v ut w C /
        (1 + t * classMixMean (heightOneSystem F) u v ut w C))) • vt C := ⟨_, rfl⟩
  have hlim : ∀ S, ruleHeight F.meanMatrix S ≤ 1 → Tendsto (fun n : ℕ => (n : ℝ) *
      (1 - F.evalReal^[n] (expStart t w n) S)) atTop (𝓝 (A S)) := fun S hS => by
    rw [hA]
    exact tendsto_mul_one_sub_iterate_expStart_height_one F hF hrad hBR hC₀ hw hconv ht huv vt ut
      hvt hut hS
  refine ⟨fun S => if 2 ≤ ruleHeight F.meanMatrix S then 0 else A S, fun S => ?_,
    fun S hS => if_pos hS, fun S hS => by
      have e : (fun S => if 2 ≤ ruleHeight F.meanMatrix S then 0 else A S) S = A S :=
          if_neg (by omega)
      rw [e]; exact hlim S (by omega)⟩
  change 0 ≤ if 2 ≤ ruleHeight F.meanMatrix S then 0 else A S
  split_ifs with hS
  · exact le_rfl
  · refine ge_of_tendsto' (hlim S (by omega)) fun n => mul_nonneg (Nat.cast_nonneg n) ?_
    exact sub_nonneg.2 ((iterate_mem_Icc hF (fun S => (expStart_mem ht hw n).1 S)
      (fun S => (expStart_mem ht hw n).2 S) n).2 S)

end

end PricedGrammars.DepthTail
