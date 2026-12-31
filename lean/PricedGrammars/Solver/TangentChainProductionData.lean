/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Pricing.ChargeSelfCompensation
import PricedGrammars.Solver.TangentChainKilledChain

/-!
# Production data of the killed chain: subsequences and criteria

Along any sequence of share vectors at one positive charge, the chart `P(p|R)`, the descent
fractions `c_p(S)Γ̄(S)/Γ̄(p)` and the root fractions `γ(p)/Γ̄(p)` all lie in `[0, 1]`, so a
subsequence makes all of them converge. This gives the production form of the criteria for
`limsup ρ(J_n) = 1` and `ρ(J_n) → 1`.

## Main results

* `Skeleton.exists_subseq_production_data` — along any sequence of share vectors some subsequence
  makes the chart, descent fractions and root fractions converge.
* `Skeleton.limsup_realRadius_solverJacobian_eq_one_iff_production` — `limsup ρ(J_n) = 1` iff
  along some subsequence the production data converge and some nonempty `C` has, at every `R ∈ C`,
  every production of positive limit probability with root fraction `0` and descent mass `1` into
  `C`.
* `Skeleton.tendsto_realRadius_solverJacobian_one_iff_production` — `ρ(J_n) → 1` iff this holds
  along every subsequence along which the production data converge.

## Modeling decisions

The production data are the library's `chart`, `mult`, `chargedLfp` and `prodChargeFun`; the
limits are existential data `P`, `a`, `l`.

## Scope

Finite skeletons, productive, at a positive charge; sequences of share vectors. No approach to a
wall point is singled out.
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ : G.ProdFun}

/-- A bounded sequence of finitely many coordinates in `[0, 1]` has a subsequence along which
every coordinate converges. -/
theorem exists_subseq_pi_tendsto {ι : Type*} [Finite ι] (f : ℕ → ι → ℝ)
    (hf : ∀ n i, f n i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : ι → ℝ,
      ∀ i, Tendsto (fun n => f (ψ n) i) atTop (𝓝 (L i)) := by
  have hK : IsCompact (Set.univ.pi fun _ : ι => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨L, -, ψ, hψ, ht⟩ := hK.tendsto_subseq (x := f) fun n => fun i _ => hf n i
  exact ⟨ψ, hψ, L, fun i => tendsto_pi_nhds.1 ht i⟩

/-- **Compactness of the production data.** Along a sequence of share vectors at a positive charge
on a productive skeleton, a subsequence makes the chart, the descent fractions and the root
fractions converge. -/
theorem exists_subseq_production_data (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    {ms : ℕ → G.ProdFun} (hms : ∀ n, G.IsShareVector (ms n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (P l : ∀ R, G.Production R → ℝ) (a : ∀ R, G.Production R → V → ℝ),
      (∀ R p, Tendsto (fun n => G.chart γ (ms (ψ n)) R p) atTop (𝓝 (P R p))) ∧
      (∀ R p S, Tendsto (fun n => (G.mult R p S : ℝ) * G.chargedLfp γ (ms (ψ n)) S /
        G.prodChargeFun γ (G.chargedLfp γ (ms (ψ n))) R p) atTop (𝓝 (a R p S))) ∧
      (∀ R p, Tendsto (fun n => γ R p /
        G.prodChargeFun γ (G.chargedLfp γ (ms (ψ n))) R p) atTop (𝓝 (l R p))) := by
  let ι : Type _ :=
    (Σ R, G.Production R) ⊕ (Σ R, G.Production R × V) ⊕ (Σ R, G.Production R)
  let f : ℕ → ι → ℝ := fun n i => match i with
    | Sum.inl ⟨R, p⟩ => G.chart γ (ms n) R p
    | Sum.inr (Sum.inl ⟨R, p, S⟩) => (G.mult R p S : ℝ) * G.chargedLfp γ (ms n) S /
        G.prodChargeFun γ (G.chargedLfp γ (ms n)) R p
    | Sum.inr (Sum.inr ⟨R, p⟩) => γ R p / G.prodChargeFun γ (G.chargedLfp γ (ms n)) R p
  have hf : ∀ n i, f n i ∈ Set.Icc (0 : ℝ) 1 := by
    intro n i
    have hΓ := fun S => chargedLfp_pos_of_isShareVector hG hγ (hms n) S
    have hp := fun R p => prodChargeFun_chargedLfp_pos hG hγ (hms n) R p
    rcases i with ⟨R, p⟩ | ⟨R, p, S⟩ | ⟨R, p⟩
    · refine ⟨(Skeleton.chart_pos_of_isShareVector hG hγ (hms n) R p).le, ?_⟩
      have := sum_chart_eq_one hG hγ (hms n) R
      have := Finset.single_le_sum (f := fun q => G.chart γ (ms n) R q)
        (fun q _ => (Skeleton.chart_pos_of_isShareVector hG hγ (hms n) R q).le) (Finset.mem_univ p)
      change G.chart γ (ms n) R p ≤ 1
      linarith
    · refine ⟨?_, ?_⟩
      · have := hΓ S; have := hp R p; change 0 ≤ _ / _; positivity
      · change _ / _ ≤ 1
        rw [div_le_one (hp R p)]
        exact mult_mul_chargedLfp_le hG hγ (hms n) R p S
    · refine ⟨?_, ?_⟩
      · have := hγ R p; have := hp R p; change 0 ≤ _ / _; positivity
      · change _ / _ ≤ 1
        rw [div_le_one (hp R p), prodChargeFun_apply]
        have := Finset.sum_nonneg (s := Finset.univ)
          (f := fun T => (G.mult R p T : ℝ) * G.chargedLfp γ (ms n) T)
          (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hΓ T).le)
        linarith
  obtain ⟨ψ, hψ, L, hL⟩ := exists_subseq_pi_tendsto f hf
  exact ⟨ψ, hψ, fun R p => L (Sum.inl ⟨R, p⟩), fun R p => L (Sum.inr (Sum.inr ⟨R, p⟩)),
    fun R p S => L (Sum.inr (Sum.inl ⟨R, p, S⟩)),
    fun R p => hL (Sum.inl ⟨R, p⟩), fun R p S => hL (Sum.inr (Sum.inl ⟨R, p, S⟩)),
    fun R p => hL (Sum.inr (Sum.inr ⟨R, p⟩))⟩

/-- **The production data converge along a subsequence**: at the charge `γ` and the shares
`ms (φ n)`, the chart `P(p|R)`, the descent fractions `c_p(S)Γ̄(S)/Γ̄(p)` and the root fractions
`γ(p)/Γ̄(p)` converge to `P`, `a` and `l`. -/
def TendstoProductionData (G : Skeleton V) (γ : G.ProdFun) (ms : ℕ → G.ProdFun) (φ : ℕ → ℕ)
    (P l : ∀ R, G.Production R → ℝ) (a : ∀ R, G.Production R → V → ℝ) : Prop :=
  (∀ R p, Tendsto (fun n => G.chart γ (ms (φ n)) R p) atTop (𝓝 (P R p))) ∧
  (∀ R p S, Tendsto (fun n => (G.mult R p S : ℝ) * G.chargedLfp γ (ms (φ n)) S /
    G.prodChargeFun γ (G.chargedLfp γ (ms (φ n))) R p) atTop (𝓝 (a R p S))) ∧
  (∀ R p, Tendsto (fun n => γ R p /
    G.prodChargeFun γ (G.chargedLfp γ (ms (φ n))) R p) atTop (𝓝 (l R p)))

/-- **The limsup criterion in production form.** `limsup ρ(J_n) = 1` iff along some subsequence the
chart, descent fractions and root fractions converge to `P`, `a`, `l` and some nonempty set `C` of
rules has, at every `R ∈ C`, every production of positive limit probability with root fraction `0`
and descent mass `1` into `C`. Here `G` is productive, `γ` is a positive charge and `J_n` is the
solver Jacobian at `γ` and a share vector `ms n`. -/
theorem limsup_realRadius_solverJacobian_eq_one_iff_production [DecidableEq V] [Nonempty V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {ms : ℕ → G.ProdFun}
    (hms : ∀ n, G.IsShareVector (ms n)) :
    Filter.limsup (fun n => (G.solverJacobian γ (ms n)).realRadius) Filter.atTop = 1 ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (P l : ∀ R, G.Production R → ℝ)
        (a : ∀ R, G.Production R → V → ℝ), TendstoProductionData G γ ms φ P l a ∧
        ∃ C : Finset V, C.Nonempty ∧ ∀ R ∈ C, ∀ p, 0 < P R p →
          l R p = 0 ∧ ∑ S ∈ C, a R p S = 1 := by
  rw [limsup_realRadius_solverJacobian_eq_one_iff hG hγ hms]
  constructor
  · rintro ⟨φ, hφ, A', hA', C, hC, hCc⟩
    obtain ⟨ψ, hψ, P, l, a, hP, ha, hl⟩ :=
      exists_subseq_production_data hG hγ (ms := fun n => ms (φ n)) fun n => hms _
    obtain ⟨hlim, hcls⟩ := killedChain_limit_production_form hG hγ hms
      (φ := fun n => φ (ψ n)) hP ha hl
    have hA'M : A' = Matrix.of fun R S => ∑ p, P R p * a R p S :=
      tendsto_nhds_unique (hA'.comp hψ.tendsto_atTop) hlim
    subst hA'M
    exact ⟨fun n => φ (ψ n), hφ.comp hψ, P, l, a, ⟨hP, ha, hl⟩, C, hC, (hcls C).1 hCc⟩
  · rintro ⟨φ, hφ, P, l, a, ⟨hP, ha, hl⟩, C, hC, hCc⟩
    obtain ⟨hlim, hcls⟩ := killedChain_limit_production_form hG hγ hms hP ha hl
    exact ⟨φ, hφ, _, hlim, C, hC, (hcls C).2 hCc⟩

/-- **The limit criterion in production form.** `ρ(J_n) → 1` iff along every subsequence along which
the chart, descent fractions and root fractions converge to `P`, `a`, `l`, some nonempty set `C` of
rules has, at every `R ∈ C`, every production of positive limit probability with root fraction `0`
and descent mass `1` into `C`. Here `G` is productive, `γ` is a positive charge and `J_n` is the
solver Jacobian at `γ` and a share vector `ms n`. -/
theorem tendsto_realRadius_solverJacobian_one_iff_production [DecidableEq V] [Nonempty V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {ms : ℕ → G.ProdFun}
    (hms : ∀ n, G.IsShareVector (ms n)) :
    Filter.Tendsto (fun n => (G.solverJacobian γ (ms n)).realRadius) Filter.atTop (𝓝 1) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (P l : ∀ R, G.Production R → ℝ)
        (a : ∀ R, G.Production R → V → ℝ), TendstoProductionData G γ ms φ P l a →
        ∃ C : Finset V, C.Nonempty ∧ ∀ R ∈ C, ∀ p, 0 < P R p →
          l R p = 0 ∧ ∑ S ∈ C, a R p S = 1 := by
  rw [tendsto_realRadius_solverJacobian_one_iff hG hγ hms]
  constructor
  · intro h φ hφ P l a ⟨hP, ha, hl⟩
    obtain ⟨hlim, hcls⟩ := killedChain_limit_production_form hG hγ hms hP ha hl
    obtain ⟨C, hC, hCc⟩ := h φ hφ _ hlim
    exact ⟨C, hC, (hcls C).1 hCc⟩
  · intro h φ hφ A' hA'
    obtain ⟨ψ, hψ, P, l, a, hP, ha, hl⟩ :=
      exists_subseq_production_data hG hγ (ms := fun n => ms (φ n)) fun n => hms _
    obtain ⟨hlim, hcls⟩ := killedChain_limit_production_form hG hγ hms
      (φ := fun n => φ (ψ n)) hP ha hl
    have hA'M : A' = Matrix.of fun R S => ∑ p, P R p * a R p S :=
      tendsto_nhds_unique (hA'.comp hψ.tendsto_atTop) hlim
    subst hA'M
    obtain ⟨C, hC, hCc⟩ := h (fun n => φ (ψ n)) (hφ.comp hψ) P l a ⟨hP, ha, hl⟩
    exact ⟨C, hC, (hcls C).2 hCc⟩

end Skeleton

end PricedGrammars
