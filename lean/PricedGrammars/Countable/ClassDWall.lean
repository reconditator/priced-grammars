/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.FiniteRuleShareScale
import PricedGrammars.Classical.NonnegKernel.LeftEigenvectorPotential
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinPotential
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.LeftEigenvectorPairing

/-!
# The wall of class D: the summable pairing and the uniform limit at the Perron value

Let `Q` be a law on a countable skeleton whose mean matrix `M_Q` has a bounded Perron vector
`M_Q v = ρ v` (`0 < inf v ≤ sup v < ∞`, T1). Under a Doeblin condition `(Dn)` on `M_Q` and
`ρ < ∞`, with `u` the normalised left eigenvector (`u M_Q = ρ u`, `Σ u v = 1`, summable):
* the pairing `(𝔰 - ρ) ⟨u, Γ̄^{γ,𝔰}_Q⟩ = ⟨u, d^γ_Q⟩` holds at every `𝔰 ∈ (ρ, ∞)` for every
  charge with a ceiling (any summable left eigenvector);
* `(𝔰 - ρ) Γ̄^{γ,𝔰}_Q → v ⟨u, d^γ_Q⟩` uniformly over the rules as `𝔰 ↓ ρ`, with an error at most
  `(𝔰 - ρ) E γ_max`;
* with a charge floor as well, the read-off at share scale `𝔰` tends, uniformly over the rules and
  the productions, to the size-biased production law `Q(p|R) Σ_S c_p(S) v(S) / (ρ v(R))`.
At a bounded Perron vector alone, with a charge floor and `ρ < ∞`, the share scale of every point
of the family of `Q` exceeds `ρ` at some rule (in supremum), and, with a ceiling too,
`ρ` is the infimum over the
family of the supremum over the rules of the share scale: the Perron value is the least share
scale in supremum form and is never attained.

## Main results

* `PricedGrammars.CountableSkeleton.sub_mul_tsum_mul_discountedExpectedCharge_of_tsum_ne_top` —
  `(𝔰 - ρ) ⟨u, Γ̄^{γ,𝔰}_Q⟩ = ⟨u, d^γ⟩` for a summable left eigenvector `u` at `ρ`, a charge with a
  ceiling, a law and `ρ < 𝔰 < ∞`.
* `PricedGrammars.CountableSkeleton.exists_sub_mul_discountedExpectedCharge_le_add` — one
  `E < ∞` with `|(𝔰 - ρ) Γ̄^{γ,𝔰}_Q(R) - v(R) ⟨u, d^γ⟩| ≤ (𝔰 - ρ) E γ_max` for every normalised
  left eigenvector, every charge at most `γ_max`, every `𝔰 ∈ (ρ, ∞)` and every rule; T1, `(Dn)`,
  `ρ < ∞`.
* `PricedGrammars.CountableSkeleton.eventually_sub_mul_discountedExpectedCharge_le_add` — the
  uniform limit `(𝔰 - ρ) Γ̄^{γ,𝔰}_Q → v ⟨u, d^γ⟩` as `𝔰 ↓ ρ`; same hypotheses.
* `PricedGrammars.CountableSkeleton.eventually_shareScaleReadOff_le_add` — the read-off at share
  scale `𝔰` tends to the size-biased production law uniformly in the rule and the production;
  T1, `(Dn)`, `ρ < ∞`, a charge floor and a ceiling.
* `PricedGrammars.CountableSkeleton.radius_lt_iSup_shareScale_lawFamily`,
  `PricedGrammars.CountableSkeleton.iInf_iSup_shareScale_lawFamily_eq_radius` — at every point
  `y ∈ (0, ∞)^V` of the family of `Q`, `ρ < sup_R ms_R`, and `ρ` is the infimum over `y` of
  `sup_R ms_R`; T1 and `ρ < ∞` (nonempty rule set), a charge floor for the first, a floor and a
  ceiling for the second.

## Modeling decisions

* The left eigenvector is quantified (`transpose (M_Q) • u = ρ • u` with `Σ u v = 1`); it exists and
  is unique under `(Dn)` and `ρ < ∞` (`NonnegKernel.BoundedPerronVector.exists_transpose_smul_eq`,
  `NonnegKernel.BoundedPerronVector.eq_of_transpose_smul_eq`) and is then summable, which the
  normalisation gives at once (`Σ u ≤ (inf v)⁻¹`).
* `ρ < ∞` is a hypothesis; on a law with boundedly many references per production it holds
  (`PricedGrammars.CountableSkeleton.radius_ne_top_of_hasBoundedRefs`).
* Uniform convergence in `[0, ∞]` is written as: for every `ε > 0`, eventually as `𝔰 ↓ ρ`, the two
  sides differ by at most `ε` at every rule (and production), in both directions.
* The size-biased production law is written out, `Q(p|R) Σ_S c_p(S) v(S) / (ρ v(R))`; the read-off
  is `CountableSkeleton.shareScaleReadOff`.
* The family of a law is `CountableSkeleton.lawFamily`; its share scale at a rule is
  `CountableSkeleton.shareScale`.

## Scope

* Irreducibility, boundedly many references per production (beyond `ρ < ∞`) and a finishing floor
  are not used; the pairing needs no Perron vector at all, only a summable left eigenvector.
* The uniform limit of the read-off needs the charge floor (the pairing `⟨u, d^γ⟩` must be
  positive); the limit of `(𝔰 - ρ) Γ̄` does not.
* Without `(Dn)` nothing uniform is claimed here; the pointwise wall of a light-block law is in
  `PricedGrammars/Countable/WallConstant.lean`.

## Tags

class D, wall, Doeblin condition, left eigenvector, pairing, share scale, read-off, size-biased
production law, least share scale
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The pairing with a summable left eigenvector**: for a law, a charge with a ceiling, a left
eigenvector `u` of the mean matrix at `ρ` with `Σ u < ∞` and a share scale `𝔰 ∈ (ρ, ∞)`,
`(𝔰 − ρ) ⟨u, Γ̄^{γ,𝔰}_Q⟩ = ⟨u, d^γ⟩`. -/
theorem sub_mul_tsum_mul_discountedExpectedCharge_of_tsum_ne_top
    {γ : ∀ R, G.Production R → ℝ≥0} (hb : G.IsBoundedCharge γ) (Q : G.ProperLaw)
    {u : V → ℝ≥0∞} {ρ s : ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = ρ • u) (hsum : ∑' R, u R ≠ ⊤)
    (hs : ρ < s) (hst : s ≠ ⊤) :
    (s - ρ) * ∑' R, u R * G.discountedExpectedCharge γ Q.rows s R =
      ∑' R, u R * G.chargePerNode γ Q.rows R := by
  obtain ⟨C, hC⟩ := hb
  have hd : ∑' R, u R * G.chargePerNode γ Q.rows R ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum (ENNReal.coe_ne_top (r := C))) ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun R => ?_
    gcongr
    simpa [chargePerNode_unitCharge Q] using chargePerNode_le_of_ceiling Q hC R
  have hfin : ∑' R, u R * G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ := by
    simp_rw [discountedExpectedCharge_apply]
    exact NonnegKernel.tsum_mul_discounted_ne_top_of_transpose_smul_eq hu hs hst hd
  exact sub_mul_tsum_mul_discountedExpectedCharge γ Q.rows hu (zero_le.trans_lt hs).ne' hst
    (ne_top_of_lt hs) hfin

variable {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF V}

/-- **The wall of class D, with a linear rate**: for a law whose mean matrix has a bounded Perron
vector with `ρ < ∞` and a Doeblin condition, there is `E < ∞` such that for every normalised left
eigenvector `u`, every charge at most `C`, every `𝔰 ∈ (ρ, ∞)` and every rule `R`,
`(𝔰 − ρ) Γ̄^{γ,𝔰}_Q(R)` and `v(R) ⟨u, d^γ⟩` differ by at most `(𝔰 − ρ) E C`. -/
theorem exists_sub_mul_discountedExpectedCharge_le_add (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius ≠ ⊤)
    (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) :
    ∃ E : ℝ≥0∞, E ≠ ⊤ ∧ ∀ u : V → ℝ≥0∞,
      NonnegKernel.transpose (G.meanMatrix Q.rows) • u = P.radius • u →
      ∑' R, u R * P.vec R = 1 → ∀ (γ : ∀ R, G.Production R → ℝ≥0) (C : ℝ≥0),
      (∀ R p, γ R p ≤ C) → ∀ s : ℝ≥0∞, P.radius < s → s ≠ ⊤ → ∀ R,
        (s - P.radius) * G.discountedExpectedCharge γ Q.rows s R ≤
            P.vec R * ∑' S, u S * G.chargePerNode γ Q.rows S + (s - P.radius) * (E * C) ∧
        P.vec R * ∑' S, u S * G.chargePerNode γ Q.rows S ≤
            (s - P.radius) * G.discountedExpectedCharge γ Q.rows s R +
              (s - P.radius) * (E * C) := by
  obtain ⟨E, hE, h⟩ := P.exists_sub_mul_discounted_le_add hρ hD
  refine ⟨E, hE, fun u hu hu1 γ C hC s hs hst R => ?_⟩
  rw [discountedExpectedCharge_apply]
  exact h u hu hu1 _ C (fun S => by
    simpa [chargePerNode_unitCharge Q] using chargePerNode_le_of_ceiling Q hC S) s hs hst R

/-- **The wall of class D is reached uniformly**: for a law whose mean matrix has a bounded Perron
vector with `ρ < ∞` and a Doeblin condition, a charge with a ceiling and a normalised left
eigenvector `u`, `(𝔰 − ρ) Γ̄^{γ,𝔰}_Q → v ⟨u, d^γ⟩` uniformly over the rules as `𝔰 ↓ ρ`. -/
theorem eventually_sub_mul_discountedExpectedCharge_le_add {γ : ∀ R, G.Production R → ℝ≥0}
    (hb : G.IsBoundedCharge γ) (Q : G.ProperLaw) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius ≠ ⊤) (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = P.radius • u)
    (hu1 : ∑' R, u R * P.vec R = 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] P.radius, ∀ R,
      (s - P.radius) * G.discountedExpectedCharge γ Q.rows s R ≤
          P.vec R * ∑' S, u S * G.chargePerNode γ Q.rows S + ε ∧
        P.vec R * ∑' S, u S * G.chargePerNode γ Q.rows S ≤
          (s - P.radius) * G.discountedExpectedCharge γ Q.rows s R + ε := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨E, hE, h⟩ := exists_sub_mul_discountedExpectedCharge_le_add Q P hρ hD
  have hlim : Tendsto (fun s => (s - P.radius) * (E * C)) (𝓝[>] P.radius) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.sub (tendsto_id (x := 𝓝 P.radius)) tendsto_const_nhds (Or.inr hρ)
    rw [tsub_self] at h1
    have h2 : Tendsto (fun s => (s - P.radius) * (E * C)) (𝓝[>] P.radius)
        (𝓝 (0 * (E * C))) :=
      ENNReal.Tendsto.mul_const (h1.mono_left nhdsWithin_le_nhds)
        (Or.inr (ENNReal.mul_ne_top hE ENNReal.coe_ne_top))
    rwa [zero_mul] at h2
  filter_upwards [hlim.eventually (Iio_mem_nhds hε),
    Ioo_mem_nhdsGT (lt_top_iff_ne_top.2 hρ)] with s hsε hs R
  obtain ⟨h1, h2⟩ := h u hu hu1 γ C hC s hs.1 hs.2.ne R
  have hle : (s - P.radius) * (E * C) ≤ ε := le_of_lt hsε
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

/-- For `0 < ρ < ∞` and `c < ∞`, `1 - (1 - (s - ρ) c) ρ ((1 + (s - ρ) c) s)⁻¹` tends to zero in
`[0, ∞]` as `s ↓ ρ`. -/
private theorem tendsto_one_sub_mul_inv_nhdsGT {ρ c0 : ℝ≥0∞} (hρ0 : ρ ≠ 0) (hρ : ρ ≠ ⊤)
    (hc0t : c0 ≠ ⊤) :
    Tendsto (fun s => 1 - (1 - (s - ρ) * c0) * ρ * ((1 + (s - ρ) * c0) * s)⁻¹) (𝓝[>] ρ)
      (𝓝 0) := by
  have hη : Tendsto (fun s => (s - ρ) * c0) (𝓝[>] ρ) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.sub (tendsto_id (x := 𝓝 ρ)) tendsto_const_nhds (Or.inr hρ)
    rw [tsub_self] at h1
    have h2 : Tendsto (fun s => (s - ρ) * c0) (𝓝[>] ρ) (𝓝 (0 * c0)) :=
      ENNReal.Tendsto.mul_const (h1.mono_left nhdsWithin_le_nhds) (Or.inr hc0t)
    rwa [zero_mul] at h2
  have h1m : Tendsto (fun s => 1 - (s - ρ) * c0) (𝓝[>] ρ) (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hη (Or.inl ENNReal.one_ne_top)
  have h1p : Tendsto (fun s => 1 + (s - ρ) * c0) (𝓝[>] ρ) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add hη
  have hid : Tendsto (fun s : ℝ≥0∞ => s) (𝓝[>] ρ) (𝓝 ρ) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun s => ((1 + (s - ρ) * c0) * s)⁻¹) (𝓝[>] ρ)
      (𝓝 (1 * ρ)⁻¹) :=
    tendsto_inv_iff.2 (ENNReal.Tendsto.mul h1p (Or.inl one_ne_zero) hid
      (Or.inr ENNReal.one_ne_top))
  have hnum : Tendsto (fun s => (1 - (s - ρ) * c0) * ρ) (𝓝[>] ρ)
      (𝓝 (1 * ρ)) := ENNReal.Tendsto.mul_const h1m (Or.inr hρ)
  have hl : Tendsto (fun s => (1 - (s - ρ) * c0) * ρ *
      ((1 + (s - ρ) * c0) * s)⁻¹) (𝓝[>] ρ) (𝓝 1) := by
    have h := ENNReal.Tendsto.mul hnum (Or.inl (by simpa using hρ0)) hden
      (Or.inr (by simpa using hρ))
    rwa [one_mul, ENNReal.mul_inv_cancel hρ0 hρ] at h
  have h1l : Tendsto (fun s => 1 - (1 - (s - ρ) * c0) * ρ *
      ((1 + (s - ρ) * c0) * s)⁻¹) (𝓝[>] ρ) (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hl (Or.inl ENNReal.one_ne_top)
  exact h1l

/-- **A lower bound for the read-off from two-sided bounds on the discounted charge**: if
`(1 - η) v(S) k ≤ Γ̄^{γ,s}_Q(S)` at every rule `S` and `Γ̄^{γ,s}_Q(R) ≤ (1 + η) v(R) k`, with
`0 < k < ∞` and `0 < v(R) < ∞`, then `(1 - η) ρ ((1 + η) s)⁻¹` times
`Q(p|R) Σ_S c_p(S) v(S) / (ρ v(R))` is at most the read-off at share scale `s`. -/
private theorem mul_le_shareScaleReadOff_of_bounds {γ : ∀ R, G.Production R → ℝ≥0}
    (Q : G.ProperLaw) {v : V → ℝ≥0∞} {ρ s η k : ℝ≥0∞}
    (hk0 : k ≠ 0) (hkt : k ≠ ⊤) {R : V} (hvR0 : v R ≠ 0) (hvRt : v R ≠ ⊤)
    (hlo : ∀ S, (1 - η) * (v S * k) ≤ G.discountedExpectedCharge γ Q.rows s S)
    (hup : G.discountedExpectedCharge γ Q.rows s R ≤ (1 + η) * (v R * k)) (q : G.Production R) :
    (1 - η) * ρ * ((1 + η) * s)⁻¹ * (Q.rows R q *
        (∑ S ∈ (G.mult R q).support, (G.mult R q S : ℝ≥0∞) * v S) / (ρ * v R)) ≤
      G.shareScaleReadOff γ s Q R q := by
  rcases eq_or_ne η ⊤ with hηt | hηt
  · simp [hηt]
  have h1η0 : 1 + η ≠ 0 := by simp
  have h1ηt : 1 + η ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hηt⟩
  set X := ∑ S ∈ (G.mult R q).support, (G.mult R q S : ℝ≥0∞) * v S
  set Y := ∑ S ∈ (G.mult R q).support,
    (G.mult R q S : ℝ≥0∞) * G.discountedExpectedCharge γ Q.rows s S
  have hY : (1 - η) * k * X ≤ Y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    calc (1 - η) * k * ((G.mult R q S : ℝ≥0∞) * v S)
        = (G.mult R q S : ℝ≥0∞) * ((1 - η) * (v S * k)) := by ring
      _ ≤ (G.mult R q S : ℝ≥0∞) * G.discountedExpectedCharge γ Q.rows s S := by
        gcongr; exact hlo S
  have hinv : ((1 + η) * (v R * k))⁻¹ = (1 + η)⁻¹ * ((v R)⁻¹ * k⁻¹) := by
    rw [ENNReal.mul_inv (Or.inl h1η0) (Or.inl h1ηt), ENNReal.mul_inv (Or.inl hvR0) (Or.inl hvRt)]
  calc (1 - η) * ρ * ((1 + η) * s)⁻¹ * (Q.rows R q * X / (ρ * v R))
      = (1 - η) * (1 + η)⁻¹ * s⁻¹ * Q.rows R q * X * (v R)⁻¹ * (ρ * ρ⁻¹) := by
        rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl h1η0) (Or.inl h1ηt),
          ENNReal.mul_inv (Or.inr hvRt) (Or.inr hvR0)]
        ring
    _ ≤ (1 - η) * (1 + η)⁻¹ * s⁻¹ * Q.rows R q * X * (v R)⁻¹ * (k * k⁻¹) := by
        rw [ENNReal.mul_inv_cancel hk0 hkt]
        exact mul_le_mul' le_rfl (ENNReal.mul_inv_le_one ρ)
    _ = Q.rows R q * ((1 - η) * k * X) * ((1 + η) * (v R * k))⁻¹ * s⁻¹ := by
        rw [hinv]; ring
    _ ≤ Q.rows R q * Y * (G.discountedExpectedCharge γ Q.rows s R)⁻¹ * s⁻¹ := by
        gcongr Q.rows R q * ?_ * ?_ * s⁻¹
        exact ENNReal.inv_le_inv.2 hup
    _ ≤ Q.rows R q * G.prodCharge γ (G.discountedExpectedCharge γ Q.rows s) q *
          (G.discountedExpectedCharge γ Q.rows s R)⁻¹ * s⁻¹ := by
        gcongr
        exact le_add_self
    _ = G.shareScaleReadOff γ s Q R q := by
        simp only [shareScaleReadOff, lawFamily_apply, ← ProperLaw.rows_apply, div_eq_mul_inv]

/-- **The read-off of class D tends to the size-biased production law, uniformly**: for a law whose
mean matrix has a bounded Perron vector with `ρ < ∞` and a Doeblin condition, and a charge with a
floor and a ceiling, the read-off at share scale `𝔰` tends to
`Q(p|R) Σ_S c_p(S) v(S) / (ρ v(R))` as `𝔰 ↓ ρ`, uniformly over the rules `R` and the productions
`p`. -/
theorem eventually_shareScaleReadOff_le_add {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ) (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius ≠ ⊤)
    (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] P.radius, ∀ R (p : G.Production R),
      G.shareScaleReadOff γ s Q R p ≤ Q.rows R p *
          (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * P.vec S) /
          (P.radius * P.vec R) + ε ∧
        Q.rows R p * (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * P.vec S) /
          (P.radius * P.vec R) ≤ G.shareScaleReadOff γ s Q R p + ε := by
  have hρ0 : P.radius ≠ 0 := P.radius_ne_zero hD
  obtain ⟨u, hu, hu1, -, -⟩ := P.exists_transpose_smul_eq hρ hD
  obtain ⟨cf, hcf, hcfle⟩ := hfl
  obtain ⟨C, hC⟩ := hb
  obtain ⟨a, ha, hav⟩ := P.lower
  obtain ⟨E, hE, hlin⟩ := exists_sub_mul_discountedExpectedCharge_le_add Q P hρ hD
  have hdC : ∀ R, G.chargePerNode γ Q.rows R ≤ C := fun R => by
    simpa [chargePerNode_unitCharge Q] using chargePerNode_le_of_ceiling Q hC R
  have hdf : ∀ R, (cf : ℝ≥0∞) ≤ G.chargePerNode γ Q.rows R := fun R => by
    simpa [chargePerNode_unitCharge Q] using chargePerNode_ge_of_floor Q hcfle R
  set K := ∑' S, u S * G.chargePerNode γ Q.rows S with hKdef
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  have hsum : ∑' S, u S ≤ (a : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, ← hu1, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun S => by gcongr; exact hav S
  have hsum0 : ∑' S, u S ≠ 0 := by
    intro h0
    rw [ENNReal.tsum_eq_zero] at h0
    simp [h0] at hu1
  have hKt : K ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C))
      (ENNReal.inv_ne_top.2 ha0)) ?_
    calc K ≤ ∑' S, u S * C := ENNReal.tsum_le_tsum fun S => by gcongr; exact hdC S
      _ = C * ∑' S, u S := by rw [ENNReal.tsum_mul_right, mul_comm]
      _ ≤ C * (a : ℝ≥0∞)⁻¹ := by gcongr
  have hK0 : K ≠ 0 := by
    have : (cf : ℝ≥0∞) * ∑' S, u S ≤ K := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun S => by rw [mul_comm]; gcongr; exact hdf S
    exact (lt_of_lt_of_le (ENNReal.mul_pos (by exact_mod_cast hcf.ne') hsum0) this).ne'
  have haK0 : (a : ℝ≥0∞) * K ≠ 0 := mul_ne_zero ha0 hK0
  have haKt : (a : ℝ≥0∞) * K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hKt
  set c0 : ℝ≥0∞ := E * C * ((a : ℝ≥0∞) * K)⁻¹ with hc0
  have hc0t : c0 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hE ENNReal.coe_ne_top)
    (ENNReal.inv_ne_top.2 haK0)
  have h1l : Tendsto (fun s => 1 - (1 - (s - P.radius) * c0) * P.radius *
      ((1 + (s - P.radius) * c0) * s)⁻¹) (𝓝[>] P.radius) (𝓝 0) :=
    tendsto_one_sub_mul_inv_nhdsGT hρ0 hρ hc0t
  filter_upwards [h1l.eventually (Iio_mem_nhds hε),
    Ioo_mem_nhdsGT (lt_top_iff_ne_top.2 hρ)] with s hsε hs R p
  set ρ := P.radius
  set η := (s - ρ) * c0 with hηdef
  have hs0 : s ≠ 0 := (zero_le.trans_lt hs.1).ne'
  have hst : s ≠ ⊤ := hs.2.ne
  have hsρ0 : s - ρ ≠ 0 := (tsub_pos_of_lt hs.1).ne'
  have hsρt : s - ρ ≠ ⊤ := ENNReal.sub_ne_top hst
  have hηt : η ≠ ⊤ := ENNReal.mul_ne_top hsρt hc0t
  have h1ηt : 1 + η ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hηt⟩
  have hηeq : (s - ρ) * (E * C) = η * ((a : ℝ≥0∞) * K) := by
    rw [hηdef, hc0, mul_assoc, mul_assoc, ENNReal.inv_mul_cancel haK0 haKt, mul_one]
  have hlow : ∀ S, (1 - η) * (P.vec S * K) ≤ (s - ρ) * G.discountedExpectedCharge γ Q.rows s S :=
    fun S => by
      have hX : P.vec S * K ≠ ⊤ := ENNReal.mul_ne_top (P.vec_ne_top S) hKt
      have hηX : (s - ρ) * (E * C) ≤ η * (P.vec S * K) := by
        rw [hηeq]; gcongr; exact hav S
      rw [ENNReal.sub_mul (fun _ _ => hX), one_mul]
      exact tsub_le_iff_right.2 ((hlin u hu hu1 γ C hC s hs.1 hst S).2.trans (by gcongr))
  have hup : (s - ρ) * G.discountedExpectedCharge γ Q.rows s R ≤ (1 + η) * (P.vec R * K) := by
    have hηX : (s - ρ) * (E * C) ≤ η * (P.vec R * K) := by
      rw [hηeq]; gcongr; exact hav R
    calc (s - ρ) * G.discountedExpectedCharge γ Q.rows s R
        ≤ P.vec R * K + (s - ρ) * (E * C) := (hlin u hu hu1 γ C hC s hs.1 hst R).1
      _ ≤ P.vec R * K + η * (P.vec R * K) := by gcongr
      _ = (1 + η) * (P.vec R * K) := by ring
  have hcancel : ∀ x : ℝ≥0∞, (s - ρ) * x * (s - ρ)⁻¹ = x := fun x => by
    rw [mul_comm (s - ρ), mul_assoc, ENNReal.mul_inv_cancel hsρ0 hsρt, mul_one]
  have hΓlo : ∀ S, (1 - η) * (P.vec S * K) * (s - ρ)⁻¹ ≤
      G.discountedExpectedCharge γ Q.rows s S := fun S => by
    calc (1 - η) * (P.vec S * K) * (s - ρ)⁻¹
        ≤ (s - ρ) * G.discountedExpectedCharge γ Q.rows s S * (s - ρ)⁻¹ :=
          mul_le_mul_left (hlow S) _
      _ = G.discountedExpectedCharge γ Q.rows s S := hcancel _
  have hΓup : G.discountedExpectedCharge γ Q.rows s R ≤ (1 + η) * (P.vec R * K) * (s - ρ)⁻¹ := by
    calc G.discountedExpectedCharge γ Q.rows s R
        = (s - ρ) * G.discountedExpectedCharge γ Q.rows s R * (s - ρ)⁻¹ := (hcancel _).symm
      _ ≤ (1 + η) * (P.vec R * K) * (s - ρ)⁻¹ := by gcongr
  have hΓt : G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top h1ηt
      (ENNReal.mul_ne_top (P.vec_ne_top R) hKt)) (ENNReal.inv_ne_top.2 hsρ0)) hΓup
  have hΓ0 : G.discountedExpectedCharge γ Q.rows s R ≠ 0 :=
    (discountedExpectedCharge_pos (fun R p => lt_of_lt_of_le hcf (hcfle R p)) Q hst R).ne'
  -- the two rows
  have hvR0 : P.vec R ≠ 0 := (P.vec_pos R).ne'
  have hvRt : P.vec R ≠ ⊤ := P.vec_ne_top R
  have hr : ∑' q, G.shareScaleReadOff γ s Q R q ≤ 1 :=
    (tsum_shareScaleReadOff γ Q hs0 hst hΓ0 hΓt).le
  have ht : ∑' q, Q.rows R q *
      (∑ S ∈ (G.mult R q).support, (G.mult R q S : ℝ≥0∞) * P.vec S) / (ρ * P.vec R) = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← meanMatrix_smul_apply, P.eq, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_inv_cancel (mul_ne_zero hρ0 hvR0) (ENNReal.mul_ne_top hρ hvRt)
  have hlq : ∀ q : G.Production R, (1 - η) * ρ * ((1 + η) * s)⁻¹ * (Q.rows R q *
      (∑ S ∈ (G.mult R q).support, (G.mult R q S : ℝ≥0∞) * P.vec S) / (ρ * P.vec R)) ≤
      G.shareScaleReadOff γ s Q R q :=
    mul_le_shareScaleReadOff_of_bounds Q (k := K * (s - ρ)⁻¹)
      (mul_ne_zero hK0 (ENNReal.inv_ne_zero.2 hsρt))
      (ENNReal.mul_ne_top hKt (ENNReal.inv_ne_top.2 hsρ0)) hvR0 hvRt
      (fun S => by simpa only [mul_assoc] using hΓlo S) (by simpa only [mul_assoc] using hΓup)
  obtain ⟨h1, h2⟩ := ENNReal.le_add_one_sub_of_mul_le hr ht hlq p
  have hle : 1 - (1 - η) * ρ * ((1 + η) * s)⁻¹ ≤ ε := le_of_lt hsε
  exact ⟨h2.trans (by gcongr), h1.trans (by gcongr)⟩

/-- **The Perron value lies below the supremum of the share scale along the family**: for a law
whose mean matrix has a bounded Perron vector with `ρ < ∞`, a charge with a floor and every point
`y ∈ (0, ∞)^V` of the family of the law, `ρ < sup_R ms_R(y)` (nonempty rule set). -/
theorem radius_lt_iSup_shareScale_lawFamily [Nonempty V] {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (Q : G.ProperLaw) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius ≠ ⊤) {y : V → ℝ≥0∞} (hpos : ∀ R, 0 < y R) (hfin : ∀ R, y R ≠ ⊤) :
    P.radius < ⨆ R, G.shareScale (G.lawFamily γ Q y) R := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨cf, hcf, hcfle⟩ := hfl
  obtain ⟨R₀⟩ := ‹Nonempty V›
  have hdf : ∀ R, (cf : ℝ≥0∞) ≤ G.chargePerNode γ Q.rows R := fun R => by
    simpa [chargePerNode_unitCharge Q] using chargePerNode_ge_of_floor Q hcfle R
  have hst : (⨆ R, G.shareScale (G.lawFamily γ Q y) R) ≠ ⊤ := ne_top_of_le_ne_top hρ hcon
  have hs0 : (⨆ R, G.shareScale (G.lawFamily γ Q y) R) ≠ 0 := by
    have h2 : 0 < G.shareScale (G.lawFamily γ Q y) R₀ := by
      rw [shareScale_lawFamily, Pi.add_apply]
      refine ENNReal.div_pos (lt_of_lt_of_le ?_ ((hdf R₀).trans le_self_add)).ne' (hfin R₀)
      exact_mod_cast hcf
    exact (h2.trans_le (le_iSup (fun R => G.shareScale (G.lawFamily γ Q y) R) R₀)).ne'
  have hle := discountedExpectedCharge_le_of_shareScale_lawFamily_le Q hs0 hst hpos hfin
    (fun R => le_iSup (fun R => G.shareScale (G.lawFamily γ Q y) R) R)
  have h := mul_discountedExpectedCharge_le_of_mul_chargePerNode_le
    (⨆ R, G.shareScale (G.lawFamily γ Q y) R) (γ' := G.unitCharge)
    (fun R => chargePerNode_ge_of_floor Q hcfle R) R₀
  rw [discountedExpectedCharge_apply, chargePerNode_unitCharge Q] at h
  have htop := P.tsum_discounted_one_eq_top hs0 hst hcon R₀
  rw [show (1 : V → ℝ≥0∞) = fun _ => 1 from rfl, htop,
    ENNReal.mul_top (by exact_mod_cast hcf.ne')] at h
  exact hfin R₀ (top_le_iff.1 (h.trans (hle R₀)))

/-- **The Perron value is the least share scale along the family, in supremum form**: for a law
whose mean matrix has a bounded Perron vector with `ρ < ∞` and a charge with a floor and a
ceiling, the infimum over the points `y ∈ (0, ∞)^V` of the family of `sup_R ms_R(y)` is `ρ`
(nonempty rule set); with `CountableSkeleton.radius_lt_iSup_shareScale_lawFamily` it is never
attained. -/
theorem iInf_iSup_shareScale_lawFamily_eq_radius [Nonempty V] {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ) (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius ≠ ⊤) :
    ⨅ (y : V → ℝ≥0∞) (_ : ∀ R, 0 < y R ∧ y R ≠ ⊤), ⨆ R, G.shareScale (G.lawFamily γ Q y) R =
      P.radius := by
  refine le_antisymm ?_ (le_iInf₂ fun y hy => (radius_lt_iSup_shareScale_lawFamily hfl Q P hρ
    (fun R => (hy R).1) (fun R => (hy R).2)).le)
  obtain ⟨C, hC⟩ := hb
  obtain ⟨a, ha, hav⟩ := P.lower
  have hdC : ∀ R, G.chargePerNode γ Q.rows R ≤ C := fun R => by
    simpa [chargePerNode_unitCharge Q] using chargePerNode_le_of_ceiling Q hC R
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hae0 : (a : ℝ≥0∞) * ε ≠ 0 :=
    mul_ne_zero (by exact_mod_cast ha.ne') (by exact_mod_cast hε.ne')
  have haet : (a : ℝ≥0∞) * ε ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  set t : ℝ≥0∞ := (C : ℝ≥0∞) / ((a : ℝ≥0∞) * ε) + 1 with htdef
  have ht0 : t ≠ 0 := by simp [htdef]
  have htt : t ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top ENNReal.coe_ne_top hae0,
    ENNReal.one_ne_top⟩
  have hC' : (C : ℝ≥0∞) ≤ ε * (t * a) := by
    calc (C : ℝ≥0∞) = C / ((a : ℝ≥0∞) * ε) * ((a : ℝ≥0∞) * ε) :=
          (ENNReal.div_mul_cancel hae0 haet).symm
      _ ≤ t * ((a : ℝ≥0∞) * ε) := by gcongr; exact le_self_add
      _ = ε * (t * a) := by ring
  have hy : ∀ R, 0 < (t • P.vec) R ∧ (t • P.vec) R ≠ ⊤ := fun R => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨ENNReal.mul_pos ht0 (P.vec_pos R).ne', ENNReal.mul_ne_top htt (P.vec_ne_top R)⟩
  refine (iInf₂_le (t • P.vec) hy).trans (iSup_le fun R => ?_)
  have htv0 : t * P.vec R ≠ 0 := mul_ne_zero ht0 (P.vec_pos R).ne'
  have htvt : t * P.vec R ≠ ⊤ := ENNReal.mul_ne_top htt (P.vec_ne_top R)
  rw [shareScale_lawFamily, Pi.add_apply, smul_comm, P.eq]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.add_div, show t * (P.radius * P.vec R) = P.radius * (t * P.vec R) by ring,
    ENNReal.mul_div_cancel_right htv0 htvt, add_comm]
  gcongr
  refine ENNReal.div_le_of_le_mul ((hdC R).trans (hC'.trans ?_))
  gcongr
  exact hav R

end CountableSkeleton

end PricedGrammars

end
