/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.LeastDerivationSize
import PricedGrammars.Classical.Analysis.WeightedHarmonicMeanRange
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.CertifiedShareSets
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.InfiniteProductions
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.RuleCut
import PricedGrammars.Countable.SolvedChargeComparison
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Base profiles, targets and references on countable skeletons

Part of what a tuner does with a profile is to mix it with a base profile, and part of what it
asks of a profile is a target of solved charges, given per rule or as count equalities. This
module reads these on countable skeletons, under a charge floor where a uniqueness is needed.

* **A grounded base.** If a base profile `sp⁰` gives share at least `c` to a terminal production
  `e_R` of every rule, every mixture `sp = (1 − λ)sp′ + λsp⁰` (`λ ∈ (0, 1]`) has
  `Γ̄_sp(R) ≤ γ(e_R)/sp(e_R) ≤ γ(e_R)/(λc)`; when `c > 0`, `sp′` and `sp⁰` are share profiles and
  `sup_R γ(e_R) < ∞` it is a bounded-charge profile, hence under a floor exact, and its mean matrix
  then has `ℓ∞` spectral radius at most `1 − λc`. The share-shrink margin carries rule by rule:
  `Φ_sp ≤ Φ_{λsp⁰}` and the structural bound at `λsp⁰` is a supersolution.
* **A witness base.** The bounded-charge profiles' witness condition passes from a base to every
  mixture with the share floor scaled by `λ`, and a base meeting it exists, at charges in
  `[γ_min, γ_max]`, iff the least derivation sizes are bounded over the rules.
* **The default base** (constant on each row) exists iff every rule has finitely many productions.
* **Targets as solved charges.** A profile prices a target `T` exactly when
  `Σ_p sp_p/γ_T(p) = 1/T(R)` at every rule; at a positive charge such a profile exists iff at every
  rule `T(R)` lies strictly between `inf_p γ_T(p)` and `sup_p γ_T(p)` or all `γ_T(p)` equal `T(R)` —
  on a rule with infinitely many productions the interval is open. Under a floor the target is then
  the solved charge of every profile of its slice, and their law's expected charge only at an exact
  profile.
* **Count targets.** For a strictly positive law `Q` of finite expected charge at a positive charge,
  the count equalities at `Q` hold iff `T = d_Q + M_Q T`, i.e. iff `T` is in the fibre
  `Γ̄^γ_Q + (finite harmonic functions of M_Q)`; the profile with solved charge `T` and law `Q` is
  the read-off at the target, `sp^T`, under a charge floor the exact read-off only when
  `T = Γ̄^γ_Q`.

## Main results

* `CountableSkeleton.chargedLfp_mixture_groundedBase` — the grounded-base bounds,
  boundedness, exactness and the `ℓ∞` spectral radius at most `1 − λc`, packaged;
  `CountableSkeleton.linftySpectralRadius_meanMatrix_mixture_le_one_sub_mul_div` — the margin
  `1 − λc·γ_min/γ_max`, which it implies.
* `CountableSkeleton.chargedLfp_mixture_le_structuralBound` — the shrink margin rule by
  rule: `Φ_sp ≤ Φ_{λsp⁰}`, the structural bound at `λsp⁰` is a supersolution, `Γ̄_sp` lies below it.
* `CountableSkeleton.exists_witnessBase_iff` — the witness condition passes to every mixture, and
  a base meeting it exists iff least derivation sizes are bounded (charge floor, bounded charge).
* `CountableSkeleton.exists_isShareProfile_forall_eq_iff` — a profile constant on every row
  exists iff every rule has finitely many productions.
* `CountableSkeleton.targetSlice` — the per-rule check and the slice under a floor, packaged; its
  parts are `CountableSkeleton.chargedPhiAtShares_apply_eq_iff_tsum` and
  `CountableSkeleton.exists_isShareProfile_chargedPhiAtShares_eq_iff`.
* `CountableSkeleton.countTarget` — the count equalities, the fibre and the read-off at the
  target, packaged; its parts are `CountableSkeleton.tsum_prodCharge_mul_uses_eq_iff` and
  `CountableSkeleton.lawFamily_readOffAtTarget`.

## Modeling decisions

* **Mixtures** are `(1 − λ) • sp′ + λ • sp⁰` in the `[0, ∞]`-module of share functions, with
  `λ ∈ (0, 1]` a `[0, ∞]` number.
* **The witness condition** is the one of `CountableSkeleton.mem_boundedChargeProfiles_of_witness`:
  a production `w R` at every rule, a rank `ht < n_w` falling along the references of the `w R`,
  at most `bd` references per production, charges at most `γ_max`, shares at least `sf > 0`.
* **A target** is `T : V → [0, ∞]`, positive and finite at every rule; `γ_T(p)` is
  `CountableSkeleton.prodCharge γ T p`. The interval is stated with `⨅` and `⨆` over the row in
  `[0, ∞]`, so it reads the same on finite and rules with infinitely many productions.
* **Expected uses** at a rule are `v(R)·Q(p|R)` for a visit vector `v` positive and finite at the
  rule (the tree-law visitation of a start, at a rule it reaches); the count equality at `R` is
  `Σ_p γ_T(p)·t(p) = T(R)·Σ_p t(p)`, the `[0, ∞]` form of `Σ_p (γ_T(p) − T(R))·t(p) = 0`.
* **The read-off at a target** is the family of the law at the target,
  `CountableSkeleton.lawFamily γ Q T`; the exact read-off is `CountableSkeleton.chartInv γ Q`.

## Scope

* The operations that carry a base into a law (pseudo-shares, shrink, adapting to a base,
  tempering, the maximum a posteriori estimate) are not built on countable skeletons; only the base
  profiles and the mixtures are.
* That no base profile meets the witness condition on a given skeleton follows, under a charge floor
  at a bounded charge, from unbounded least derivation sizes by
  `CountableSkeleton.exists_witnessBase_iff`; such a skeleton is in
  `CountableSkeleton.BoundaryWalkWitness.not_exists_witnessBase`. That some mixture is inexact for
  every base is not claimed.
* The witness values on a chain (a target passing the check whose slice is an inexact profile, a
  count target met by an exact profile) are not restated here.

## Tags

countable skeleton, base profile, mixture, terminal production, bounded-charge profile, target,
interval check, count equality, harmonic part, read-off
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-! ### Mixtures with a base profile -/

/-- The value of a mixture of two share functions. -/
theorem mixture_apply (sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞) (lam : ℝ≥0∞) (R : V)
    (p : G.Production R) :
    ((1 - lam) • sp' + lam • sp₀) R p = (1 - lam) * sp' R p + lam * sp₀ R p := rfl

/-- A mixture of two profiles at a coefficient in `[0, 1]` is a profile. -/
theorem isShareProfile_mixture {sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞} (hsp' : G.IsShareProfile sp')
    (hsp₀ : G.IsShareProfile sp₀) {lam : ℝ≥0∞} (hlam1 : lam ≤ 1) :
    G.IsShareProfile ((1 - lam) • sp' + lam • sp₀) :=
  convex_setOf_isShareProfile hsp' hsp₀ zero_le zero_le (tsub_add_cancel_of_le hlam1)

/-- The mixture lies above the scaled base. -/
theorem smul_le_mixture (sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞) (lam : ℝ≥0∞) (R : V)
    (p : G.Production R) : lam * sp₀ R p ≤ ((1 - lam) • sp' + lam • sp₀) R p := by
  rw [mixture_apply]; exact le_add_self

/-- **The grounded-base bound**: if the base gives share at least `c` to a terminal production `e_R`
of every rule, every mixture has `Γ̄_sp(R) ≤ γ(e_R)/sp(e_R) ≤ γ(e_R)/(λc)`. Here `sp′` and `sp⁰` are
share profiles and `λ ≤ 1`. -/
theorem chargedLfp_mixture_le_of_isTerminal {sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞}
    (hsp' : G.IsShareProfile sp') (hsp₀ : G.IsShareProfile sp₀) {lam : ℝ≥0∞} (hlam1 : lam ≤ 1)
    {e : ∀ R, G.Production R} (he : ∀ R, G.IsTerminal (e R)) {c : ℝ≥0∞}
    (hc : ∀ R, c ≤ sp₀ R (e R)) (R : V) :
    G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀) R ≤
        (γ R (e R) : ℝ≥0∞) / ((1 - lam) • sp' + lam • sp₀) R (e R) ∧
      (γ R (e R) : ℝ≥0∞) / ((1 - lam) • sp' + lam • sp₀) R (e R) ≤
        (γ R (e R) : ℝ≥0∞) / (lam * c) :=
  ⟨chargedLfp_le_div_of_isTerminal (isShareProfile_mixture hsp' hsp₀ hlam1) (he R),
    ENNReal.div_le_div_left ((mul_le_mul' (le_refl lam) (hc R)).trans
      (smul_le_mixture sp' sp₀ lam R (e R))) _⟩

/-- **A grounded mixture is a bounded-charge profile** when the charges of the grounding terminal
productions are bounded, `λ > 0` and `c > 0`. Here `sp′` and `sp⁰` are share profiles, `λ ≤ 1`, and
`sp⁰` gives share at least `c` to a terminal production of every rule. -/
theorem mixture_mem_boundedChargeProfiles {sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞}
    (hsp' : G.IsShareProfile sp') (hsp₀ : G.IsShareProfile sp₀) {lam : ℝ≥0∞} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {e : ∀ R, G.Production R} (he : ∀ R, G.IsTerminal (e R)) {c : ℝ≥0∞}
    (hc0 : 0 < c) (hc : ∀ R, c ≤ sp₀ R (e R)) {C : ℝ≥0} (hC : ∀ R, γ R (e R) ≤ C) :
    (1 - lam) • sp' + lam • sp₀ ∈ G.boundedChargeProfiles γ := by
  refine ⟨isShareProfile_mixture hsp' hsp₀ hlam1, ?_⟩
  have hlc : lam * c ≠ 0 := (ENNReal.mul_pos hlam0.ne' hc0.ne').ne'
  refine lt_of_le_of_lt (iSup_le fun R => ?_) (ENNReal.div_lt_top (ENNReal.coe_ne_top (r := C)) hlc)
  obtain ⟨h1, h2⟩ := chargedLfp_mixture_le_of_isTerminal (γ := γ) hsp' hsp₀ hlam1 he hc R
  exact h1.trans (h2.trans (ENNReal.div_le_div_right (ENNReal.coe_le_coe.mpr (hC R)) _))

/-- At a terminal production the spine stops with probability at least the share:
`sp_e ≤ d_x(R)/x(R)` at a solved charge. -/
theorem le_spineKilling_of_isTerminal {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) {R : V} {e : G.Production R} (he : G.IsTerminal e) :
    m R e ≤ G.spineKilling γ m x R := by
  rw [spineKilling_apply]
  refine ENNReal.le_div_iff_mul_le (Or.inl (hx.pos R).ne') (Or.inl (hx.ne_top R)) |>.mpr ?_
  rw [← hx.pricingOutput_mul_prodCharge e, prodCharge_of_isTerminal γ x he, chargePerNode_apply]
  exact ENNReal.le_tsum (f := fun p => G.pricingOutput γ m x R p * γ R p) e

/-- **The margin of a grounded mixture**: under a charge floor, with the grounding charges bounded,
the mean matrix of the mixture's pricing output has `ℓ∞` spectral radius at most `1 − λc`. Here
`sp′` and `sp⁰` are share profiles, `0 < λ ≤ 1`, `c > 0`, and `sp⁰` gives share at least `c` to a
terminal production of every rule. -/
theorem linftySpectralRadius_meanMatrix_mixture_le {sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞}
    (hfl : G.HasChargeFloor γ) (hsp' : G.IsShareProfile sp') (hsp₀ : G.IsShareProfile sp₀)
    {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {e : ∀ R, G.Production R}
    (he : ∀ R, G.IsTerminal (e R)) {c : ℝ≥0∞} (hc0 : 0 < c) (hc : ∀ R, c ≤ sp₀ R (e R))
    {C : ℝ≥0} (hC : ∀ R, γ R (e R) ≤ C) :
    (G.meanMatrix (G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
      (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀)))).linftySpectralRadius ≤
      1 - lam * c := by
  set sp := (1 - lam) • sp' + lam • sp₀
  have hm := mixture_mem_boundedChargeProfiles (γ := γ) hsp' hsp₀ hlam0 hlam1 he hc0 hc hC
  have hx := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  have hsmul : G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp)) •
      G.chargedLfp γ sp ≤ (1 - lam * c) • G.chargedLfp γ sp := by
    intro R
    refine hx.meanMatrix_smul_apply_le_one_sub_mul hm.1.isClosedShareProfile ?_
    exact ((mul_le_mul' (le_refl lam) (hc R)).trans (smul_le_mixture sp' sp₀ lam R (e R))).trans
      (le_spineKilling_of_isTerminal hx (he R))
  exact NonnegKernel.linftySpectralRadius_le_of_smul_le hsmul
    (fun S => leastCharge_le_chargedPhiAtShares γ (hm.1.2 S).le _ |>.trans_eq
      (congrFun hx.fixed S))
    (le_iSup _) ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne' hm.2.ne

/-- **The margin in the form `1 − λc·γ_min/γ_max`**, implied by `1 − λc` since `γ_min ≤ γ_max` on a
skeleton with a rule. Here the charge has a floor, `sp′` and `sp⁰` are share profiles, `0 < λ ≤ 1`,
`c > 0`, `sp⁰` gives share at least `c` to a terminal production of every rule, and the charges of
those productions are bounded. -/
theorem linftySpectralRadius_meanMatrix_mixture_le_one_sub_mul_div [Nonempty V]
    {sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞} (hfl : G.HasChargeFloor γ)
    (hsp' : G.IsShareProfile sp') (hsp₀ : G.IsShareProfile sp₀) {lam : ℝ≥0∞} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {e : ∀ R, G.Production R} (he : ∀ R, G.IsTerminal (e R)) {c : ℝ≥0∞}
    (hc0 : 0 < c) (hc : ∀ R, c ≤ sp₀ R (e R)) {C : ℝ≥0} (hC : ∀ R, γ R (e R) ≤ C) :
    (G.meanMatrix (G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
      (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀)))).linftySpectralRadius ≤
      1 - lam * c * (G.leastCharge γ / G.maxCharge γ) := by
  refine (linftySpectralRadius_meanMatrix_mixture_le hfl hsp' hsp₀ hlam0 hlam1 he hc0 hc
    hC).trans (tsub_le_tsub_left ?_ 1)
  obtain ⟨R⟩ := ‹Nonempty V›
  have hle : G.leastCharge γ ≤ G.maxCharge γ :=
    (iInf_le_of_le R (iInf_le _ (e R))).trans (le_iSup_of_le R (le_iSup_of_le (e R) le_rfl))
  refine mul_le_of_le_one_right' (ENNReal.div_le_of_le_mul ?_)
  rw [one_mul]; exact hle

/-- **The grounded base, packaged.** A base profile `sp⁰` giving share at least `c > 0` to a
terminal production `e_R` of every rule, any profile `sp′` and `λ ∈ (0, 1]`: the mixture
`sp = (1 − λ)sp′ + λsp⁰` is a profile with `Γ̄_sp(R) ≤ γ(e_R)/sp(e_R) ≤ γ(e_R)/(λc)`; when the
charges `γ(e_R)` are bounded it is a bounded-charge profile, and under a charge floor it is then
exact and its mean matrix has `ℓ∞` spectral radius at most `1 − λc`. -/
theorem chargedLfp_mixture_groundedBase {sp₀ : ∀ R, G.Production R → ℝ≥0∞}
    (hsp₀ : G.IsShareProfile sp₀) {e : ∀ R, G.Production R} (he : ∀ R, G.IsTerminal (e R))
    {c : ℝ≥0∞} (hc0 : 0 < c) (hc : ∀ R, c ≤ sp₀ R (e R)) (sp' : ∀ R, G.Production R → ℝ≥0∞)
    (hsp' : G.IsShareProfile sp') {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    G.IsShareProfile ((1 - lam) • sp' + lam • sp₀) ∧
    (∀ R, G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀) R ≤
        (γ R (e R) : ℝ≥0∞) / ((1 - lam) • sp' + lam • sp₀) R (e R) ∧
      (γ R (e R) : ℝ≥0∞) / ((1 - lam) • sp' + lam • sp₀) R (e R) ≤
        (γ R (e R) : ℝ≥0∞) / (lam * c)) ∧
    ∀ C : ℝ≥0, (∀ R, γ R (e R) ≤ C) →
      (1 - lam) • sp' + lam • sp₀ ∈ G.boundedChargeProfiles γ ∧
      (G.HasChargeFloor γ → G.IsExactProfile γ ((1 - lam) • sp' + lam • sp₀) ∧
        (G.meanMatrix (G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
          (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀)))).linftySpectralRadius ≤
          1 - lam * c) :=
  ⟨isShareProfile_mixture hsp' hsp₀ hlam1,
    chargedLfp_mixture_le_of_isTerminal hsp' hsp₀ hlam1 he hc,
    fun _ hC => ⟨mixture_mem_boundedChargeProfiles hsp' hsp₀ hlam0 hlam1 he hc0 hc hC,
      fun hfl => ⟨harmonicPart_eq_zero_of_mem_boundedChargeProfiles hfl
          (mixture_mem_boundedChargeProfiles hsp' hsp₀ hlam0 hlam1 he hc0 hc hC),
        linftySpectralRadius_meanMatrix_mixture_le hfl hsp' hsp₀ hlam0 hlam1 he hc0 hc hC⟩⟩⟩

/-- **The shrink margin carries rule by rule**: for unnormalised base shares `sp⁰` and
`λ ∈ (0, 1]`, the mixture's charged operator lies below the map of `λsp⁰`, the structural bound at
`λsp⁰` is a supersolution of that map, and `Γ̄_sp` lies below it. -/
theorem chargedLfp_mixture_le_structuralBound {sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞}
    (hsp₀ : G.IsUnnormalizedShares sp₀) {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (∀ x, G.chargedPhiAtShares γ ((1 - lam) • sp' + lam • sp₀) x ≤
      G.chargedPhiAtShares γ (lam • sp₀) x) ∧
    G.IsSupersolution γ (lam • sp₀) (G.structuralBound γ (lam • sp₀)) ∧
    G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀) ≤ G.structuralBound γ (lam • sp₀) := by
  have hle : ∀ R p, (lam • sp₀) R p ≤ ((1 - lam) • sp' + lam • sp₀) R p :=
    fun R p => smul_le_mixture sp' sp₀ lam R p
  have hu : G.IsUnnormalizedShares (lam • sp₀) := fun R p =>
    ⟨ENNReal.mul_pos hlam0.ne' (hsp₀ R p).1.ne',
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hlam1) (hsp₀ R p).2⟩
  exact ⟨fun x => chargedPhiAtShares_anti_shares γ hle x, isSupersolution_structuralBound γ hu,
    (chargedLfp_anti_shares γ hle).trans (chargedLfp_le_structuralBound γ hu)⟩

/-! ### The witness condition for a base -/

/-- **A base meeting the bounded-charge profiles' witness condition**, packaged. The condition at
share floor `sf` passes from a base to every mixture with any profile at coefficient `λ ∈ (0, 1]`,
with `sf` replaced by `λ·sf`, so every such mixture is a bounded-charge profile
(`CountableSkeleton.mem_boundedChargeProfiles_of_witness`, which needs no charge floor); and, under
a charge floor at a bounded charge, a base meeting the condition exists iff the least derivation
sizes are bounded over the rules.

Kept, though the proof does not read it: that `sp₀` and `sp'` are share profiles, in the first
clause, the lower bound `λ·sf`. The clause mixes a base share profile with another share profile. -/
theorem exists_witnessBase_iff :
    (∀ (sp₀ sp' : ∀ R, G.Production R → ℝ≥0∞) (w : ∀ R, G.Production R) (sf lam : ℝ≥0∞),
      G.IsShareProfile sp₀ → G.IsShareProfile sp' → lam ≤ 1 → (∀ R, sf ≤ sp₀ R (w R)) →
        ∀ R, lam * sf ≤ ((1 - lam) • sp' + lam • sp₀) R (w R)) ∧
    (∀ (sp₀ sp' : ∀ R, G.Production R → ℝ≥0∞) (w : ∀ R, G.Production R) (ht : V → ℕ)
      (nw bd : ℕ) (γmax : ℝ≥0) (sf lam : ℝ≥0∞), G.IsShareProfile sp₀ → G.IsShareProfile sp' →
      0 < lam → lam ≤ 1 → (∀ R, ht R < nw) → (∀ R S, G.mult R (w R) S ≠ 0 → ht S < ht R) →
      (∀ R, G.refCount (w R) ≤ bd) → (∀ R, γ R (w R) ≤ γmax) → 0 < sf →
      (∀ R, sf ≤ sp₀ R (w R)) → (1 - lam) • sp' + lam • sp₀ ∈ G.boundedChargeProfiles γ) ∧
    (G.HasChargeFloor γ → G.IsBoundedCharge γ →
      ((∃ (sp₀ : ∀ R, G.Production R → ℝ≥0∞) (w : ∀ R, G.Production R) (ht : V → ℕ)
      (nw bd : ℕ) (γmax : ℝ≥0) (sf : ℝ≥0∞), G.IsShareProfile sp₀ ∧ (∀ R, ht R < nw) ∧
      (∀ R S, G.mult R (w R) S ≠ 0 → ht S < ht R) ∧ (∀ R, G.refCount (w R) ≤ bd) ∧
      (∀ R, γ R (w R) ≤ γmax) ∧ 0 < sf ∧ ∀ R, sf ≤ sp₀ R (w R)) ↔
      ∃ L : ℕ, ∀ R, G.leastDerivationSize R ≤ L)) := by
  have hpass : ∀ (sp₀ sp' : ∀ R, G.Production R → ℝ≥0∞) (w : ∀ R, G.Production R)
      (sf lam : ℝ≥0∞), lam ≤ 1 → (∀ R, sf ≤ sp₀ R (w R)) →
        ∀ R, lam * sf ≤ ((1 - lam) • sp' + lam • sp₀) R (w R) :=
    fun sp₀ sp' w _ lam _ hsf R =>
      (mul_le_mul' (le_refl lam) (hsf R)).trans (smul_le_mixture sp' sp₀ lam R (w R))
  refine ⟨fun sp₀ sp' w sf lam _ _ hlam1 hsf => hpass sp₀ sp' w sf lam hlam1 hsf, ?_, ?_⟩
  · intro sp₀ sp' w ht nw bd γmax sf lam hsp₀ hsp' hlam0 hlam1 h1 h2 h3 h4 hsf0 hsf
    exact mem_boundedChargeProfiles_of_witness (isShareProfile_mixture hsp' hsp₀ hlam1) w h1 h2 h3
      h4 (ENNReal.mul_pos hlam0.ne' hsf0.ne') (hpass sp₀ sp' w sf lam hlam1 hsf)
  · intro hfl hb
    constructor
    · rintro ⟨sp₀, w, ht, nw, bd, γmax, sf, hsp₀, h1, h2, h3, h4, hsf0, hsf⟩
      exact (boundedChargeProfiles_nonempty_iff hfl hb).mp
        ⟨sp₀, mem_boundedChargeProfiles_of_witness hsp₀ w h1 h2 h3 h4 hsf0 hsf⟩
    · rintro ⟨L, hL⟩
      have hfin : ∀ R, G.leastDerivationSize R ≠ ⊤ := fun R =>
        ne_top_of_le_ne_top (ENat.natCast_ne_top L) (hL R)
      choose w hw using fun R => exists_production_of_leastDerivationSize_ne_top (hfin R)
      obtain ⟨C, hC⟩ := hb
      obtain ⟨m, hm, hm2⟩ := exists_isShareProfile_inv_two_le w
      have hcoe : ∀ R, ((G.leastDerivationSize R).toNat : ℕ∞) = G.leastDerivationSize R :=
        fun R => ENat.natCast_toNat (hfin R)
      refine ⟨m, w, fun R => (G.leastDerivationSize R).toNat, L + 1, L, C, 2⁻¹, hm,
        fun R => ?_, fun R S hS => ?_, fun R => ?_, fun R => hC R (w R), by norm_num, hm2⟩
      · have h := hL R
        rw [← hcoe R, Nat.cast_le] at h
        dsimp only
        omega
      · have h := (hw R).1 S hS
        rwa [← hcoe R, ← hcoe S, Nat.cast_lt] at h
      · have h := (hw R).2.trans_le (hL R)
        exact (Nat.cast_lt.mp h).le

/-! ### The default base -/

/-- **The default base**: a share profile constant on every row exists iff every rule has finitely
many productions (on a rule with finitely many productions the constant is `1/n_R`; on a rule with
infinitely many productions no profile is constant). -/
theorem exists_isShareProfile_forall_eq_iff :
    (∃ sp, G.IsShareProfile sp ∧ ∀ R (p q : G.Production R), sp R p = sp R q) ↔
      ∀ R, Finite (G.Production R) := by
  constructor
  · rintro ⟨sp, hsp, hc⟩ R
    by_contra hfin
    have : Infinite (G.Production R) := not_finite_iff_infinite.mp hfin
    exact IsShareProfile.not_forall_eq hsp R (sp R (G.nonempty R).some) fun p => hc R p _
  · intro hfin
    refine ⟨fun R _ => ((Nat.card (G.Production R) : ℝ≥0∞))⁻¹, ⟨fun R p => ⟨?_, ?_⟩, fun R => ?_⟩,
      fun _ _ _ => rfl⟩
    · exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    · have : Nonempty (G.Production R) := G.nonempty R
      exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    · have : Nonempty (G.Production R) := G.nonempty R
      have : Fintype (G.Production R) := Fintype.ofFinite _
      rw [shareScale_apply, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)

/-! ### Targets as solved charges -/

/-- **The fibre of a target, one rule**: `T(R)` is fixed by the charged operator of `sp` at `T` iff
`Σ_p sp_p/γ_T(p) = 1/T(R)`. -/
theorem chargedPhiAtShares_apply_eq_iff_tsum (sp : ∀ R, G.Production R → ℝ≥0∞) (T : V → ℝ≥0∞)
    (R : V) :
    G.chargedPhiAtShares γ sp T R = T R ↔ ∑' p, sp R p / G.prodCharge γ T p = (T R)⁻¹ := by
  rw [chargedPhiAtShares_apply]
  constructor
  · intro h; rw [← h, inv_inv]
  · intro h; rw [h, inv_inv]

/-- **The per-rule interval check** on countable skeletons: at a positive charge and a target `T`
positive and finite at every rule, some share profile has `T` as a fixed point of its charged
operator iff at every rule `inf_p γ_T(p) < T(R) < sup_p γ_T(p)` or every `γ_T(p)` equals `T(R)`. -/
theorem exists_isShareProfile_chargedPhiAtShares_eq_iff (hγ : G.IsPositiveCharge γ)
    {T : V → ℝ≥0∞} (hT0 : ∀ R, 0 < T R) (hTt : ∀ R, T R ≠ ⊤) :
    (∃ sp, G.IsShareProfile sp ∧ G.chargedPhiAtShares γ sp T = T) ↔
      ∀ R, (⨅ p : G.Production R, G.prodCharge γ T p < T R ∧
          T R < ⨆ p : G.Production R, G.prodCharge γ T p) ∨
        ∀ p : G.Production R, G.prodCharge γ T p = T R := by
  have key : ∀ R, (∃ q : G.Production R → ℝ≥0∞, (∀ p, 0 < q p ∧ q p ≠ ⊤) ∧ ∑' p, q p = 1 ∧
      ENNReal.weightedHarmonicMean q (fun p => G.prodCharge γ T p) = T R) ↔
      (⨅ p : G.Production R, G.prodCharge γ T p < T R ∧
          T R < ⨆ p : G.Production R, G.prodCharge γ T p) ∨
        ∀ p : G.Production R, G.prodCharge γ T p = T R := fun R => by
    have := G.countable R
    have := G.nonempty R
    exact ENNReal.exists_weightedHarmonicMean_eq_iff
      (fun p => (ENNReal.coe_pos.mpr (hγ R p)).trans_le (le_prodCharge γ T p))
      (fun p => prodCharge_ne_top γ hTt p) (hT0 R) (hTt R)
  constructor
  · rintro ⟨sp, hsp, hfix⟩ R
    refine (key R).mp ⟨sp R, hsp.1 R, hsp.2 R, ?_⟩
    rw [ENNReal.weightedHarmonicMean_def, ← chargedPhiAtShares_apply, hfix]
  · intro h
    choose q hq using fun R => (key R).mpr (h R)
    refine ⟨q, ⟨fun R => (hq R).1, fun R => (hq R).2.1⟩, funext fun R => ?_⟩
    rw [chargedPhiAtShares_apply, ← ENNReal.weightedHarmonicMean_def]
    exact (hq R).2.2

/-- **Targets as solved charges, packaged.** At a target `T` positive and finite at every rule:
a profile `sp` has `T` as a fixed point exactly when `Σ_p sp_p/γ_T(p) = 1/T(R)` at every rule,
its pricing output there being `sp_p·T(R)/γ_T(p)`; at a positive charge such a profile exists iff
at every rule `T(R)` lies strictly between `inf_p γ_T(p)` and `sup_p γ_T(p)` or all `γ_T(p)` equal
`T(R)`; and on a productive skeleton under a charge floor every profile of the slice has solved
charge `Γ̄_sp = T`, its law's expected charge is at most `T`, with equality exactly at an exact
profile. The last part needs no productive skeleton:
`CountableSkeleton.targetSlice_of_hasChargeFloor`. -/
theorem targetSlice {T : V → ℝ≥0∞} (hT0 : ∀ R, 0 < T R) (hTt : ∀ R, T R ≠ ⊤) :
    (∀ sp : ∀ R, G.Production R → ℝ≥0∞, (G.chargedPhiAtShares γ sp T = T ↔
      ∀ R, ∑' p, sp R p / G.prodCharge γ T p = (T R)⁻¹) ∧
      ∀ R p, G.pricingOutput γ sp T R p = sp R p * T R / G.prodCharge γ T p) ∧
    (G.IsPositiveCharge γ → ((∃ sp, G.IsShareProfile sp ∧ G.chargedPhiAtShares γ sp T = T) ↔
      ∀ R, (⨅ p : G.Production R, G.prodCharge γ T p < T R ∧
          T R < ⨆ p : G.Production R, G.prodCharge γ T p) ∨
        ∀ p : G.Production R, G.prodCharge γ T p = T R)) ∧
    (G.Productive → G.HasChargeFloor γ → ∀ sp, G.IsShareProfile sp →
      G.chargedPhiAtShares γ sp T = T →
      G.chargedLfp γ sp = T ∧ G.expectedCharge γ (G.chart γ sp) ≤ T ∧
        (G.expectedCharge γ (G.chart γ sp) = T ↔ G.IsExactProfile γ sp)) := by
  refine ⟨fun sp => ⟨⟨fun h R => (chargedPhiAtShares_apply_eq_iff_tsum sp T R).mp (congrFun h R),
      fun h => funext fun R => (chargedPhiAtShares_apply_eq_iff_tsum sp T R).mpr (h R)⟩,
      fun R p => pricingOutput_apply γ sp T R p⟩,
    fun hγ => exists_isShareProfile_chargedPhiAtShares_eq_iff hγ hT0 hTt, ?_⟩
  intro hG hfl sp hsp hfix
  have hx : G.IsSolvedCharge γ sp T := ⟨hT0, hTt, hfix⟩
  have hT : T = G.chargedLfp γ sp :=
    (isSolvedCharge_iff_eq_chargedLfp_of_hasChargeFloor hG hsp.1 hfl
      (fun R => (hsp.2 R).le)).mp hx
  have hchart : G.chart γ sp = G.pricingOutput γ sp T := by rw [hT]; rfl
  refine ⟨hT.symm, ?_, ?_⟩
  · rw [hchart]; exact hx.expectedCharge_pricingOutput_le fun R => (hsp.2 R).le
  · rw [hchart, IsExactProfile, ← hT]
    exact (hx.isExactAt_iff_expectedCharge_eq hsp.isClosedShareProfile).symm

/-! ### Count targets -/

/-- **The count equality at one rule**: for proper rows `Q` and a visit value `v(R) ∈ (0, ∞)`, the
expected uses `t(p) = v(R)·Q(p|R)` meet `Σ_p γ_T(p)·t(p) = T(R)·Σ_p t(p)` iff
`d_Q(R) + (M_Q T)(R) = T(R)`. -/
theorem tsum_prodCharge_mul_uses_eq_iff (Q : G.ProperLaw) (T : V → ℝ≥0∞) {v : V → ℝ≥0∞} {R : V}
    (hv0 : v R ≠ 0) (hvt : v R ≠ ⊤) :
    ∑' p, G.prodCharge γ T p * (v R * Q.rows R p) = T R * ∑' p, v R * Q.rows R p ↔
      (G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • T) R = T R := by
  have hQ : ∑' p, Q.rows R p = 1 := (Q.productionLaw R).tsum_coe
  rw [chargePerNode_add_meanMatrix_smul_apply, ENNReal.tsum_mul_left, hQ, mul_one]
  have : ∑' p, G.prodCharge γ T p * (v R * Q.rows R p) =
      v R * ∑' p, Q.rows R p * G.prodCharge γ T p := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun p => by ring
  rw [this, mul_comm (T R)]
  exact ENNReal.mul_right_inj hv0 hvt

/-- **The read-off at a target**: for a strictly positive law `Q` of finite expected charge at a
positive charge and a finite harmonic function `h` of its mean matrix, the family `sp^T` of `Q` at
`T = Γ̄^γ_Q + h` is a profile with solved charge `T` and pricing output `Q`; it is the only profile
with a solved charge `T` and output `Q`; it is the exact read-off iff `h = 0` (under a charge
floor); and on a productive skeleton under a charge floor its least fixed point is `T`. -/
theorem lawFamily_readOffAtTarget (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hfin : G.HasFiniteExpectedCharge γ Q.rows) {h : V → ℝ≥0∞}
    (hh : (G.meanMatrix Q.rows).IsHarmonic h) (hht : ∀ R, h R ≠ ⊤) :
    G.IsShareProfile (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h)) ∧
    G.IsSolvedCharge γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h))
      (G.expectedCharge γ Q.rows + h) ∧
    G.pricingOutput γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h))
      (G.expectedCharge γ Q.rows + h) = Q.rows ∧
    (∀ sp, G.IsSolvedCharge γ sp (G.expectedCharge γ Q.rows + h) →
      G.pricingOutput γ sp (G.expectedCharge γ Q.rows + h) = Q.rows →
      sp = G.lawFamily γ Q (G.expectedCharge γ Q.rows + h)) ∧
    (G.HasChargeFloor γ →
      (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h) = G.chartInv γ Q ↔ h = 0)) ∧
    (G.Productive → G.HasChargeFloor γ →
      G.chargedLfp γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h)) =
        G.expectedCharge γ Q.rows + h) := by
  set T := G.expectedCharge γ Q.rows + h with hTdef
  have hT0 : ∀ R, 0 < T R := fun R =>
    (expectedCharge_pos hγ Q R).trans_le le_self_add
  have hTt : ∀ R, T R ≠ ⊤ := fun R => ENNReal.add_ne_top.mpr ⟨hfin R, hht R⟩
  have hmem : T ∈ {y | (∀ R, 0 < y R ∧ y R ≠ ⊤) ∧ ∀ R, G.shareScale (G.lawFamily γ Q y) R = 1} := by
    rw [setOf_shareScale_lawFamily_eq_one hγ Q]
    exact ⟨hTt, h, ⟨hh, hht⟩, rfl⟩
  have hsp : G.IsShareProfile (G.lawFamily γ Q T) := by
    refine ⟨fun R p => ⟨?_, ?_⟩, hmem.2⟩
    · rw [lawFamily_apply]
      exact ENNReal.div_pos (ENNReal.mul_pos (hQ R p).ne'
        ((ENNReal.coe_pos.mpr (hγ R p)).trans_le (le_prodCharge γ T p)).ne').ne' (hTt R)
    · rw [lawFamily_apply]
      exact ENNReal.div_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
        (PMF.coe_le_one _ p)) (prodCharge_ne_top γ hTt p)) (hT0 R).ne'
  have hx : G.IsSolvedCharge γ (G.lawFamily γ Q T) T :=
    ⟨hT0, hTt, chargedPhiAtShares_lawFamily hγ Q hTt⟩
  refine ⟨hsp, hx, pricingOutput_lawFamily hγ Q hT0 hTt, ?_, ?_, ?_⟩
  · intro sp hsx hout
    have hL : hsx.pricedLaw = Q := ProperLaw.rows_injective (hsx.pricedLaw_rows.trans hout)
    rw [← hsx.lawFamily_pricedLaw hγ, hL]
  · intro hfl
    have h0 : (G.meanMatrix Q.rows).IsHarmonic 0 ∧ ∀ R, (0 : V → ℝ≥0∞) R ≠ ⊤ := by
      refine ⟨?_, fun _ => ENNReal.zero_ne_top⟩
      funext R
      simp [NonnegKernel.smul_apply]
    have hinj := lawFamily_expectedCharge_add_injOn hfl hfin
    constructor
    · intro heq
      refine hinj ⟨hh, hht⟩ h0 ?_
      simp only [add_zero]
      exact heq
    · rintro rfl
      simp only [hTdef, add_zero]
      rfl
  · intro hG hfl
    exact ((isSolvedCharge_iff_eq_chargedLfp_of_hasChargeFloor hG hsp.1 hfl
      (fun R => (hsp.2 R).le)).mp hx).symm

/-- **Count targets name a law, packaged.** For a strictly positive law `Q` of finite expected
charge at a positive charge: (i) at a rule of visit value `v(R) ∈ (0, ∞)` the count equality for
the uses `v(R)·Q(p|R)` holds iff `d_Q(R) + (M_Q T)(R) = T(R)`; (ii) the finite `T` with
`T = d_Q + M_Q T` are exactly `Γ̄^γ_Q + h`, `h` a finite harmonic function of `M_Q` (the fibre);
(iii) for each such `h` the profile with solved charge `T = Γ̄^γ_Q + h` and output `Q` is the
read-off at the target `sp^T`, which is the exact read-off only when `h = 0` (under a floor), and
whose least fixed point is `T` on a productive skeleton under a floor. Under a floor the least
fixed point is `T` with no productive skeleton, at a law of finite expected charge and a finite
harmonic `h`: `CountableSkeleton.chargedLfp_lawFamily_expectedCharge_add`. -/
theorem countTarget (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hfin : G.HasFiniteExpectedCharge γ Q.rows) :
    (∀ (T v : V → ℝ≥0∞) R, v R ≠ 0 → v R ≠ ⊤ →
      (∑' p, G.prodCharge γ T p * (v R * Q.rows R p) = T R * ∑' p, v R * Q.rows R p ↔
        (G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • T) R = T R)) ∧
    {T : V → ℝ≥0∞ | T = G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • T ∧ ∀ R, T R ≠ ⊤} =
      (fun h => G.expectedCharge γ Q.rows + h) ''
        {h | (G.meanMatrix Q.rows).IsHarmonic h ∧ ∀ R, h R ≠ ⊤} ∧
    ∀ h, (G.meanMatrix Q.rows).IsHarmonic h → (∀ R, h R ≠ ⊤) →
      G.IsShareProfile (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h)) ∧
      G.IsSolvedCharge γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h))
        (G.expectedCharge γ Q.rows + h) ∧
      G.pricingOutput γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h))
        (G.expectedCharge γ Q.rows + h) = Q.rows ∧
      (∀ sp, G.IsSolvedCharge γ sp (G.expectedCharge γ Q.rows + h) →
        G.pricingOutput γ sp (G.expectedCharge γ Q.rows + h) = Q.rows →
        sp = G.lawFamily γ Q (G.expectedCharge γ Q.rows + h)) ∧
      (G.HasChargeFloor γ →
        (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h) = G.chartInv γ Q ↔ h = 0)) ∧
      (G.Productive → G.HasChargeFloor γ →
        G.chargedLfp γ (G.lawFamily γ Q (G.expectedCharge γ Q.rows + h)) =
          G.expectedCharge γ Q.rows + h) :=
  ⟨fun T _ _ hv0 hvt => tsum_prodCharge_mul_uses_eq_iff Q T hv0 hvt,
    (NonnegKernel.image_potential_add_eq hfin).symm,
    fun _ hh hht => lawFamily_readOffAtTarget hγ hQ hfin hh hht⟩

end CountableSkeleton

end PricedGrammars
