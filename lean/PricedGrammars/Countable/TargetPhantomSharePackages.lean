/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.CoreRuleSetMeans
public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Countable.PhantomShare
public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Countable.RuleCut
import PricedGrammars.Countable.PhantomShareInstances
import PricedGrammars.Countable.SolvedChargeTargets

/-!
# The grounded base and the two instances of the phantoms' share identity, each as one statement

Two statements about pricing on countable skeletons, each a conjunction of facts proved separately
in `PricedGrammars/Countable/SolvedChargeTargets.lean` and
`PricedGrammars/Countable/PhantomShareInstances.lean`, stated here whole.

## Main results

* `CountableSkeleton.groundedBase` — a base profile giving share at least `c > 0` to a terminal
  production `e_R` of every rule, mixed at `λ ∈ (0, 1]` into any profile: the mixture is a profile
  with `Γ̄_sp(R) ≤ γ(e_R)/sp(e_R) ≤ γ(e_R)/(λc)`; with the charges `γ(e_R)` bounded it is a
  bounded-charge profile, and under a charge floor it is exact with both margins
  `ρ_∞(M_sp) ≤ 1 − λc` and, on a skeleton with a rule, `ρ_∞(M_sp) ≤ 1 − λc·γ_min/γ_max`.
* `CountableSkeleton.phantomShare_identity` — the two instances of the phantoms' share
  identity: a mask read with the production count kept (for unnormalised shares, no further
  hypothesis), and, on a productive skeleton under a charge floor at a share profile, the inlining
  onto a finite core rule set.

## Modeling decisions

* Each statement keeps the hypotheses of its parts where they stand: the margins and exactness of
  the grounded base sit under the bound on `γ(e_R)` and the charge floor; the inlining instance
  sits under productivity, the floor, a share profile and a finite core rule set, while the mask
  instance needs only unnormalised shares.
* `γ_min` and `γ_max` are `CountableSkeleton.leastCharge` and `CountableSkeleton.maxCharge`.

## Scope

* Nothing new is proved here; the content is that of the parts named above.
* No production is adjoined in the inlining instance: the deficit is read on the inlined
  pricing as it stands.

## Tags

countable skeleton, grounded base, mixture, spectral margin, phantoms' share, inlining, mask
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-- **A grounded base profile lands among the bounded-charge profiles, with both margins.** For a
base profile `sp⁰` giving share at least `c > 0` to a terminal production `e_R` of every rule, any
profile `sp′` and `λ ∈ (0, 1]`, the mixture `sp = (1 − λ)sp′ + λsp⁰` is a profile with
`Γ̄_sp(R) ≤ γ(e_R)/sp(e_R) ≤ γ(e_R)/(λc)`; when the charges `γ(e_R)` are bounded it is a
bounded-charge profile, and under a charge floor it is then exact, its mean matrix has `ℓ∞`
spectral radius at most `1 − λc`, and, on a skeleton with a rule, at most
`1 − λc·γ_min/γ_max`. -/
theorem groundedBase {sp₀ : ∀ R, G.Production R → ℝ≥0∞} (hsp₀ : G.IsShareProfile sp₀)
    {e : ∀ R, G.Production R} (he : ∀ R, G.IsTerminal (e R)) {c : ℝ≥0∞} (hc0 : 0 < c)
    (hc : ∀ R, c ≤ sp₀ R (e R)) (sp' : ∀ R, G.Production R → ℝ≥0∞) (hsp' : G.IsShareProfile sp')
    {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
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
          1 - lam * c ∧
        (Nonempty V →
          (G.meanMatrix (G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
            (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀)))).linftySpectralRadius ≤
            1 - lam * c * (G.leastCharge γ / G.maxCharge γ))) := by
  obtain ⟨h1, h2, h3⟩ :=
    chargedLfp_mixture_groundedBase (γ := γ) hsp₀ he hc0 hc sp' hsp' hlam0 hlam1
  refine ⟨h1, h2, fun C hC => ⟨(h3 C hC).1, fun hfl => ⟨((h3 C hC).2 hfl).1,
    ((h3 C hC).2 hfl).2, fun _ => ?_⟩⟩⟩
  exact linftySpectralRadius_meanMatrix_mixture_le_one_sub_mul_div hfl hsp' hsp₀ hlam0 hlam1 he
    hc0 hc hC

variable {sp : ∀ R, G.Production R → ℝ≥0∞}

open Classical in
/-- **The two instances of the phantoms' share identity.** (i) For unnormalised shares `sp`
and a mask `A` (the production count kept): the kept shares' charged operator is the map of `sp`
with the masked productions priced at `∞`; at every rule where `x` is a positive fixed point of it,
`d + M x + (dft + mk) ⊙ x = ms(sp) ⊙ x`; at a share profile and a solved charge of the kept
shares, `x = Γ̄^γ_P + Σ_k M^k (mk ⊙ x) + 𝔥`; and the natural phantoms are the mask of the
non-phantoms. (ii) On a productive skeleton under a charge floor, at a share profile, with
`x = Γ̄_sp` and a finite core rule set `V₀`: no phantom (`dft ≡ 0`), `x = Γ̄^γ_P + 𝔥`; on the
grammar inlined onto `V₀`, `d^{V₀} + M^{V₀} x|_{V₀} + (1 − ms^{V₀}) ⊙ x|_{V₀} = x|_{V₀}`, with
`(1 − ms^{V₀}_R)·x(R)` the harmonic part of `x` under the taboo kernel at `V₀`; and
`x|_{V₀} = (diag ms^{V₀} − M^{V₀})⁻¹ d^{V₀}` in real numbers. -/
theorem phantomShare_identity (hsp : G.IsUnnormalizedShares sp) :
    (∀ A : ∀ R, Set (G.Production R),
      (∀ x R, G.chargedPhiAtShares γ (G.keptShares sp A) x R =
        (∑' p, sp R p / (if p ∈ A R then G.prodCharge γ x p else ⊤))⁻¹) ∧
      (∀ (x : V → ℝ≥0∞) R, G.chargedPhiAtShares γ (G.keptShares sp A) x R = x R → 0 < x R →
        G.chargePerNode γ (G.pricingOutput γ (G.keptShares sp A) x) R +
            (G.meanMatrix (G.pricingOutput γ (G.keptShares sp A) x) • x) R +
            (G.phantomShare γ (G.keptShares sp A) x R +
              G.shareScale (G.keptShares sp (fun S => (A S)ᶜ)) R) * x R =
          G.shareScale sp R * x R) ∧
      (G.IsShareProfile sp → ∀ x, G.IsSolvedCharge γ (G.keptShares sp A) x →
        x = G.expectedCharge γ (G.pricingOutput γ (G.keptShares sp A) x) +
          (G.meanMatrix (G.pricingOutput γ (G.keptShares sp A) x)).potential
            (fun S => G.shareScale (G.keptShares sp (fun S => (A S)ᶜ)) S * x S) +
          G.harmonicPart γ (G.keptShares sp A) x) ∧
      ∀ x : V → ℝ≥0∞,
        G.pricingOutput γ (G.keptShares sp fun _ => {p | ¬ G.IsPhantom γ x p}) x =
          G.pricingOutput γ sp x ∧
        ∀ R, G.shareScale (G.keptShares sp fun _ => {p | ¬ G.IsPhantom γ x p}ᶜ) R =
          G.phantomShare γ sp x R) ∧
    (G.Productive → G.HasChargeFloor γ → G.IsShareProfile sp →
      ∀ (V₀ : Set V) [Fintype V₀] [DecidableEq V₀],
      (∀ R, G.phantomShare γ sp (G.chargedLfp γ sp) R = 0) ∧
      G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) +
          G.harmonicPart γ sp (G.chargedLfp γ sp) = G.chargedLfp γ sp ∧
      (∀ R : V₀, G.pieceExpectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) V₀ R +
          ((G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).firstEntranceKernel
            V₀ • fun S : V₀ => G.chargedLfp γ sp S) R +
          G.coreShareScaleDeficit γ sp (G.chargedLfp γ sp) V₀ R *
            G.chargedLfp γ sp R = G.chargedLfp γ sp R) ∧
      (∀ R : V₀, G.coreShareScaleDeficit γ sp (G.chargedLfp γ sp) V₀ R *
          G.chargedLfp γ sp R =
        ((G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).taboo
          V₀).harmonicPart (G.chargedLfp γ sp) R) ∧
      (fun R : V₀ => (G.chargedLfp γ sp R).toReal) =
        ((Matrix.diagonal fun R =>
            (G.coreShareScale γ sp (G.chargedLfp γ sp) V₀ R).toReal) -
          ((G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).firstEntranceKernel
            V₀).toMatrix)⁻¹.mulVec
          fun R =>
            (G.pieceExpectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) V₀ R).toReal) :=
  ⟨fun A => phantomShare_identity_keptShares hsp A,
    fun hG hfl hsp' V₀ _ _ => phantomShare_identity_inlineOnto hG hfl hsp' V₀⟩

end CountableSkeleton

end PricedGrammars
