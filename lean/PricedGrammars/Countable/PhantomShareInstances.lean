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
public import PricedGrammars.Countable.RuleCut
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.InliningResolvent
import PricedGrammars.Countable.InliningShareScale
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# Two instances of the phantoms' share identity: a mask and an inlining

At a fixed point `x` of the charged operator, `d_x + M_x x + dft ⊙ x = ms ⊙ x`, where the
phantoms' share `dft(R)` totals the shares of the productions priced at `∞` (the phantoms,
`PricedGrammars/Countable/PhantomShare.lean`). This module proves that two operations are
this identity.

* **A mask read with the production count kept.** Keeping the productions of a set `A` and pricing
  the kept shares `sp|_A` (the shares outside `A` dropped, the row not renormalised) is the charged
  operator of `sp` with the masked productions priced at `∞`: a masked production is a phantom by
  fiat, whatever it references. The identity then reads `d + M x + (dft + tsh_A) ⊙ x = ms(sp) ⊙ x`,
  `tsh_A(R)` the tail share of `R`, and, for a share profile `sp`, at a solved charge of the kept
  shares `x = Σ_k M^k d + Σ_k M^k (tsh_A ⊙ x) + lim_n M^n x`: the over-report of the masked pricing
  over its law's expected charge is the potential of the tail shares plus the harmonic part. A
  natural phantom (a reference of infinite value) is the case `A` = the non-phantoms.
* **Inlining onto a core rule set.** On a productive skeleton, at a share profile under a charge
  floor, the least fixed point has no phantom (`dft ≡ 0`) and the escape sits in the harmonic part;
  on the grammar inlined onto `V₀` the identity holds with the deficit `1 − ms^{V₀}_R` of the core
  rule's share scale `ms^{V₀}_R`, the spine's chance of escaping before a core-rule leaf.

## Main results

* `CountableSkeleton.chargedPhiAtShares_keptShares_apply` — the charged operator of the kept shares
  is the charged operator of `sp` with every masked production priced at `∞`; no hypothesis.
* `CountableSkeleton.chargePerNode_add_meanMatrix_smul_add_tailShare` — at a rule where `x` is a
  fixed point of the kept shares' map and positive, at unnormalised shares `sp`:
  `d(R) + (M x)(R) + (dft(R) + tsh_A(R))·x(R) = ms_R(sp)·x(R)`.
* `CountableSkeleton.eq_expectedCharge_add_potential_tailShare_add_harmonicPart` — at a share
  profile and a solved charge of the kept shares: `x = Γ̄^γ_P + Σ_k M^k (tsh_A ⊙ x) + 𝔥`.
* `CountableSkeleton.keptShares_not_isPhantom` — at any vector, keeping the non-phantoms changes
  neither the charged operator's value there nor the pricing output, and the tail share is the
  phantoms' share.
* `CountableSkeleton.phantomShare_identity_keptShares` — the mask instance, packaged.
* `CountableSkeleton.pieceExpectedCharge_add_firstEntranceKernel_smul_add_coreShareScaleDeficit` —
  at a closed share profile, a positive charge and a solved charge with row mass one on `V₀`:
  `d^{V₀}(R) + (M^{V₀} x|_{V₀})(R) + (1 − ms^{V₀}_R)·x(R) = x(R)` on `V₀`.
* `CountableSkeleton.phantomShare_identity_inlineOnto` — the inlining instance, packaged, on a
  productive skeleton at a share profile under a charge floor, `V₀` finite.

## Modeling decisions

* **The mask** is a family `A R` of sets of productions; the kept shares are
  `CountableSkeleton.keptShares sp A`, zero off `A`, not renormalised (the production count kept,
  in profile normalisation); the tail share `tsh_A(R)` is the share scale of the shares kept on the
  complement, `CountableSkeleton.shareScale (keptShares sp Aᶜ) R`, which is
  `CountableSkeleton.tailShare sp A R` by definition.
* **Phantoms by fiat** are read through the charged operator only: the map of the kept shares at `x`
  is the map of `sp` with the expected charge of every masked production replaced by `∞`. The
  natural phantoms' share `CountableSkeleton.phantomShare` of the kept shares stays in
  the identity, so it holds at every fixed point positive at the rule, finite or not.
* **No production is adjoined** in the inlining instance: the deficit `1 − ms^{V₀}_R`
  (`CountableSkeleton.coreShareScaleDeficit`) enters the identity on the inlined grammar's means
  (`CountableSkeleton.pieceExpectedCharge`, the first-entrance kernel), which is the identity a
  production of share `1 − ms^{V₀}_R` priced at `∞` would give.
* All values are read in `[0, ∞]`; the inlining identity's real resolvent form is
  `CountableSkeleton.toReal_eq_inv_mulVec_pieceExpectedCharge`.

## Scope

* With finitely many rules the harmonic part of a solved charge vanishes at a positive charge and
  share scale at most one (`CountableSkeleton.IsSolvedCharge.isExactAt_of_finite`), so the potential
  of the tail shares is then the whole over-report; on countably many rules its vanishing is not
  claimed here.
* The witness values of the inlining instance on a two-ray walk are not restated here.
* The wall form of the identity (a limit of share scales) is not treated.

## Tags

countable skeleton, phantoms' share, phantom production, mask, kept shares, inlining, core rule
set, harmonic part, potential
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞}

/-! ### A mask read with the production count kept -/

open Classical in
/-- **A masked production is priced at `∞`**: the charged operator of the kept shares `sp|_A` is the
charged operator of `sp` with the production charge of every production outside `A` replaced by
`∞`. -/
theorem chargedPhiAtShares_keptShares_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (A : ∀ R, Set (G.Production R)) (x : V → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ (G.keptShares sp A) x R =
      (∑' p, sp R p / (if p ∈ A R then G.prodCharge γ x p else ⊤))⁻¹ := by
  classical
  rw [chargedPhiAtShares_apply]
  congr 1
  refine tsum_congr fun p => ?_
  rw [keptShares_apply]
  by_cases hp : p ∈ A R
  · rw [Set.indicator_of_mem hp, if_pos hp]
  · rw [Set.indicator_of_notMem hp, if_neg hp, ENNReal.zero_div, ENNReal.div_top]

/-- Each production's term at the kept shares: `P(p|R)·γ_x(p)` plus its natural phantom share and
its summand of the tail share, times `x(R)`, is `sp_p·x(R)`, at unnormalised shares `sp` and at a
rule where `x` is a fixed point of the kept shares' map and positive. -/
theorem pricingOutput_keptShares_mul_prodCharge_add (hsp : G.IsUnnormalizedShares sp)
    {A : ∀ R, Set (G.Production R)} {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ (G.keptShares sp A) x R = x R) (hpos : 0 < x R)
    (p : G.Production R) [Decidable (G.IsPhantom γ x p)] :
    G.pricingOutput γ (G.keptShares sp A) x R p * G.prodCharge γ x p +
        ((if G.IsPhantom γ x p then G.keptShares sp A R p else 0) +
          G.keptShares sp (fun S => (A S)ᶜ) R p) * x R = sp R p * x R := by
  by_cases hA : p ∈ A R
  · have hc : p ∉ (A R)ᶜ := fun h => h hA
    rw [keptShares_apply sp (fun S => (A S)ᶜ), Set.indicator_of_notMem hc, add_zero]
    by_cases hph : G.IsPhantom γ x p
    · rw [pricingOutput_eq_zero_of_isPhantom hph, zero_mul, zero_add, if_pos hph, keptShares_apply,
        Set.indicator_of_mem hA]
    · rw [if_neg hph, zero_mul, add_zero, pricingOutput_apply, keptShares_apply,
        Set.indicator_of_mem hA]
      have hne : G.prodCharge γ x p ≠ 0 := by
        intro h0
        have hterm : G.keptShares sp A R p / G.prodCharge γ x p = ⊤ := by
          rw [h0, keptShares_apply, Set.indicator_of_mem hA]
          exact ENNReal.div_zero (hsp R p).1.ne'
        have hsum : ∑' q, G.keptShares sp A R q / G.prodCharge γ x q = ⊤ :=
          top_le_iff.mp (hterm ▸ ENNReal.le_tsum p)
        rw [chargedPhiAtShares_apply, hsum, ENNReal.inv_top] at hfix
        exact hpos.ne' hfix.symm
      exact ENNReal.div_mul_cancel hne hph
  · have hc : p ∈ (A R)ᶜ := hA
    have h0 : G.keptShares sp A R p = 0 := by
      rw [keptShares_apply, Set.indicator_of_notMem hA]
    rw [pricingOutput_apply, h0, zero_mul, ENNReal.zero_div, zero_mul, zero_add, ite_self,
      zero_add, keptShares_apply sp (fun S => (A S)ᶜ), Set.indicator_of_mem hc]

/-- **The phantoms' share identity of a mask**: at a rule where `x` is a fixed point of the
kept shares' charged operator and positive, at unnormalised shares `sp`,
`d(R) + (M x)(R) + (dft(R) + tsh_A(R))·x(R) = ms_R(sp)·x(R)`, with `d`, `M` the charge per node
and mean matrix of the pricing output of the kept shares, `dft` their natural phantoms' share and
`tsh_A(R)` the tail share. -/
theorem chargePerNode_add_meanMatrix_smul_add_tailShare (hsp : G.IsUnnormalizedShares sp)
    {A : ∀ R, Set (G.Production R)} {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ (G.keptShares sp A) x R = x R) (hpos : 0 < x R) :
    G.chargePerNode γ (G.pricingOutput γ (G.keptShares sp A) x) R +
        (G.meanMatrix (G.pricingOutput γ (G.keptShares sp A) x) • x) R +
        (G.phantomShare γ (G.keptShares sp A) x R +
          G.shareScale (G.keptShares sp (fun S => (A S)ᶜ)) R) * x R =
      G.shareScale sp R * x R := by
  classical
  rw [← Pi.add_apply, chargePerNode_add_meanMatrix_smul_apply, phantomShare,
    shareScale_apply, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add,
    shareScale_apply, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun p => by
    convert pricingOutput_keptShares_mul_prodCharge_add hsp hfix hpos p

/-- At a solved charge of the kept shares there is no natural phantom: the identity of a mask at a
share profile `sp` is `d + M x + tsh_A ⊙ x = x`. -/
theorem chargePerNode_add_meanMatrix_smul_add_tailShare_eq (hsp : G.IsShareProfile sp)
    {A : ∀ R, Set (G.Production R)} {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ (G.keptShares sp A) x)
    (R : V) :
    G.chargePerNode γ (G.pricingOutput γ (G.keptShares sp A) x) R +
        (G.meanMatrix (G.pricingOutput γ (G.keptShares sp A) x) • x) R +
        G.shareScale (G.keptShares sp (fun S => (A S)ᶜ)) R * x R = x R := by
  have h := chargePerNode_add_meanMatrix_smul_add_tailShare hsp.1 (congrFun hx.fixed R)
    (hx.pos R)
  have h0 : G.phantomShare γ (G.keptShares sp A) x R = 0 := by
    classical
    rw [phantomShare, ENNReal.tsum_eq_zero]
    intro p
    rw [if_neg]
    rw [isPhantom_iff]
    rintro ⟨S, -, hS⟩
    exact hx.ne_top S hS
  rwa [h0, zero_add, hsp.2 R, one_mul] at h

/-- **The over-report of a mask** at a share profile `sp` and a solved charge `x` of the kept
shares: `x = Γ̄^γ_P + Σ_k M^k (tsh_A ⊙ x) + 𝔥`, the law's expected charge, the potential of the tail
shares and the harmonic part (the three fates of the spine, a masked production read as a phantom).
-/
theorem eq_expectedCharge_add_potential_tailShare_add_harmonicPart
    (hsp : G.IsShareProfile sp) {A : ∀ R, Set (G.Production R)} {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ (G.keptShares sp A) x) :
    x = G.expectedCharge γ (G.pricingOutput γ (G.keptShares sp A) x) +
      (G.meanMatrix (G.pricingOutput γ (G.keptShares sp A) x)).potential
        (fun S => G.shareScale (G.keptShares sp (fun S => (A S)ᶜ)) S * x S) +
      G.harmonicPart γ (G.keptShares sp A) x := by
  set K := G.meanMatrix (G.pricingOutput γ (G.keptShares sp A) x)
  set d := G.chargePerNode γ (G.pricingOutput γ (G.keptShares sp A) x)
  set e : V → ℝ≥0∞ := fun S => G.shareScale (G.keptShares sp (fun S => (A S)ᶜ)) S * x S
  have hx' : x = (d + e) + K • x := by
    funext R
    have h := chargePerNode_add_meanMatrix_smul_add_tailShare_eq hsp hx R
    simp only [Pi.add_apply]
    rw [← h]
    ring
  have h := NonnegKernel.potential_add_harmonicPart hx'
  rw [NonnegKernel.potential_add] at h
  rw [expectedCharge, harmonicPart]
  exact h.symm

/-- **A natural phantom is the case of the mask of the non-phantoms**: at any vector `x`, keeping
the productions that are not phantoms at `x` leaves the charged operator's value at `x` and the
pricing output unchanged, and the tail share is the phantoms' share. -/
theorem keptShares_not_isPhantom (γ : ∀ R, G.Production R → ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) :
    G.chargedPhiAtShares γ (G.keptShares sp fun _ => {p | ¬ G.IsPhantom γ x p}) x =
        G.chargedPhiAtShares γ sp x ∧
      G.pricingOutput γ (G.keptShares sp fun _ => {p | ¬ G.IsPhantom γ x p}) x =
        G.pricingOutput γ sp x ∧
      ∀ R, G.shareScale (G.keptShares sp fun _ => {p | ¬ G.IsPhantom γ x p}ᶜ) R =
        G.phantomShare γ sp x R := by
  classical
  refine ⟨?_, ?_, fun R => ?_⟩
  · funext R
    rw [chargedPhiAtShares_keptShares_apply, chargedPhiAtShares_apply]
    congr 1
    refine tsum_congr fun p => ?_
    by_cases hp : G.IsPhantom γ x p
    · rw [if_neg (show p ∉ {p | ¬ G.IsPhantom γ x p} from fun h => h hp), ENNReal.div_top,
        show G.prodCharge γ x p = ⊤ from hp,
        ENNReal.div_top]
    · rw [if_pos (show p ∈ {p | ¬ G.IsPhantom γ x p} from hp)]
  · funext R p
    by_cases hp : G.IsPhantom γ x p
    · rw [pricingOutput_eq_zero_of_isPhantom hp, pricingOutput_eq_zero_of_isPhantom hp]
    · rw [pricingOutput_apply, pricingOutput_apply, keptShares_apply,
        Set.indicator_of_mem (show p ∈ {p | ¬ G.IsPhantom γ x p} from hp)]
  · rw [shareScale_apply, phantomShare]
    refine tsum_congr fun p => ?_
    rw [keptShares_apply]
    by_cases hp : G.IsPhantom γ x p
    · rw [Set.indicator_of_mem (by simpa using hp), if_pos hp]
    · rw [Set.indicator_of_notMem (by simpa using hp), if_neg hp]

open Classical in
/-- **The mask instance of the phantoms' share identity**, packaged: for unnormalised shares
`sp` and a mask `A` (the production count kept), the kept shares' charged operator is the map of
`sp` with the masked productions priced at `∞`; at every rule where `x` is a fixed point of it and
positive, `d + M x + (dft + tsh_A) ⊙ x = ms(sp) ⊙ x`; and where `sp` is a share profile and `x`
a solved charge of the kept shares, `x = Γ̄^γ_P + Σ_k M^k (tsh_A ⊙ x) + 𝔥` (the over-report is
the potential of the tail shares plus the harmonic part). The natural phantoms are the mask of the
non-phantoms. -/
theorem phantomShare_identity_keptShares (hsp : G.IsUnnormalizedShares sp)
    (A : ∀ R, Set (G.Production R)) :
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
        G.phantomShare γ sp x R :=
  ⟨fun x R => chargedPhiAtShares_keptShares_apply γ sp A x R,
    fun _ _ hfix hpos => chargePerNode_add_meanMatrix_smul_add_tailShare hsp hfix hpos,
    fun hsp' _ hx => eq_expectedCharge_add_potential_tailShare_add_harmonicPart hsp' hx,
    fun x => (keptShares_not_isPhantom γ sp x).2⟩

/-! ### Inlining onto a core rule set -/

/-- **The identity on the inlined grammar**: at a closed share profile, a
positive charge and a solved charge `x` whose priced law has row mass one on `V₀`, at every core
rule `d^{V₀}(R) + (M^{V₀} x|_{V₀})(R) + (1 − ms^{V₀}_R)·x(R) = x(R)`. -/
theorem pieceExpectedCharge_add_firstEntranceKernel_smul_add_coreShareScaleDeficit (V₀ : Set V)
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrow : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) (R : V₀) :
    G.pieceExpectedCharge γ (G.pricingOutput γ m x) V₀ R +
        ((G.meanMatrix (G.pricingOutput γ m x)).firstEntranceKernel V₀ • fun S : V₀ => x S) R +
        G.coreShareScaleDeficit γ m x V₀ R * x R = x R := by
  rw [← coreShareScale_mul_eq V₀ hx hrow R, ← add_mul,
    coreShareScale_add_coreShareScaleDeficit (coreShareScale_le_one V₀ hγ hm hx hrow R), one_mul]

/-- **The inlining instance of the phantoms' share identity**, packaged. On a productive
skeleton, at a share profile `sp` under a charge floor, with `x = Γ̄_sp` and `V₀` finite: on `G` the
identity holds with no phantom (`dft ≡ 0`) and the escape sits in the harmonic part,
`x = Γ̄^γ_P + 𝔥`; on the grammar inlined onto `V₀` it holds with the deficit `1 − ms^{V₀}_R`,
`d^{V₀} + M^{V₀} x|_{V₀} + (1 − ms^{V₀}) ⊙ x|_{V₀} = x|_{V₀}`, where `(1 − ms^{V₀}_R)·x(R)` is the
harmonic part of `x` under the taboo kernel at `V₀` (the spine's escape before a core-rule leaf);
and `x|_{V₀} = (diag ms^{V₀} − M^{V₀})⁻¹ d^{V₀}` in real numbers. -/
theorem phantomShare_identity_inlineOnto (hG : G.Productive) (hfl : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) (V₀ : Set V) [Fintype V₀] [DecidableEq V₀] :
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
      ((G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).taboo V₀).harmonicPart
        (G.chargedLfp γ sp) R) ∧
    (fun R : V₀ => (G.chargedLfp γ sp R).toReal) =
      ((Matrix.diagonal fun R =>
          (G.coreShareScale γ sp (G.chargedLfp γ sp) V₀ R).toReal) -
        ((G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).firstEntranceKernel
          V₀).toMatrix)⁻¹.mulVec
        fun R =>
          (G.pieceExpectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) V₀ R).toReal := by
  have hγ := hfl.hasPerRuleChargeFloor.isPositiveCharge
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hsp hfl
  have hrow : ∀ R : V₀,
      G.rowMass (G.pricingOutput γ sp (G.chargedLfp γ sp)) V₀ R = 1 :=
    fun R => rowMass_pricingOutput_chargedLfp_eq_one V₀ hG hsp hfl R
  exact ⟨phantomShare_chargedLfp hG hsp.1,
    hx.expectedCharge_add_harmonicPart hsp.isClosedShareProfile,
    pieceExpectedCharge_add_firstEntranceKernel_smul_add_coreShareScaleDeficit V₀ hγ
        hsp.isClosedShareProfile
      hx hrow,
    coreShareScaleDeficit_mul_eq_harmonicPart V₀ hγ hsp.isClosedShareProfile hx hrow,
    toReal_eq_inv_mulVec_pieceExpectedCharge V₀ hγ hsp.isClosedShareProfile hx hrow⟩

end CountableSkeleton

end PricedGrammars
