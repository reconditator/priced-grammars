/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedReadOff
import PricedGrammars.Classical.Computability.RefutableProjection
import PricedGrammars.Classical.Computability.RefutableUniversal
import PricedGrammars.Countable.CodedHypothesisRefutation
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.EnumeratedComputablePricing
import PricedGrammars.Countable.Finishing

/-!
# On an enumerated presentation share scale at most one and a coded tail bound are refutable

On an enumerated presentation, where a rule may have infinitely many productions, two hypotheses, at
data that are computable rows, are refuted by a machine in finite time whenever they fail. Share
scale at most one: the share scale is the supremum of its sums over the productions numbered at most
`N`, so a sum above one is found at a finite stage. A tail bound given as a code, read as a
computable modulus of the stage approximants of the expected charge: the expected charge is lower
semicomputable on an enumerated presentation, so an approximant that stays more than `2⁻¹ ^ k` below
it is found at a finite stage.

## Main definitions

* `CountableSkeleton.EnumeratedPresentation.IsExpectedChargeStageModulus` — a stage function `t`
  with `Γ̄^γ_Q(R) ≤ expectedChargeStage a (t R k) R + 2⁻¹ ^ k` at every rule and precision: the
  tail bound of `EnumeratedPresentation.isComputable_expectedCharge_of_tailBound` at one
  parameter.

## Main results

* `CountableSkeleton.EnumeratedPresentation.shareScale_eq_iSup_keptShares_keptSet` — the share
  scale is the supremum over `N` of the share scale of the productions numbered at most `N`.
* `CountableSkeleton.EnumeratedPresentation.rePred_not_forall_shareScale_le_one` — with the
  shares a computable row, "the share scale exceeds one at some rule", as a predicate of the
  parameter, is recursively enumerable.
* `CountableSkeleton.EnumeratedPresentation.cutSkeleton_expectedCharge` — the expected charge of
  the cut skeleton at stage `N` is the expected charge at the row of the productions numbered at
  most `N`.
* `CountableSkeleton.EnumeratedPresentation.expectedCharge_eq_iSup_keptShares` — the expected
  charge is the supremum over `N` of those expected charges.
* `CountableSkeleton.EnumeratedPresentation.isLowerSemicomputable_expectedCharge` — with the
  charge and a row function computable rows, the expected charge is lower semicomputable,
  uniformly in the parameter and the rule.
* `CountableSkeleton.EnumeratedPresentation.rePred_not_isExpectedChargeStageModulus` — with the
  charge and a row function computable rows, for a stage function computable in the parameter, the
  rule and the precision, "it is not a modulus of the stage approximants of the expected charge", as
  a predicate of the parameter, is recursively enumerable.

## Modeling decisions

* **The code is a computable function of the parameter.** The modulus enters as a stage function
  `t a (R, k)` computable jointly in the parameter, the rule and the precision; a family that
  carries a code of the modulus in its parameter reads it there. The floor as a code and its
  refutation are `CountableSkeleton.IsChargeFloorCode` and
  `CountableSkeleton.EnumeratedPresentation.rePred_not_isChargeFloorCode`.
* **The row function is any computable row**, not necessarily a law; the expected charge is the
  library's `CountableSkeleton.expectedCharge`, the least solution of its affine equation, with
  values in `[0, ∞]`.
* **The stage approximants are those of `EnumeratedPresentation.expectedChargeStage`**: the first
  `N` generations on the cut skeleton at stage `N`. They lie below the expected charge, so a
  modulus brackets it from both sides.

## Scope

* One-sided: the violation of each hypothesis is recursively enumerable. That the modulus
  hypothesis itself is not recursively enumerable on some presented family is shown by
  `CountableSkeleton.EnumeratedStageModulusWitness.not_rePred_isExpectedChargeStageModulus`; for
  the share scale on an enumerated presentation no such witness is given here.
* A modulus given by a code of a partial recursive function that may diverge is not treated: the
  stage function is total and computable.
* Whether a computable expected charge always admits a computable modulus is not stated here.
* No level of the arithmetical hierarchy is named; the statements are about `REPred` only.

## Tags

enumerated presentation, share scale, expected charge, lower semicomputable, tail bound, modulus,
recursively enumerable, hypothesis given as a code
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EnumeratedPresentation

variable {V α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (E : EnumeratedPresentation G)

/-! ### The share scale -/

/-- **The share scale is the supremum of the kept share scales**: at every parameter and rule,
the share scale is the supremum over the stages `N` of the share scale of the productions
numbered at most `N`. -/
theorem shareScale_eq_iSup_keptShares_keptSet (m : ∀ a R, (G a).Production R → ℝ≥0∞) (a : α)
    (R : V) :
    (G a).shareScale (m a) R =
      ⨆ N, (G a).shareScale ((G a).keptShares (m a) (E.keptSet a N)) R := by
  refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.tsum_le_tsum fun p ↦ keptShares_le _ _ R p)
  rw [shareScale, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let N := s.sup fun p ↦ (E.prodEquiv a R p : ℕ)
  refine le_trans ?_ (le_iSup _ N)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp ↦ ?_)) (ENNReal.sum_le_tsum s)
  rw [keptShares_apply, Set.indicator_of_mem]
  exact Finset.le_sup (f := fun p ↦ (E.prodEquiv a R p : ℕ)) hp

/-- **Share scale above one is found in finite time on an enumerated presentation**: with the
shares a computable row, the parameters at which the share scale exceeds one at some rule form
a recursively enumerable predicate. A rule may have infinitely many productions. -/
theorem rePred_not_forall_shareScale_le_one {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hm : E.IsComputableRow m) :
    REPred fun a ↦ ¬ ∀ R, (G a).shareScale (m a) R ≤ 1 := by
  have h := REPred.exists_of_prod (p := fun a N ↦
      ¬ ∀ R, (E.cutSkeleton (a, N)).shareScale (E.cutShares m (a, N)) R ≤ 1)
    (E.cutPresentation.rePred_not_forall_shareScale_le_one (E.isComputableRow_cutShares hm))
  refine h.of_eq fun a ↦ ?_
  have hcut : ∀ N R, (E.cutSkeleton (a, N)).shareScale (E.cutShares m (a, N)) R =
      (G a).shareScale ((G a).keptShares (m a) (E.keptSet a N)) R := fun N R ↦ by
    rw [E.shareScale_keptShares_keptSet m (a, N) R, shareScale, tsum_fintype]
  simp only [hcut, ← not_forall]
  refine not_congr ⟨fun h R ↦ ?_, fun h N R ↦ ?_⟩
  · rw [E.shareScale_eq_iSup_keptShares_keptSet]
    exact iSup_le fun N ↦ h N R
  · exact le_trans (ENNReal.tsum_le_tsum fun p ↦ keptShares_le _ _ R p) (h R)

/-! ### The expected charge -/

/-- **The expected charge of the cut skeleton is the expected charge at the kept shares**: at
stage `N`, the expected charge of the cut skeleton at the cut charge and the cut row is the
expected charge of `G a` at the row of the productions numbered at most `N`. -/
theorem cutSkeleton_expectedCharge (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (q : α × ℕ) :
    (E.cutSkeleton q).expectedCharge (E.cutCharge γ q) (E.cutShares Q q) =
      (G q.1).expectedCharge (γ q.1) ((G q.1).keptShares (Q q.1) (E.keptSet q.1 q.2)) := by
  set Qk := (G q.1).keptShares (Q q.1) (E.keptSet q.1 q.2)
  refine le_antisymm (NonnegKernel.potential_le_of_le _ fun R ↦ ?_)
    (NonnegKernel.potential_le_of_le _ fun R ↦ ?_)
  · rw [E.cutSkeleton_chargePerNode_add_meanMatrix_smul γ Q q,
      ← expectedCharge_eq_tsum_rows_mul_prodCharge]
  · rw [chargePerNode_add_meanMatrix_smul_apply,
      ← E.cutSkeleton_chargePerNode_add_meanMatrix_smul γ Q q, ← expectedCharge_eq]

/-- **The expected charge is the supremum of the expected charges at the kept shares.** -/
theorem expectedCharge_eq_iSup_keptShares (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (a : α) :
    (G a).expectedCharge (γ a) (Q a) =
      ⨆ N, (G a).expectedCharge (γ a) ((G a).keptShares (Q a) (E.keptSet a N)) := by
  have hmono : Monotone fun N ↦ (G a).keptShares (Q a) (E.keptSet a N) := fun N N' h R p ↦ by
    simp only [keptShares_apply]
    exact Set.indicator_le_indicator_of_subset (E.keptSet_mono a h R) (fun _ ↦ bot_le) p
  rw [← expectedCharge_iSup_of_monotone (γ a) hmono]
  congr 1
  funext R p
  obtain ⟨N, hN⟩ := E.exists_mem_keptSet a R p
  refine le_antisymm (le_trans ?_ (le_iSup _ N)) (iSup_le fun N ↦ keptShares_le _ _ R p)
  rw [keptShares_apply, Set.indicator_of_mem hN]

/-- **The expected charge is lower semicomputable on an enumerated presentation**: with the
charge and a row function computable rows, the expected charge is lower semicomputable,
uniformly in the parameter and the rule. A rule may have infinitely many productions. -/
theorem isLowerSemicomputable_expectedCharge {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : E.IsComputableRow Q) :
    ENNReal.IsLowerSemicomputable fun q : α × V ↦
      (G q.1).expectedCharge (γ q.1) (Q q.1) q.2 := by
  have hcut := E.cutPresentation.isLowerSemicomputable_expectedCharge
    (E.isComputableRow_cutCharge hγ) (E.isComputableRow_cutShares hQ)
  have hre : ENNReal.IsLowerSemicomputable fun p : (α × V) × ℕ ↦
      (E.cutSkeleton (p.1.1, p.2)).expectedCharge (E.cutCharge γ (p.1.1, p.2))
        (E.cutShares Q (p.1.1, p.2)) p.1.2 :=
    hcut.comp (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
      (Computable.snd.comp Computable.fst))
  have h := ENNReal.IsLowerSemicomputable.iSup (y := fun (q : α × V) (N : ℕ) ↦
    (E.cutSkeleton (q.1, N)).expectedCharge (E.cutCharge γ (q.1, N))
      (E.cutShares Q (q.1, N)) q.2) hre
  convert h using 2 with q
  simp only [cutSkeleton_expectedCharge]
  rw [E.expectedCharge_eq_iSup_keptShares γ Q q.1, iSup_apply]

/-! ### A tail bound given as a code -/

/-- **A modulus of the stage approximants of the expected charge** at a parameter `a`: a stage
function `t` such that, at every rule `R` and every precision `2⁻¹ ^ k`, the stage approximant
at stage `t R k` comes within `2⁻¹ ^ k` of the expected charge. This is the tail bound of
`EnumeratedPresentation.isComputable_expectedCharge_of_tailBound`, read at one parameter. -/
def IsExpectedChargeStageModulus (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (a : α) (t : V → ℕ → ℕ) : Prop :=
  ∀ R k, (G a).expectedCharge (γ a) (Q a) R ≤ E.expectedChargeStage γ Q a (t R k) R + 2⁻¹ ^ k

/-- **A wrong modulus is refuted in finite time**: on an enumerated presentation with the
charge and a row function computable rows, for a stage function computable jointly in the
parameter, the rule and the precision, the parameters at which it is not a modulus of the stage
approximants of the expected charge form a recursively enumerable predicate. -/
theorem rePred_not_isExpectedChargeStageModulus {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : E.IsComputableRow Q)
    {t : α → V × ℕ → ℕ} (ht : Computable₂ t) :
    REPred fun a ↦ ¬ E.IsExpectedChargeStageModulus γ Q a fun R k ↦ t a (R, k) := by
  obtain ⟨c, hc, hval⟩ := E.exists_computable_expectedChargeStage hγ hQ
  obtain ⟨d, hd, -, hdeq⟩ := (E.isLowerSemicomputable_expectedCharge hγ hQ).exists_monotone
  let f : α → V × ℕ × ℕ → Bool := fun a b ↦
    !FracCode.blt (FracCode.add (c (a, t a (b.1, b.2.1)) b.1)
      (FracCode.pow (some (1, 1)) b.2.1)) (d (a, b.1) b.2.2)
  have hf : Computable₂ f := by
    have hR : Computable fun x : α × (V × ℕ × ℕ) ↦ x.2.1 := Computable.fst.comp Computable.snd
    have hk : Computable fun x : α × (V × ℕ × ℕ) ↦ x.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hn : Computable fun x : α × (V × ℕ × ℕ) ↦ x.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    exact (Primrec.not.to_comp.comp (FracCode.primrec₂_blt.to_comp.comp
      (FracCode.primrec₂_add.to_comp.comp
        (hc.comp (Computable.fst.pair (ht.comp Computable.fst (hR.pair hk))) hR)
        (FracCode.primrec₂_pow.to_comp.comp (Computable.const _) hk))
      (hd.comp (Computable.fst.pair hR) hn))).to₂
  have key : ∀ (a : α) (b : V × ℕ × ℕ), f a b = true ↔ ENNReal.ofFracCode (d (a, b.1) b.2.2) ≤
      E.expectedChargeStage γ Q a (t a (b.1, b.2.1)) b.1 + 2⁻¹ ^ b.2.1 := fun a b ↦ by
    rw [← not_lt, ← hval, ← ENNReal.ofFracCode_pow_half, ← ENNReal.ofFracCode_add,
      ← FracCode.blt_iff]
    simp [f]
  refine (REPred.not_forall_of_computable₂ hf).of_eq fun a ↦ not_congr ?_
  simp only [key, IsExpectedChargeStageModulus, hdeq (a, _), iSup_le_iff]
  exact ⟨fun h R k n ↦ h (R, k, n), fun h b ↦ h b.1 b.2.1 b.2.2⟩

end EnumeratedPresentation

end CountableSkeleton

end PricedGrammars
