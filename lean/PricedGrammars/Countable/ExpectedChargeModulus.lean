/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedCodedHypothesisRefutation
import PricedGrammars.Classical.Computability.ApproximationModulus
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Classical.Computability.SemicomputableProduct
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.ComputableReadOff
import PricedGrammars.Countable.Finishing

/-!
# A modulus for the expected charge, and the read-off at every production

On a computable presentation of a family of countable skeletons, with the charge and a row
function given as computable rows, the partial sums `Σ_{j < n} M_Q^j d^γ_Q` of the expected
charge are named by computable codes. Where the expected charge is finite, it is computable
exactly when these partial sums have a computable modulus. Where moreover the row function is a
law and the expected charge is nonzero, a computable expected charge gives the read-off
`Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` as one computable family over the parameter, the rule and the
position of the production — at every production, those with references included.

On an enumerated presentation the stage approximants of the expected charge rise to it, and, with
the charge and the row function computable rows, where the expected charge is finite it is
computable exactly when a computable stage function is a modulus of the stage approximants at every
parameter.

## Main results

* `CountableSkeleton.ComputablePresentation.isComputable_expectedCharge_iff_exists_modulus` —
  at a finite expected charge: computable if and only if the partial sums have a computable
  modulus.
* `CountableSkeleton.ComputablePresentation.isComputable_chartInv` — at a law of finite,
  nonzero and computable expected charge, the read-off is computable at every production.
* `CountableSkeleton.ComputablePresentation.isComputable_chartInv_of_expectedChargeModulus` —
  at a law of finite and nonzero expected charge whose partial sums have a computable modulus,
  the read-off is computable at every production.
* `CountableSkeleton.EnumeratedPresentation.expectedCharge_eq_iSup_expectedChargeStage` — the
  expected charge is the supremum of its stage approximants.
* `CountableSkeleton.EnumeratedPresentation.isComputable_expectedCharge_iff_exists_stageModulus`
  — at a finite expected charge: computable if and only if a computable stage function is a
  modulus of the stage approximants at every parameter.

## Modeling decisions

* The read-off is the library's exact read-off `CountableSkeleton.chartInv` of a law at its own
  expected charge. It is read as one family over the parameter, the rule and a number, which
  agrees with the read-off at the position of every production; at a number past the end of
  the rule's list of reference lists the family is unconstrained.
* The modulus on a computable presentation is the hypothesis of
  `CountableSkeleton.ComputablePresentation.isComputable_expectedCharge_of_modulus`; on an
  enumerated presentation it is
  `CountableSkeleton.EnumeratedPresentation.IsExpectedChargeStageModulus`, the stage function
  computable jointly in the parameter, the rule and the precision.
* The product of the term `Q(p|R)·Γ̄^γ_Q(p)` with the inverse of `Γ̄^γ_Q(R)` is taken by
  `ENNReal.IsComputable.mul`, whose side condition holds because the expected charge is finite
  and nonzero at every rule.

## Scope

* Both equivalences assume a finite expected charge at every parameter and rule; it is needed for
  the direction to a modulus, since a finite partial sum plus `2⁻¹ ^ k` does not bound an infinite
  expected charge. The direction from a modulus to computability does not use it (it is
  `CountableSkeleton.ComputablePresentation.isComputable_expectedCharge_of_modulus` and
  `CountableSkeleton.EnumeratedPresentation.isComputable_expectedCharge_of_tailBound`).
* The read-off statements assume the expected charge finite and nonzero at every rule; a charge
  positive on every production makes it nonzero
  (`CountableSkeleton.expectedCharge_pos`). At a rule where it is `0` or `∞` nothing is
  stated.
* The read-off on an enumerated presentation at every production is
  `CountableSkeleton.EnumeratedPresentation.isComputable_chartInv`, not restated here.

## Tags

computable presentation, enumerated presentation, expected charge, modulus, read-off,
computable real
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0}

/-- **Computable exactly when the partial sums have a computable modulus**: on a computable
presentation, at a charge and a row function that are computable rows, where the expected charge
is finite at every parameter and rule, it is computable, uniformly in the parameter and the rule,
if and only if a computable `N` bounds it by the partial sum of its series up to `N(a, R, k)` plus
`2⁻¹ ^ k` at every parameter, rule and precision `k`. -/
theorem isComputable_expectedCharge_iff_exists_modulus (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : P.IsComputableRow Q)
    (hfin : ∀ a, (G a).HasFiniteExpectedCharge (γ a) (Q a)) :
    ENNReal.IsComputable (fun q : α × V ↦ (G q.1).expectedCharge (γ q.1) (Q q.1) q.2) ↔
      ∃ N : α × V → ℕ → ℕ, Computable₂ N ∧ ∀ q k,
        (G q.1).expectedCharge (γ q.1) (Q q.1) q.2 ≤ (∑ j ∈ Finset.range (N q k),
          (G q.1).meanMatrix (Q q.1) ^ j • (G q.1).chargePerNode (γ q.1) (Q q.1)) q.2 +
            2⁻¹ ^ k := by
  obtain ⟨c, hc, hval⟩ := P.exists_computable_expectedCharge_partialSum hγ hQ
  have hs : Computable₂ fun (q : α × V) (n : ℕ) ↦ c q.1 (n, q.2) :=
    hc.comp (Computable.fst.comp Computable.fst) (Computable.snd.pair
      (Computable.snd.comp Computable.fst))
  rw [ENNReal.isComputable_iff_exists_modulus_of_iSup hs (fun q ↦ ?_) fun q ↦ hfin q.1 q.2]
  · simp only [hval]
  · simp only [hval, expectedCharge_apply, ENNReal.tsum_eq_iSup_nat, Finset.sum_apply]

/-- **The read-off is computable at every production where the expected charge is**: on a
computable presentation, at a charge and a law that are computable rows, where the expected
charge of the law is finite, nonzero and computable, uniformly in the parameter and the rule, one
computable family over the parameter, the rule and a number agrees with the read-off
`Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` at the position of every production. -/
theorem isComputable_chartInv (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) {Q : ∀ a, (G a).ProperLaw}
    (hQ : P.IsComputableRow fun a ↦ (Q a).rows)
    (hfin : ∀ a, (G a).HasFiniteExpectedCharge (γ a) (Q a).rows)
    (hy0 : ∀ a R, (G a).expectedCharge (γ a) (Q a).rows R ≠ 0)
    (hy : ENNReal.IsComputable fun q : α × V ↦ (G q.1).expectedCharge (γ q.1) (Q q.1).rows q.2) :
    ∃ r : α × (V × ℕ) → ℝ≥0∞, ENNReal.IsComputable r ∧
      ∀ a R p, (G a).chartInv (γ a) (Q a) R p = r (a, (R, (P.prodEquiv a R p : ℕ))) := by
  obtain ⟨cγ, hcγ, hvγ⟩ := hγ
  obtain ⟨cQ, hcQ, hvQ⟩ := hQ
  set y : α × V → ℝ≥0∞ := fun q ↦ (G q.1).expectedCharge (γ q.1) (Q q.1).rows q.2 with hydef
  let san : FracCode → FracCode := fun c ↦ some (c.getD (0, 0))
  have hsan : Computable san := Computable.option_some.comp
    (Computable.option_getD Computable.id (Computable.const _))
  have hsan_eq : ∀ c : FracCode, ENNReal.ofFracCode c ≠ ⊤ → ENNReal.ofFracCode (san c) =
      ENNReal.ofFracCode c := fun c hc ↦ by
    cases c with
    | none => exact absurd rfl hc
    | some p => rfl
  let L : α × (V × ℕ) → List (α × V) := fun i ↦
    ((P.refLists i.1 i.2.1).getD i.2.2 []).map (Prod.mk i.1)
  have hL : Computable L := Computable.list_map
    ((Primrec.list_getD []).to_comp.comp
      (P.computable_rows.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd))
    (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd).to₂
  have hγc : Computable fun i : α × (V × ℕ) ↦ san (cγ i.1 i.2) :=
    hsan.comp (hcγ.comp Computable.fst Computable.snd)
  have hQc : Computable fun i : α × (V × ℕ) ↦ san (cQ i.1 i.2) :=
    hsan.comp (hcQ.comp Computable.fst Computable.snd)
  set u : α × (V × ℕ) → ℝ≥0∞ := fun i ↦ ENNReal.ofFracCode (san (cγ i.1 i.2)) +
    ((L i).map y).sum
  set w : α × (V × ℕ) → ℝ≥0∞ := fun i ↦ ENNReal.ofFracCode (san (cQ i.1 i.2)) * u i
  have hu : ENNReal.IsComputable u := (ENNReal.isComputable_ofFracCode hγc).add (hy.listSum hL)
  have hw : ENNReal.IsComputable w := hu.ofFracCode_mul hQc (fun _ ↦ Option.some_ne_none _)
  have hyR : ENNReal.IsComputable fun i : α × (V × ℕ) ↦ (y (i.1, i.2.1))⁻¹ :=
    (hy.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))).inv
  refine ⟨fun i ↦ w i * (y (i.1, i.2.1))⁻¹, hw.mul hyR fun i ↦
    ⟨fun _ ↦ ENNReal.inv_ne_zero.2 (hfin i.1 i.2.1),
      fun h ↦ absurd (ENNReal.inv_eq_top.1 h) (hy0 i.1 i.2.1)⟩, fun a R p ↦ ?_⟩
  rw [chartInv_apply, prodChargeAtExpected_apply, P.prodCharge_eq, div_eq_mul_inv]
  change _ = w (a, (R, (P.prodEquiv a R p : ℕ))) * (y (a, R))⁻¹
  congr 2
  · rw [hsan_eq _ (by rw [← hvQ]; exact PMF.apply_ne_top _ _), ← hvQ]
    rfl
  · simp only [u, L, List.map_map]
    rw [hsan_eq _ (by rw [← hvγ]; exact ENNReal.coe_ne_top), ← hvγ, P.prodRefList_eq_getD]
    rfl

/-- **Under a computable modulus the read-off is computable at every production**: on a
computable presentation, at a charge and a law that are computable rows, where the expected
charge of the law is finite and nonzero and its partial sums have a computable modulus, one
computable family over the parameter, the rule and a number agrees with the read-off at the
position of every production. -/
theorem isComputable_chartInv_of_expectedChargeModulus (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) {Q : ∀ a, (G a).ProperLaw}
    (hQ : P.IsComputableRow fun a ↦ (Q a).rows)
    (hfin : ∀ a, (G a).HasFiniteExpectedCharge (γ a) (Q a).rows)
    (hy0 : ∀ a R, (G a).expectedCharge (γ a) (Q a).rows R ≠ 0)
    {N : α × V → ℕ → ℕ} (hN : Computable₂ N)
    (hmod : ∀ q k, (G q.1).expectedCharge (γ q.1) (Q q.1).rows q.2 ≤
      (∑ j ∈ Finset.range (N q k), (G q.1).meanMatrix (Q q.1).rows ^ j •
        (G q.1).chargePerNode (γ q.1) (Q q.1).rows) q.2 + 2⁻¹ ^ k) :
    ∃ r : α × (V × ℕ) → ℝ≥0∞, ENNReal.IsComputable r ∧
      ∀ a R p, (G a).chartInv (γ a) (Q a) R p = r (a, (R, (P.prodEquiv a R p : ℕ))) :=
  P.isComputable_chartInv hγ hQ hfin hy0
    (P.isComputable_expectedCharge_of_modulus hγ (Q := fun a ↦ (Q a).rows) hQ hN hmod)

end ComputablePresentation

namespace EnumeratedPresentation

variable {V α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (E : EnumeratedPresentation G)

/-- The stage approximant at stage `N` is the `N`-th iterate from `0` of the affine map
`y ↦ d^γ_{Q_N} + M_{Q_N} y` of `G a` at the row `Q_N` of the productions numbered at most `N`. -/
theorem expectedChargeStage_eq_iterate (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (a : α) (N : ℕ) :
    (fun R ↦ E.expectedChargeStage γ Q a N R) =
      (NonnegKernel.affineOrderHom ((G a).meanMatrix ((G a).keptShares (Q a) (E.keptSet a N)))
        ((G a).chargePerNode (γ a) ((G a).keptShares (Q a) (E.keptSet a N))))^[N] 0 := by
  have hf : ⇑(NonnegKernel.affineOrderHom
      ((E.cutSkeleton (a, N)).meanMatrix (E.cutShares Q (a, N)))
      ((E.cutSkeleton (a, N)).chargePerNode (E.cutCharge γ (a, N)) (E.cutShares Q (a, N)))) =
      ⇑(NonnegKernel.affineOrderHom
        ((G a).meanMatrix ((G a).keptShares (Q a) (E.keptSet a N)))
        ((G a).chargePerNode (γ a) ((G a).keptShares (Q a) (E.keptSet a N)))) := by
    funext x R
    rw [NonnegKernel.affineOrderHom_apply, NonnegKernel.affineOrderHom_apply,
      E.cutSkeleton_chargePerNode_add_meanMatrix_smul γ Q (a, N),
      chargePerNode_add_meanMatrix_smul_apply]
  funext R
  rw [expectedChargeStage, ← NonnegKernel.iterate_affineOrderHom_zero, hf]

/-- **The expected charge is the supremum of its stage approximants**, for every row function,
at every parameter and rule. -/
theorem expectedCharge_eq_iSup_expectedChargeStage (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (a : α) (R : V) :
    (G a).expectedCharge (γ a) (Q a) R = ⨆ N, E.expectedChargeStage γ Q a N R := by
  refine le_antisymm ?_ (iSup_le fun N ↦ E.expectedChargeStage_le γ Q a N R)
  set A : ℕ → (V → ℝ≥0∞) →o (V → ℝ≥0∞) := fun N ↦ NonnegKernel.affineOrderHom
    ((G a).meanMatrix ((G a).keptShares (Q a) (E.keptSet a N)))
    ((G a).chargePerNode (γ a) ((G a).keptShares (Q a) (E.keptSet a N))) with hA
  have hmono : ∀ {N N' : ℕ}, N ≤ N' → ⇑(A N) ≤ ⇑(A N') := fun {N N'} h x S ↦ by
    simp only [hA, NonnegKernel.affineOrderHom_apply, chargePerNode_add_meanMatrix_smul_apply]
    refine ENNReal.tsum_le_tsum fun p ↦ mul_le_mul_left ?_ _
    simp only [keptShares_apply]
    exact Set.indicator_le_indicator_of_subset (E.keptSet_mono a h S) (fun _ ↦ bot_le) p
  rw [E.expectedCharge_eq_iSup_keptShares γ Q a, iSup_apply]
  refine iSup_le fun N ↦ ?_
  rw [expectedCharge, NonnegKernel.potential_eq_iSup_iterate, iSup_apply]
  refine iSup_le fun n ↦ ?_
  refine le_trans ?_ (le_iSup _ (max N n))
  rw [show E.expectedChargeStage γ Q a (max N n) R = (A (max N n))^[max N n] 0 R from
    congrFun (E.expectedChargeStage_eq_iterate γ Q a (max N n)) R]
  calc ((A N)^[n] 0) R ≤ ((A (max N n))^[n] 0) R :=
        Monotone.iterate_le_of_le (A N).monotone (hmono (le_max_left N n)) n 0 R
    _ ≤ ((A (max N n))^[max N n] 0) R :=
        Monotone.monotone_iterate_of_le_map (A (max N n)).monotone zero_le
          (le_max_right N n) R

/-- **Computable exactly when a computable stage function is a modulus**: on an enumerated
presentation, at a charge and a row function that are computable rows, where the expected charge
is finite at every parameter and rule, it is computable, uniformly in the parameter and the rule,
if and only if a stage function computable jointly in the parameter, the rule and the precision
is a modulus of the stage approximants at every parameter. -/
theorem isComputable_expectedCharge_iff_exists_stageModulus {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : E.IsComputableRow Q)
    (hfin : ∀ a, (G a).HasFiniteExpectedCharge (γ a) (Q a)) :
    ENNReal.IsComputable (fun q : α × V ↦ (G q.1).expectedCharge (γ q.1) (Q q.1) q.2) ↔
      ∃ t : α → V × ℕ → ℕ, Computable₂ t ∧
        ∀ a, E.IsExpectedChargeStageModulus γ Q a fun R k ↦ t a (R, k) := by
  obtain ⟨c, hc, hval⟩ := E.exists_computable_expectedChargeStage hγ hQ
  have hs : Computable₂ fun (q : α × V) (n : ℕ) ↦ c (q.1, n) q.2 :=
    hc.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
      (Computable.snd.comp Computable.fst)
  rw [ENNReal.isComputable_iff_exists_modulus_of_iSup hs (fun q ↦ by
    simp only [hval]; exact E.expectedCharge_eq_iSup_expectedChargeStage γ Q q.1 q.2)
    fun q ↦ hfin q.1 q.2]
  simp only [hval, IsExpectedChargeStageModulus]
  constructor
  · rintro ⟨N, hN, h⟩
    exact ⟨fun a Rk ↦ N (a, Rk.1) Rk.2, hN.comp (Computable.fst.pair
      (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd),
      fun a R k ↦ h (a, R) k⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨fun q k ↦ t q.1 (q.2, k), ht.comp (Computable.fst.comp Computable.fst)
      ((Computable.snd.comp Computable.fst).pair Computable.snd), fun q k ↦ h q.1 q.2 k⟩

end EnumeratedPresentation

end CountableSkeleton

end PricedGrammars
