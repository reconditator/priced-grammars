/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedPresentation
public import PricedGrammars.Countable.ReadOff
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.PartialEquiv
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.Finishing

/-!
# The read-off on an enumerated presentation under a computable tail bound

On an enumerated presentation of a family of countable skeletons, with the charge and a law
given as computable rows, the exact read-off `Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` of the law is computable
as soon as its expected charge is computable, finite and nonzero; and the expected charge is
computable under a computable tail bound: a computable stage, for every rule and every precision
`2⁻¹ ^ k`, at which the stage approximant comes within `2⁻¹ ^ k` of the expected charge. The stage
approximant at stage `N` counts the first `N` generations of a derivation and only the
productions numbered at most `N`; it never exceeds the expected charge.

## Main definitions

* `CountableSkeleton.EnumeratedPresentation.expectedChargeStage` — the stage approximant: the sum
  of the first `N` terms of the expected-charge series on the cut skeleton at stage `N`.

## Main results

* `ENNReal.IsLowerSemicomputable.listSum`, `ENNReal.IsUpperSemicomputable.listSum`,
  `ENNReal.IsComputable.listSum` — the sum of a semicomputable family along a computable list of
  indices is semicomputable on the same side.
* `CountableSkeleton.EnumeratedPresentation.expectedChargeStage_le` — the stage approximant is at
  most the expected charge, for every row function, at every stage and every rule.
* `CountableSkeleton.EnumeratedPresentation.isComputable_chartInv` — with the charge and the law
  computable rows, where the expected charge is finite, nonzero and computable, uniformly in the
  parameter and the rule, the read-off is computable, uniformly in the parameter, the rule and
  the number of the production.
* `CountableSkeleton.EnumeratedPresentation.isComputable_expectedCharge_of_tailBound`,
  `CountableSkeleton.EnumeratedPresentation.isComputable_chartInv_of_tailBound` — with the charge
  and a row function computable rows, under a computable tail bound, the expected charge is
  computable, and, for a law where it is finite and nonzero, so is the read-off.

## Modeling decisions

* **The read-off is `CountableSkeleton.chartInv`**, the exact read-off of a law at its own
  expected charge. It is read on a family over the parameter, the rule and a number: a
  computable family agreeing with the read-off at the number of every production. At a number
  that names no production the family's value carries no meaning.
* **The tail bound is a computable stage function** `t` with
  `Γ̄^γ_Q(R) ≤ expectedChargeStage a (t (a, R) k) R + 2⁻¹ ^ k`. The stage approximant is named by
  computable fraction codes (through the cut presentation and
  `ComputablePresentation.exists_computable_expectedCharge_partialSum`) and is at most the expected
  charge, so the tail bound brackets the expected charge from both sides.
* **Nonzero expected charge** is a hypothesis of the read-off statements; at a charge positive on
  every production it holds for every law (`CountableSkeleton.expectedCharge_pos`).

## Scope

* The tail bound is a hypothesis; that it can be dropped is false: on one rule with infinitely
  many terminal productions, with a floor given as a computable code and a positive charge, the
  read-off is not lower semicomputable
  (`CountableSkeleton.EnumeratedReadOffWitness.readOff_not_isLowerSemicomputable`). Whether a
  computable expected charge always admits a computable tail bound in this form is not stated
  here.
* A tail bound on the charges of the productions of each rule alone is not treated here.
  Nothing here derives a tail bound from bounded charges.
* The charge and the law are rows of fractions (`EnumeratedPresentation.IsComputableRow`).

## Tags

countable skeleton, enumerated presentation, read-off, expected charge, tail bound, computable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace ENNReal

variable {ι κ : Type*} [Primcodable ι] [Primcodable κ]

/-- **Monotone codes from below**: a lower semicomputable family is the supremum of a computable
double family of fraction codes whose values increase in the second index. -/
theorem IsLowerSemicomputable.exists_monotone {x : ι → ℝ≥0∞} (hx : IsLowerSemicomputable x) :
    ∃ c : ι → ℕ → FracCode, Computable₂ c ∧ (∀ i, Monotone fun n ↦ ofFracCode (c i n)) ∧
      ∀ i, x i = ⨆ n, ofFracCode (c i n) := by
  obtain ⟨c, hc, h⟩ := hx
  let cm : ι → ℕ → FracCode := fun i n ↦
    Nat.rec (motive := fun _ ↦ FracCode) (c i 0) (fun m acc ↦ FracCode.max acc (c i (m + 1))) n
  have hcm : ∀ i n, cm i (n + 1) = FracCode.max (cm i n) (c i (n + 1)) := fun _ _ ↦ rfl
  have hmono : ∀ i, Monotone fun n ↦ ofFracCode (cm i n) := fun i ↦
    monotone_nat_of_le_succ fun n ↦ by rw [hcm, ofFracCode_max]; exact le_max_left _ _
  have hle : ∀ i n, ofFracCode (c i n) ≤ ofFracCode (cm i n) := fun i n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => rw [hcm, ofFracCode_max]; exact le_max_right _ _
  have hge : ∀ i n, ofFracCode (cm i n) ≤ ⨆ m, ofFracCode (c i m) := fun i n ↦ by
    induction n with
    | zero => exact le_iSup (fun m ↦ ofFracCode (c i m)) 0
    | succ n ih =>
      rw [hcm, ofFracCode_max]
      exact max_le ih (le_iSup (fun m ↦ ofFracCode (c i m)) (n + 1))
  refine ⟨cm, ?_, hmono, fun i ↦ ?_⟩
  · exact (Computable.nat_rec Computable.snd (hc.comp Computable.fst (Computable.const 0))
      (FracCode.primrec₂_max.to_comp.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.fst)
          (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂).to₂
  · rw [h]
    exact le_antisymm (iSup_mono (hle i)) (iSup_le (hge i))

/-- **Antitone codes from above**: an upper semicomputable family is the infimum of a computable
double family of fraction codes whose values decrease in the second index. -/
theorem IsUpperSemicomputable.exists_antitone {x : ι → ℝ≥0∞} (hx : IsUpperSemicomputable x) :
    ∃ c : ι → ℕ → FracCode, Computable₂ c ∧ (∀ i, Antitone fun n ↦ ofFracCode (c i n)) ∧
      ∀ i, x i = ⨅ n, ofFracCode (c i n) := by
  obtain ⟨c, hc, h⟩ := hx
  let cm : ι → ℕ → FracCode := fun i n ↦
    Nat.rec (motive := fun _ ↦ FracCode) (c i 0) (fun m acc ↦ FracCode.min acc (c i (m + 1))) n
  have hcm : ∀ i n, cm i (n + 1) = FracCode.min (cm i n) (c i (n + 1)) := fun _ _ ↦ rfl
  have hanti : ∀ i, Antitone fun n ↦ ofFracCode (cm i n) := fun i ↦
    antitone_nat_of_succ_le fun n ↦ by rw [hcm, ofFracCode_min]; exact min_le_left _ _
  have hle : ∀ i n, ofFracCode (cm i n) ≤ ofFracCode (c i n) := fun i n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => rw [hcm, ofFracCode_min]; exact min_le_right _ _
  have hge : ∀ i n, ⨅ m, ofFracCode (c i m) ≤ ofFracCode (cm i n) := fun i n ↦ by
    induction n with
    | zero => exact iInf_le (fun m ↦ ofFracCode (c i m)) 0
    | succ n ih =>
      rw [hcm, ofFracCode_min]
      exact le_min ih (iInf_le (fun m ↦ ofFracCode (c i m)) (n + 1))
  refine ⟨cm, ?_, hanti, fun i ↦ ?_⟩
  · exact (Computable.nat_rec Computable.snd (hc.comp Computable.fst (Computable.const 0))
      (FracCode.primrec₂_min.to_comp.comp (Computable.snd.comp Computable.snd)
        (hc.comp (Computable.fst.comp Computable.fst)
          (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂).to₂
  · rw [h]
    exact le_antisymm (le_iInf (hge i)) (iInf_mono (hle i))

/-- **A list sum of lower semicomputable values**: the sum of a lower semicomputable family along
a list of indices computable in the outer index is lower semicomputable. -/
theorem IsLowerSemicomputable.listSum {y : κ → ℝ≥0∞} (hy : IsLowerSemicomputable y)
    {L : ι → List κ} (hL : Computable L) :
    IsLowerSemicomputable fun i ↦ ((L i).map y).sum := by
  obtain ⟨c, hc, hmono, h⟩ := hy.exists_monotone
  refine ⟨fun i n ↦ FracCode.sum ((L i).map fun j ↦ c j n), ?_, fun i ↦ ?_⟩
  · exact (FracCode.primrec_sum.to_comp.comp (Computable.list_map (hL.comp Computable.fst)
      (hc.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂)).to₂
  · simp only [ofFracCode_sum, List.map_map]
    induction L i with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [ih, h j, ENNReal.iSup_add_iSup_of_monotone (hmono j)]
      intro n m hnm
      refine List.sum_le_sum fun k _ ↦ ?_
      exact hmono k hnm

/-- **A list sum of upper semicomputable values**: the sum of an upper semicomputable family along
a list of indices computable in the outer index is upper semicomputable. -/
theorem IsUpperSemicomputable.listSum {y : κ → ℝ≥0∞} (hy : IsUpperSemicomputable y)
    {L : ι → List κ} (hL : Computable L) :
    IsUpperSemicomputable fun i ↦ ((L i).map y).sum := by
  obtain ⟨c, hc, hanti, h⟩ := hy.exists_antitone
  refine ⟨fun i n ↦ FracCode.sum ((L i).map fun j ↦ c j n), ?_, fun i ↦ ?_⟩
  · exact (FracCode.primrec_sum.to_comp.comp (Computable.list_map (hL.comp Computable.fst)
      (hc.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂)).to₂
  · simp only [ofFracCode_sum, List.map_map]
    induction L i with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [ih, h j, ENNReal.iInf_add_iInf]
      intro n m
      refine ⟨max n m, add_le_add (hanti j (le_max_left n m)) ?_⟩
      exact List.sum_le_sum fun k _ ↦ hanti k (le_max_right n m)

/-- **A list sum of computable values**: the sum of a computable family along a list of indices
computable in the outer index is computable. -/
theorem IsComputable.listSum {y : κ → ℝ≥0∞} (hy : IsComputable y) {L : ι → List κ}
    (hL : Computable L) : IsComputable fun i ↦ ((L i).map y).sum :=
  ⟨hy.1.listSum hL, hy.2.listSum hL⟩

end ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EnumeratedPresentation

variable {V α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (E : EnumeratedPresentation G)

/-- The production charge at a vector is the charge plus the sum of the vector along the
production's enumerated list of references. -/
theorem prodCharge_eq (γ : ∀ a R, (G a).Production R → ℝ≥0) (x : V → ℝ≥0∞) (a : α) (R : V)
    (p : (G a).Production R) :
    (G a).prodCharge (γ a) x p =
      γ a R p + (((E.enum a (R, E.prodEquiv a R p)).getD []).map x).sum := by
  rw [prodCharge]
  congr 1
  suffices ∀ L : List V, ((L.map fun S ↦ Finsupp.single S (1 : ℕ)).sum).sum
      (fun S k ↦ (k : ℝ≥0∞) * x S) = (L.map x).sum by
    rw [E.mult_eq a R p]
    exact this _
  intro L
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun _ _ _ ↦ by push_cast; ring), Finsupp.sum_single_index (by simp), ih]
    simp

/-- **The stage approximant** of the expected charge at stage `N`: the sum of the first `N` terms
of the expected-charge series on the cut skeleton at stage `N`, that is, the expected charge over
the first `N` generations of a derivation, counting only the productions numbered at most `N`. -/
def expectedChargeStage (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (a : α) (N : ℕ) (R : V) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range N, (E.cutSkeleton (a, N)).meanMatrix (E.cutShares Q (a, N)) ^ j •
    (E.cutSkeleton (a, N)).chargePerNode (E.cutCharge γ (a, N)) (E.cutShares Q (a, N))) R

/-- The affine map of the expected charge on the cut skeleton at stage `N` is the affine map of
`G a` at the rows of the productions numbered at most `N`. -/
theorem cutSkeleton_chargePerNode_add_meanMatrix_smul (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (q : α × ℕ) (x : V → ℝ≥0∞) (R : V) :
    ((E.cutSkeleton q).chargePerNode (E.cutCharge γ q) (E.cutShares Q q) +
      (E.cutSkeleton q).meanMatrix (E.cutShares Q q) • x) R =
      ∑' p, (G q.1).keptShares (Q q.1) (E.keptSet q.1 q.2) R p *
        (G q.1).prodCharge (γ q.1) x p := by
  rw [chargePerNode_add_meanMatrix_smul_apply]
  set e := E.prodEquiv q.1 R
  set f : (G q.1).Production R → ℝ≥0∞ := fun p ↦
    (G q.1).keptShares (Q q.1) (E.keptSet q.1 q.2) R p * (G q.1).prodCharge (γ q.1) x p
  set g : ℕ → ℝ≥0∞ := fun k ↦ if h : (E.enum q.1 (R, k)).isSome then f (e.symm ⟨k, h⟩) else 0
  have hg : ∀ k, q.2 < k → g k = 0 := fun k hk ↦ by
    simp only [g]
    split_ifs with h
    · simp only [f, keptShares_apply]
      rw [Set.indicator_of_notMem (by simp [keptSet, e]; omega), zero_mul]
    · rfl
  have hR : ∑' p, f p = ∑ k ∈ Finset.range (q.2 + 1), g k := by
    rw [← e.symm.tsum_eq f]
    have hsupp : Function.support g ⊆ Set.range (Subtype.val :
        {k : ℕ // (E.enum q.1 (R, k)).isSome} → ℕ) := fun k hk ↦ by
      by_contra hn
      refine hk ?_
      simp only [g]
      rw [dif_neg fun h ↦ hn ⟨⟨k, h⟩, rfl⟩]
    calc ∑' s, f (e.symm s) = ∑' s : {k : ℕ // (E.enum q.1 (R, k)).isSome}, g s.1 :=
          tsum_congr fun s ↦ by simp only [g, dif_pos s.2]
      _ = ∑' k, g k := Function.Injective.tsum_eq Subtype.val_injective hsupp
      _ = ∑ k ∈ Finset.range (q.2 + 1), g k :=
          tsum_eq_sum fun k hk ↦ hg k (by simpa using hk)
  rw [hR, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [g, cutShares]
  split_ifs with h
  · simp only [f, keptShares_apply]
    rw [Set.indicator_of_mem (by simp [keptSet, e]; omega)]
    congr 1
    simp only [prodCharge, cutCharge, dif_pos h]
    rfl
  · exact zero_mul _

/-- **The stage approximant is at most the expected charge**, for every row function, at every stage
and every rule. -/
theorem expectedChargeStage_le (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (Q : ∀ a R, (G a).Production R → ℝ≥0∞) (a : α) (N : ℕ) (R : V) :
    E.expectedChargeStage γ Q a N R ≤ (G a).expectedCharge (γ a) (Q a) R := by
  set K := (E.cutSkeleton (a, N)).meanMatrix (E.cutShares Q (a, N))
  set d := (E.cutSkeleton (a, N)).chargePerNode (E.cutCharge γ (a, N)) (E.cutShares Q (a, N))
  have hsub : d + K • (G a).expectedCharge (γ a) (Q a) ≤ (G a).expectedCharge (γ a) (Q a) :=
    fun S ↦ by
    rw [E.cutSkeleton_chargePerNode_add_meanMatrix_smul γ Q (a, N)]
    conv_rhs => rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
    exact ENNReal.tsum_le_tsum fun p ↦ by gcongr; exact keptShares_le _ _ S p
  refine le_trans ?_ (K.potential_le_of_le hsub R)
  rw [expectedChargeStage, Finset.sum_apply, NonnegKernel.potential_apply]
  exact ENNReal.sum_le_tsum _

/-- For a charge and rows given as computable rows, the stage approximants are named by fraction
codes computable in the parameter, the stage and the rule. -/
theorem exists_computable_expectedChargeStage {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : E.IsComputableRow Q) :
    ∃ c : α × ℕ → V → FracCode, Computable₂ c ∧
      ∀ a N R, ENNReal.ofFracCode (c (a, N) R) = E.expectedChargeStage γ Q a N R := by
  obtain ⟨c, hc, hval⟩ := E.cutPresentation.exists_computable_expectedCharge_partialSum
    (E.isComputableRow_cutCharge hγ) (E.isComputableRow_cutShares hQ)
  exact ⟨fun q R ↦ c q (q.2, R), (hc.comp Computable.fst
    ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂,
    fun a N R ↦ hval (a, N) N R⟩

/-- **A computable tail bound makes the expected charge computable**: with the charge and a row
function computable rows, if a computable stage function `t` has
`Γ̄^γ_Q(R) ≤ expectedChargeStage a (t (a, R) k) R + 2⁻¹ ^ k` at every parameter, rule and `k`,
the expected charge is computable, uniformly in the parameter and the rule. -/
theorem isComputable_expectedCharge_of_tailBound {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : E.IsComputableRow Q)
    {t : α × V → ℕ → ℕ} (ht : Computable₂ t)
    (htail : ∀ a R k, (G a).expectedCharge (γ a) (Q a) R ≤
      E.expectedChargeStage γ Q a (t (a, R) k) R + 2⁻¹ ^ k) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).expectedCharge (γ q.1) (Q q.1) q.2 := by
  obtain ⟨c, hc, hval⟩ := E.exists_computable_expectedChargeStage hγ hQ
  have hcode : Computable₂ fun (q : α × V) (k : ℕ) ↦ c (q.1, t q k) q.2 :=
    (hc.comp (Computable.fst.comp Computable.fst |>.pair ht) (Computable.snd.comp Computable.fst))
  refine ⟨⟨fun q k ↦ c (q.1, t q k) q.2, hcode, fun q ↦ ?_⟩,
    ⟨fun q k ↦ FracCode.add (c (q.1, t q k) q.2) (FracCode.pow (some (1, 1)) k),
      FracCode.primrec₂_add.to_comp.comp hcode
        (FracCode.primrec₂_pow.to_comp.comp (Computable.const _) Computable.snd), fun q ↦ ?_⟩⟩
  · simp only [hval]
    refine le_antisymm (ENNReal.le_of_forall_le_add_inv_two_pow fun k ↦ ?_)
      (iSup_le fun k ↦ E.expectedChargeStage_le γ Q _ _ _)
    refine (htail q.1 q.2 k).trans ?_
    gcongr
    exact le_iSup (fun k ↦ E.expectedChargeStage γ Q q.1 (t q k) q.2) k
  · simp only [ENNReal.ofFracCode_add, ENNReal.ofFracCode_pow_half, hval]
    refine le_antisymm (le_iInf fun k ↦ htail q.1 q.2 k) ?_
    refine ENNReal.le_of_forall_le_add_inv_two_pow fun k ↦ (iInf_le _ k).trans ?_
    gcongr
    exact E.expectedChargeStage_le γ Q _ _ _

/-- **The read-off is computable where the expected charge is**: with the charge and a law
computable rows, where the expected charge of the law is finite, nonzero and computable,
uniformly in the parameter and the rule, one computable family over the parameter, the rule and
a number agrees with the read-off `Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` at the number of every
production. -/
theorem isComputable_chartInv {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows)
    (hfin : ∀ a, (G a).HasFiniteExpectedCharge (γ a) (Q a).rows)
    (hy0 : ∀ a R, (G a).expectedCharge (γ a) (Q a).rows R ≠ 0)
    (hy : ENNReal.IsComputable fun q : α × V ↦ (G q.1).expectedCharge (γ q.1) (Q q.1).rows q.2) :
    ∃ r : α × (V × ℕ) → ℝ≥0∞, ENNReal.IsComputable r ∧
      ∀ a R p, (G a).chartInv (γ a) (Q a) R p = r (a, (R, E.prodEquiv a R p)) := by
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
  let L : α × (V × ℕ) → List (α × V) := fun i ↦ ((E.enum i.1 i.2).getD []).map (Prod.mk i.1)
  have hL : Computable L := Computable.list_map
    (Computable.option_getD (E.computable_enum.comp Computable.fst Computable.snd)
      (Computable.const _)) (Computable.pair (Computable.fst.comp Computable.fst)
        Computable.snd).to₂
  have hγc : Computable fun i : α × (V × ℕ) ↦ san (cγ i.1 i.2) :=
    hsan.comp (hcγ.comp Computable.fst Computable.snd)
  have hQc : Computable fun i : α × (V × ℕ) ↦ san (cQ i.1 i.2) :=
    hsan.comp (hcQ.comp Computable.fst Computable.snd)
  set u : α × (V × ℕ) → ℝ≥0∞ := fun i ↦ ENNReal.ofFracCode (san (cγ i.1 i.2)) +
    ((L i).map y).sum
  set w : α × (V × ℕ) → ℝ≥0∞ := fun i ↦ ENNReal.ofFracCode (san (cQ i.1 i.2)) * u i
  have hu : ENNReal.IsComputable u := (ENNReal.isComputable_ofFracCode hγc).add (hy.listSum hL)
  have hw : ENNReal.IsComputable w := hu.ofFracCode_mul hQc (fun _ ↦ Option.some_ne_none _)
  have hyR : ENNReal.IsComputable fun i : α × (V × ℕ) ↦ y (i.1, i.2.1) :=
    hy.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))
  refine ⟨fun i ↦ w i * (y (i.1, i.2.1))⁻¹, ⟨hw.1.mul hyR.2.inv, ?_⟩, fun a R p ↦ ?_⟩
  · have hup := (hw.2.inv.mul hyR.1).inv
    refine (show (fun i ↦ ((w i)⁻¹ * y (i.1, i.2.1))⁻¹) = fun i ↦ w i * (y (i.1, i.2.1))⁻¹ from
      funext fun i ↦ ?_) ▸ hup
    rw [ENNReal.mul_inv (Or.inr (hfin i.1 i.2.1)) (Or.inr (hy0 i.1 i.2.1)), inv_inv]
  · rw [chartInv_apply, prodChargeAtExpected_apply, E.prodCharge_eq γ, div_eq_mul_inv]
    change _ = w (a, (R, E.prodEquiv a R p)) * (y (a, R))⁻¹
    congr 2
    · rw [hsan_eq _ (by rw [← hvQ]; exact PMF.apply_ne_top _ _), ← hvQ]
      rfl
    · simp only [u, L, List.map_map]
      rw [hsan_eq _ (by rw [← hvγ]; exact ENNReal.coe_ne_top), ← hvγ]
      rfl

/-- **Under a computable tail bound the read-off is computable**: with the charge and a law
computable rows, where the expected charge of the law is finite and nonzero, if a computable
stage function `t` has `Γ̄^γ_Q(R) ≤ expectedChargeStage a (t (a, R) k) R + 2⁻¹ ^ k` at every
parameter, rule and `k`, one computable family over the parameter, the rule and a number agrees
with the read-off at the number of every production. -/
theorem isComputable_chartInv_of_tailBound {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows)
    (hfin : ∀ a, (G a).HasFiniteExpectedCharge (γ a) (Q a).rows)
    (hy0 : ∀ a R, (G a).expectedCharge (γ a) (Q a).rows R ≠ 0)
    {t : α × V → ℕ → ℕ} (ht : Computable₂ t)
    (htail : ∀ a R k, (G a).expectedCharge (γ a) (Q a).rows R ≤
      E.expectedChargeStage γ (fun a ↦ (Q a).rows) a (t (a, R) k) R + 2⁻¹ ^ k) :
    ∃ r : α × (V × ℕ) → ℝ≥0∞, ENNReal.IsComputable r ∧
      ∀ a R p, (G a).chartInv (γ a) (Q a) R p = r (a, (R, E.prodEquiv a R p)) :=
  E.isComputable_chartInv hγ hQ hfin hy0
    (E.isComputable_expectedCharge_of_tailBound hγ hQ ht htail)

end EnumeratedPresentation

end CountableSkeleton

end PricedGrammars
