/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Pricing.FinishingLawDecidable
public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.RationalRadiusCertificates
import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
import PricedGrammars.Pricing.CriticalClassDecidable
import PricedGrammars.Pricing.CriticalTiltWall
import PricedGrammars.Pricing.CyclicBlockRadiusClass
import PricedGrammars.Pricing.LocalReadOffLimits
import PricedGrammars.Pricing.PoleLimit
import PricedGrammars.Pricing.SizeBiasedSupport
import PricedGrammars.Pricing.WallDirectionLimits

/-!
# Where a law sits on the wall is decidable on codes, and its share vector there is rational

On a productive skeleton, a proper, strictly positive critical law sits on the wall at each of its
critical components: at a cyclic component `C` whose block of the mean matrix has radius one, the
share vector `m^sb_C(Q)` of the size-biased production law is a closed share vector whose support is
not productive, the size tilts of the law are safe, and both the read-off at share scale `𝔰 ↓ 1` and
the read-off share vectors of the size tilts as `x ↑ 1` tend to `m^sb_C(Q)` at the rules of `C`, at
every positive charge. This module names that conjunction (`Skeleton.SitsOnWallAt`), proves that, on
a productive skeleton, a proper strictly positive law of real spectral radius at most one sits on
the wall exactly at the classes of its mean matrix whose block has radius one, and reads both facts
on the codes of finite skeletons with rational laws (`LawCode`): where the law sits on the wall is
decidable, and the share vector there is rational, given by a rational right Perron vector of the
block.

## Main definitions

* `Skeleton.SitsOnWallAt` — the law sits on the wall at a set of rules `C`: `C` is a cyclic
  component with block radius one, and the facts above hold at `C`.
* `LawCode.SitsOnWall` — on a code and a list, the code's law is finishing and sits on the wall
  at the listed rules.
* `LawCode.IsOnWall` — the code's law is finishing and sits on the wall at some set of rules.

## Main results

* `Skeleton.sitsOnWallAt_of_mem_cycComponents` — on a productive finite skeleton, a
  proper strictly positive law of real spectral radius at most one sits on the wall at every
  cyclic component whose block has radius one.
* `Skeleton.sitsOnWallAt_iff` — under the same hypotheses, the law sits on the wall at `C`
  exactly when `C` is a class of the mean matrix (`Matrix.IsClass`) whose block has radius one.
* `Skeleton.exists_sitsOnWallAt_iff` — under the same hypotheses, the law sits on the wall at
  some set of rules exactly when its real spectral radius is one.
* `Skeleton.exists_ratCast_isRightPerronVectorOn` — at a strictly positive law with rational
  values, a cyclic component whose block has radius one carries a rational right Perron vector.
* `Skeleton.exists_rat_sizeBiasedShares_eq` — there, `m^sb_C(Q)_p` is
  `n_R·Q(p|R)·(Σ_{S∈C} c_p(S)·u(S))/u(R)` for a rational vector `u` positive on `C` and fixed by
  the block.
* `LawCode.sitsOnWall_iff` — a code's law sits on the wall at the listed rules exactly when it is
  finishing and the listed rules form a class whose block has radius one.
* `LawCode.computablePred_sitsOnWall` — **"the law sits on the wall at the listed rules" is
  decidable on codes.**
* `LawCode.isOnWall_iff_isCriticalLaw`, `LawCode.computablePred_isOnWall` — a code's law sits on
  the wall exactly when it is critical (`LawCode.IsCriticalLaw`), and this is decidable.
* `LawCode.exists_rat_sizeBiasedShares_eq` — where a code's law sits on the wall, the share
  vector of the size-biased production law is the rational
  `n_i·q_p·(Σ_{j∈L} c_p(j)·u(j))/u(i)` for a rational vector `u` positive on the listed rules
  `L` and fixed by the block.

## Modeling decisions

* "Sits on the wall at `C`" is the conjunction of the facts the library proves of a critical
  law at a critical component (`Skeleton.not_productive_maskSub_ite_supportMask_sizeBiasedShares`,
  `Skeleton.sizeTiltRows_safe_of_realRadius_le_one`,
  `Skeleton.tendsto_shareScaleReadOff_sizeBiasedShares`,
  `Skeleton.tendsto_chartInv_sizeBiasedShares_of_mem`), read on the skeleton itself (no cut) and
  with the critical-component condition as its first conjunct; the support is kept at the rules
  of `C` and every production elsewhere, as in
  `Skeleton.not_productive_maskSub_ite_supportMask_sizeBiasedShares`. Its unproductivity is read
  on the family itself, by the masked productivity test `Skeleton.MaskProductive` (a rule derives
  through productions of the family), so no masked skeleton is formed in the definition. At a
  strictly positive law the family is a kept set
  (`Skeleton.isKeptSet_ite_supportMask_sizeBiasedShares`), and on a kept set the test is
  productivity of the masked skeleton (`Skeleton.isProductive_maskSub_iff`).
* The facts are proved from productivity, a proper strictly positive law and real spectral
  radius at most one; no start rule and no reachability is read, and the charge is any positive
  charge.
* On codes, finishing is `LawCode.IsFinishingLaw` (the code passes the row check
  `LawCode.NoEmptyRow`, under which its skeleton is formed; the law is proper and
  strictly positive and every derivation finishes); it supplies productivity and radius at most
  one through `Skeleton.forall_extinctionVector_eq_one_iff_productive`. `LawCode.SitsOnWall` and
  `LawCode.IsOnWall` read the skeleton under the row check as `∃ h : LawCode.NoEmptyRow c, …`, so
  they stay predicates of every code; `LawCode.exists_rat_law_eq` and
  `LawCode.exists_rat_sizeBiasedShares_eq` take the row check as a hypothesis. A set of rules is
  given by a list (`RatMatrixCode.listedSet`), and the decisions are those of
  `LawCode.computablePred_isFinishingLaw_and_isClass_and_componentRadius_eq_one` and
  `LawCode.computablePred_isCriticalLaw`.

## Scope

* `Skeleton.sitsOnWallAt_iff` reads the first conjunct of `Skeleton.SitsOnWallAt`; whether the
  remaining facts alone single out the classes whose block has radius one is not proved here.
* `LawCode.exists_rat_sizeBiasedShares_eq` states that the rational vector `u` exists; a
  computable function from codes to `u` is not given here.
* The dial limit at a rule, `CountableSkeleton.IsDialLimitAt`, is not related here to
  `Skeleton.SitsOnWallAt`.
-/

@[expose] public section

open Filter Topology

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

variable (G) in
/-- **A law sits on the wall at a critical component**: `C` is a cyclic component whose block of
the mean matrix has radius one; the share vector `m^sb_C(Q)` of the size-biased production law
is a closed share vector at the rules of `C` whose support, kept at the rules of `C` with every
production elsewhere, fails the masked productivity test (`Skeleton.MaskProductive`: some rule
does not derive through productions of that family); the size tilts `Q^{(x)}`, `0 < x < 1`,
are safe; and at every positive charge and every rule of `C` both the read-off at share scale
`𝔰 ↓ 1` and the read-off share vectors of the size tilts as `x ↑ 1` tend to `m^sb_C(Q)`. -/
def SitsOnWallAt (Q : G.ProdFun) (C : Finset V) : Prop :=
  (C ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C = 1) ∧
    (∀ R ∈ C, ∀ p : G.Production R, 0 ≤ G.sizeBiasedShares Q C R p) ∧
    (∀ R ∈ C, ∑ p : G.Production R, G.sizeBiasedShares Q C R p = G.n R) ∧
    ¬ G.MaskProductive (fun R ↦ if R ∈ C then G.supportMask (G.sizeBiasedShares Q C) R
        else Finset.univ) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, G.IsProperLaw (G.sizeTiltRows Q x) ∧
      G.IsPositiveLaw (G.sizeTiltRows Q x) ∧ G.IsSubcriticalLaw (G.sizeTiltRows Q x)) ∧
    ∀ γ : G.ProdFun, G.IsPositiveCharge γ → ∀ R ∈ C, ∀ p : G.Production R,
      Tendsto (fun σ ↦ G.shareScaleReadOff γ σ Q R p) (𝓝[>] 1)
          (𝓝 (G.sizeBiasedShares Q C R p)) ∧
        Tendsto (fun x ↦ G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
          (𝓝 (G.sizeBiasedShares Q C R p))

/-- **A law of radius at most one sits on the wall at each of its critical components.** On a
finite productive skeleton, at a proper strictly positive law whose mean
matrix has real spectral radius at most one, the law sits on the wall at every cyclic component
whose block has radius one. -/
theorem sitsOnWallAt_of_mem_cycComponents (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hrad : (G.meanMatrix Q).componentRadius C = 1) : G.SitsOnWallAt Q C := by
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p ↦ (hQ R p).le
  have hρ1 : (G.meanMatrix Q).realRadius = 1 :=
    le_antisymm hρ (hrad ▸ Matrix.componentRadius_le_realRadius hM C)
  have hsafe : ∀ x ∈ Set.Ioo (0 : ℝ) 1, G.IsProperLaw (G.sizeTiltRows Q x) ∧
      G.IsPositiveLaw (G.sizeTiltRows Q x) ∧ G.IsSubcriticalLaw (G.sizeTiltRows Q x) :=
    fun x hx ↦ sizeTiltRows_safe_of_realRadius_le_one hG hQp hQ hρ hx.1 hx.2
  refine ⟨⟨hC, hrad⟩, fun R hR p ↦ sizeBiasedShares_nonneg hQ hC hR p,
    fun R hR ↦ sum_sizeBiasedShares hQ hC hR,
    fun hK ↦ not_productive_maskSub_ite_supportMask_sizeBiasedShares hQ hC
      fun R ↦ G.isProductive_maskSub_of_isMaskProductive _ (hK R), hsafe,
    fun γ hγ R hR p ↦ ⟨?_, ?_⟩⟩
  · have h := tendsto_shareScaleReadOff_sizeBiasedShares G γ hγ Q hQp hQ C hC
      (hrad.trans hρ1.symm) R hR p
    rwa [hρ1] at h
  · have hlim := tendsto_sizeTiltRows_nhdsLT_one hG hQp hQ hρ
    have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), G.IsProperLaw (G.sizeTiltRows Q x) ∧
        G.IsSubcriticalLaw (G.sizeTiltRows Q x) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦
        ⟨(hsafe x hx).1, (hsafe x hx).2.2⟩
    exact tendsto_chartInv_sizeBiasedShares_of_mem hγ hC (fun T _ q ↦ hQ T q) hrad
      (fun T _ q ↦ tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim T) q) hev hR p

/-- **Where a law of radius at most one sits on the wall: exactly at its critical classes.** On
a finite productive skeleton, at a proper strictly positive law whose mean
matrix has real spectral radius at most one, the law sits on the wall at `C` exactly when `C` is
a class of the mean matrix whose block has radius one. -/
theorem sitsOnWallAt_iff (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1)
    (C : Finset V) :
    G.SitsOnWallAt Q C ↔
      (G.meanMatrix Q).IsClass (C : Set V) ∧ (G.meanMatrix Q).componentRadius C = 1 := by
  rw [← mem_cycComponents_iff_isClass_meanMatrix hQ]
  exact ⟨fun h ↦ h.1, fun h ↦ sitsOnWallAt_of_mem_cycComponents hG hQp hQ hρ h.1 h.2⟩

/-- **A law of radius at most one sits on the wall somewhere exactly when it is critical.** On a
finite productive skeleton, at a proper strictly positive law whose mean
matrix has real spectral radius at most one, some set of rules carries the law on the wall
exactly when the real spectral radius is one. -/
theorem exists_sitsOnWallAt_iff (hG : G.Productive) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1) :
    (∃ C, G.SitsOnWallAt Q C) ↔ (G.meanMatrix Q).realRadius = 1 := by
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p ↦ (hQ R p).le
  constructor
  · rintro ⟨C, h⟩
    exact le_antisymm hρ (h.1.2 ▸ Matrix.componentRadius_le_realRadius hM C)
  · intro h1
    obtain ⟨C, hC, hCr⟩ :=
      Matrix.exists_isClass_componentRadius_eq_realRadius hM (by rw [h1]; norm_num)
    exact ⟨C, (sitsOnWallAt_iff hG hQp hQ hρ C).2 ⟨hC, hCr.trans h1⟩⟩

/-- **A critical component of a rational law carries a rational right Perron vector.** At a
strictly positive law with rational values, on a cyclic component whose block of the mean matrix
has radius one, some rational vector is a right Perron vector of the block. -/
theorem exists_ratCast_isRightPerronVectorOn {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hQrat : ∀ R p, ∃ q : ℚ, Q R p = q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hrad : (G.meanMatrix Q).componentRadius C = 1) :
    ∃ u : V → ℚ, G.IsRightPerronVectorOn Q C fun R ↦ (u R : ℝ) := by
  classical
  choose q hq using hQrat
  obtain ⟨v, hv⟩ := exists_isRightPerronVectorOn hQ hC
  have hcl := isClass_meanMatrix hQ hC
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p ↦ (hQ R p).le
  obtain ⟨c₀, hc₀⟩ := hcl.nonempty
  have : Nonempty ↥(C : Set V) := ⟨⟨c₀, hc₀⟩⟩
  set A := (G.meanMatrix Q).submatrix (fun x : ↥(C : Set V) ↦ (x : V))
    (fun x : ↥(C : Set V) ↦ (x : V)) with hA
  have hirr : ∀ a b : ↥(C : Set V), ∃ k, 0 < (A ^ k) a b := fun a b ↦ by
    obtain ⟨k, -, hk⟩ := hcl.connected a a.2 b b.2
    exact ⟨k, Matrix.IsClass.pow_pos_submatrix hM hcl k a b hk⟩
  have hsum : ∀ (x : V → ℝ) (a : ↥(C : Set V)),
      (A *ᵥ fun b ↦ x b) a = ∑ S ∈ C, G.meanMatrix Q a S * x S := fun x a ↦ by
    rw [Matrix.mulVec, dotProduct]
    exact (Finset.sum_subtype C (fun _ ↦ Iff.rfl) (fun S ↦ G.meanMatrix Q a S * x S)).symm
  let N : Matrix ↥(C : Set V) ↥(C : Set V) ℚ :=
    fun a b ↦ ∑ p : G.Production a, q a p * (G.mult a p b : ℚ)
  have hAN : A = N.map ((↑) : ℚ → ℝ) := by
    ext a b
    rw [Matrix.map_apply]
    simp only [hA, N, Matrix.submatrix_apply, Skeleton.meanMatrix_apply, hq]
    push_cast
    rfl
  have hvA : (A *ᵥ fun b : ↥(C : Set V) ↦ v b) = fun b : ↥(C : Set V) ↦ v b := by
    funext a
    rw [hsum, hv.2 a a.2, hrad, one_mul]
  have hdet : (1 - A).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun b : ↥(C : Set V) ↦ v b, fun h0 ↦ (hv.1 c₀ hc₀).ne' (congrFun h0 ⟨c₀, hc₀⟩), ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hvA, sub_self]
  have h1 : (1 - A) = (Rat.castHom ℝ).mapMatrix (1 - N) := by
    ext a b
    simp [hAN, Matrix.one_apply]
    split_ifs <;> simp
  rw [h1, ← RingHom.map_det, map_eq_zero_iff _ (Rat.castHom ℝ).injective] at hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hNw : N *ᵥ w = w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
    exact hw.symm
  have hAw : ∀ a, (A *ᵥ fun b ↦ (w b : ℝ)) a =
      (G.meanMatrix Q).componentRadius C * (w a : ℝ) := by
    intro a
    rw [hAN, Matrix.map_ratCast_mulVec, hNw, hrad, one_mul]
  obtain ⟨t, ht⟩ := Matrix.eq_smul_of_mulVec_eq (A := A) (fun a b ↦ hM a b) hirr
    (z := fun b ↦ v b) (w := fun b ↦ (w b : ℝ)) (r := (G.meanMatrix Q).componentRadius C)
    (fun a ↦ hv.1 a a.2) (fun a ↦ by rw [hsum]; exact hv.2 a a.2) hAw
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hw0 (funext fun a ↦ by exact_mod_cast (ht a).trans (zero_mul _))
  set s : ℚ := if (0 : ℝ) < t then 1 else -1 with hs
  have hst : 0 < (s : ℝ) * t := by
    rcases ht0.lt_or_gt with htn | htp
    · rw [hs, if_neg (not_lt.2 htn.le)]; push_cast; linarith
    · rw [hs, if_pos htp]; push_cast; linarith
  refine ⟨fun R ↦ if h : R ∈ C then s * w ⟨R, h⟩ else 0, fun R hR ↦ ?_, fun R hR ↦ ?_⟩
  · simp only [dif_pos hR]
    push_cast
    rw [ht ⟨R, hR⟩, ← mul_assoc]
    exact mul_pos hst (hv.1 R hR)
  · set we : V → ℝ := fun S ↦ if h : S ∈ C then (w ⟨S, h⟩ : ℝ) else 0 with hwe_def
    have hwe : (fun b : ↥(C : Set V) ↦ we b) = fun b ↦ (w b : ℝ) := by
      funext b
      simp [we]
    have h2 := hsum we ⟨R, hR⟩
    rw [hwe, hAw] at h2
    calc ∑ S ∈ C, G.meanMatrix Q R S * ((if h : S ∈ C then s * w ⟨S, h⟩ else 0 : ℚ) : ℝ)
        = s * ∑ S ∈ C, G.meanMatrix Q R S * we S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          simp [we, hS]
          ring
      _ = _ := by
          rw [← h2]
          simp [hR]
          ring

/-- **At a critical component of a rational law the share vector of the size-biased production
law is given by a rational right Perron vector.** At a strictly positive law with rational values,
on a cyclic component `C` whose block of the mean matrix has radius one, some rational vector `u`,
positive on `C` and fixed by the block, gives `m^sb_C(Q)_p = n_R·Q(p|R)·(Σ_{S∈C} c_p(S)·u(S))/u(R)`
at every rule `R ∈ C`. -/
theorem exists_rat_sizeBiasedShares_eq {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hQrat : ∀ R p, ∃ q : ℚ, Q R p = q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hrad : (G.meanMatrix Q).componentRadius C = 1) :
    ∃ u : V → ℚ, (∀ R ∈ C, 0 < u R) ∧
      (∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * (u S : ℝ) = u R) ∧
      ∀ R ∈ C, ∀ p : G.Production R, G.sizeBiasedShares Q C R p =
        G.n R * Q R p * (∑ S ∈ C, (G.mult R p S : ℝ) * u S) / u R := by
  obtain ⟨u, hu⟩ := exists_ratCast_isRightPerronVectorOn hQ hQrat hC hrad
  refine ⟨u, fun R hR ↦ Rat.cast_pos.1 (hu.1 R hR), fun R hR ↦ by rw [hu.2 R hR, hrad, one_mul],
    fun R hR p ↦ ?_⟩
  change (G.n R : ℝ) * G.sizeBiasedLaw Q C R p = _
  rw [sizeBiasedLaw_eq hQ hC hu hR p, hrad, one_mul, mul_div_assoc, mul_div_assoc, mul_assoc]

end Skeleton

namespace LawCode

open RatMatrixCode

/-- The law of a code takes rational values. Here the code passes the row check. -/
theorem exists_rat_law_eq (c : LawCode) (h : NoEmptyRow c) (i : Fin c.length)
    (p : (skeleton c h).Production i) : ∃ q : ℚ, law c h i p = q :=
  ⟨_, rfl⟩

/-- **The law of a code sits on the wall at the listed rules**: the law is finishing
(`IsFinishingLaw`) and, on the skeleton the code forms under the row check (`NoEmptyRow`), sits
on the wall (`Skeleton.SitsOnWallAt`) at the set of rules the list names. -/
def SitsOnWall (x : LawCode × List ℕ) : Prop :=
  IsFinishingLaw x.1 ∧ ∃ h : NoEmptyRow x.1,
    (skeleton x.1 h).SitsOnWallAt (law x.1 h) (listedSet x.2 x.1.length)

/-- **A finishing law sits on the wall exactly at its critical classes**: on a code and a list,
the law sits on the wall at the listed rules exactly when the law is finishing and, on the
code's skeleton, the listed rules form a class of the mean matrix whose block has radius one. -/
theorem sitsOnWall_iff (x : LawCode × List ℕ) :
    SitsOnWall x ↔ IsFinishingLaw x.1 ∧ ∃ h : NoEmptyRow x.1,
      ((skeleton x.1 h).meanMatrix (law x.1 h)).IsClass
          (listedSet x.2 x.1.length : Set (Fin x.1.length)) ∧
        ((skeleton x.1 h).meanMatrix (law x.1 h)).componentRadius
          (listedSet x.2 x.1.length) = 1 := by
  refine and_congr_right fun hf ↦ exists_congr fun h ↦ ?_
  obtain ⟨_, hQ, hQpos, he⟩ := hf
  obtain ⟨hG, hρ⟩ :=
    (Skeleton.forall_extinctionVector_eq_one_iff_productive hQ hQpos).1 he
  exact Skeleton.sitsOnWallAt_iff hG hQ hQpos hρ _

/-- **"The law sits on the wall at the listed rules" is decidable on codes**: the pairs of a code
and a list whose law is finishing and sits on the wall at the listed rules form a computable
predicate. -/
theorem computablePred_sitsOnWall : ComputablePred SitsOnWall := by
  have h : SitsOnWall = fun x : LawCode × List ℕ ↦ IsFinishingLaw x.1 ∧ ∃ h : NoEmptyRow x.1,
      ((skeleton x.1 h).meanMatrix (law x.1 h)).IsClass
          (listedSet x.2 x.1.length : Set (Fin x.1.length)) ∧
        ((skeleton x.1 h).meanMatrix (law x.1 h)).componentRadius
          (listedSet x.2 x.1.length) = 1 :=
    funext fun x ↦ propext (sitsOnWall_iff x)
  rw [h]
  exact computablePred_isFinishingLaw_and_isClass_and_componentRadius_eq_one

/-- **The law of a code sits on the wall**: the law is finishing and, on the skeleton the code
forms under the row check (`NoEmptyRow`), sits on the wall (`Skeleton.SitsOnWallAt`) at some set
of rules. -/
def IsOnWall (c : LawCode) : Prop :=
  IsFinishingLaw c ∧ ∃ h : NoEmptyRow c, ∃ C, (skeleton c h).SitsOnWallAt (law c h) C

/-- **A code's law sits on the wall exactly when it is critical.** -/
theorem isOnWall_iff_isCriticalLaw (c : LawCode) : IsOnWall c ↔ IsCriticalLaw c := by
  by_cases h : NoEmptyRow c
  · rw [isCriticalLaw_iff c h]
    refine and_congr_right fun hf ↦ ?_
    obtain ⟨_, hQ, hQpos, he⟩ := hf
    obtain ⟨hG, hρ⟩ :=
      (Skeleton.forall_extinctionVector_eq_one_iff_productive hQ hQpos).1 he
    exact ⟨fun ⟨_, hC⟩ ↦ (Skeleton.exists_sitsOnWallAt_iff hG hQ hQpos hρ).1 hC,
      fun h1 ↦ ⟨h, (Skeleton.exists_sitsOnWallAt_iff hG hQ hQpos hρ).2 h1⟩⟩
  · exact ⟨fun hw ↦ absurd hw.1.1 h, fun hc ↦ absurd hc.1.1 h⟩

/-- **"The law sits on the wall" is decidable on codes.** -/
theorem computablePred_isOnWall : ComputablePred IsOnWall := by
  have h : IsOnWall = IsCriticalLaw := funext fun c ↦ propext (isOnWall_iff_isCriticalLaw c)
  rw [h]
  exact computablePred_isCriticalLaw

/-- **Where a code's law sits on the wall, the share vector there is rational.** On a code
passing the row check, if the law sits on the wall at the listed rules `L`, some rational vector
`u`, positive on `L` and fixed by the block of the mean matrix on `L`, gives at every rule
`i ∈ L` and production `p` the share vector of the size-biased production law as the rational
`n_i·q_p·(Σ_{j∈L} c_p(j)·u(j))/u(i)`, where `q_p` is the rational the code names at `p` and
`c_p(j)` the number of references of `p` to `j`. -/
theorem exists_rat_sizeBiasedShares_eq {x : LawCode × List ℕ} (hr : NoEmptyRow x.1)
    (h : SitsOnWall x) :
    ∃ u : Fin x.1.length → ℚ, (∀ i ∈ listedSet x.2 x.1.length, 0 < u i) ∧
      (∀ i ∈ listedSet x.2 x.1.length, ∑ j ∈ listedSet x.2 x.1.length,
        (skeleton x.1 hr).meanMatrix (law x.1 hr) i j * (u j : ℝ) = u i) ∧
      ∀ i ∈ listedSet x.2 x.1.length, ∀ p : (skeleton x.1 hr).Production i,
        (skeleton x.1 hr).sizeBiasedShares (law x.1 hr) (listedSet x.2 x.1.length) i p =
          (((skeleton x.1 hr).n i * prob ((x.1.row i).get p).2 *
            (∑ j ∈ listedSet x.2 x.1.length, ((skeleton x.1 hr).mult i p j : ℚ) * u j) /
              u i : ℚ) : ℝ) := by
  obtain ⟨_, hW⟩ := h.2
  obtain ⟨u, hu0, hufix, hu⟩ := Skeleton.exists_rat_sizeBiasedShares_eq h.1.2.2.1
    (exists_rat_law_eq x.1 hr) hW.1.1 hW.1.2
  refine ⟨u, hu0, hufix, fun i hi p ↦ ?_⟩
  rw [hu i hi p]
  push_cast
  rfl

end LawCode

end PricedGrammars
