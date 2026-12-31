/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.TreeSystemDeadFamilies
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.SizeBiasedShares

/-!
# The fixed points of the tree system at a proper law with zero entries

On a finite skeleton `G`, not assumed productive, let `Q` be a proper law whose entries may be
zero. References, reach and components are read through the productions of positive probability,
that is on the support skeleton of `Q`. A component is *single-reference* when every such
production at a rule of the component makes exactly one reference into the component, counted with
multiplicity; references to rules outside the component are allowed. The tree system of `Q` has
finitely many fixed points in `[0,1]^V` exactly when no component is single-reference, and then
the fixed points are in bijection with the *dead families*: the sets of supercritical components
(block radius above one) that hold, with each component, every supercritical component that reaches
it. A fixed point `q` is sent to the supercritical components on which `q < 1`.

## Main definitions

* `Skeleton.IsProperLaw.supportSkeleton`, `Skeleton.IsProperLaw.supportLaw` — the skeleton of the
  productions of positive probability of a proper law, and the law on it.
* `Skeleton.IsSingleReference` — every production at a rule of a set `C` makes exactly one
  reference into `C`, counted with multiplicity.

## Main results

* `Skeleton.finite_treeFixedPoints_iff` — at a proper law, the fixed points in `[0,1]^V` are
  finitely many iff no component of the support skeleton is single-reference.
* `Skeleton.exists_treeFixedPoint_eq_on_singleReference` — on a single-reference component of the
  support skeleton of a proper law, every value `t ∈ [0,1]` is taken by a fixed point.
* `Skeleton.treeFamily_bijOn_of_isProperLaw` — at a proper law without single-reference
  components, `q ↦ {supercritical components on which q < 1}` is a bijection from the fixed
  points onto the dead families, and `q_R < 1` iff `R` lies in or reaches a member.
* `Skeleton.NoSingleReference.treeSystem_family` — the same at a proper strictly positive law on a
  skeleton without single-reference components, with the antichain of a fixed point.
* `Skeleton.not_isSingleReference_of_productive` — a productive skeleton has no single-reference
  component.
* `Skeleton.refs_supportSkeleton_iff`, `Skeleton.isSingleReference_supportSkeleton_iff`,
  `Skeleton.componentRadius_supportLaw` — the reading of the support skeleton on `G` and `Q`.

## Modeling decisions

* The support skeleton keeps at every rule the productions of positive probability, with their
  references; a proper law keeps at least one at every rule. The tree system and the mean matrix
  of the law on it are those of `Q` (`Skeleton.generatingMap_supportLaw`,
  `ImportedLaw.meanMatrix_supportRestrict`), and the law on it is strictly positive.
* A component is `Condensation.component` of the support skeleton, so a rule on no cycle is a
  component by itself; it is not single-reference, since it makes no reference to itself.
* Dead families, `Skeleton.treeFamily` and `Skeleton.InOrReaches` are those of
  `TreeSystemDeadFamilies` and `TreeSystemFixedPoints`, read on the support skeleton.
* The namespace `PricedGrammars.Skeleton.NoSingleReference` holds the statements at a
  strictly positive law with the absence of single-reference components in place of productivity; a
  declaration there that has a counterpart on productive skeletons carries its name.

## Scope

Finite skeletons and proper laws. With a single-reference component the fixed points are not
classified here; only that they are infinitely many (`Skeleton.finite_treeFixedPoints_iff`). The
conditioned law of a fixed point is not treated in this module.

## Tags

tree system, fixed point, dead family, support of a law, single-reference component
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section Support

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The support skeleton of a proper law**: the same rules, and at every rule the productions of
positive probability with their references and surcharges. -/
noncomputable abbrev IsProperLaw.supportSkeleton {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    Skeleton V :=
  G.maskSub hQ.support

/-- **The law on its support skeleton**: the probabilities of `Q` at the productions where they are
positive. -/
noncomputable abbrev IsProperLaw.supportLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    hQ.supportSkeleton.ProdFun :=
  G.supportRestrict Q Q hQ.isKeptSet_supportMask

/-- **A single-reference set of rules**: every production at a rule of `C` makes exactly one
reference into `C`, counted with multiplicity. References to rules outside `C` are allowed. -/
def IsSingleReference (G : Skeleton V) (C : Finset V) : Prop :=
  ∀ R ∈ C, ∀ p : G.Production R, ∑ S ∈ C, G.mult R p S = 1

/-- `R` references `S` in the support skeleton of a proper law iff a production of positive
probability does. -/
theorem refs_supportSkeleton_iff {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R S : V} :
    Condensation.Refs hQ.supportSkeleton R S ↔
      ∃ p : G.Production R, 0 < Q R p ∧ G.mult R p S ≠ 0 :=
  ⟨fun ⟨p, hp⟩ => ⟨p.1, (G.mem_supportMask Q p.1).1 p.2, hp⟩,
    fun ⟨p, h0, hp⟩ => ⟨⟨p, (G.mem_supportMask Q p).2 h0⟩, hp⟩⟩

/-- A set of rules is single-reference in the support skeleton of a proper law iff every production
of positive probability at its rules makes exactly one reference into it. -/
theorem isSingleReference_supportSkeleton_iff {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {C : Finset V} :
    hQ.supportSkeleton.IsSingleReference C ↔
      ∀ R ∈ C, ∀ p : G.Production R, 0 < Q R p → ∑ S ∈ C, G.mult R p S = 1 :=
  ⟨fun h R hR p hp => h R hR ⟨p, (G.mem_supportMask Q p).2 hp⟩,
    fun h R hR p => h R hR p.1 ((G.mem_supportMask Q p.1).1 p.2)⟩

/-- A sum over the productions of the support skeleton of a proper law is the sum over all
productions, for a summand that vanishes where the law does. -/
theorem sum_supportSkeleton {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (f : G.Production R → ℝ) (hf : ∀ p, Q R p = 0 → f p = 0) :
    ∑ p : hQ.supportSkeleton.Production R, f p.1 = ∑ p, f p := by
  refine (Finset.sum_coe_sort (hQ.support R) f).trans
    (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hf p ?_)
  exact le_antisymm (not_lt.1 fun h => hp ((G.mem_supportMask Q p).2 h)) (hQ.1 R p)

theorem isPositiveLaw_supportLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    hQ.supportSkeleton.IsPositiveLaw hQ.supportLaw :=
  fun _ p => (G.mem_supportMask Q p.1).1 p.2

theorem isProperLaw_supportLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    hQ.supportSkeleton.IsProperLaw hQ.supportLaw :=
  ⟨fun R p => hQ.1 R p.1, fun _ =>
    ImportedLaw.sum_supportRestrict hQ⟩

/-- **The same tree system**: the generating map of a proper law on its support skeleton is that of
the law. -/
theorem generatingMap_supportLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    hQ.supportSkeleton.generatingMap hQ.supportLaw = G.generatingMap Q := by
  funext x R
  exact sum_supportSkeleton hQ (fun p => Q R p * ∏ S, x S ^ G.mult R p S)
    fun p hp => by simp only [hp, zero_mul]

/-- **The same fixed points** of the tree system of a proper law, on the skeleton and on the support
skeleton. -/
theorem isTreeFixedPoint_supportLaw_iff {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {q : V → ℝ} :
    IsTreeFixedPoint hQ.supportSkeleton hQ.supportLaw q ↔ IsTreeFixedPoint G Q q := by
  unfold IsTreeFixedPoint
  rw [generatingMap_supportLaw]

end Support

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The same block radii**: the radius of a block of a proper law on its support skeleton is that
of the law. -/
theorem componentRadius_supportLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (C : Finset V) :
    hQ.supportSkeleton.componentRadius hQ.supportLaw C = G.componentRadius Q C := by
  unfold componentRadius
  rw [ImportedLaw.meanMatrix_supportRestrict hQ.isKeptSet_supportMask hQ.1]

omit [DecidableEq V] in
/-- **No nonempty single-reference set on a productive skeleton**: a derivation from a rule of the
set could not leave it. -/
theorem not_isSingleReference_of_productive (hG : G.Productive) {C : Finset V}
    (hne : C.Nonempty) : ¬ G.IsSingleReference C := by
  intro h1
  have hnp : ∀ R, G.IsProductive R → R ∉ C := by
    intro R h
    induction h with
    | step p hp ih =>
        intro hRC
        obtain ⟨S, hSC, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (by rw [h1 _ hRC p]; exact one_ne_zero)
        exact ih S hS hSC
  obtain ⟨R, hR⟩ := hne
  exact hnp R (hG R) hR

/-! ### Without single-reference components, at a strictly positive law -/

namespace NoSingleReference

/-- **A component whose defect equation is affine is single-reference.** If a frame fixed point is
`< 1` on the component `C`, every rule outside `C` referenced from `C` is frozen at one and every
production at a rule of `C` keeps at most one reference in `C`, then every such production keeps
exactly one. Here `Q` is proper and strictly positive. -/
theorem isSingleReference_of_affine {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b e : V → ℝ} (hd : NoDefect G C b) (he : IsFrameFixed G Q C b e)
    (hel : ∀ R ∈ C, e R < 1)
    (haff : ∀ i ∈ C, ∀ p : G.Production i, ∑ S ∈ C, G.mult i p S ≤ 1) : G.IsSingleReference C := by
  obtain ⟨R₀, hR₀⟩ := id hC
  have hne : C.Nonempty := ⟨R₀, hR₀ ▸ Condensation.mem_component_self G R₀⟩
  obtain ⟨T0, hT0, hmax⟩ := Finset.exists_max_image C (fun R => 1 - e R) hne
  set m := 1 - e T0 with hmdef
  have hm : 0 < m := by have := hel T0 hT0; linarith
  have hoff : ∀ T ∈ C, ∀ p : G.Production T, ∀ S, S ∉ C → G.mult T p S ≠ 0 → e S = 1 := by
    intro T hT p S hS hc
    rw [he.2.1 S hS]; exact hd T hT p S hc hS
  have hmono : ∀ T ∈ C, ∀ p : G.Production T,
      ∏ S, e S ^ G.mult T p S = ∏ S ∈ C, e S ^ G.mult T p S := by
    intro T hT p
    symm
    refine Finset.prod_subset (Finset.subset_univ C) fun S _ hS => ?_
    by_cases hc : G.mult T p S = 0
    · simp [hc]
    · rw [hoff T hT p S hS hc, one_pow]
  have key : ∀ T ∈ C, e T = 1 - m → ∀ p : G.Production T,
      (∃ S ∈ C, G.mult T p S ≠ 0) ∧ ∀ S ∈ C, G.mult T p S ≠ 0 → e S = 1 - m := by
    intro T hT hTm
    have hbound : ∀ p : G.Production T, 1 - ∏ S, e S ^ G.mult T p S ≤ m ∧
        (1 - ∏ S, e S ^ G.mult T p S = m →
          (∃ S ∈ C, G.mult T p S ≠ 0) ∧ ∀ S ∈ C, G.mult T p S ≠ 0 → e S = 1 - m) := by
      intro p
      rw [hmono T hT p]
      have hle := haff T hT p
      by_cases h0 : ∀ S ∈ C, G.mult T p S = 0
      · have : ∏ S ∈ C, e S ^ G.mult T p S = 1 :=
          Finset.prod_eq_one fun S hS => by rw [h0 S hS, pow_zero]
        rw [this]
        exact ⟨by linarith, fun h => by linarith⟩
      · push Not at h0
        obtain ⟨σ, hσC, hσ⟩ := h0
        have h1 : G.mult T p σ = 1 := by
          have : G.mult T p σ ≤ ∑ S ∈ C, G.mult T p S :=
            Finset.single_le_sum (f := fun S => G.mult T p S) (fun _ _ => Nat.zero_le _) hσC
          omega
        have hrest : ∀ S ∈ C, S ≠ σ → G.mult T p S = 0 := by
          intro S hS hSσ
          have h2 : ∑ S ∈ C, G.mult T p S = G.mult T p σ +
              ∑ S ∈ C.erase σ, G.mult T p S := (Finset.add_sum_erase C _ hσC).symm
          have : ∑ S ∈ C.erase σ, G.mult T p S = 0 := by omega
          exact (Finset.sum_eq_zero_iff.1 this) S (Finset.mem_erase.2 ⟨hSσ, hS⟩)
        have hprod : ∏ S ∈ C, e S ^ G.mult T p S = e σ := by
          rw [Finset.prod_eq_single σ (fun S hS hSσ => by rw [hrest S hS hSσ, pow_zero])
            (fun h => absurd hσC h), h1, pow_one]
        rw [hprod]
        refine ⟨by linarith [hmax σ hσC], fun h => ⟨⟨σ, hσC, hσ⟩, fun S hS hSc => ?_⟩⟩
        have : S = σ := by_contra fun hne => hSc (hrest S hS hne)
        subst this; linarith
    have hrow : m = ∑ p : G.Production T, Q T p * (1 - ∏ S, e S ^ G.mult T p S) := by
      have h1 := he.2.2 T hT
      rw [generatingMap_apply] at h1
      have : ∑ p : G.Production T, Q T p * (1 - ∏ S, e S ^ G.mult T p S) =
          1 - e T := by
        rw [← h1]
        simp_rw [mul_sub, mul_one]
        rw [Finset.sum_sub_distrib, hQ.2 T]
      rw [this, hTm]; ring
    have hmsum : m = ∑ p : G.Production T, Q T p * m := by rw [← Finset.sum_mul, hQ.2 T, one_mul]
    have hall := (Finset.sum_eq_sum_iff_of_le (fun p _ =>
      mul_le_mul_of_nonneg_left (hbound p).1 (hQ.1 T p))).1 (hrow.symm.trans hmsum)
    intro p
    exact (hbound p).2 (mul_left_cancel₀ (hpos T p).ne' (hall p (Finset.mem_univ p)))
  have hZ : ∀ T ∈ C, e T = 1 - m := fun T hT =>
    spread_comp hC (fun T => e T = 1 - m)
      (fun T hT hTm p S hS hSC => (key T hT hTm p).2 S hSC hS) hT0 hT (by rw [hmdef]; ring)
  intro R hR p
  obtain ⟨S, hSC, hS⟩ := (key R hR (hZ R hR) p).1
  have h1 : G.mult R p S ≤ ∑ S ∈ C, G.mult R p S :=
    Finset.single_le_sum (f := fun S => G.mult R p S) (fun _ _ => Nat.zero_le _) hSC
  have h2 := haff R hR p
  omega

/-- **Uniqueness, against a lower frame fixed point**, on a component `C` that is not
single-reference: a frame fixed point `z < 1` on `C` above another one, `e`, with the same values
off `C`, equals it, when every rule outside `C` referenced from `C` is frozen at one. Here `Q` is
proper and strictly positive. -/
theorem eq_of_le_of_lt_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b e z : V → ℝ} (hns : ¬ G.IsSingleReference C) (hd : NoDefect G C b)
    (he : IsFrameFixed G Q C b e)
    (hez : ∀ R, e R ≤ z R) (hz : IsFrameFixed G Q C b z) (hzl : ∀ R ∈ C, z R < 1) : z = e := by
  have hel : ∀ R ∈ C, e R < 1 := fun R hR => (hez R).trans_lt (hzl R hR)
  by_contra hne
  have hne' : ∃ R ∈ C, e R < z R := by
    by_contra h
    push Not at h
    apply hne; funext R
    by_cases hRC : R ∈ C
    · exact le_antisymm (h R hRC) (hez R)
    · rw [hz.2.1 R hRC, he.2.1 R hRC]
  obtain ⟨t, w, ht, hwf, hw, ⟨i0, hi0C, hi0⟩, hws⟩ := exists_hitting hQ he hz hez hzl hne'
  have hwall : ∀ T ∈ C, w T = 1 := fun T hT =>
    spread_comp hC (fun T => w T = 1) (fun T hT hzT p S hS _ => eq_one_of_gen_eq_one hQ hpos hw
      (le_antisymm (gen_le_one hQ hw T) (hzT ▸ hws T hT)) p hS) hi0C hT hi0
  set τ := 1 - 1 / t with hτ
  have hτ0 : 0 < τ := by
    have : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht
    linarith
  have hτ1 : τ < 1 := by
    have : 0 < 1 / t := by positivity
    linarith
  have hzC : ∀ R ∈ C, z R = (1 - τ) + τ * e R := by
    intro R hR
    have h1 := hwf R
    rw [hwall R hR] at h1
    simp only [hτ]
    field_simp
    nlinarith [h1]
  have hzS : ∀ T ∈ C, ∀ p : G.Production T, ∀ S, G.mult T p S ≠ 0 →
      z S = (1 - τ) + τ * e S := by
    intro T hT p S hS
    by_cases hSC : S ∈ C
    · exact hzC S hSC
    · have h1 := hd T hT p S hS hSC
      rw [hz.2.1 S hSC, he.2.1 S hSC, h1]; ring
  have hprodz : ∀ T ∈ C, ∀ p : G.Production T, ∏ S, z S ^ G.mult T p S =
      ∏ S, ((1 - τ) + τ * e S) ^ G.mult T p S := by
    intro T hT p
    refine Finset.prod_congr rfl fun S _ => ?_
    by_cases hc : G.mult T p S = 0
    · simp [hc]
    · rw [hzS T hT p S hc]
  have haff : ∀ i ∈ C, ∀ p : G.Production i, ∑ S ∈ C, G.mult i p S ≤ 1 := by
    intro i hi p
    by_contra hbig
    push Not at hbig
    have hsub : ∑ S ∈ C, G.mult i p S ≤ ∑ S ∈ Finset.univ.filter (fun S => e S < 1), G.mult i p S :=
      Finset.sum_le_sum_of_subset fun S hS => by simp [hel S hS]
    have hstrict := monomial_strict_chord (G.mult i p) hτ0 hτ1 he.1 (by omega)
    have hweak : ∀ p' : G.Production i, ∏ S, ((1 - τ) + τ * e S) ^ G.mult i p' S ≤
        (1 - τ) + τ * ∏ S, e S ^ G.mult i p' S := fun p' =>
      monomial_chord_one_le (G.mult i p') hτ0.le hτ1.le he.1
    have hzi := hz.2.2 i hi
    rw [generatingMap_apply] at hzi
    have he_i := he.2.2 i hi
    rw [generatingMap_apply] at he_i
    have hlhs : ∑ p' : G.Production i, Q i p' * ∏ S, ((1 - τ) + τ * e S) ^ G.mult i p' S =
        ∑ p' : G.Production i, Q i p' * ((1 - τ) + τ * ∏ S, e S ^ G.mult i p' S) := by
      calc _ = z i := by
            rw [← hzi]; exact Finset.sum_congr rfl fun p' _ => by rw [hprodz i hi p']
        _ = (1 - τ) + τ * e i := hzC i hi
        _ = _ := by
            have h2 : ∀ p' : G.Production i, Q i p' * ((1 - τ) + τ * ∏ S, e S ^ G.mult i p' S) =
                (1 - τ) * Q i p' + τ * (Q i p' * ∏ S, e S ^ G.mult i p' S) := fun p' => by ring
            simp_rw [h2]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQ.2 i, he_i]
            ring
    have hall := (Finset.sum_eq_sum_iff_of_le (fun p' _ =>
      mul_le_mul_of_nonneg_left (hweak p') (hQ.1 i p'))).1 hlhs
    have := mul_left_cancel₀ (hpos i p).ne' (hall p (Finset.mem_univ p))
    exact absurd this hstrict.ne
  exact hns (isSingleReference_of_affine hQ hpos hC hd he hel haff)

/-- On a component `C` that is not single-reference, with every rule outside `C` referenced from
`C` frozen at one, a frame fixed point `< 1` on `C` forces block radius `> 1`. Here `Q` is proper
and strictly positive. -/
theorem frameFixed_noDefect_radius_gt_one {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b : V → ℝ} (hns : ¬ G.IsSingleReference C) (hd : NoDefect G C b) {x : V → ℝ}
    (hx : IsFrameFixed G Q C b x)
    (hlt : ∀ R ∈ C, x R < 1) : 1 < Matrix.componentRadius (G.meanMatrix Q) C := by
  classical
  obtain ⟨R₀, hR₀⟩ := hC
  have hR₀C : R₀ ∈ C := hR₀ ▸ Condensation.mem_component_self G R₀
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p => (hpos R p).le
  by_cases hac : Condensation.IsAcyclicComponent G R₀
  · exfalso
    obtain ⟨hsing, hnref⟩ := hac
    have hC1 : C = {R₀} := by rw [← hR₀]; exact hsing
    have h1 := hx.2.2 R₀ hR₀C
    rw [generatingMap_apply] at h1
    have hone : ∀ p : G.Production R₀, ∏ S, x S ^ G.mult R₀ p S = 1 := by
      intro p
      refine Finset.prod_eq_one fun S _ => ?_
      by_cases hc : G.mult R₀ p S = 0
      · simp [hc]
      · have hS : S ∉ C := by
          rw [hC1, Finset.mem_singleton]
          rintro rfl
          exact hnref ⟨p, hc⟩
        rw [hx.2.1 S hS, hd R₀ hR₀C p S hc hS, one_pow]
    simp_rw [hone, mul_one, hQ.2 R₀] at h1
    linarith [hlt R₀ hR₀C]
  · have hcyc : C ∈ Condensation.cycComponents G :=
      (Condensation.mem_cycComponents G C).2 ⟨R₀, hac, hR₀⟩
    have hcl := isClass_meanMatrix hpos hcyc
    obtain ⟨u, v, hu, hu0, -, -, hue, -, -⟩ :=
      PoweredComponent.exists_perron_pair_componentRadius hMnn hcl
    by_contra hle
    push Not at hle
    set ρ := Matrix.componentRadius (G.meanMatrix Q) C with hρ
    set B := (G.meanMatrix Q).blockOn (C : Set V) with hB
    let w : V → ℝ := fun S => if S ∈ C then 1 - x S else 0
    have hw0 : ∀ S, 0 ≤ w S := fun S => by
      by_cases hS : S ∈ C
      · simp only [w, hS, if_true]; linarith [(hx.1 S).2]
      · simp [w, hS]
    have hBw : ∀ i, (B.mulVec w) i =
        if i ∈ C then ∑ S ∈ C, G.meanMatrix Q i S * (1 - x S) else 0 := by
      intro i
      by_cases hi : i ∈ C
      · simp only [hi, if_true]
        simp only [Matrix.mulVec, dotProduct, hB, Matrix.blockOn, Matrix.of_apply, Finset.mem_coe,
          hi, true_and, ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl fun S hS => by simp [w, hS]
      · simp only [hi, if_false]
        simp [Matrix.mulVec, dotProduct, hB, Matrix.blockOn, hi]
    have hu0' : ∀ i, 0 ≤ u i := fun i => by
      by_cases hi : i ∈ C
      · exact (hu i hi).le
      · rw [hu0 i hi]
    have hdiff : ∀ i, 0 ≤ (B.mulVec w) i - w i := by
      intro i
      rw [hBw i]
      by_cases hi : i ∈ C
      · simp only [hi, if_true, w]
        linarith [(noDefect_supersolution hQ hpos hd hx hi).1]
      · simp [hi, w]
    have hpair : ∑ i, u i * (B.mulVec w) i = ρ * ∑ i, u i * w i := by
      have := Matrix.dotProduct_mulVec u B w
      rw [hue, smul_dotProduct, smul_eq_mul] at this
      exact this
    have hsum : ∑ i, u i * ((B.mulVec w) i - w i) = (ρ - 1) * ∑ i, u i * w i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hpair]; ring
    have hnn : 0 ≤ ∑ i, u i * w i := Finset.sum_nonneg fun i _ => mul_nonneg (hu0' i) (hw0 i)
    have hzero : ∑ i, u i * ((B.mulVec w) i - w i) = 0 :=
      le_antisymm (by rw [hsum]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hu0' i) (hdiff i))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hu0' i) (hdiff i)).1 hzero
    have haff : ∀ i ∈ C, ∀ p : G.Production i, ∑ S ∈ C, G.mult i p S ≤ 1 := by
      intro i hi p
      by_contra hbig
      push Not at hbig
      have h0 := hall i (Finset.mem_univ i)
      have h1 : (B.mulVec w) i - w i = 0 :=
        (mul_eq_zero.1 h0).resolve_left (hu i hi).ne'
      rw [hBw i] at h1
      simp only [hi, if_true, w] at h1
      have := (noDefect_supersolution hQ hpos hd hx hi).2 ⟨p, by omega⟩ hlt
      linarith
    exact hns (isSingleReference_of_affine hQ hpos ⟨R₀, hR₀⟩ hd hx hlt haff)

/-- On a component `C` that is not single-reference, with every rule outside `C` referenced from `C`
frozen at one, two frame fixed points `< 1` on `C` with the same values off `C` coincide. Here `Q`
is proper and strictly positive. -/
theorem frameFixed_noDefect_unique {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : ∃ R₀, Condensation.component G R₀ = C)
    {b : V → ℝ} (hns : ¬ G.IsSingleReference C) (hd : NoDefect G C b) {x y : V → ℝ}
    (hx : IsFrameFixed G Q C b x)
    (hy : IsFrameFixed G Q C b y) (hxl : ∀ R ∈ C, x R < 1) (hyl : ∀ R ∈ C, y R < 1) :
    x = y := by
  obtain ⟨e, he, hleast⟩ := exists_least_frameFixed_of_isFrameFixed hQ hx
  rw [eq_of_le_of_lt_one hQ hpos hC hns hd he (hleast x hx) hx hxl,
    eq_of_le_of_lt_one hQ hpos hC hns hd he (hleast y hy) hy hyl]

/-- The component of a rule below which a fixed point `q` of the tree system is `1` and on which it
is `< 1` is a member of the antichain `A(q)`, when no component is single-reference. Here `Q` is
proper and strictly positive. -/
theorem component_mem_treeAntichain {Q : G.ProdFun} {q : V → ℝ}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C)
    (hq : IsTreeFixedPoint G Q q) {R : V} (hR : q R < 1)
    (hbel : ∀ S, Condensation.StrictlyBelow G S R → q S = 1) :
    Condensation.component G R ∈ treeAntichain G Q q := by
  have hfr : IsFrameFixed G Q (Condensation.component G R) q q :=
    ⟨hq.1, fun _ _ => rfl, fun R' _ => congrFun hq.2 R'⟩
  have hnd : NoDefect G (Condensation.component G R) q := fun R' hR' p S hS hSn =>
    hbel S (Condensation.strictlyBelow_of_mult_ne_zero G hR' hS hSn)
  have hC : ∃ R₀, Condensation.component G R₀ = Condensation.component G R := ⟨R, rfl⟩
  have hlt : ∀ T ∈ Condensation.component G R, q T < 1 := by
    rcases frameFixed_noDefect_dichotomy hQ hpos hC hfr with h | h
    · exact absurd (h R (Condensation.mem_component_self G R)) hR.ne
    · exact h
  have hrad := frameFixed_noDefect_radius_gt_one hQ hpos hC (hns _ hC) hnd hfr hlt
  exact ⟨⟨⟨R, rfl⟩, (one_lt_componentRadius_iff _ _).2 hrad⟩, hlt, fun R' hR' S hS =>
    hbel S ((Condensation.strictlyBelow_iff_of_mem_component G hR' S).1 hS)⟩

/-- At a fixed point `q` of the tree system, `q_R < 1` only on rules lying in or reaching a member
of the antichain `A(q)`, when no component is single-reference. Here `Q` is proper and strictly
positive. -/
theorem inOrReaches_of_lt_one {Q : G.ProdFun} {q : V → ℝ}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C)
    (hq : IsTreeFixedPoint G Q q) {R : V} (hR : q R < 1) :
    InOrReaches G (treeAntichain G Q q) R := by
  refine Condensation.strictlyBelow_induction G
    (P := fun R => q R < 1 → InOrReaches G (treeAntichain G Q q) R) (fun R ih hR => ?_) R hR
  by_cases hex : ∃ S, Condensation.StrictlyBelow G S R ∧ q S < 1
  · obtain ⟨S, hS, hSq⟩ := hex
    exact inOrReaches_of_reach hS.1 (ih S hS hSq)
  · push Not at hex
    exact ⟨Condensation.component G R, component_mem_treeAntichain hQ hpos hns hq hR
      fun S hS => le_antisymm (hq.1 S).2 (hex S hS), Or.inl (Condensation.mem_component_self G R)⟩

/-- A fixed point of the tree system is determined by its antichain when no component is
single-reference. Here `Q` is proper and strictly positive, and the fixed points lie in `[0,1]^V`.
-/
theorem treeSystem_antichain_injective {Q : G.ProdFun} {q q' : V → ℝ}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C)
    (hq : IsTreeFixedPoint G Q q) (hq' : IsTreeFixedPoint G Q q')
    (h : treeAntichain G Q q = treeAntichain G Q q') : q = q' := by
  classical
  have key : ∀ R, ∀ T ∈ Condensation.component G R, q T = q' T := by
    intro R
    refine Condensation.strictlyBelow_induction G
      (P := fun R => ∀ T ∈ Condensation.component G R, q T = q' T) (fun R ih => ?_) R
    have hIH : ∀ S, Condensation.ReachByStep G R S → S ∉ Condensation.component G R →
        q S = q' S :=
      fun S h hn => ih S ⟨h, hn⟩ S (Condensation.mem_component_self G S)
    have hC : ∃ R₀, Condensation.component G R₀ = Condensation.component G R := ⟨R, rfl⟩
    have hx := hq.coneVec_frameFixed R
    have hx' : IsFrameFixed G Q (Condensation.component G R) (coneVec G q R) (coneVec G q' R) := by
      have hx'0 := hq'.coneVec_frameFixed R
      refine ⟨hx'0.1, fun S hS => ?_, hx'0.2.2⟩
      by_cases hr : Condensation.ReachByStep G R S
      · rw [coneVec_of_reach G hr, coneVec_of_reach G hr]; exact (hIH S hr hS).symm
      · rw [coneVec_of_not G hS hr, coneVec_of_not G hS hr]
    suffices hxx : ∀ T ∈ Condensation.component G R, coneVec G q R T = coneVec G q' R T by
      intro T hT
      have := hxx T hT
      rwa [coneVec_of_mem G hT, coneVec_of_mem G hT] at this
    by_cases hdef : HasDefect G (Condensation.component G R) (coneVec G q R)
    · have := frameFixed_defect_unique hQ hpos hC hx.1 hdef hx hx'
      exact fun T _ => congrFun this T
    · have hnd : NoDefect G (Condensation.component G R) (coneVec G q R) :=
        fun R' hR' p S hS hSn => by
          by_contra hne
          exact hdef ⟨R', hR', p, S, hS, hSn, lt_of_le_of_ne (hx.1 S).2 hne⟩
      have hRm := Condensation.mem_component_self G R
      -- a member of `A` is `< 1` on its component
      have hbad : ∀ {u u' : V → ℝ}, IsTreeFixedPoint G Q u → IsTreeFixedPoint G Q u' →
          treeAntichain G Q u = treeAntichain G Q u' →
          (∀ S, Condensation.ReachByStep G R S → S ∉ Condensation.component G R → u S = u' S) →
          u R = 1 → u' R < 1 → False := by
        intro u u' hu hu' huu hIH' hR1 hR2
        have hmem := component_mem_treeAntichain hQ hpos hns hu' hR2 fun S hS => by
          rw [← hIH' S hS.1 hS.2]
          exact hu.eq_one_of_reach hQ hpos hR1 hS.1
        rw [← huu] at hmem
        exact (hmem.2.1 R hRm).ne hR1
      rcases frameFixed_noDefect_dichotomy hQ hpos hC hx with h1 | h1 <;>
        rcases frameFixed_noDefect_dichotomy hQ hpos hC hx' with h2 | h2
      · exact fun T hT => by rw [h1 T hT, h2 T hT]
      · exfalso
        refine hbad hq hq' h hIH ?_ ?_
        · have := h1 R hRm; rwa [coneVec_of_mem G hRm] at this
        · have := h2 R hRm; rwa [coneVec_of_mem G hRm] at this
      · exfalso
        refine hbad hq' hq h.symm (fun S hr hn => (hIH S hr hn).symm) ?_ ?_
        · have := h2 R hRm; rwa [coneVec_of_mem G hRm] at this
        · have := h1 R hRm; rwa [coneVec_of_mem G hRm] at this
      · have := frameFixed_noDefect_unique hQ hpos hC (hns _ hC) hnd hx hx' h1 h2
        exact fun T _ => congrFun this T
  exact funext fun R => key R R (Condensation.mem_component_self G R)

/-- At a fixed point `q` of the tree system, the antichain `A(q)` is the set of members of
`treeFamily q` that reach no other member, when no component is single-reference. Here `Q` is proper
and strictly positive. -/
theorem treeAntichain_eq {Q : G.ProdFun} {q : V → ℝ} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q)
    (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C)
    (hq : IsTreeFixedPoint G Q q) :
    treeAntichain G Q q =
      familyMinimal G (treeFamily G Q q) := by
  ext C
  constructor
  · intro hC
    refine ⟨IsTreeFixedPoint.treeAntichain_subset_treeFamily hC, fun D hD hCD => ?_⟩
    obtain ⟨hne, R, hR, S, hS, hRS⟩ := hCD
    have hb := strictlyBelow_of_compReaches hC.1.1 hD.1.1 hne hR hS hRS
    exact (hD.2 S hS).ne (hC.2.2 R hR S hb)
  · rintro ⟨⟨hsup, hlt⟩, hno⟩
    refine ⟨hsup, hlt, fun R hR S hb => ?_⟩
    by_contra hS1
    have hSlt : q S < 1 := lt_of_le_of_ne (hq.1 S).2 hS1
    obtain ⟨E, hE, hcase⟩ := inOrReaches_of_lt_one hQ hpos hns hq hSlt
    have hEfam := IsTreeFixedPoint.treeAntichain_subset_treeFamily hE
    have hRC : Condensation.component G R = C := component_eq_of_mem_refComponent hsup.1 hR
    have hSnot := hb.2
    obtain ⟨T, hT, hST⟩ : ∃ T ∈ E, T = S ∨ Condensation.ReachByStep G S T := by
      rcases hcase with hS' | ⟨T, hT, hST⟩
      · exact ⟨S, hS', Or.inl rfl⟩
      · exact ⟨T, hT, Or.inr hST⟩
    by_cases hEC : C = E
    · subst hEC
      rcases hST with rfl | hST
      · exact hSnot (hRC ▸ hT)
      · exact hSnot (Condensation.mem_component_of_reach_of_reach G
          (Condensation.mem_component_self G R) (hRC ▸ hT) hb.1 hST)
    · refine hno E hEfam ⟨hEC, R, hR, T, hT, ?_⟩
      rcases hST with rfl | hST
      · exact hb.1
      · exact hb.1.trans hST

/-- At a fixed point `q` of the tree system, `q_R < 1` exactly on the rules in or reaching a member
of `treeFamily q`, when no component is single-reference. Here `Q` is proper and strictly
positive. -/
theorem lt_one_iff_inOrReaches {Q : G.ProdFun} {q : V → ℝ} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C)
    (hq : IsTreeFixedPoint G Q q) (R : V) :
    q R < 1 ↔ InOrReaches G (treeFamily G Q q) R := by
  constructor
  · intro h
    obtain ⟨C, hC, h'⟩ := inOrReaches_of_lt_one hQ hpos hns hq h
    exact ⟨C, IsTreeFixedPoint.treeAntichain_subset_treeFamily hC, h'⟩
  · rintro ⟨C, hC, hR | ⟨S, hS, hRS⟩⟩
    · exact hC.2 R hR
    · by_contra hnot
      have h1 : q R = 1 := le_antisymm (hq.1 R).2 (not_lt.1 hnot)
      exact (hC.2 S hS).ne (IsTreeFixedPoint.eq_one_of_reach hQ hpos hq h1 hRS)

/-- Every dead family is the family of a fixed point of the tree system, when no component is
single-reference. Here `Q` is proper and strictly positive. -/
theorem isDeadFamily_exists_fixedPoint {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C)
    {F : Set (Finset V)}
    (hF : G.IsDeadFamily Q F) : ∃ q, IsTreeFixedPoint G Q q ∧ treeFamily G Q q = F := by
  have hA : G.IsSupercriticalAntichain Q (familyMinimal G F) :=
    ⟨fun C hC => hF.1 C hC.1, fun C hC D hD => hC.2 D hD.1⟩
  obtain ⟨q, hq, hqA⟩ := treeSystem_exists_fixedPoint hQ hpos hA
  refine ⟨q, hq, Set.Subset.antisymm ?_ ?_⟩
  · rintro C ⟨hsup, hlt⟩
    obtain ⟨R0, hR0⟩ := hsup.1
    have hR0C : R0 ∈ C := hR0 ▸ Condensation.mem_component_self G R0
    obtain ⟨E, hE, hcase⟩ := inOrReaches_of_lt_one hQ hpos hns hq (hlt R0 hR0C)
    rw [hqA] at hE
    by_cases hEC : C = E
    · exact hEC ▸ hE.1
    · refine hF.2 E hE.1 C hsup ⟨hEC, R0, hR0C, ?_⟩
      rcases hcase with hh | ⟨T, hT, hRT⟩
      · exact absurd (hR0.symm.trans (component_eq_of_mem_refComponent (hF.1 E hE.1).1 hh)) hEC
      · exact ⟨T, hT, hRT⟩
  · intro C hC
    refine ⟨hF.1 C hC, ?_⟩
    have key : ∀ R, Condensation.component G R ∈ F → InOrReaches G (familyMinimal G F) R := by
      intro R
      refine Condensation.strictlyBelow_induction G
        (P := fun R => Condensation.component G R ∈ F → InOrReaches G (familyMinimal G F) R)
        (fun R ih hR => ?_) R
      by_cases hmin : ∀ D ∈ F, ¬ G.CompReaches (Condensation.component G R) D
      · exact ⟨_, ⟨hR, hmin⟩, Or.inl (Condensation.mem_component_self G R)⟩
      · push Not at hmin
        obtain ⟨D, hD, hne, R', hR', S, hS, hRS⟩ := hmin
        have hbel : Condensation.StrictlyBelow G S R' := by
          refine ⟨hRS, fun hm => hne ?_⟩
          rw [← Condensation.component_eq_of_mem G hR', ← Condensation.component_eq_of_mem G hm]
          exact component_eq_of_mem_refComponent (hF.1 D hD).1 hS
        have hSD : Condensation.component G S ∈ F := by
          rw [component_eq_of_mem_refComponent (hF.1 D hD).1 hS]; exact hD
        have hbel' := (Condensation.strictlyBelow_iff_of_mem_component G hR' S).1 hbel
        exact inOrReaches_of_reach hbel'.1 (ih S hbel' hSD)
    intro R hRC
    have h := key R (by rw [component_eq_of_mem_refComponent (hF.1 C hC).1 hRC]; exact hC)
    exact hq.lt_one_of_inOrReaches hQ hpos (by rw [hqA]; exact h)

/-- **The fixed points as dead families, without single-reference components.** At a proper strictly
positive law on a finite skeleton none of whose components is single-reference, at every fixed point
`q` of the tree system: `treeFamily q` is a dead family, the antichain `A(q)` is its set of members
reaching no other member and `q_R < 1` exactly on the rules in or reaching a member;
`q ↦ treeFamily q` is injective on the fixed points and onto the dead families. -/
theorem treeSystem_family {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C) :
    (∀ q, IsTreeFixedPoint G Q q →
      G.IsDeadFamily Q (treeFamily G Q q) ∧
      treeAntichain G Q q = familyMinimal G (treeFamily G Q q) ∧
      ∀ R, q R < 1 ↔ InOrReaches G (treeFamily G Q q) R) ∧
    (∀ q q', IsTreeFixedPoint G Q q → IsTreeFixedPoint G Q q' →
      treeFamily G Q q = treeFamily G Q q' → q = q') ∧
    (∀ F, G.IsDeadFamily Q F → ∃ q, IsTreeFixedPoint G Q q ∧ treeFamily G Q q = F) :=
  ⟨fun _ hq => ⟨hq.isDeadFamily hQ hpos, treeAntichain_eq hQ hpos hns hq,
      lt_one_iff_inOrReaches hQ hpos hns hq⟩,
    fun _ _ hq hq' h => treeSystem_antichain_injective hQ hpos hns hq hq'
      ((treeAntichain_eq hQ hpos hns hq).trans
        (h ▸ (treeAntichain_eq hQ hpos hns hq').symm)),
    fun _ hF => isDeadFamily_exists_fixedPoint hQ hpos hns hF⟩

end NoSingleReference

/-! ### A single-reference component carries every value -/

/-- On a single-reference component `C`, every value `t ∈ [0,1]` is taken on all of `C` by a fixed
point of the tree system. Here `Q` is proper. -/
theorem exists_treeFixedPoint_eq_of_isSingleReference {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {C : Finset V} (hC : G.IsRefComponent C) (h1 : G.IsSingleReference C) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ q, IsTreeFixedPoint G Q q ∧ ∀ R ∈ C, q R = t := by
  classical
  -- the rules outside `C` that reach it
  let E : Finset V := Finset.univ.filter fun R =>
    R ∉ C ∧ ∃ S ∈ C, Condensation.ReachByStep G R S
  let b : V → ℝ := fun R => if R ∈ C then t else 1
  have hb : ∀ S, 0 ≤ b S ∧ b S ≤ 1 := fun S => by
    by_cases hS : S ∈ C
    · simpa [b, hS] using ht
    · simp [b, hS]
  have hE : ∀ R, R ∈ E ↔ R ∉ C ∧ ∃ S ∈ C, Condensation.ReachByStep G R S := fun R => by
    simp [E]
  obtain ⟨q, hq, -⟩ := exists_least_frameFixed (C := E) hQ hb
  have hqC : ∀ R ∈ C, q R = t := fun R hR => by
    rw [hq.2.1 R fun h => ((hE R).1 h).1 hR]; simp [b, hR]
  have hqO : ∀ R, R ∉ C → (∀ S ∈ C, ¬ Condensation.ReachByStep G R S) → q R = 1 :=
    fun R hR hn => by
      rw [hq.2.1 R fun h => ((hE R).1 h).2.elim fun S hS => hn S hS.1 hS.2]; simp [b, hR]
  refine ⟨q, ⟨hq.1, funext fun R => ?_⟩, hqC⟩
  by_cases hRE : R ∈ E
  · exact hq.2.2 R hRE
  by_cases hR : R ∈ C
  · -- a rule of `C`: one reference into `C`, of value `t`; the others do not reach `C`
    have hout : ∀ (p : G.Production R) S, S ∉ C → G.mult R p S ≠ 0 → q S = 1 := by
      intro p S hS hp
      refine hqO S hS fun T hT hST => hS ?_
      have hcomp := component_eq_of_mem_refComponent hC hR
      have hRS : Condensation.ReachByStep G R S := Relation.TransGen.single ⟨p, hp⟩
      have hT' : T ∈ Condensation.component G R := by rw [hcomp]; exact hT
      have := Condensation.mem_component_of_reach_of_reach G
        (Condensation.mem_component_self G R) hT' hRS hST
      rwa [hcomp] at this
    have hprod : ∀ p : G.Production R, ∏ S, q S ^ G.mult R p S = t := by
      intro p
      have e1 : ∏ S, q S ^ G.mult R p S = ∏ S ∈ C, q S ^ G.mult R p S := by
        symm
        refine Finset.prod_subset (Finset.subset_univ C) fun S _ hS => ?_
        by_cases hc : G.mult R p S = 0
        · simp [hc]
        · rw [hout p S hS hc, one_pow]
      rw [e1, Finset.prod_congr rfl fun S hS => by rw [hqC S hS], Finset.prod_pow_eq_pow_sum,
        h1 R hR p, pow_one]
    rw [generatingMap_apply, hqC R hR]
    simp_rw [hprod]
    rw [← Finset.sum_mul, hQ.2 R, one_mul]
  · -- a rule that does not reach `C`: neither do its references
    have hn : ∀ S ∈ C, ¬ Condensation.ReachByStep G R S := fun S hS h =>
      hRE ((hE R).2 ⟨hR, S, hS, h⟩)
    rw [hqO R hR hn]
    refine gen_eq_one_at hQ fun p S hp => ?_
    have hRS : Condensation.ReachByStep G R S := Relation.TransGen.single ⟨p, hp⟩
    exact hqO S (fun hS => hn S hS hRS) fun T hT hST => hn T hT (hRS.trans hST)

/-! ### At a proper law, zero entries allowed -/

/-- **A single-reference component carries a continuum of fixed points.** At a proper law `Q`, let
`C` be a component of the support skeleton on which every production of positive probability makes
exactly one reference into `C`. For every `t ∈ [0,1]` the tree system of `Q` has a fixed point in
`[0,1]^V` equal to `t` on all of `C`. -/
theorem exists_treeFixedPoint_eq_on_singleReference {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {C : Finset V} (hC : hQ.supportSkeleton.IsRefComponent C)
    (h1 : hQ.supportSkeleton.IsSingleReference C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q, IsTreeFixedPoint G Q q ∧ ∀ R ∈ C, q R = t := by
  obtain ⟨q, hq, h⟩ :=
    exists_treeFixedPoint_eq_of_isSingleReference (isProperLaw_supportLaw hQ) hC h1 ht
  exact ⟨q, (isTreeFixedPoint_supportLaw_iff hQ).1 hq, h⟩

/-- **The fixed points as dead families, at a proper law.** Let `Q` be a proper law, zero entries
allowed, on a finite skeleton, and let no component of its support skeleton be single-reference.
Then `q ↦ {C supercritical | q < 1 on C}` is a bijection from the fixed points of the tree system
in `[0,1]^V` onto the dead families, and `q_R < 1` iff `R` lies in or reaches a member of the family
of `q`. Reach, components and families are read on the support skeleton. -/
theorem treeFamily_bijOn_of_isProperLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hns : ∀ C, hQ.supportSkeleton.IsRefComponent C → ¬ hQ.supportSkeleton.IsSingleReference C) :
    Set.BijOn (treeFamily hQ.supportSkeleton hQ.supportLaw) {q | IsTreeFixedPoint G Q q}
        {F | hQ.supportSkeleton.IsDeadFamily hQ.supportLaw F} ∧
      ∀ q, IsTreeFixedPoint G Q q → ∀ R, q R < 1 ↔
        InOrReaches hQ.supportSkeleton (treeFamily hQ.supportSkeleton hQ.supportLaw q) R := by
  obtain ⟨h1, h2, h3⟩ := NoSingleReference.treeSystem_family (isProperLaw_supportLaw hQ)
    (isPositiveLaw_supportLaw hQ) hns
  have e := fun q : V → ℝ => isTreeFixedPoint_supportLaw_iff hQ (q := q)
  refine ⟨⟨fun q hq => (h1 q ((e q).2 hq)).1,
    fun q hq q' hq' h => h2 q q' ((e q).2 hq) ((e q').2 hq') h, fun F hF => ?_⟩,
    fun q hq => (h1 q ((e q).2 hq)).2.2⟩
  obtain ⟨q, hq, hqF⟩ := h3 F hF
  exact ⟨q, (e q).1 hq, hqF⟩

/-- **When the fixed points are finitely many.** At a proper law on a finite skeleton, zero entries
allowed, the tree system has finitely many fixed points in `[0,1]^V` iff no component of the support
skeleton is single-reference, that is iff every component has a rule and a production there of
positive probability making no reference, or at least two, into the component. -/
theorem finite_treeFixedPoints_iff {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    {q : V → ℝ | IsTreeFixedPoint G Q q}.Finite ↔
      ∀ C, hQ.supportSkeleton.IsRefComponent C → ¬ hQ.supportSkeleton.IsSingleReference C := by
  constructor
  · intro hfin C hC h1
    obtain ⟨R, hR⟩ := id hC
    have hRC : R ∈ C := hR ▸ Condensation.mem_component_self _ R
    refine (Set.Icc_infinite (zero_lt_one' ℝ)) ((hfin.image fun q => q R).subset fun t ht => ?_)
    obtain ⟨q, hq, h⟩ := exists_treeFixedPoint_eq_on_singleReference hQ hC h1 ht
    exact ⟨q, hq, h R hRC⟩
  · intro hns
    exact Set.Finite.of_injOn (Set.mapsTo_univ _ _)
      (treeFamily_bijOn_of_isProperLaw hQ hns).1.injOn Set.finite_univ

end Skeleton

end PricedGrammars
