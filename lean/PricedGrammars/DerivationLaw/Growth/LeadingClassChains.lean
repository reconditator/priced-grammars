/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Growth.LeadingClasses
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.DepthTail.CriticalHeightChains
import PricedGrammars.DerivationLaw.DepthTail.DepthTailOrderAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues

/-!
# Chains of leading classes, their cyclic classes, and the orders along all depths

The leading classes of a rule are the classes at or below it whose block has the radius of the
matrix cut down to the rule and the rules it reaches. Three facts read the orders
`n ^ (d - 1) r ^ n` on the matrix itself. The number `d` is the greatest number of leading classes
on a chain going down from the rule. A leading class of period `h` splits, for every `H ≥ 1` that
`h` divides, into `h` classes of `M ^ H`. Where the leading classes are aperiodic, the limits of the
depth tail hold along all depths.

## Main results

* `PricedGrammars.DepthTail.isGreatest_ownHeight` — the own height is the greatest number of leading
  classes on a chain.
* `PricedGrammars.DepthTail.ncard_isClass_pow_of_isPeriod` and
  `PricedGrammars.DepthTail.existsUnique_isClass_pow_of_mem` — for `H ≥ 1` that `h` divides, a class
  of period `h` is the disjoint union of `h` classes of `M ^ H`.
* `PricedGrammars.Skeleton.tendsto_depthMass_div_pow_of_aperiodic` — the limit of the depth tail
  over its order, along all depths, at a rule of own rate in `(0, 1)` whose leading classes are
  aperiodic.
* `PricedGrammars.Skeleton.tendsto_depthMass_div_pow_of_criticalHeight_eq_zero` — the limit at a
  rule of critical height zero at every proper law, on the derivations that finish, when in the mean
  matrix of the rows conditioned on finishing its own rate is positive and its leading classes are
  aperiodic.

## Modeling decisions

* A chain is a sequence of leading classes, each reaching the next, a different one (`ClassAbove`).
* Aperiodic leading classes are given as `IsLeadingPeriodMultiple M R 1`
  (`isLeadingPeriodMultiple_one_iff`).

## Scope

* Finite nonnegative matrices; proper laws on finite skeletons.

## Tags

spectral radius, period, cyclic class, chain of classes, depth tail
-/

@[expose] public section

open Matrix Filter
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- **The own height of a rule is the greatest number of leading classes on a chain**: at a positive
own rate it is the greatest `ℓ` for which there are leading classes `c 0, …, c (ℓ - 1)` of `R`, each
reaching the next, a different one. Here `M` is nonnegative. -/
theorem isGreatest_ownHeight (hM : ∀ i j, 0 ≤ M i j) {R : V} (hr : 0 < ownRate M R) :
    IsGreatest {ℓ | ∃ c : ℕ → Set V, (∀ i < ℓ, IsLeadingClass M R (c i)) ∧
      ∀ i, i + 1 < ℓ → ClassAbove M (c i) (c (i + 1))} (ownHeight M R) := by
  have hA := inv_smul_apply_nonneg hM hr
  have hreach : ∀ i j, ((ownRate M R)⁻¹ • M).Reachable i j ↔ M.Reachable i j := fun i j =>
    reachable_smul_iff (inv_pos.2 hr)
  have habove : ∀ C C', ClassAbove ((ownRate M R)⁻¹ • M) C C' ↔ ClassAbove M C C' := fun C C' => by
    simp only [ClassAbove, hreach]
  have hto : ∀ {C c c'}, C ∈ {C | M.IsClass C} → c ∈ C → c' ∈ C → M.Reachable c c' :=
    fun hC hc hc' => IsClass.connected hC _ hc _ hc'
  refine ⟨?_, ?_⟩
  · rcases (isGreatest_ruleHeight hA R).1 with h | ⟨C, c, hRC, h0, hcrit, hab⟩
    · exact ⟨fun _ => ∅, fun i hi => absurd hi (by rw [ownHeight, h]; omega),
        fun i hi => absurd hi (by rw [ownHeight, h]; omega)⟩
    · refine ⟨c, fun i hi => ?_, fun i hi => (habove _ _).1 (hab i hi)⟩
      induction i with
      | zero =>
        obtain ⟨h1, h2⟩ := (isCriticalClass_inv_smul_iff hM hr _).1 (hcrit 0 hi)
        refine ⟨h1, h2, ?_⟩
        rw [h0]
        rcases hRC with hRC | ⟨x, hx, hRx⟩
        · exact ⟨R, hRC, Or.inl rfl⟩
        · exact ⟨x, hx, Or.inr ((hreach _ _).1 hRx)⟩
      | succ i ih =>
        have hi' := ih (by omega)
        obtain ⟨h1, h2⟩ := (isCriticalClass_inv_smul_iff hM hr _).1 (hcrit (i + 1) hi)
        obtain ⟨-, a, ha, b, hb, hab'⟩ := (habove _ _).1 (hab i hi)
        obtain ⟨x, hx, hRx⟩ := hi'.reached
        refine ⟨h1, h2, b, hb, Or.inr ?_⟩
        have hxb := (hto hi'.isClass hx ha).trans hM hab'
        rcases hRx with rfl | hRx
        · exact hxb
        · exact hRx.trans hM hxb
  · rintro ℓ ⟨c, hc, hab⟩
    refine (isGreatest_ruleHeight hA R).2 ?_
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · exact Or.inl rfl
    · refine Or.inr ⟨c 0, c, ?_, rfl, fun i hi => (hc i hi).isCriticalClass hM hr,
        fun i hi => (habove _ _).2 (hab i hi)⟩
      obtain ⟨x, hx, hRx⟩ := (hc 0 hℓ).reached
      rcases hRx with rfl | hRx
      · exact Or.inl hx
      · exact Or.inr ⟨x, hx, (hreach _ _).2 hRx⟩

/-! ### The cyclic classes of a class -/

open scoped Classical in
/-- Inside a class `D` of period `h ∣ H`, `H ≥ 1`, one rule reaches another in steps of `M ^ H`
exactly when they have the same residue under a cyclic class map. Here `M` is nonnegative and its
block on `D` is irreducible. -/
private theorem reachable_pow_iff_of_isCyclicClassMap (hM : ∀ i j, 0 ≤ M i j) {D : Set V}
    (hD : M.IsClass D) {c₀ : D} {h : ℕ}
    (hirr : (M.submatrix (Subtype.val : D → V) Subtype.val).IsIrreducible)
    (hper : (M.submatrix (Subtype.val : D → V) Subtype.val).IsPeriod c₀ h) {φ : D → ZMod h}
    (hφ : (M.submatrix (Subtype.val : D → V) Subtype.val).IsCyclicClassMap c₀ h φ) {H : ℕ}
    (hH : 0 < H) (hdvd : h ∣ H) (a b : D) : (M ^ H).Reachable (a : V) b ↔ φ a = φ b := by
  constructor
  · rintro ⟨k, -, hk⟩
    rw [← pow_mul, ← IsClass.pow_submatrix_pos_iff hM hD] at hk
    exact (hφ.eq_of_pow_apply_pos_of_dvd hirr (hdvd.mul_right k) hk).symm
  · intro hab
    obtain ⟨K, hK⟩ := hφ.exists_pow_pow_apply_pos_of_le hirr hper
    obtain ⟨q, rfl⟩ := hdvd
    have hq : 0 < q := Nat.pos_of_mul_pos_left hH
    refine ⟨K + 1, Nat.succ_pos K, ?_⟩
    have h1 := hK (q * (K + 1)) ((Nat.le_succ K).trans (Nat.le_mul_of_pos_left _ hq)) a b hab
    rw [← pow_mul, IsClass.pow_submatrix_pos_iff hM hD] at h1
    rwa [← pow_mul, mul_assoc]

open scoped Classical in
/-- The rules of a class `D` of one residue are a class of `M ^ H`. Here `M` is nonnegative, its
block on `D` is irreducible of period `h`, the residues are those of a cyclic class map, and `H ≥ 1`
is a multiple of `h`. -/
private theorem isClass_pow_residue (hM : ∀ i j, 0 ≤ M i j) {D : Set V}
    (hD : M.IsClass D) {c₀ : D} {h : ℕ}
    (hirr : (M.submatrix (Subtype.val : D → V) Subtype.val).IsIrreducible)
    (hper : (M.submatrix (Subtype.val : D → V) Subtype.val).IsPeriod c₀ h) {φ : D → ZMod h}
    (hφ : (M.submatrix (Subtype.val : D → V) Subtype.val).IsCyclicClassMap c₀ h φ) {H : ℕ}
    (hH : 0 < H) (hdvd : h ∣ H) (s : ZMod h) :
    (M ^ H).IsClass (Subtype.val '' {a : D | φ a = s}) := by
  have key := reachable_pow_iff_of_isCyclicClassMap hM hD hirr hper hφ hH hdvd
  have hdown : ∀ {a b : V}, (M ^ H).Reachable a b → M.Reachable a b := by
    rintro a b ⟨k, hk0, hk⟩
    exact ⟨H * k, Nat.mul_pos hH hk0, by rwa [pow_mul]⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hφ.surjective hirr hper s
    exact ⟨a, a, ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (key a b).2 (Eq.trans ha (Eq.symm hb))
  · rintro x ⟨_, ⟨a, ha, rfl⟩, hxa⟩ ⟨_, ⟨b, hb, rfl⟩, hbx⟩
    have hx : x ∈ D := hD.maximal x ⟨a, a.2, hdown hxa⟩ ⟨b, b.2, hdown hbx⟩
    exact ⟨⟨x, hx⟩, ((key ⟨x, hx⟩ a).1 hxa).trans ha, rfl⟩

open scoped Classical in
/-- **A class of period `h` splits into `h` cyclic classes**: for every `H ≥ 1` that `h` divides
there are exactly `h` classes of `M ^ H` inside it. Here `M` is nonnegative. -/
theorem ncard_isClass_pow_of_isPeriod (hM : ∀ i j, 0 ≤ M i j) {D : Set V} (hD : M.IsClass D)
    {c₀ : D} {h : ℕ} (hper : (M.submatrix (Subtype.val : D → V) Subtype.val).IsPeriod c₀ h)
    {H : ℕ} (hH : 0 < H) (hdvd : h ∣ H) :
    {C : Set V | (M ^ H).IsClass C ∧ C ⊆ D}.ncard = h := by
  have : NeZero h := ⟨hper.pos.ne'⟩
  have hirr : (M.submatrix (Subtype.val : D → V) Subtype.val).IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos fun a b : D => hM a b).2 fun a b => by
      obtain ⟨k, hk0, hk⟩ := hD.connected a a.2 b b.2
      exact ⟨k, hk0, (IsClass.pow_submatrix_pos_iff hM hD k a b).2 hk⟩
  obtain ⟨φ, hφ⟩ := exists_isCyclicClassMap hirr hper
  have hcl := isClass_pow_residue hM hD hirr hper hφ hH hdvd
  have heq : {C : Set V | (M ^ H).IsClass C ∧ C ⊆ D} =
      Set.range fun s : ZMod h => (Subtype.val '' {a : D | φ a = s} : Set V) := by
    ext C
    constructor
    · rintro ⟨hC, hsub⟩
      obtain ⟨x, hx⟩ := hC.nonempty
      exact ⟨φ ⟨x, hsub hx⟩, (IsClass.eq_of_mem hC (hcl _) hx ⟨⟨x, hsub hx⟩, rfl, rfl⟩).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨hcl s, by rintro _ ⟨a, -, rfl⟩; exact a.2⟩
  have hinj : Function.Injective fun s : ZMod h =>
      (Subtype.val '' {a : D | φ a = s} : Set V) := by
    intro s t hst
    obtain ⟨a, ha⟩ := hφ.surjective hirr hper s
    obtain ⟨b, hb, hba⟩ : (a : V) ∈ (Subtype.val '' {a : D | φ a = t} : Set V) :=
      (Set.ext_iff.1 hst a).1 ⟨a, ha, rfl⟩
    rw [← ha, ← Subtype.ext hba]
    exact hb
  rw [heq, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_zmod]

/-- Every rule of a class lies in exactly one class of `M ^ H` inside it, for every `H ≥ 1`. Here
`M` is nonnegative. -/
theorem existsUnique_isClass_pow_of_mem (hM : ∀ i j, 0 ≤ M i j) {D : Set V} (hD : M.IsClass D)
    {H : ℕ} (hH : 0 < H) {a : V} (ha : a ∈ D) :
    ∃! C : Set V, (M ^ H).IsClass C ∧ C ⊆ D ∧ a ∈ C := by
  have hdown : ∀ {x y : V}, (M ^ H).Reachable x y → M.Reachable x y := by
    rintro x y ⟨k, hk0, hk⟩
    exact ⟨H * k, Nat.mul_pos hH hk0, by rwa [pow_mul]⟩
  have hMH : ∀ i j, 0 ≤ (M ^ H) i j := Matrix.pow_apply_nonneg hM H
  have haa : (M ^ H).Reachable a a := by
    obtain ⟨k, hk0, hk⟩ := hD.connected a ha a ha
    refine ⟨k, hk0, ?_⟩
    rw [← pow_mul, mul_comm]
    exact pow_mul_apply_self_pos hM hk H
  refine ⟨{x | (M ^ H).Reachable a x ∧ (M ^ H).Reachable x a}, ⟨⟨⟨a, haa, haa⟩, ?_, ?_⟩, ?_,
    haa, haa⟩, ?_⟩
  · exact fun x hx y hy => hx.2.trans hMH hy.1
  · rintro x ⟨c, hc, hxc⟩ ⟨c', hc', hcx⟩
    exact ⟨hc'.1.trans hMH hcx, hxc.trans hMH hc.2⟩
  · exact fun x hx => hD.maximal x ⟨a, ha, hdown hx.2⟩ ⟨a, ha, hdown hx.1⟩
  · rintro C ⟨hC, -, haC⟩
    ext x
    exact ⟨fun hx => ⟨hC.connected a haC x hx, hC.connected x hx a haC⟩,
      fun hx => hC.maximal x ⟨a, haC, hx.2⟩ ⟨a, haC, hx.1⟩⟩

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

open PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The order of the depth tail along all depths, aperiodic leading classes.** `Q` is a proper law
and `R` a rule of own rate `0 < σ < 1` and own height `k + 1` whose leading classes are aperiodic:
the probability of a node at depth `n` over `n ^ k σ ^ n` has a positive limit. -/
theorem tendsto_depthMass_div_pow_of_aperiodic (hQ : G.IsProperLaw Q) {R : V}
    (hσ0 : 0 < ownRate (G.meanMatrix Q) R) (hσ1 : ownRate (G.meanMatrix Q) R < 1)
    (hap : IsLeadingPeriodMultiple (G.meanMatrix Q) R 1) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
          ((n : ℝ) ^ (ownHeight (G.meanMatrix Q) R - 1) * ownRate (G.meanMatrix Q) R ^ n)) atTop
      (𝓝 c) := by
  obtain ⟨-, -, h⟩ := depthMass_order_of_ownRate_lt_one hQ hσ1
  obtain ⟨k, hk, -, h⟩ := h hσ0
  obtain ⟨c, hc, hlim⟩ := h 1 one_pos ((isLeadingPeriodMultiple_iff
    (G.offspringSystem Q hQ.1).meanMatrix_nonneg hσ0 one_pos).1 hap) 0
  refine ⟨c, hc, ?_⟩
  simpa only [hk, one_mul, add_zero, Nat.add_sub_cancel] using hlim

/-- **The order of the depth tail along all depths at critical height zero, at every proper law**,
on the derivations that finish: `R` has critical height zero under `Q`, and own rate `σ > 0` in the
mean matrix of the rows conditioned on finishing, and its leading classes there are aperiodic. The
probability that the derivation finishes and has a node at depth `n`, over `n ^ (d - 1) σ ^ n` with
`d` the own height, has a positive limit. -/
theorem tendsto_depthMass_div_pow_of_criticalHeight_eq_zero (hQ : G.IsProperLaw Q) {R : V}
    (hR : G.criticalHeight Q R = 0) (hσ0 : 0 < ownRate (G.meanMatrix (G.extinctionDualRows Q)) R)
    (hap : IsLeadingPeriodMultiple (G.meanMatrix (G.extinctionDualRows Q)) R 1) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
          ((n : ℝ) ^ (ownHeight (G.meanMatrix (G.extinctionDualRows Q)) R - 1) *
            ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ n)) atTop (𝓝 c) := by
  obtain ⟨-, -, h⟩ := depthMass_order_of_criticalHeight_eq_zero hQ hR
  obtain ⟨k, hk, -, h⟩ := h hσ0
  obtain ⟨c, hc, hlim⟩ := h 1 one_pos ((isLeadingPeriodMultiple_iff
    (meanMatrix_extinctionDualRows_nonneg hQ) hσ0 one_pos).1 hap) 0
  refine ⟨c, hc, ?_⟩
  simpa only [hk, one_mul, add_zero, Nat.add_sub_cancel] using hlim

end PricedGrammars.Skeleton
