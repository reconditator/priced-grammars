/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ClosedShareProductiveSupport
public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.StructureChange.KeptRestriction
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.NamedLawInstancesConditional

/-!
# The restriction along the support of a weight table

For a weight table `ω` on a skeleton and a start `r`, the
restriction along the support of `ω` (`Skeleton.restrictToKept` along `Skeleton.supportMask ω`)
keeps the rules reached from `r` through productions of positive weight whose every child can
finish, each with those productions. This module says when it is formed, what it keeps, that it
loses no derivation of positive weight, and that the table's named law on it is drawn by the
chart, with no hypothesis on the reached rules from which no derivation finishes.

## Main definitions

* `Skeleton.supportTable` — the table read on it.

## Main results

* `Skeleton.isMaskProductive_support_iff` — a rule derives within the support of `ω` exactly
  when its tree total is nonzero; otherwise (tree total zero) it
  does not derive within the support.
* `Skeleton.tsum_restrictToKept_support` — at a nonnegative table, sums over derivations weighted
  by any function of the size agree on the restriction and on the skeleton, from every kept rule.
* `Skeleton.treeTotal_supportTable` — for a table of any sign, the tree total of a kept
  rule is the same on the restriction and on the skeleton.
* `Skeleton.door_productiveSupport` — for a nonnegative table with nonzero tree total and finite
  size-weighted total at `r`: the restriction is formed, is
  productive and preconditioned; the table's named law on it is proper, strictly positive and
  subcritical, gives each derivation its weight over the tree total of the table at `r`, and at
  every positive charge exactly one share vector prices to it.
* `Skeleton.mem_productiveSupport_iff` — the rules kept are exactly those reached from `r` through
  productions of positive weight whose every child has a nonzero tree total (`CountFlow.UsedReaches`
  along that family).
* `Skeleton.keptReachSet_eq_reach_iff` — the restriction keeps every rule reached through positive
  weight exactly when every such rule has a nonzero tree total;
  `Skeleton.not_mem_productiveSupport_of_treeTotal_eq_zero` — a rule of tree total zero is never
  kept.
* `Skeleton.narrow_namedRows_iff` — at a nonnegative table, the restrictions along the support of
  `ω` and along the support of its named law are formed together, keep the same rules and the same
  productions at every kept rule, exactly when the tree total of `ω` at `r` is finite.

## Modeling decisions

* The restriction is `Skeleton.restrictToKept` along the plain family `Skeleton.supportMask ω` (the
  productions of positive weight), formed under the proof that `r` derives within that family; no
  masked skeleton is formed and no kept-set hypothesis is asked.
* "Kept" is read through `CountFlow.UsedReaches` along the kept productive mask, which needs no
  formation proof (`Skeleton.mem_keptReachSet` turns it into membership once formed).
* Tree totals and size-weighted totals are `NamedLaw.treeTotal` and `NamedLaw.sizeTotal`, in
  `ℝ≥0∞`; a nonzero tree total is the reading of "can finish within the support".

## Scope

* The tables here are nonnegative wherever sums over derivations of the real weight or named laws
  are read; the statements on the support and the tree totals of the table alone, among them
  `Skeleton.isMaskProductive_support_iff`, `Skeleton.mem_productiveSupport_iff` and the tree-total
  transfer `Skeleton.treeTotal_supportTable`, hold for a table of any sign, a tree total
  reading every weight through `ENNReal.ofReal`.
* A rule reached through positive weight with a nonzero tree total can still be left out of the
  restriction, when every path to it passes a production with a child from which no derivation
  finishes; `Skeleton.mem_productiveSupport_iff` is the exact statement, and
  `SupportRestrictionDropWitness.drop_witness` is a grammar with such a rule.
* The labelled copy and the draw law are not treated here.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw GrammarCoarsening

variable {W : Type*} [Fintype W] (H : Skeleton W)

/-! ### Deriving within the support is a nonzero tree total -/

/-- A rule deriving within the support of a weight table `ω` has a nonzero tree total. -/
theorem treeTotal_ne_zero_of_isMaskProductive (ω : H.ProdFun) {R : W}
    (h : H.IsMaskProductive (H.supportMask ω) R) : NamedLaw.treeTotal ω R ≠ 0 := by
  classical
  induction h with
  | @step R p hp hch ih =>
    rw [NamedLaw.treeTotal, ← TreeSystem.treeStep_treeTotal,
      TreeSystem.treeStep_apply _ _]
    intro h0
    rw [Finset.sum_eq_zero_iff] at h0
    have h1 := h0 p (Finset.mem_univ p)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact (ENNReal.ofReal_pos.2 ((H.mem_supportMask ω p).1 hp)).ne' h2
    · rw [Finset.prod_eq_zero_iff] at h2
      obtain ⟨S, -, hS⟩ := h2
      by_cases hm : H.mult R p S = 0
      · rw [hm, pow_zero] at hS
        exact one_ne_zero hS
      · exact ih S hm (pow_eq_zero_iff hm |>.1 hS)

/-- A rule of nonzero tree total derives within the support of a weight table `ω`. -/
theorem isMaskProductive_of_treeTotal_ne_zero (ω : H.ProdFun) {R : W}
    (hR : NamedLaw.treeTotal ω R ≠ 0) : H.IsMaskProductive (H.supportMask ω) R := by
  classical
  set w : ∀ T : W, H.Production T → ℝ≥0∞ := fun T p => ENNReal.ofReal (ω T p)
  have key : ∀ (n : ℕ) (R : W), TreeSystem.treeTotalAt w n R ≠ 0 →
      H.IsMaskProductive (H.supportMask ω) R := by
    intro n
    induction n with
    | zero =>
        intro R hR
        exact absurd (TreeSystem.treeTotalAt_zero w) hR
    | succ n ih =>
        intro R hR
        rw [TreeSystem.treeTotalAt_succ w,
          TreeSystem.treeStep_apply w _] at hR
        obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
        have hwp : w R p ≠ 0 := left_ne_zero_of_mul hp
        have hprod := right_ne_zero_of_mul hp
        rw [Finset.prod_ne_zero_iff] at hprod
        refine .step p ((H.mem_supportMask ω p).2 (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hwp)))
          fun S hS => ih S ?_
        intro h0
        exact hprod S (Finset.mem_univ S) (by rw [h0]; exact zero_pow hS)
  rw [NamedLaw.treeTotal, TreeSystem.treeTotal_eq_iSup_treeTotalAt] at hR
  obtain ⟨n, hn⟩ : ∃ n, TreeSystem.treeTotalAt w n R ≠ 0 := by
    by_contra hcon
    exact hR (ENNReal.iSup_eq_zero.2 fun n => not_not.1 fun h => hcon ⟨n, h⟩)
  exact key n R hn

/-- **A rule derives within the support of a table exactly when its tree total is nonzero**. -/
theorem isMaskProductive_support_iff (ω : H.ProdFun) (R : W) :
    H.IsMaskProductive (H.supportMask ω) R ↔ NamedLaw.treeTotal ω R ≠ 0 :=
  ⟨H.treeTotal_ne_zero_of_isMaskProductive ω, H.isMaskProductive_of_treeTotal_ne_zero ω⟩

/-! ### Derivations of positive weight live in the restriction -/

variable {H}

/-- **Sums over derivations are the same on the restriction along the support**: for a nonnegative
table, every kept rule `x` and any weight `g` of the size, the sum of `g` of the size times the
weight of the derivation is the same over the derivations of the restriction from `x` and over those
of the skeleton from `x`. Here the restriction is taken at a start that derives within the support.
-/
theorem tsum_restrictToKept_support (ω : H.ProdFun) (hω0 : ∀ T p, 0 ≤ ω T p)
    {r : W} (hr : H.IsMaskProductive (H.supportMask ω) r) (g : ℕ → ℝ≥0∞)
    (x : {R : W // R ∈ H.keptReachSet (H.supportMask ω) r hr}) :
    ∑' t : (H.restrictToKept (H.supportMask ω) r hr).Derivation x,
        g (nodeCount t) * ENNReal.ofReal (t.prob (H.keptProdFun (H.supportMask ω) r hr ω)) =
      ∑' τ : H.Derivation x.1, g (nodeCount τ) * ENNReal.ofReal (τ.prob ω) := by
  classical
  set c := H.restrictToKeptCoarsening (H.supportMask ω) r hr
  have hval : ∀ t : (H.restrictToKept (H.supportMask ω) r hr).Derivation x,
      g (nodeCount (c.forget x t)) * ENNReal.ofReal ((c.forget x t).prob ω) =
        g (nodeCount t) * ENNReal.ofReal (t.prob (H.keptProdFun (H.supportMask ω) r hr ω)) := by
    intro t
    have huses := Coarsening.uses_forget c x t
    rw [← Derivation.card_uses, ← Derivation.card_uses, huses, Multiset.card_map,
      Derivation.prob_eq, Derivation.prob_eq, huses, Multiset.map_map]
    rfl
  simp only [← hval]
  refine (H.injective_restrictToKeptCoarsening_forget _ r hr x).tsum_eq
    (f := fun τ : H.Derivation x.1 => g (nodeCount τ) * ENNReal.ofReal (τ.prob ω))
    fun (τ : H.Derivation x.1) hτ => ?_
  have hpos : τ.prob ω ≠ 0 := by
    intro h0
    exact hτ (by simp only [h0, ENNReal.ofReal_zero, mul_zero])
  exact H.exists_restrictToKeptCoarsening_forget_eq _ r hr τ x.2
    (uses_mem_keptProductiveMask_supportMask hω0 τ hpos)

/-! ### The restriction along the support, and the named law on it -/

/-- The table `ω` read on the restriction along its support. -/
noncomputable abbrev supportTable (ω : H.ProdFun) {r : W}
    (hr : H.IsMaskProductive (H.supportMask ω) r) : (productiveSupport ω r hr).ProdFun :=
  H.keptProdFun (H.supportMask ω) r hr ω

/-- A weight table is strictly positive on the restriction along its support. Here the restriction
is taken at a start that derives within the support. -/
theorem supportTable_pos (ω : H.ProdFun) {r : W} (hr : H.IsMaskProductive (H.supportMask ω) r)
    (T) (p : (productiveSupport ω r hr).Production T) : 0 < supportTable ω hr T p :=
  (H.mem_supportMask ω p.1).1 ((H.mem_keptProductiveMask _).1 p.2).1

/-- At a nonnegative table, the tree total of a kept rule is the same on the restriction along the
support and on the skeleton. Here the restriction is taken at a start that derives within the
support. -/
private theorem treeTotal_supportTable_of_nonneg (ω : H.ProdFun) (hω0 : ∀ T p, 0 ≤ ω T p)
    {r : W} (hr : H.IsMaskProductive (H.supportMask ω) r) (x) :
    NamedLaw.treeTotal (supportTable ω hr) x = NamedLaw.treeTotal ω x.1 := by
  have h := tsum_restrictToKept_support ω hω0 hr (fun _ => 1) x
  simp only [one_mul] at h
  rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _
    (fun T p => (supportTable_pos ω hr T p).le), NamedLaw.treeTotal,
    ← TreeSystem.tsum_ofReal_prob_eq_treeTotal ω hω0]
  exact h

/-- **The tree total of a kept rule is the same on the restriction along the support and on the
skeleton, for a table of any sign**: the tree total reads every weight through `ENNReal.ofReal`,
which sends a negative weight to `0`, as it sends the weight of a production outside the support.
Here the restriction is taken at a start that derives within the support. -/
theorem treeTotal_supportTable (ω : H.ProdFun) {r : W}
    (hr : H.IsMaskProductive (H.supportMask ω) r) (x) :
    NamedLaw.treeTotal (supportTable ω hr) x = NamedLaw.treeTotal ω x.1 := by
  classical
  set ω' : H.ProdFun := fun T p => max (ω T p) 0
  have hω' : ∀ T p, 0 ≤ ω' T p := fun T p => le_max_right _ _
  have hof : ∀ a : ℝ, ENNReal.ofReal (max a 0) = ENNReal.ofReal a := fun a => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have hmask : H.supportMask ω = H.supportMask ω' := by
    funext T
    ext p
    rw [H.mem_supportMask, H.mem_supportMask]
    exact ⟨fun h => lt_max_of_lt_left h, fun h => (lt_max_iff.1 h).resolve_right (lt_irrefl 0)⟩
  have key : ∀ (K : ∀ T, Finset (H.Production T)) (hK : K = H.supportMask ω')
      (hr : H.IsMaskProductive K r) (x : {R : W // R ∈ H.keptReachSet K r hr}),
      NamedLaw.treeTotal (H.keptProdFun K r hr ω) x = NamedLaw.treeTotal ω x.1 := by
    intro K hK hr x
    subst hK
    have h := treeTotal_supportTable_of_nonneg ω' hω' hr x
    have hl : NamedLaw.treeTotal (H.keptProdFun (H.supportMask ω') r hr ω) x =
        NamedLaw.treeTotal (H.keptProdFun (H.supportMask ω') r hr ω') x := by
      simp only [NamedLaw.treeTotal, keptProdFun, ω', hof]
    have hR : NamedLaw.treeTotal ω' x.1 = NamedLaw.treeTotal ω x.1 := by
      simp only [NamedLaw.treeTotal, ω', hof]
    rw [hl, h, hR]
  exact key _ hmask hr x

/-- At a nonnegative table, the size-weighted total of a kept rule is the same on the restriction
along the support and on the skeleton. Here the restriction is taken at a start that derives within
the support. -/
theorem sizeTotal_supportTable (ω : H.ProdFun) (hω0 : ∀ T p, 0 ≤ ω T p)
    {r : W} (hr : H.IsMaskProductive (H.supportMask ω) r) (x) :
    NamedLaw.sizeTotal (supportTable ω hr) x = NamedLaw.sizeTotal ω x.1 :=
  tsum_restrictToKept_support ω hω0 hr (fun n => (n : ℝ≥0∞)) x

/-- **The chart draws the named law of a table on the restriction along its support.** For a
nonnegative table with a nonzero tree total
and a finite size-weighted total at `r` (whatever rules of total zero it reaches through positive
weight): the restriction along the support is formed, it is
productive and preconditioned at its start; the table's named law there is proper, strictly
positive and subcritical, the tree total at the start is the table's tree total at `r` (finite),
each derivation gets its weight over that total, and at every positive charge exactly one share
vector prices to the named law. -/
theorem door_productiveSupport [DecidableEq W] (ω : H.ProdFun)
    (hω0 : ∀ T p, 0 ≤ ω T p) {r : W}
    (hZ : NamedLaw.treeTotal ω r ≠ 0) (hsize : NamedLaw.sizeTotal ω r ≠ ⊤) :
    ∃ hr : H.IsMaskProductive (H.supportMask ω) r,
      (productiveSupport ω r hr).Productive ∧
      (productiveSupport ω r hr).IsPreconditioned (H.keptStart _ r hr) ∧
      (productiveSupport ω r hr).IsProperLaw ((productiveSupport ω r hr).namedRows (supportTable ω
          hr)) ∧
      (productiveSupport ω r hr).IsPositiveLaw ((productiveSupport ω r hr).namedRows (supportTable ω
          hr)) ∧
      (productiveSupport ω r hr).IsSubcriticalLaw ((productiveSupport ω r hr).namedRows
          (supportTable ω hr)) ∧
      NamedLaw.treeTotal (supportTable ω hr) (H.keptStart _ r hr) = NamedLaw.treeTotal ω r ∧
      NamedLaw.treeTotal ω r ≠ ⊤ ∧
      (∀ t : (productiveSupport ω r hr).Derivation (H.keptStart _ r hr),
        t.prob ((productiveSupport ω r hr).namedRows (supportTable ω hr)) =
          t.prob (supportTable ω hr) / (NamedLaw.treeTotal ω r).toReal) ∧
      ∀ γ : (productiveSupport ω r hr).ProdFun, (productiveSupport ω r hr).IsPositiveCharge γ →
        ∃! m, (productiveSupport ω r hr).IsShareVector m ∧
          (productiveSupport ω r hr).chart γ m = (productiveSupport ω r hr).namedRows (supportTable
              ω hr) := by
  have hr := H.isMaskProductive_of_treeTotal_ne_zero ω hZ
  obtain ⟨hpre, hprod⟩ := restrictToKept_isPreconditioned_productive H _ hr
  have hpos := supportTable_pos ω hr
  have hZeq : NamedLaw.treeTotal (supportTable ω hr) (H.keptStart _ r hr) =
      NamedLaw.treeTotal ω r := treeTotal_supportTable ω hr (H.keptStart _ r hr)
  have hsizeL : NamedLaw.sizeTotal (supportTable ω hr) (H.keptStart _ r hr) ≠ ⊤ := by
    rw [sizeTotal_supportTable ω hω0 hr]
    exact hsize
  obtain ⟨hfin, hprob, hP, hposL, hsub, hγ, -⟩ :=
    NamedLaw.door hprod hpos (NamedLaw.door_of_start hprod hpre hpos hsizeL)
  refine ⟨hr, hprod, hpre, hP, hposL, hsub, hZeq, ?_, fun t => ?_, hγ⟩
  · rw [← hZeq]
    exact (hfin _).2
  · rw [hprob t, hZeq]

/-! ### What the restriction keeps -/

/-- **What the restriction along the support keeps**: exactly the rules reached from its start `r`
through productions of positive weight whose every child has a nonzero tree total. Here `r` derives
within the support. -/
theorem mem_productiveSupport_iff (ω : H.ProdFun) {r : W}
    (hr : H.IsMaskProductive (H.supportMask ω) r) (R : W) :
    R ∈ H.keptReachSet (H.supportMask ω) r hr ↔
      CountFlow.UsedReaches H (fun T q => 0 < ω T q ∧
        ∀ S, H.mult T q S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0) r R := by
  rw [H.mem_keptReachSet _ hr]
  have e : (fun T (q : H.Production T) => q ∈ H.keptProductiveMask (H.supportMask ω) T) =
      fun T q => 0 < ω T q ∧ ∀ S, H.mult T q S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0 := by
    funext T q
    rw [H.mem_keptProductiveMask, H.mem_supportMask]
    simp only [H.isMaskProductive_support_iff]
  rw [e]

/-- **A rule of tree total zero is never kept** by the restriction along the support. Here the
restriction is taken at a start that derives within the support. -/
theorem not_mem_productiveSupport_of_treeTotal_eq_zero (ω : H.ProdFun) {r : W}
    (hr : H.IsMaskProductive (H.supportMask ω) r) {R : W} (h0 : NamedLaw.treeTotal ω R = 0) :
    R ∉ H.keptReachSet (H.supportMask ω) r hr := fun hR =>
  H.treeTotal_ne_zero_of_isMaskProductive ω (H.isMaskProductive_of_mem_keptReachSet _ hr hR) h0

/-- When every rule reached from `r` through positive weight has a nonzero tree total, the
restriction along the support at the start `r` keeps every such rule. Here `r` derives within the
support. -/
theorem mem_productiveSupport_of_reach (ω : H.ProdFun) {r : W}
    (hr : H.IsMaskProductive (H.supportMask ω) r)
    (hall : ∀ R, CountFlow.UsedReaches H (fun T q => q ∈ H.supportMask ω T) r R →
      NamedLaw.treeTotal ω R ≠ 0)
    {R : W} (hR : CountFlow.UsedReaches H (fun T q => q ∈ H.supportMask ω T) r R) :
    R ∈ H.keptReachSet (H.supportMask ω) r hr := by
  rw [mem_productiveSupport_iff ω hr]
  induction hR with
  | refl => exact .refl
  | @step T S hT q hq hm ih =>
    refine .step ih q ⟨(H.mem_supportMask ω q).1 hq, fun S' hS' => hall S' ?_⟩ hm
    exact .step hT q hq hS'

/-- **The restriction along the support keeps every rule reached through positive weight exactly
when every such rule has a nonzero tree total**. Here the restriction is taken at a start that
derives within the support, and the rules are those reached from that start. -/
theorem keptReachSet_eq_reach_iff (ω : H.ProdFun) {r : W}
    (hr : H.IsMaskProductive (H.supportMask ω) r) :
    (∀ R, R ∈ H.keptReachSet (H.supportMask ω) r hr ↔
        CountFlow.UsedReaches H (fun T q => q ∈ H.supportMask ω T) r R) ↔
      ∀ R, CountFlow.UsedReaches H (fun T q => q ∈ H.supportMask ω T) r R →
        NamedLaw.treeTotal ω R ≠ 0 := by
  constructor
  · intro h R hR h0
    exact not_mem_productiveSupport_of_treeTotal_eq_zero ω hr h0 ((h R).2 hR)
  · intro hall R
    refine ⟨fun hR => ?_, mem_productiveSupport_of_reach ω hr hall⟩
    exact CountFlow.UsedReaches.mono (fun T q hq => ((H.mem_keptProductiveMask _).1 hq).1)
      ((H.mem_keptReachSet _ hr).1 hR)

/-! ### The restriction along the support of the named law -/

/-- A rule whose children all have finite tree totals has a finite tree total. -/
theorem treeTotal_ne_top_of_children {ω : H.ProdFun} {x : W}
    (h : ∀ p S, H.mult x p S ≠ 0 → NamedLaw.treeTotal ω S ≠ ⊤) :
    NamedLaw.treeTotal ω x ≠ ⊤ := by
  classical
  rw [NamedLaw.treeTotal, ← TreeSystem.treeStep_treeTotal,
    TreeSystem.treeStep_apply _ _]
  refine ENNReal.sum_ne_top.2 fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.prod_ne_top fun S _ => ?_)
  by_cases hm : H.mult x p S = 0
  · rw [hm, pow_zero]; exact ENNReal.one_ne_top
  · exact ENNReal.pow_ne_top (h p S hm)

/-- A production of positive weight whose children have nonzero tree totals, at a rule of finite
tree total, has children of finite tree total. -/
theorem treeTotal_ne_top_of_kept {ω : H.ProdFun} {x : W} (hx : NamedLaw.treeTotal ω x ≠ ⊤)
    {p : H.Production x} (hp : 0 < ω x p)
    (hch : ∀ S, H.mult x p S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0)
    {S : W} (hS : H.mult x p S ≠ 0) : NamedLaw.treeTotal ω S ≠ ⊤ := by
  classical
  intro hSt
  apply hx
  rw [NamedLaw.treeTotal, ← TreeSystem.treeStep_treeTotal,
    TreeSystem.treeStep_apply _ _, eq_top_iff]
  refine le_trans ?_ (Finset.single_le_sum (f := fun q => ENNReal.ofReal (ω x q) *
    ∏ U, TreeSystem.treeTotal (fun T p => ENNReal.ofReal (ω T p)) U ^ H.mult x q U)
    (fun _ _ => zero_le) (Finset.mem_univ p))
  have hprod : ∏ U, TreeSystem.treeTotal (fun T p => ENNReal.ofReal (ω T p)) U ^ H.mult x p U
      = ⊤ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S)]
    change NamedLaw.treeTotal ω S ^ _ * _ = ⊤
    rw [hSt, ENNReal.top_pow hS]
    refine ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun U _ => ?_)
    by_cases h : H.mult x p U = 0
    · rw [h, pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (hch U h)
  rw [hprod, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne']

/-- **Where the named law of a nonnegative table is positive**: at a production of positive
weight whose children have nonzero finite tree totals, at a rule of nonzero finite tree total. -/
theorem namedRows_pos_iff {ω : H.ProdFun} (hω0 : ∀ T p, 0 ≤ ω T p) {x : W}
    (p : H.Production x) :
    0 < H.namedRows ω x p ↔ 0 < ω x p ∧
      (∀ S, H.mult x p S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0 ∧ NamedLaw.treeTotal ω S ≠ ⊤) ∧
      NamedLaw.treeTotal ω x ≠ 0 ∧ NamedLaw.treeTotal ω x ≠ ⊤ := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne (hω0 x p) fun h0 => ?_,
      fun S hS => NamedLaw.treeTotal_ne_zero_ne_top_of_namedRows_pos hω0 h hS, ?_⟩
    · rw [NamedLaw.namedRows_apply_treeTotal ω hω0, ← h0, zero_mul, zero_div] at h
      exact lt_irrefl _ h
    · rw [NamedLaw.namedRows_apply_treeTotal ω hω0] at h
      refine ENNReal.toReal_ne_zero.1 fun h0 => ?_
      rw [h0, div_zero] at h
      exact lt_irrefl _ h
  · rintro ⟨hp, hS, h0, ht⟩
    exact NamedLaw.namedRows_pos hω0 hp hS h0 ht

/-- The kept productive mask along the support of a weight table: the productions of positive weight
whose every child has a nonzero tree total. -/
theorem mem_kept_iff (ω : H.ProdFun) {x : W} (p : H.Production x) :
    p ∈ H.keptProductiveMask (H.supportMask ω) x ↔
      0 < ω x p ∧ ∀ S, H.mult x p S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0 := by
  rw [H.mem_keptProductiveMask, H.mem_supportMask]
  simp only [H.isMaskProductive_support_iff]

/-- **A rule derives within the support of the named law of a nonnegative table exactly when its
tree total is nonzero and finite**. -/
theorem isMaskProductive_namedRows_iff {ω : H.ProdFun}
    (hω0 : ∀ T p, 0 ≤ ω T p) (x : W) :
    H.IsMaskProductive (H.supportMask (H.namedRows ω)) x ↔
      NamedLaw.treeTotal ω x ≠ 0 ∧ NamedLaw.treeTotal ω x ≠ ⊤ := by
  constructor
  · intro h
    cases h with
    | step p hp _ =>
      exact ((namedRows_pos_iff hω0 p).1 ((H.mem_supportMask _ p).1 hp)).2.2
  · rintro ⟨h0, ht⟩
    have key : ∀ y, H.IsMaskProductive (H.supportMask ω) y → NamedLaw.treeTotal ω y ≠ ⊤ →
        H.IsMaskProductive (H.supportMask (H.namedRows ω)) y := by
      intro y hy
      induction hy with
      | @step R p hp hch ih =>
        intro hRt
        have hp' : 0 < ω R p := (H.mem_supportMask ω p).1 hp
        have hch0 : ∀ S, H.mult R p S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0 := fun S hS =>
          H.treeTotal_ne_zero_of_isMaskProductive ω (hch S hS)
        have hcht : ∀ S, H.mult R p S ≠ 0 → NamedLaw.treeTotal ω S ≠ ⊤ := fun S hS =>
          treeTotal_ne_top_of_kept hRt hp' hch0 hS
        have hR0 : NamedLaw.treeTotal ω R ≠ 0 :=
          H.treeTotal_ne_zero_of_isMaskProductive ω (.step p hp hch)
        exact .step p ((H.mem_supportMask _ p).2 (NamedLaw.namedRows_pos hω0 hp'
          (fun S hS => ⟨hch0 S hS, hcht S hS⟩) hR0 hRt)) fun S hS => ih S hS (hcht S hS)
    exact key x (H.isMaskProductive_of_treeTotal_ne_zero ω h0) ht

/-- The kept productive mask along the support of the named law of a nonnegative table. -/
theorem mem_kept_namedRows_iff {ω : H.ProdFun} (hω0 : ∀ T p, 0 ≤ ω T p)
    {x : W} (p : H.Production x) :
    p ∈ H.keptProductiveMask (H.supportMask (H.namedRows ω)) x ↔
      0 < H.namedRows ω x p ∧
        ∀ S, H.mult x p S ≠ 0 → NamedLaw.treeTotal ω S ≠ 0 ∧ NamedLaw.treeTotal ω S ≠ ⊤ := by
  rw [H.mem_keptProductiveMask, H.mem_supportMask]
  simp only [isMaskProductive_namedRows_iff hω0]

/-- **At a rule of finite tree total the two kept masks agree**: the kept productive masks along
the support of a nonnegative table and along the support of its named law. -/
theorem mem_kept_iff_mem_kept_namedRows {ω : H.ProdFun}
    (hω0 : ∀ T p, 0 ≤ ω T p) {x : W} (hx : NamedLaw.treeTotal ω x ≠ ⊤) (p : H.Production x) :
    p ∈ H.keptProductiveMask (H.supportMask ω) x ↔
      p ∈ H.keptProductiveMask (H.supportMask (H.namedRows ω)) x := by
  rw [mem_kept_iff, mem_kept_namedRows_iff hω0]
  constructor
  · rintro ⟨hp, hch⟩
    have hcht := fun S hS => treeTotal_ne_top_of_kept hx hp hch (S := S) hS
    have hx0 : NamedLaw.treeTotal ω x ≠ 0 :=
      H.treeTotal_ne_zero_of_isMaskProductive ω (.step p ((H.mem_supportMask ω p).2 hp)
        fun S hS => H.isMaskProductive_of_treeTotal_ne_zero ω (hch S hS))
    have hS : ∀ S, H.mult x p S ≠ 0 →
        NamedLaw.treeTotal ω S ≠ 0 ∧ NamedLaw.treeTotal ω S ≠ ⊤ :=
      fun S hS => ⟨hch S hS, hcht S hS⟩
    exact ⟨NamedLaw.namedRows_pos hω0 hp hS hx0 hx, hS⟩
  · rintro ⟨hp, hch⟩
    exact ⟨((namedRows_pos_iff hω0 p).1 hp).1, fun S hS => (hch S hS).1⟩

/-- **The restriction along the support of a table is the restriction along the support of its
named law, exactly at a finite tree total.** For a
nonnegative table `ω` and a rule `r`: the restrictions along the support of `ω` and along
the support of its named law are formed together, keep the same rules from `r` and keep the same
productions at every kept rule, if and only if the tree total of `ω` at `r` is finite. -/
theorem narrow_namedRows_iff (ω : H.ProdFun) (hω0 : ∀ T p, 0 ≤ ω T p)
    (r : W) :
    ((H.IsMaskProductive (H.supportMask ω) r ↔
        H.IsMaskProductive (H.supportMask (H.namedRows ω)) r) ∧
      (∀ x, CountFlow.UsedReaches H
          (fun T q => q ∈ H.keptProductiveMask (H.supportMask ω) T) r x ↔
        CountFlow.UsedReaches H
          (fun T q => q ∈ H.keptProductiveMask (H.supportMask (H.namedRows ω)) T) r x) ∧
      ∀ x, CountFlow.UsedReaches H
          (fun T q => q ∈ H.keptProductiveMask (H.supportMask ω) T) r x →
        ∀ p : H.Production x, p ∈ H.keptProductiveMask (H.supportMask ω) x ↔
          p ∈ H.keptProductiveMask (H.supportMask (H.namedRows ω)) x) ↔
    NamedLaw.treeTotal ω r ≠ ⊤ := by
  constructor
  · rintro ⟨hgen, -, -⟩ htop
    have hK : H.IsMaskProductive (H.supportMask ω) r :=
      H.isMaskProductive_of_treeTotal_ne_zero ω (by rw [htop]; exact ENNReal.top_ne_zero)
    exact ((isMaskProductive_namedRows_iff hω0 r).1 (hgen.1 hK)).2 htop
  · intro hr
    have hfin : ∀ x, CountFlow.UsedReaches H
        (fun T q => q ∈ H.keptProductiveMask (H.supportMask ω) T) r x →
          NamedLaw.treeTotal ω x ≠ ⊤ := by
      intro x hx
      induction hx with
      | refl => exact hr
      | @step T S _ q hq hm ih =>
        have h := (mem_kept_iff ω q).1 hq
        exact treeTotal_ne_top_of_kept ih h.1 h.2 hm
    have hfin' : ∀ x, CountFlow.UsedReaches H
        (fun T q => q ∈ H.keptProductiveMask (H.supportMask (H.namedRows ω)) T) r x →
          NamedLaw.treeTotal ω x ≠ ⊤ := by
      intro x hx
      induction hx with
      | refl => exact hr
      | @step T S _ q hq hm _ =>
        exact (((mem_kept_namedRows_iff hω0 q).1 hq).2 S hm).2
    refine ⟨?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
      fun x hx p => mem_kept_iff_mem_kept_namedRows hω0 (hfin x hx) p⟩
    · rw [H.isMaskProductive_support_iff, isMaskProductive_namedRows_iff hω0]
      exact ⟨fun h => ⟨h, hr⟩, fun h => h.1⟩
    · induction hx with
      | refl => exact .refl
      | @step T S hT q hq hm ih =>
        exact .step ih q ((mem_kept_iff_mem_kept_namedRows hω0 (hfin T hT) q).1 hq) hm
    · induction hx with
      | refl => exact .refl
      | @step T S hT q hq hm ih =>
        exact .step ih q ((mem_kept_iff_mem_kept_namedRows hω0 (hfin' T hT) q).2 hq) hm

end Skeleton

end PricedGrammars
