/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStaySegments
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.ForcedEntryDetour
import PricedGrammars.Sweep.Laps.ForcedStayRoundsAnyWidth
import PricedGrammars.Sweep.Laps.LapsAtomBound
import PricedGrammars.Sweep.Laps.LapsEntryCutLaw
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# The heaviest forced mass on a cyclic component whose stays leave no choice

Fix a grammar `G`, a proper subcritical law `P` and a cyclic component `C` in which every forced
stay is determined: each rule of `C` has one stay, with one child inside `C`
(`Laps.IsNoChoice`). Forcing a minimum on such a component does not make the derivations share the
mass of the stays among themselves, since there is nothing to choose inside `C`. Whether the
heaviest mass then keeps a floor as the minimum grows is decided by the children the stays have
outside `C`:

* if every such child has a derivation of probability one, in particular if there is none, some
  derivation keeps a fixed positive mass at every minimum;
* if one of them has no derivation of probability one, each lap around `C` multiplies the mass by
  the heaviest derivation of that child, which is below one, and the heaviest mass falls
  geometrically in the minimum.

## Main definitions

* `Laps.DecoratedSkeleton.minimumOn G C m` — the setting with minimum `m` on `C`, minimum `0`
  elsewhere, width one everywhere and the switch off.

## Main results

* `Laps.DecoratedSkeleton.exists_pos_forall_exists_le_forcedLaw_minimumOn_iff` — on a no-choice
  component, one positive floor serves the heaviest mass from every rule of `C` at every minimum
  exactly when every reference of a stay of `C` to a rule outside `C` has a derivation of
  probability one.
* `Laps.DecoratedSkeleton.exists_pos_forall_exists_le_forcedLaw_singleton` — under the same
  condition on the references of the stays, the floor `κ / W` at every setting forcing no other
  cyclic component reachable from `C` (each has minimum `0` and width one), `W` the width of `C`;
  `Laps.DecoratedSkeleton.exists_pos_forall_exists_enters_le_forcedLaw_singleton` — under that
  condition again, a floor for each width of `C` from every start that reaches `C`, for derivations
  that enter `C`, when no other component is forced and `P` is strictly positive.
* `Laps.DecoratedSkeleton.exists_isCyclicExitRule_forall_exists_le_forcedLaw_singleton` — the
  mechanism, at every setting that gives each reference of a stay of `C` to a rule outside `C` a
  derivation of entry average one: some exit rule `γ` of `C` is such that every derivation from `γ`
  is continued upwards by forced stays to one from `R ∈ C` whose forced mass is at least its spent
  mass over the width.
* `Laps.DecoratedSkeleton.exists_lt_one_forall_forcedLaw_singleton_le_pow_of_isNoChoice` — the fall:
  a child of a stay outside `C` with no derivation of probability one gives `c < 1` and `n ≥ 1` with
  every derivation entering `C` of forced mass at most `c ^ (m / n)`, `m` the minimum of `C`, at
  every setting forcing no other cyclic component reachable from `C`.
* `Laps.DecoratedSkeleton.exists_pos_forall_exists_le_forcedLaw_minimumOn_iff_isRigid` — under a
  strictly positive law, the no-choice components that keep such a floor are the rigid ones.
* `Laps.DecoratedSkeleton.exists_pos_forall_exists_le_sum_entryFactor` — `P` proper and subcritical,
  every reference of a stay of `C` to a rule outside `C` having a derivation of probability one, at
  settings forcing no other cyclic component and of width `W` on `C`: from every rule, some
  derivation keeps a floor of entry average.
* `Laps.DecoratedSkeleton.forcedLaw_singleton_eq_prob_of_forall_rule` — with the switch off, or from
  a start in a cyclic component, a derivation meeting only rules of minimum `0` and width one keeps
  its probability under `P`, whatever is forced elsewhere.
* `Laps.DecoratedSkeleton.forcedLaw_singleton_le_one_sub_of_ne` — beside a derivation of forced mass
  at least `x`, every other has at most `1 − x`.
* `Laps.exists_pos_forall_prob_le` — a proper subcritical law has a heaviest derivation from every
  rule.

## Modeling decisions

* **The floor is per width.** A derivation entering `C` draws its count uniformly from
  `m, …, m + W − 1`, and the derivation followed here takes one of these counts; the floor is
  `κ / W` with `κ` free of `W`, `m`, the switch and the ranges of components `C` does not reach.
* **Probability one, not absence.** A child outside `C` with a derivation of probability one costs
  nothing, so the criterion is stated with it; a stay without children outside `C` satisfies it
  with nothing to check.
* **Exponent `m / n` is floor division**, `n` a bound on the stays in a row before the rule with the
  losing child is met.
* **JUNK VALUE.** `Laps.DecoratedSkeleton.minimumOn G C m` has minimum `0` everywhere when `C` is
  not a cyclic component.

## Scope

The floor and the fall are proved for no-choice components and a proper subcritical law `P`. The
numbers `κ`, `c` and `n` are shown to exist; no value is computed for them. The floor from every
start asks that no cyclic component other than `C` be forced; the floor and the fall from the rules
of `C` ask it only of the components reachable from `C`.

## Tags

decorated law, forced law, forced stay, no-choice component, heaviest derivation
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {C : Finset V}

/-! ### A heaviest derivation -/

/-- Nonnegative parts summing to one have a largest member, and it is positive. -/
theorem exists_pos_forall_le_of_tsum_ofReal_eq_one {ι : Type*} {f : ι → ℝ}
    (h : ∑' i, ENNReal.ofReal (f i) = 1) : ∃ i, 0 < f i ∧ ∀ j, f j ≤ f i := by
  obtain ⟨i₀, h₀⟩ : ∃ i, 0 < f i := by
    by_contra hc
    push Not at hc
    simp [ENNReal.ofReal_of_nonpos (hc _)] at h
  have hfin := ENNReal.finite_const_le_of_tsum_ne_top (a := fun i => ENNReal.ofReal (f i))
    (by rw [h]; exact ENNReal.one_ne_top) (ε := ENNReal.ofReal (f i₀))
    (ENNReal.ofReal_pos.2 h₀).ne'
  obtain ⟨i, -, hmax⟩ := Set.exists_max_image _ f hfin
    ⟨i₀, le_refl (ENNReal.ofReal (f i₀))⟩
  have hi0 : f i₀ ≤ f i := hmax i₀ (le_refl (ENNReal.ofReal (f i₀)))
  refine ⟨i, h₀.trans_le hi0, fun j => ?_⟩
  by_cases hj : f i₀ ≤ f j
  · exact hmax j (ENNReal.ofReal_le_ofReal hj)
  · linarith

/-- **A heaviest derivation exists** from every rule, and its probability is positive: `P` is a
proper subcritical law. -/
theorem exists_pos_forall_prob_le {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (R : V) :
    ∃ τ : G.Derivation R, 0 < τ.prob P ∧ ∀ τ' : G.Derivation R, τ'.prob P ≤ τ.prob P :=
  exists_pos_forall_le_of_tsum_ofReal_eq_one (tsum_ofReal_prob_eq_one hPp hPsub R)

namespace DecoratedSkeleton

variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-! ### One step down a no-choice component -/

/-- A child occurrence of a stay of a no-choice component, other than the one inside the component,
is outside the component. -/
theorem not_mem_of_ne_of_isNoChoice (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C) {S : V}
    (hS : S ∈ C) {q : G.Production S} {o₀ o : Σ U, Fin (G.mult S q U)} (ho₀ : o₀.1 ∈ C)
    (ho : o ≠ o₀) : o.1 ∉ C := fun h =>
  ho (eq_of_mem_of_inComponentChildren_le_one
    (inComponentChildren_le_one_of_isNoChoice hC hnc hS q) h ho₀)

/-- **A stay of a no-choice component**, at an exit rule with a positive count or at an exit-free
rule: the decoration sum is that of the child inside the component at the label the continuation
receives, times the entry averages of the children outside. Here `P` is proper. -/
theorem decorationMass_stay_of_isNoChoice (hPp : G.IsProperLaw P) (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C) {S : V} (hS : S ∈ C) {q : G.Production S}
    {o₀ : Σ U, Fin (G.mult S q U)} (ho₀ : o₀.1 ∈ C)
    (ch : ∀ U, Fin (G.mult S q U) → G.Derivation U) (v : σ.Label)
    (hv : IsExitFree G S ∨ (v.1 : ℕ) ≠ 0) :
    σ.decorationMass P (Derivation.node q ch) v =
      σ.decorationMass P (ch o₀.1 o₀.2) (σ.targetLabel S v) *
        ∏ o ∈ Finset.univ.erase o₀,
          ∑ w : σ.Label, σ.entryFactor o.1 w * σ.decorationMass P (ch o.1 o.2) w := by
  have hq : IsStay G S q :=
    isStay_of_mult_ne_zero hC hS (fun h => by have := o₀.2.isLt; omega) ho₀
  have hkeep : keepRow (P S) (σ.keptSet S v) q = 1 := by
    by_cases hf : IsExitFree G S
    · have h1 := hPp.2 S
      rw [Fintype.sum_eq_single q fun p hp => absurd ((hnc S hS).1.unique
        (by by_contra h; exact hf.2 ⟨p, h⟩) hq) hp] at h1
      rw [keepRow_keptSet_of_isExitFree hPp hf, h1]
    · have hg : IsCyclicExitRule G S := by
        refine ⟨(component_eq_and_not_isAcyclicComponent hC hS).2, ?_⟩
        by_contra h
        exact hf ⟨(component_eq_and_not_isAcyclicComponent hC hS).2, h⟩
      rw [keepRow_keptSet_of_isCyclicExitRule hg (hv.resolve_left hf), stayRow_eq_one_of_isNoChoice
          hnc hS hq]
  rw [decorationMass_node_of_labelFactor_eq v q ch
    (fun o w => if o.1 ∈ C then labelWindow false (σ.target S v) 1 w else σ.entryFactor o.1 w)
    (labelFactor_eq_prod_of_inComponentChildren_le_one hC hS v q
      (inComponentChildren_le_one_of_isNoChoice hC hnc hS q)), hkeep, one_mul,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ o₀)]
  congr 1
  · simp_rw [if_pos ho₀]
    exact sum_labelWindow_one_mul _ _
  · refine Finset.prod_congr rfl fun o ho => ?_
    simp_rw [if_neg (not_mem_of_ne_of_isNoChoice hC hnc hS ho₀ (Finset.ne_of_mem_erase ho))]

/-- The entry average of a decoration sum is nonnegative, for a nonnegative `P`. -/
theorem sum_entryFactor_mul_nonneg (hP : ∀ R p, 0 ≤ P R p) {U : V} (d : G.Derivation U) :
    0 ≤ ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P d w :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (labelWindow_nonneg _ _ _ _) (decorationMass_nonneg hP _ _)

/-- The entry average of a decoration sum is at most one, for a proper `P`. -/
theorem sum_entryFactor_mul_le_one (hPp : G.IsProperLaw P) {U : V} (d : G.Derivation U) :
    ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P d w ≤ 1 :=
  sum_mul_le_of_ne_zero _ _ (fun _ => labelWindow_nonneg _ _ _ _)
    (sum_labelWindow _ (σ.entryWidth_pos U) (σ.entryMin_add_entryWidth_le U))
    fun _ _ => decorationMass_le_one hPp _ _

/-- **A stay passes a derivation on without loss**: at an exit rule with a positive count or at an
exit-free rule of a no-choice component, when every reference of the stay outside the component has
a derivation of entry average one, every derivation of the child inside the component extends to
one of the rule with the same decoration sum. Here `P` is proper and subcritical. -/
theorem exists_decorationMass_stay_eq (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C) {S T : V} (hS : S ∈ C) {q : G.Production S}
    (hside : ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P d w = 1)
    (hT : G.mult S q T ≠ 0) (hTC : T ∈ C) (v : σ.Label)
    (hv : IsExitFree G S ∨ (v.1 : ℕ) ≠ 0) (d : G.Derivation T) :
    ∃ τ : G.Derivation S, σ.decorationMass P τ v = σ.decorationMass P d (σ.targetLabel S v) := by
  classical
  set o₀ : Σ U, Fin (G.mult S q U) := ⟨T, ⟨0, Nat.pos_of_ne_zero hT⟩⟩ with ho₀
  have he : ∀ o : Σ U, Fin (G.mult S q U), ∃ e : G.Derivation o.1, o.1 ∉ C →
      ∑ w : σ.Label, σ.entryFactor o.1 w * σ.decorationMass P e w = 1 := by
    intro o
    by_cases ho : o.1 ∈ C
    · obtain ⟨e⟩ := nonempty_derivation_of_isSubcriticalLaw hPp hPsub o.1
      exact ⟨e, fun h => absurd ho h⟩
    · obtain ⟨e, h⟩ := hside o.1 ho (fun h => by have := o.2.isLt; omega)
      exact ⟨e, fun _ => h⟩
  choose e he using he
  refine ⟨.node q fun U k => Function.update e o₀ d ⟨U, k⟩, ?_⟩
  rw [decorationMass_stay_of_isNoChoice hPp hC hnc hS (o₀ := o₀) hTC _ v hv]
  have h0 : Function.update e o₀ d ⟨o₀.1, o₀.2⟩ = d := Function.update_self _ _ _
  rw [h0, Finset.prod_eq_one, mul_one]
  intro o ho
  have hne := Finset.ne_of_mem_erase ho
  have h1 : Function.update e o₀ d ⟨o.1, o.2⟩ = e o := Function.update_of_ne hne _ _
  rw [h1]
  exact he o (not_mem_of_ne_of_isNoChoice hC hnc hS (o₀ := o₀) hTC hne)

/-- At an exit-free rule the continuation receives the parent's label, the bit being off. -/
theorem targetLabel_of_isExitFree {S : V} (hf : IsExitFree G S) {v : σ.Label} (hv : v.2 = false) :
    σ.targetLabel S v = v := by
  refine Prod.ext (Fin.ext ?_) hv.symm
  change σ.target S v = v.1
  unfold target
  rw [if_neg hf.2]

/-- **The forced stays of a no-choice component lose no mass** when every reference of a stay
outside the component has a derivation of entry average one: from a rule `S` of the component at
count `k` with the bit off, some exit rule `γ` of it is such that every derivation from `γ` extends
to one from `S` whose decoration sum at the count `k` is its own at the spent label. Here `P` is
proper and subcritical and the setting is arbitrary. -/
theorem exists_isCyclicExitRule_forall_exists_decorationMass_eq (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C)
    (hside : ∀ S ∈ C, ∀ q : G.Production S, IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P d w = 1)
    (k : ℕ) : ∀ {S : V}, S ∈ C → ∀ v : σ.Label, v.2 = false → (v.1 : ℕ) = k →
      ∃ γ ∈ C, IsCyclicExitRule G γ ∧ ∀ d : G.Derivation γ, ∃ τ : G.Derivation S,
        σ.decorationMass P τ v = σ.decorationMass P d ((0 : Fin (σ.bound + 1)), false) := by
  induction k with
  | zero =>
    intro S hS v hv hk
    obtain rfl : v = ((0 : Fin (σ.bound + 1)), false) := Prod.ext (Fin.ext hk) hv
    obtain ⟨τ⟩ := nonempty_derivation_of_isSubcriticalLaw hPp hPsub S
    obtain ⟨w⟩ := ExitRuleWalk.nonempty_of_isProductive hC (G.isProductive_of_derivation τ) hS
    clear τ
    induction w with
    | arrive _ hg => exact ⟨_, hS, hg, fun d => ⟨d, rfl⟩⟩
    | @step S _ hf q T hT w ih =>
      obtain ⟨γ, hγ, hg, h⟩ := ih w.mem
      refine ⟨γ, hγ, hg, fun d => ?_⟩
      obtain ⟨τ', hτ'⟩ := h d
      obtain ⟨τ, hτ⟩ := exists_decorationMass_stay_eq (σ := σ) hPp hPsub hC hnc hS
        (hside S hS q (isStay_of_mult_ne_zero hC hS hT w.mem)) hT w.mem
        ((0 : Fin (σ.bound + 1)), false) (Or.inl hf) τ'
      exact ⟨τ, by rw [hτ, targetLabel_of_isExitFree hf rfl, hτ']⟩
  | succ k IH =>
    intro S hS v hv hk
    obtain ⟨τ⟩ := nonempty_derivation_of_isSubcriticalLaw hPp hPsub S
    obtain ⟨w⟩ := ExitRuleWalk.nonempty_of_isProductive hC (G.isProductive_of_derivation τ) hS
    clear τ
    induction w with
    | @arrive S _ hg =>
      obtain ⟨q, T, hTC, hT⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hS
      have ht : ((σ.targetLabel S v).1 : ℕ) = k := by
        change σ.target S v = k
        unfold target
        rw [if_pos hg.2]
        omega
      obtain ⟨γ, hγ, hg', h⟩ := IH hTC (σ.targetLabel S v) rfl ht
      refine ⟨γ, hγ, hg', fun d => ?_⟩
      obtain ⟨τ', hτ'⟩ := h d
      obtain ⟨τ, hτ⟩ := exists_decorationMass_stay_eq (σ := σ) hPp hPsub hC hnc hS
        (hside S hS q (isStay_of_mult_ne_zero hC hS hT hTC)) hT hTC v (Or.inr (by omega)) τ'
      exact ⟨τ, by rw [hτ, hτ']⟩
    | @step S _ hf q T hT w ih =>
      obtain ⟨γ, hγ, hg, h⟩ := ih w.mem
      refine ⟨γ, hγ, hg, fun d => ?_⟩
      obtain ⟨τ', hτ'⟩ := h d
      obtain ⟨τ, hτ⟩ := exists_decorationMass_stay_eq (σ := σ) hPp hPsub hC hnc hS
        (hside S hS q (isStay_of_mult_ne_zero hC hS hT w.mem)) hT w.mem v (Or.inl hf) τ'
      exact ⟨τ, by rw [hτ, targetLabel_of_isExitFree hf hv, hτ']⟩

/-- A rule of a cyclic component has the width of the component. -/
theorem entryWidth_of_mem (hC : C ∈ cycComponents G) {U : V} (hU : U ∈ C) :
    σ.entryWidth U = σ.width ⟨C, hC⟩ := by
  obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hU
  unfold entryWidth
  rw [dif_neg hnac, show cycComponentOf G hnac = ⟨C, hC⟩ from Subtype.ext hcomp]

/-- **Some derivation of a no-choice component keeps the mass of an exit**, in entry averages: with
minimum and width of `C` arbitrary, some exit rule `γ` of `C` is such that every derivation `d` from
`γ` gives one from `S ∈ C` of entry average at least the spent decoration sum of `d` over the width
of `C`. Here `P` is proper and subcritical, and every reference of a stay of `C` to a rule outside
`C` has a derivation of entry average one. -/
theorem exists_isCyclicExitRule_forall_exists_le_entryAverage (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C)
    (hside : ∀ S ∈ C, ∀ q : G.Production S, IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P d w = 1)
    {S : V} (hS : S ∈ C) :
    ∃ γ ∈ C, IsCyclicExitRule G γ ∧ ∀ d : G.Derivation γ, ∃ τ : G.Derivation S,
      σ.decorationMass P d ((0 : Fin (σ.bound + 1)), false) / σ.width ⟨C, hC⟩ ≤
        ∑ w : σ.Label, σ.entryFactor S w * σ.decorationMass P τ w := by
  have hlt : σ.minimum ⟨C, hC⟩ < σ.bound + 1 := by
    have := σ.minimum_add_width_le ⟨C, hC⟩
    have := σ.width_pos ⟨C, hC⟩
    omega
  obtain ⟨γ, hγ, hg, h⟩ := exists_isCyclicExitRule_forall_exists_decorationMass_eq hPp hPsub hC hnc
      hside
    (σ.minimum ⟨C, hC⟩) hS (⟨σ.minimum ⟨C, hC⟩, hlt⟩, false) rfl rfl
  refine ⟨γ, hγ, hg, fun d => ?_⟩
  obtain ⟨τ, hτ⟩ := h d
  refine ⟨τ, le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun w : σ.Label =>
    σ.entryFactor S w * σ.decorationMass P τ w) (fun w _ => mul_nonneg (labelWindow_nonneg _ _ _ _)
      (decorationMass_nonneg hPp.1 _ _)) (Finset.mem_univ (⟨σ.minimum ⟨C, hC⟩, hlt⟩, false)))⟩
  rw [hτ, entryFactor, entryMin_of_mem hC rfl hS, entryWidth_of_mem hC hS, labelWindow,
    if_pos ⟨rfl, le_rfl, by have := σ.width_pos ⟨C, hC⟩; simp only; omega⟩, div_eq_inv_mul]

/-- **On a no-choice component the forced stays move no mass, at every setting.** Let `C` be a
no-choice cyclic component, `P` a proper subcritical law, and `σ` a setting at which every
reference of a stay of `C` to a rule outside `C` has a derivation of entry average one (there is
nothing to ask when no stay of `C` has a child outside `C`). Then from every `R ∈ C` some exit rule
`γ` of `C` is such that every derivation `d` from `γ` gives a derivation from `R` of forced mass at
least the mass `d` has once the forced stays are done, over the width of `C`. -/
theorem exists_isCyclicExitRule_forall_exists_le_forcedLaw_singleton (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C)
    (hside : ∀ S ∈ C, ∀ q : G.Production S, IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P d w = 1)
    {R : V} (hR : R ∈ C) :
    ∃ γ ∈ C, IsCyclicExitRule G γ ∧ ∀ d : G.Derivation γ, ∃ τ : G.Derivation R,
      ENNReal.ofReal (σ.decorationMass P d ((0 : Fin (σ.bound + 1)), false) / σ.width ⟨C, hC⟩) ≤
        σ.forcedLaw P hPp R {τ} := by
  obtain ⟨γ, hγ, hg, h⟩ := exists_isCyclicExitRule_forall_exists_le_entryAverage hPp hPsub hC hnc
      hside hR
  refine ⟨γ, hγ, hg, fun d => ?_⟩
  obtain ⟨τ, hτ⟩ := h d
  refine ⟨τ, ?_⟩
  rw [← ofReal_sum_entryFactor_mul_decorationMass hPp hPsub
    (component_eq_and_not_isAcyclicComponent hC hR).2]
  exact ENNReal.ofReal_le_ofReal hτ

/-! ### Nothing forced below the component -/

/-- When every other cyclic component reachable from `C` has minimum `0` and width one, every entry
met below a rule of `C` has the window `{0}`. -/
theorem entries_spent_of_below (hC : C ∈ cycComponents G)
    (hbelow : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1)
    {S : V} (hS : S ∈ C) : ∀ S' U, Relation.ReflTransGen (Refs G) S S' → Refs G S' U →
      U ∉ component G S' → σ.entryMin U = 0 ∧ σ.entryWidth U = 1 := by
  intro S' U hSS' hS'U hU
  have hUC : U ∉ C := fun hUC => hU (by
    have hS'C : S' ∈ C := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hSS' with h | h
      · exact h ▸ hS
      · obtain ⟨T, -, rfl⟩ := (mem_cycComponents G C).1 hC
        exact mem_component_of_reach_of_reach G hS hUC h (Relation.TransGen.single hS'U)
    rw [(component_eq_and_not_isAcyclicComponent hC hS'C).1]
    exact hUC)
  unfold entryMin entryWidth
  by_cases hac : IsAcyclicComponent G U
  · rw [dif_pos hac, dif_pos hac]
    exact ⟨rfl, rfl⟩
  · rw [dif_neg hac, dif_neg hac]
    refine hbelow _ (fun heq => hUC ?_)
      ⟨S, hS, U, mem_component_self G U, Relation.TransGen.tail' hSS' hS'U⟩
    have h : component G U = C := congrArg Subtype.val heq
    exact h ▸ mem_component_self G U

/-- When nothing below `C` is forced (every other cyclic component reachable from `C` has minimum
`0` and width one), a derivation from a rule of `C` has its probability as decoration sum at the
spent label. Here `P` is proper. -/
theorem decorationMass_eq_prob_of_below (hPp : G.IsProperLaw P) (hC : C ∈ cycComponents G)
    (hbelow : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1)
    {S : V} (hS : S ∈ C) (d : G.Derivation S) :
    σ.decorationMass P d ((0 : Fin (σ.bound + 1)), false) = d.prob P :=
  decorationMass_eq_prob_of_entries_spent hPp d (entries_spent_of_below hC hbelow hS)

/-- When nothing below `C` is forced (every other cyclic component reachable from `C` has minimum
`0` and width one), a derivation of a rule outside `C` referenced from `C` has its probability as
entry average. Here `P` is proper. -/
theorem sum_entryFactor_mul_eq_prob_of_below (hPp : G.IsProperLaw P) (hC : C ∈ cycComponents G)
    (hbelow : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1)
    {S U : V} (hS : S ∈ C) (hU : U ∉ C) (hSU : Refs G S U) (d : G.Derivation U) :
    ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P d w = d.prob P := by
  have hsp := entries_spent_of_below (σ := σ) hC hbelow hS
  obtain ⟨h0, h1⟩ := hsp S U Relation.ReflTransGen.refl hSU
    (by rw [(component_eq_and_not_isAcyclicComponent hC hS).1]; exact hU)
  unfold entryFactor
  rw [h0, h1]
  refine (sum_labelWindow_one_mul (Nat.succ_pos _) _).trans ?_
  exact decorationMass_eq_prob_of_entries_spent hPp d fun S' U' h =>
    hsp S' U' (Relation.ReflTransGen.head hSU h)

/-- **One floor for every setting, in entry averages.** Let `C` be a no-choice cyclic component of
which every stay references, outside `C`, only rules with a derivation of probability one, and `P` a
proper subcritical law. Some `κ > 0` is such that at every setting forcing no other cyclic component
reachable from `C` (each has minimum `0` and width one), from every rule of `C` some derivation has
entry average at least `κ / W`, `W` the width of `C`. -/
theorem exists_pos_forall_exists_le_entryAverage (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C)
    (hside : ∀ S ∈ C, ∀ q : G.Production S, IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, d.prob P = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ σ : DecoratedSkeleton G,
      (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
        (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1) →
      ∀ R ∈ C, ∃ τ : G.Derivation R, κ / σ.width ⟨C, hC⟩ ≤
        ∑ w : σ.Label, σ.entryFactor R w * σ.decorationMass P τ w := by
  choose h hpos _ using fun R => exists_pos_forall_prob_le hPp hPsub R
  obtain ⟨S₀, -, hS₀⟩ := (mem_cycComponents G C).1 hC
  obtain ⟨γ₀, -, hmin⟩ := Finset.exists_min_image C (fun R => (h R).prob P)
    ⟨S₀, hS₀ ▸ mem_component_self G S₀⟩
  refine ⟨(h γ₀).prob P, hpos γ₀, fun σ hbelow R hR => ?_⟩
  obtain ⟨γ, hγ, -, H⟩ := exists_isCyclicExitRule_forall_exists_le_entryAverage (σ := σ) hPp hPsub
      hC hnc
    (fun S hS q hq U hU hSU => by
      obtain ⟨d, hd⟩ := hside S hS q hq U hU hSU
      exact ⟨d, by rw [sum_entryFactor_mul_eq_prob_of_below hPp hC hbelow hS hU ⟨q, hSU⟩, hd]⟩) hR
  obtain ⟨τ, hτ⟩ := H (h γ)
  refine ⟨τ, le_trans ?_ hτ⟩
  rw [decorationMass_eq_prob_of_below hPp hC hbelow hγ]
  gcongr
  exact hmin γ hγ

/-- **The heaviest mass keeps a floor at every minimum.** Let `C` be a no-choice cyclic component of
which every stay references, outside `C`, only rules with a derivation of probability one (no such
reference is the first case), and `P` a proper subcritical law. Some `κ > 0`, fixed by the grammar,
`C` and `P`, is such that at every setting forcing no other cyclic component reachable from `C`
(each has minimum `0` and width one), from every rule of `C` some derivation has forced mass at
least `κ / W`, `W` the width of `C`: the minimum of `C`, the ranges of the components `C` does not
reach and the switch are arbitrary. -/
theorem exists_pos_forall_exists_le_forcedLaw_singleton (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C)
    (hside : ∀ S ∈ C, ∀ q : G.Production S, IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, d.prob P = 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ σ : DecoratedSkeleton G,
      (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
        (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1) →
      ∀ R ∈ C, ∃ τ : G.Derivation R,
        ENNReal.ofReal (κ / σ.width ⟨C, hC⟩) ≤ σ.forcedLaw P hPp R {τ} := by
  obtain ⟨κ, hκ, H⟩ := exists_pos_forall_exists_le_entryAverage hPp hPsub hC hnc hside
  refine ⟨κ, hκ, fun σ hbelow R hR => ?_⟩
  obtain ⟨τ, hτ⟩ := H σ hbelow R hR
  refine ⟨τ, ?_⟩
  rw [← ofReal_sum_entryFactor_mul_decorationMass hPp hPsub
    (component_eq_and_not_isAcyclicComponent hC hR).2]
  exact ENNReal.ofReal_le_ofReal hτ

/-! ### The same floor from every start -/

/-- With minimum `0` and width one on every cyclic component but `C`, the entry average at a rule
outside `C` is the value at the spent label. -/
theorem sum_entryFactor_mul_of_not_mem (hC : C ∈ cycComponents G)
    (hother : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ → σ.minimum D = 0 ∧ σ.width D = 1) {U : V}
    (hU : U ∉ C) (g : σ.Label → ℝ) :
    ∑ w : σ.Label, σ.entryFactor U w * g w = g ((0 : Fin (σ.bound + 1)), false) := by
  have hw : σ.entryWidth U = 1 := by
    unfold entryWidth
    split_ifs with h
    · rfl
    · refine (hother _ fun heq => hU ?_).2
      have hc : component G U = C := congrArg Subtype.val heq
      exact hc ▸ mem_component_self G U
  unfold entryFactor
  rw [entryMin_of_not_mem hC (fun D hD => (hother D hD).1) hU, hw]
  exact sum_labelWindow_zero_one_mul false g

/-- **A node outside `C` at the spent label, from below**: with minimum `0` and width one on every
cyclic component but `C`, the decoration sum of a node over a rule outside `C` is at least the
probability of its production times positive lower bounds of its children's entry averages. Here `P`
is proper. -/
theorem mul_prod_le_decorationMass_node (hPp : G.IsProperLaw P) (hC : C ∈ cycComponents G)
    (hother : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ → σ.minimum D = 0 ∧ σ.width D = 1) {T : V}
    (hT : T ∉ C) (p : G.Production T) (ch : ∀ U, Fin (G.mult T p U) → G.Derivation U)
    {κ : (Σ U, Fin (G.mult T p U)) → ℝ} (hκ : ∀ o, 0 < κ o)
    (h : ∀ o : Σ U, Fin (G.mult T p U),
      κ o ≤ ∑ w : σ.Label, σ.entryFactor o.1 w * σ.decorationMass P (ch o.1 o.2) w) :
    P T p * ∏ o, κ o ≤
      σ.decorationMass P (Derivation.node p ch) ((0 : Fin (σ.bound + 1)), false) := by
  classical
  rw [decorationMass_node_of_spent hPp (by
    by_cases hT : IsAcyclicComponent G T
    · exact Or.inr ⟨hT, rfl⟩
    · exact Or.inl ⟨hT, rfl⟩)]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun o _ => (hκ o).le) fun o _ => ?_)
    (hPp.1 T p)
  by_cases hin : o.1 ∈ component G T ∧ ¬ IsAcyclicComponent G T
  · have hoC : o.1 ∉ C := fun hoC => hT (by
      have h1 := component_eq_of_mem G hin.1
      rw [(component_eq_and_not_isAcyclicComponent hC hoC).1] at h1
      exact h1 ▸ mem_component_self G T)
    refine (h o).trans_eq ?_
    rw [sum_entryFactor_mul_of_not_mem hC hother hoC]
    simp_rw [if_pos hin, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  · simp_rw [if_neg hin]
    exact h o

/-- **A node carrying the reach bit, from below**: at a rule `T` of an acyclic component and a
production `p` with a child occurrence `o₀` from which a cyclic component is reachable, the
decoration sum at the label `(0, true)` is at least the probability of `p`, over the number of
occurrences plus one, times positive lower bounds of the children's averages: `o₀` receives the bit
when it is acyclic, every other child is an entry. Here `P` is proper and strictly positive. -/
theorem mul_prod_le_decorationMass_node_bit (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    {T : V} (hT : IsAcyclicComponent G T) (p : G.Production T)
    {o₀ : Σ U, Fin (G.mult T p U)} (ho₀ : ¬ IsAcyclicBelow G o₀.1)
    (ch : ∀ U, Fin (G.mult T p U) → G.Derivation U)
    {κ : (Σ U, Fin (G.mult T p U)) → ℝ} (hκ : ∀ o, 0 < κ o)
    (h : ∀ o : Σ U, Fin (G.mult T p U), o ≠ o₀ ∨ ¬ IsAcyclicComponent G o.1 →
      κ o ≤ ∑ w : σ.Label, σ.entryFactor o.1 w * σ.decorationMass P (ch o.1 o.2) w)
    (h₀ : IsAcyclicComponent G o₀.1 →
      κ o₀ ≤ σ.decorationMass P (ch o₀.1 o₀.2) ((0 : Fin (σ.bound + 1)), true)) :
    P T p * ((Fintype.card (Option (Σ U, Fin (G.mult T p U))) : ℝ)⁻¹ * ∏ o, κ o) ≤
      σ.decorationMass P (Derivation.node p ch) ((0 : Fin (σ.bound + 1)), true) := by
  classical
  set v : σ.Label := ((0 : Fin (σ.bound + 1)), true) with hv
  have hm₀ : G.mult T p o₀.1 ≠ 0 := fun h => by have := o₀.2.isLt; omega
  have hTb : ¬ IsAcyclicBelow G T := fun hb => ho₀ fun S hS => hb S (by
    refine (mem_downClosure G T S).2 (Or.inr ?_)
    rcases (mem_downClosure G o₀.1 S).1 hS with rfl | hS
    · exact Relation.TransGen.single ⟨p, hm₀⟩
    · exact Relation.TransGen.head ⟨p, hm₀⟩ hS)
  have hkeep : P T p ≤ keepRow (P T) (σ.keptSet T v) p := by
    have hmem : p ∈ σ.keptSet T v := by
      unfold keptSet
      rw [if_neg (fun h => h.1 hT), if_pos ⟨hT, rfl, hTb⟩, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, o₀.1, hm₀, ho₀⟩
    have hpos : 0 < ∑ k ∈ σ.keptSet T v, P T k := Finset.sum_pos (fun k _ => hPpos T k) ⟨p, hmem⟩
    have hle : ∑ k ∈ σ.keptSet T v, P T k ≤ 1 := by
      rw [← hPp.2 T]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hPp.1 T k
    unfold keepRow
    rw [if_pos hmem, if_neg hpos.ne', le_div_iff₀ hpos]
    exact mul_le_of_le_one_right (hPp.1 T p) hle
  have hd : some o₀ ∈ σ.designations T v p := σ.mem_designations_some.2 (Or.inl ⟨hT, rfl, ho₀⟩)
  have hcard : (0 : ℝ) < ((σ.designations T v p).card : ℝ) := by
    exact_mod_cast (σ.designations_nonempty T v p).card_pos
  rw [decorationMass_node_eq_keepRow_mul]
  have hprod0 : 0 ≤ ∏ o, κ o := Finset.prod_nonneg fun o _ => (hκ o).le
  refine mul_le_mul hkeep (mul_le_mul (inv_anti₀ hcard ?_) ?_ hprod0 (inv_nonneg.2 hcard.le))
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hprod0) (keepRow_nonneg (hPp.1 T) _ _)
  · exact_mod_cast Finset.card_le_univ _
  · refine le_trans ?_ (Finset.single_le_sum (f := fun d => ∏ o : Σ U, Fin (G.mult T p U),
      ∑ w : σ.Label, σ.occFactor T v d o w * σ.decorationMass P (ch o.1 o.2) w)
      (fun d _ => Finset.prod_nonneg fun o _ => sum_occFactor_mul_nonneg hPp v ch d o) hd)
    refine Finset.prod_le_prod (fun o _ => (hκ o).le) fun o _ => ?_
    unfold occFactor
    simp_rw [if_pos hT]
    by_cases ho : some o₀ = some o ∧ IsAcyclicComponent G o.1
    · simp_rw [if_pos ho]
      obtain rfl : o₀ = o := Option.some.inj ho.1
      rw [sum_labelWindow_zero_one_mul]
      exact h₀ ho.2
    · simp_rw [if_neg ho]
      refine h o ?_
      by_contra hcon
      push Not at hcon
      exact ho ⟨by rw [hcon.1], hcon.2⟩

/-- **A floor for the entry average from every rule.** Let `P` be a proper
subcritical law and `C` a no-choice cyclic component of which every stay references, outside `C`,
only rules with a derivation of probability one. For every width `W` and every rule `U` some
`κ > 0` is such that at every setting of width `W` on `C`, minimum `0` and width one on every other
cyclic component, some derivation from `U` has entry average at least `κ`. -/
theorem exists_pos_forall_exists_le_sum_entryFactor (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C)
    (hside : ∀ S ∈ C, ∀ q : G.Production S, IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, d.prob P = 1)
    (W : ℕ) (U : V) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ σ : DecoratedSkeleton G, σ.width ⟨C, hC⟩ = W →
      (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ → σ.minimum D = 0 ∧ σ.width D = 1) →
      ∃ τ : G.Derivation U, κ ≤ ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P τ w := by
  classical
  obtain ⟨τ₀, hτ₀⟩ := exists_prob_pos hPp hPsub U
  induction τ₀ with
  | @node T p ch ih =>
    by_cases hT : T ∈ C
    · obtain ⟨κ, hκ, H⟩ := exists_pos_forall_exists_le_entryAverage hPp hPsub hC hnc hside
      refine ⟨κ / (W + 1), by positivity, fun σ hW hσ => ?_⟩
      obtain ⟨τ, hτ⟩ := H σ (fun D hD _ => hσ D hD) T hT
      refine ⟨τ, le_trans ?_ hτ⟩
      have hW0 : (0 : ℝ) < W := by exact_mod_cast hW ▸ σ.width_pos ⟨C, hC⟩
      rw [hW]
      gcongr
      linarith
    · rw [Derivation.prob_node] at hτ₀
      have hc : ∀ U k, 0 < (ch U k).prob P := fun U k =>
        (Derivation.prob_nonneg hPp.1 _).lt_of_ne' fun h0 => hτ₀.ne' (by
          rw [Finset.prod_eq_zero (Finset.mem_univ (⟨U, k⟩ : Σ U, Fin (G.mult T p U))) h0,
            mul_zero])
      have hp : 0 < P T p := (hPp.1 T p).lt_of_ne' fun h0 => hτ₀.ne' (by rw [h0, zero_mul])
      choose κ hκ H using fun o : Σ U, Fin (G.mult T p U) => ih o.1 o.2 (hc o.1 o.2)
      refine ⟨P T p * ∏ o, κ o, mul_pos hp (Finset.prod_pos fun o _ => hκ o),
        fun σ hW hσ => ?_⟩
      choose e he using fun o => H o σ hW hσ
      refine ⟨.node p fun U k => e ⟨U, k⟩, ?_⟩
      rw [sum_entryFactor_mul_of_not_mem hC hσ hT]
      exact mul_prod_le_decorationMass_node hPp hC hσ hT p _ hκ he

/-- Let `κ i ≤ f i (e i)`, and `k ≤ f i₀ t` in the case `i = i₀`. Then `κ` updated to `k` at `i₀`
is at `i` at most `f i` of `e` updated to `t` at `i₀`. -/
private theorem update_le_apply_update {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    {f : ∀ i, β i → ℝ} {κ : ι → ℝ} {e : ∀ i, β i} {i₀ i : ι} {k : ℝ} {t : β i₀}
    (h₀ : i = i₀ → k ≤ f i₀ t) (he : κ i ≤ f i (e i)) :
    Function.update κ i₀ k i ≤ f i (Function.update e i₀ t i) := by
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self, Function.update_self]
    exact h₀ rfl
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    exact he

/-- In the setting of `exists_pos_forall_exists_le_sum_entryFactor`, suppose that, if the rule
`U` is outside `C`, one `κ > 0` serves at every such setting an entering derivation from `U` by its
decoration mass at the spent label. Then one `κ > 0` serves at every such setting a derivation from
`U` that enters `C` by its entry average. -/
private theorem exists_pos_forall_exists_enters_le_sum_entryFactor (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C)
    (hside : ∀ S ∈ C, ∀ q : G.Production S, IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, d.prob P = 1)
    (W : ℕ) (U : V)
    (h : U ∉ C → ∃ κ : ℝ, 0 < κ ∧ ∀ σ : DecoratedSkeleton G, σ.width ⟨C, hC⟩ = W →
      (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ → σ.minimum D = 0 ∧ σ.width D = 1) →
      ∃ τ : G.Derivation U, (∃ n : DerivationNodes.Node τ, n.rule ∈ C) ∧
        κ ≤ σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ σ : DecoratedSkeleton G, σ.width ⟨C, hC⟩ = W →
      (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ → σ.minimum D = 0 ∧ σ.width D = 1) →
      ∃ τ : G.Derivation U, (∃ n : DerivationNodes.Node τ, n.rule ∈ C) ∧
        κ ≤ ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P τ w := by
  by_cases hUC : U ∈ C
  · obtain ⟨κ, hκ, H⟩ :=
      exists_pos_forall_exists_le_sum_entryFactor hPp hPsub hC hnc hside W U
    exact ⟨κ, hκ, fun σ hW hσ => (H σ hW hσ).imp fun τ hτ => ⟨⟨.root τ, hUC⟩, hτ⟩⟩
  · obtain ⟨κ, hκ, H⟩ := h hUC
    refine ⟨κ, hκ, fun σ hW hσ => (H σ hW hσ).imp fun τ hτ => ⟨hτ.1, ?_⟩⟩
    rw [sum_entryFactor_mul_of_not_mem hC hσ hUC]
    exact hτ.2

/-- In the setting of `exists_pos_forall_exists_le_sum_entryFactor`, with `P` strictly positive, let
`U` be a rule outside `C` that reaches a rule `R` of `C`, and `b` a position of the reach bit, with
`U` on an acyclic component when `b` is true. Some `κ > 0` is such that at every such setting some
derivation from `U` enters `C` and has decoration mass at least `κ` at the spent count with bit `b`.
-/
private theorem exists_pos_forall_exists_enters_le_decorationMass (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C)
    (hside : ∀ S ∈ C, ∀ q : G.Production S, IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, d.prob P = 1)
    {R : V} (hR : R ∈ C) (W : ℕ) (b : Bool) (U : V)
    (hUR : Relation.ReflTransGen (Refs G) U R) (hU : U ∉ C)
    (hb : b = true → IsAcyclicComponent G U) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ σ : DecoratedSkeleton G, σ.width ⟨C, hC⟩ = W →
      (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ → σ.minimum D = 0 ∧ σ.width D = 1) →
      ∃ τ : G.Derivation U, (∃ n : DerivationNodes.Node τ, n.rule ∈ C) ∧
        κ ≤ σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), b) := by
  classical
  choose κa hκa Ha using
    exists_pos_forall_exists_le_sum_entryFactor hPp hPsub hC hnc hside W
  induction hUR using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact absurd hR hU
  | @head T U hTU hUR ih =>
    have hT := hU
    clear hU
    obtain ⟨p, hp⟩ := hTU
    set o₀ : Σ U, Fin (G.mult T p U) := ⟨U, ⟨0, Nat.pos_of_ne_zero hp⟩⟩ with ho₀
    -- the child on the way, entered
    have hU := exists_pos_forall_exists_enters_le_sum_entryFactor hPp hPsub hC hnc hside
      W U fun hUC => ih false hUC (fun h => absurd h (by decide))
    have hκpos : ∀ κ : ℝ, 0 < κ → ∀ o, 0 < Function.update
        (fun o : Σ U, Fin (G.mult T p U) => κa o.1) o₀ κ o := by
      intro κ hκ o
      by_cases ho : o = o₀
      · rw [ho, Function.update_self]; exact hκ
      · rw [Function.update_of_ne ho]; exact hκa _
    have hnode : ∀ (e : ∀ o : Σ U, Fin (G.mult T p U), G.Derivation o.1) (τ₁ : G.Derivation U),
        (∃ n : DerivationNodes.Node τ₁, n.rule ∈ C) → ∃ n : DerivationNodes.Node
          (Derivation.node p fun U k => Function.update e o₀ τ₁ ⟨U, k⟩), n.rule ∈ C := by
      intro e τ₁ h
      have h' : ∃ n : DerivationNodes.Node (Function.update e o₀ τ₁ o₀), n.rule ∈ C := by
        rw [Function.update_self]
        exact h
      obtain ⟨n, hn⟩ := h'
      exact ⟨.child (ch := fun U k => Function.update e o₀ τ₁ ⟨U, k⟩) o₀.1 o₀.2 n, hn⟩
    cases b with
    | false =>
      obtain ⟨κ, hκ, H⟩ := hU
      refine ⟨P T p * ∏ o, Function.update (fun o : Σ U, Fin (G.mult T p U) => κa o.1) o₀ κ o,
        mul_pos (hPpos T p) (Finset.prod_pos fun o _ => hκpos κ hκ o), fun σ hW hσ => ?_⟩
      obtain ⟨τ₁, hn, hτ₁⟩ := H σ hW hσ
      choose e he using fun o : Σ U, Fin (G.mult T p U) => Ha o.1 σ hW hσ
      refine ⟨.node p fun U k => Function.update e o₀ τ₁ ⟨U, k⟩, hnode e τ₁ hn,
        mul_prod_le_decorationMass_node hPp hC hσ hT p _ (hκpos κ hκ) fun o => ?_⟩
      exact update_le_apply_update
        (f := fun (o : Σ U, Fin (G.mult T p U)) (τ : G.Derivation o.1) =>
          ∑ w : σ.Label, σ.entryFactor o.1 w * σ.decorationMass P τ w)
        (fun _ => hτ₁) (he o)
    | true =>
      have hTac := hb rfl
      have hUb : ¬ IsAcyclicBelow G U := fun h =>
        (component_eq_and_not_isAcyclicComponent hC hR).2 (h R ((mem_downClosure G U R).2
          ((Relation.reflTransGen_iff_eq_or_transGen.1 hUR).imp id id)))
      obtain ⟨κ, hκ, H⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ σ : DecoratedSkeleton G, σ.width ⟨C, hC⟩ = W →
          (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ → σ.minimum D = 0 ∧ σ.width D = 1) →
          ∃ τ : G.Derivation U, (∃ n : DerivationNodes.Node τ, n.rule ∈ C) ∧
            (¬ IsAcyclicComponent G U →
              κ ≤ ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P τ w) ∧
            (IsAcyclicComponent G U →
              κ ≤ σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), true)) := by
        by_cases hUac : IsAcyclicComponent G U
        · obtain ⟨κ, hκ, H⟩ := ih true
            (fun h => (component_eq_and_not_isAcyclicComponent hC h).2 hUac) (fun _ => hUac)
          exact ⟨κ, hκ, fun σ hW hσ => (H σ hW hσ).imp fun τ hτ =>
            ⟨hτ.1, fun h => absurd hUac h, fun _ => hτ.2⟩⟩
        · obtain ⟨κ, hκ, H⟩ := hU
          exact ⟨κ, hκ, fun σ hW hσ => (H σ hW hσ).imp fun τ hτ =>
            ⟨hτ.1, fun _ => hτ.2, fun h => absurd h hUac⟩⟩
      refine ⟨P T p * ((Fintype.card (Option (Σ U, Fin (G.mult T p U))) : ℝ)⁻¹ *
          ∏ o, Function.update (fun o : Σ U, Fin (G.mult T p U) => κa o.1) o₀ κ o),
        mul_pos (hPpos T p) (mul_pos (inv_pos.2 (by exact_mod_cast Fintype.card_pos))
          (Finset.prod_pos fun o _ => hκpos κ hκ o)), fun σ hW hσ => ?_⟩
      obtain ⟨τ₁, hn, hτ₁, hτ₁'⟩ := H σ hW hσ
      choose e he using fun o : Σ U, Fin (G.mult T p U) => Ha o.1 σ hW hσ
      refine ⟨.node p fun U k => Function.update e o₀ τ₁ ⟨U, k⟩, hnode e τ₁ hn,
        mul_prod_le_decorationMass_node_bit hPp hPpos hTac p (o₀ := o₀) hUb _ (hκpos κ hκ)
          (fun o h => ?_) fun h => ?_⟩
      · exact update_le_apply_update
          (f := fun (o : Σ U, Fin (G.mult T p U)) (τ : G.Derivation o.1) =>
            ∑ w : σ.Label, σ.entryFactor o.1 w * σ.decorationMass P τ w)
          (fun ho => hτ₁ (by subst ho; exact h.resolve_left (not_not.2 rfl))) (he o)
      · change _ ≤ σ.decorationMass P (Function.update e o₀ τ₁ o₀) _
        rw [Function.update_self, Function.update_self]
        exact hτ₁' h

/-- **The floor from every start.** Let `P` be a proper, strictly positive, subcritical law, `C` a
no-choice cyclic component reachable from the start `s` (or holding it) of which every stay
references, outside `C`, only rules with a derivation of probability one. For every width `W` some
`κ > 0` is such that at every minimum of `C`, at width `W` on `C`, minimum `0` and width one on
every other cyclic component and either position of the switch, some derivation from `s` that enters
`C` has forced mass at least `κ`. -/
theorem exists_pos_forall_exists_enters_le_forcedLaw_singleton (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C)
    (hside : ∀ S ∈ C, ∀ q : G.Production S, IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, d.prob P = 1)
    {s R : V} (hsR : Relation.ReflTransGen (Refs G) s R) (hR : R ∈ C) (W : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ σ : DecoratedSkeleton G, σ.width ⟨C, hC⟩ = W →
      (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ → σ.minimum D = 0 ∧ σ.width D = 1) →
      ∃ τ : G.Derivation s, (∃ n : DerivationNodes.Node τ, n.rule ∈ C) ∧
        ENNReal.ofReal κ ≤ σ.forcedLaw P hPp s {τ} := by
  classical
  have hent := exists_pos_forall_exists_enters_le_decorationMass hPp hPpos hPsub hC hnc hside
    hR W
  by_cases hs : IsAcyclicComponent G s
  · have hsC : s ∉ C := fun h => (component_eq_and_not_isAcyclicComponent hC h).2 hs
    obtain ⟨κ₁, hκ₁, H₁⟩ := hent false s hsR hsC fun _ => hs
    obtain ⟨κ₂, hκ₂, H₂⟩ := hent true s hsR hsC fun _ => hs
    refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun σ hσW hσ => ?_⟩
    obtain ⟨τ, hτ, hle⟩ : ∃ τ : G.Derivation s, (∃ n : DerivationNodes.Node τ, n.rule ∈ C) ∧
        min κ₁ κ₂ ≤ σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), σ.switch) := by
      cases σ.switch with
      | false => exact (H₁ σ hσW hσ).imp fun τ h => ⟨h.1, (min_le_left _ _).trans h.2⟩
      | true => exact (H₂ σ hσW hσ).imp fun τ h => ⟨h.1, (min_le_right _ _).trans h.2⟩
    refine ⟨τ, hτ, ?_⟩
    rw [forcedLaw_singleton_eq_decorationMass hPp hPsub]
    simp_rw [← ENNReal.ofReal_mul (σ.startLaw_nonneg s _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (σ.startLaw_nonneg s v) (decorationMass_nonneg hPp.1 τ v)]
    unfold startLaw
    simp_rw [if_pos hs]
    rw [sum_labelWindow_zero_one_mul]
    exact ENNReal.ofReal_le_ofReal hle
  · obtain ⟨κ, hκ, H⟩ := exists_pos_forall_exists_enters_le_sum_entryFactor hPp hPsub hC
      hnc hside W s fun hsC => hent false s hsR hsC fun h => absurd h (by decide)
    refine ⟨κ, hκ, fun σ hσW hσ => (H σ hσW hσ).imp fun τ hτ => ⟨hτ.1, ?_⟩⟩
    rw [← ofReal_sum_entryFactor_mul_decorationMass hPp hPsub hs]
    exact ENNReal.ofReal_le_ofReal hτ.2

/-! ### A reference outside the component that loses mass -/

/-- **One step down, from above**: at a rule `S` of a no-choice component with a positive count, a
decoration sum is at most `θ · M`, where `M` bounds the decoration sums of the child inside the
component at the label it receives, and `θ` is at least one or bounds the entry averages of the
derivations of some reference of the stay outside the component. Here `P` is proper, and `θ` and `M`
are nonnegative. -/
theorem decorationMass_le_mul_of_isNoChoice (hPp : G.IsProperLaw P) (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C) {S T : V} (hS : S ∈ C) {q : G.Production S} (hT : G.mult S q T ≠ 0)
    (hTC : T ∈ C) (v : σ.Label) (hv : (v.1 : ℕ) ≠ 0) {θ M : ℝ} (hθ0 : 0 ≤ θ) (hM0 : 0 ≤ M)
    (hθ : 1 ≤ θ ∨ ∃ U ∉ C, G.mult S q U ≠ 0 ∧ ∀ d : G.Derivation U,
      ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P d w ≤ θ)
    (hM : ∀ d : G.Derivation T, σ.decorationMass P d (σ.targetLabel S v) ≤ M)
    (τ : G.Derivation S) : σ.decorationMass P τ v ≤ θ * M := by
  classical
  have hq : IsStay G S q := isStay_of_mult_ne_zero hC hS hT hTC
  cases τ with
  | node p ch =>
    by_cases hp : p = q
    · subst hp
      set o₀ : Σ U, Fin (G.mult S p U) := ⟨T, ⟨0, Nat.pos_of_ne_zero hT⟩⟩ with ho₀
      rw [decorationMass_stay_of_isNoChoice hPp hC hnc hS (o₀ := o₀) hTC ch v (Or.inr hv), mul_comm]
      have h0 : ∀ o : Σ U, Fin (G.mult S p U),
          0 ≤ ∑ w : σ.Label, σ.entryFactor o.1 w * σ.decorationMass P (ch o.1 o.2) w :=
        fun o => sum_entryFactor_mul_nonneg hPp.1 _
      have h1 : ∀ o : Σ U, Fin (G.mult S p U),
          ∑ w : σ.Label, σ.entryFactor o.1 w * σ.decorationMass P (ch o.1 o.2) w ≤ 1 :=
        fun o => sum_entryFactor_mul_le_one hPp _
      refine mul_le_mul ?_ (hM _) (decorationMass_nonneg hPp.1 _ _) hθ0
      rcases hθ with hθ | ⟨U, hU, hSU, hd⟩
      · exact (Finset.prod_le_one (fun o _ => h0 o) fun o _ => h1 o).trans hθ
      · set o₁ : Σ U, Fin (G.mult S p U) := ⟨U, ⟨0, Nat.pos_of_ne_zero hSU⟩⟩ with ho₁
        have hne : o₁ ≠ o₀ := fun h => hU (by rw [show U = T from congrArg Sigma.fst h]; exact hTC)
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ o₁⟩)]
        exact (mul_le_of_le_one_right (h0 o₁)
          (Finset.prod_le_one (fun o _ => h0 o) fun o _ => h1 o)).trans (hd _)
    · have hnst : ¬ IsStay G S p := fun h => hp ((hnc S hS).1.unique h hq)
      have hg : IsCyclicExitRule G S := ⟨(component_eq_and_not_isAcyclicComponent hC hS).2, p, hnst⟩
      rw [decorationMass_node_eq_keepRow_mul, keepRow_keptSet_of_isCyclicExitRule hg hv,
        stayRow_eq_zero_of_not_isStay hnst, zero_mul]
      exact mul_nonneg hθ0 hM0

/-- **A run of steps from above.** Let `f` name the child inside a no-choice component of each of
its rules, and let the stay of `B ∈ C` have a reference outside `C` whose derivations have entry
averages at most `θ`. If `M` bounds the decoration sums from the rules of `C` at counts at least
`v − n`, then at count `v ≥ n` a decoration sum from `S ∈ C` is at most `M`, and at most `θ · M`
when `B` is among the first `n` rules met from `S`. Here `P` is proper, `θ` and `M` are nonnegative,
and every label has the bit off. -/
theorem decorationMass_le_of_iterate (hPp : G.IsProperLaw P) (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C) {f : V → V}
    (hf : ∀ S ∈ C, f S ∈ C ∧ ∃ q : G.Production S, G.mult S q (f S) ≠ 0) {B : V} {θ : ℝ}
    (hθ0 : 0 ≤ θ)
    (hB : ∀ q : G.Production B, IsStay G B q → ∃ U ∉ C, G.mult B q U ≠ 0 ∧
      ∀ d : G.Derivation U, ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P d w ≤ θ)
    {M : ℝ} (hM0 : 0 ≤ M) (n : ℕ) : ∀ S ∈ C, ∀ v : σ.Label, v.2 = false → n ≤ (v.1 : ℕ) →
      (∀ T ∈ C, ∀ w : σ.Label, w.2 = false → (v.1 : ℕ) ≤ w.1 + n → ∀ d : G.Derivation T,
        σ.decorationMass P d w ≤ M) →
      (∀ τ : G.Derivation S, σ.decorationMass P τ v ≤ M) ∧
        ((∃ i < n, f^[i] S = B) → ∀ τ : G.Derivation S, σ.decorationMass P τ v ≤ θ * M) := by
  induction n with
  | zero =>
    intro S hS v hv _ hM
    exact ⟨hM S hS v hv (by omega), fun ⟨i, hi, _⟩ => absurd hi (by omega)⟩
  | succ n ih =>
    intro S hS v hv hn hM
    obtain ⟨hfS, q, hq⟩ := hf S hS
    have ht1 : (v.1 : ℕ) ≤ (σ.targetLabel S v).1 + 1 := by
      change (v.1 : ℕ) ≤ σ.target S v + 1
      unfold target
      split_ifs <;> omega
    obtain ⟨h1, h2⟩ := ih (f S) hfS (σ.targetLabel S v) rfl (by omega)
      fun T hT w hw hle => hM T hT w hw (by omega)
    have hstep : ∀ {M' : ℝ}, 0 ≤ M' →
        (∀ d : G.Derivation (f S), σ.decorationMass P d (σ.targetLabel S v) ≤ M') →
        ∀ τ : G.Derivation S, σ.decorationMass P τ v ≤ M' := fun hM' h τ => by
      have := decorationMass_le_mul_of_isNoChoice hPp hC hnc hS hq hfS v (by omega) zero_le_one hM'
        (Or.inl le_rfl) h τ
      rwa [one_mul] at this
    refine ⟨hstep hM0 h1, ?_⟩
    rintro ⟨i, hi, hiB⟩
    cases i with
    | zero =>
      obtain rfl : S = B := hiB
      exact decorationMass_le_mul_of_isNoChoice hPp hC hnc hS hq hfS v (by omega) hθ0 hM0
        (Or.inr (hB q (isStay_of_mult_ne_zero hC hS hq hfS))) h1
    | succ i => exact hstep (mul_nonneg hθ0 hM0) (h2 ⟨i, by omega, hiB⟩)

omit σ in
/-- **A no-choice component is one cycle**: following the child inside the component from any of its
rules meets every other within a bounded number of steps. -/
theorem exists_iterate_eq_of_isNoChoice (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C) {B : V}
    (hB : B ∈ C) : ∃ f : V → V,
      (∀ S ∈ C, f S ∈ C ∧ ∃ q : G.Production S, G.mult S q (f S) ≠ 0) ∧
      ∃ n : ℕ, 0 < n ∧ ∀ S ∈ C, ∃ i < n, f^[i] S = B := by
  classical
  have hex : ∀ S : V, ∃ T : V, S ∈ C → T ∈ C ∧ ∃ q : G.Production S, G.mult S q T ≠ 0 := by
    intro S
    by_cases hS : S ∈ C
    · obtain ⟨q, T, hTC, hT⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hS
      exact ⟨T, fun _ => ⟨hTC, q, hT⟩⟩
    · exact ⟨S, fun h => absurd h hS⟩
  choose f hf using hex
  have huniq : ∀ S ∈ C, ∀ T ∈ C, Refs G S T → T = f S := by
    rintro S hS T hT ⟨p, hp⟩
    obtain ⟨hfS, q, hq⟩ := hf S hS
    obtain rfl : p = q := (hnc S hS).1.unique (isStay_of_mult_ne_zero hC hS hp hT)
      (isStay_of_mult_ne_zero hC hS hq hfS)
    exact congrArg Sigma.fst (eq_of_mem_of_inComponentChildren_le_one
      (inComponentChildren_le_one_of_isNoChoice hC hnc hS p)
      (o := (⟨T, ⟨0, Nat.pos_of_ne_zero hp⟩⟩ : Σ U, Fin (G.mult S p U)))
      (o' := ⟨f S, ⟨0, Nat.pos_of_ne_zero hq⟩⟩) hT hfS)
  have hreach : ∀ S ∈ C, ∀ T, ReachByStep G S T → T ∈ C → ∃ i, f^[i] S = T := by
    intro S hS T hST
    induction hST with
    | single h => exact fun hT => ⟨1, (huniq S hS _ hT h).symm⟩
    | @tail U T hSU hUT ih =>
      intro hT
      have hU : U ∈ C := by
        obtain ⟨R, -, rfl⟩ := (mem_cycComponents G C).1 hC
        exact mem_component_of_reach_of_reach G hS hT hSU (Relation.TransGen.single hUT)
      obtain ⟨i, hi⟩ := ih hU
      exact ⟨i + 1, by rw [Function.iterate_succ_apply', hi, ← huniq U hU T hT hUT]⟩
  have hhit : ∀ S : V, ∃ i, S ∈ C → f^[i] S = B := by
    intro S
    by_cases hS : S ∈ C
    · have hBS : B ∈ component G S :=
        (component_eq_and_not_isAcyclicComponent hC hS).1.symm ▸ hB
      rcases (mem_component_iff _ _ _).1 hBS with h | h
      · exact ⟨0, fun _ => h.symm⟩
      · obtain ⟨i, hi⟩ := hreach S hS B h.1 hB
        exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose i hi using hhit
  exact ⟨f, hf, C.sup i + 1, Nat.succ_pos _, fun S hS =>
    ⟨i S, Nat.lt_succ_of_le (Finset.le_sup hS), hi S hS⟩⟩

/-- **A stay that references a rule outside the component with no derivation of probability one
makes the heaviest mass fall geometrically**, on a no-choice component too. Let `P` be a proper
subcritical law and let some stay of the no-choice component `C` reference `U ∉ C`, no derivation
from `U` having probability one. Then some `c < 1` and `n ≥ 1`, fixed by the grammar, `C` and `P`,
are such that at every setting forcing no other cyclic component reachable from `C` (each has
minimum `0` and width one), every derivation having a node in `C` has forced mass at most
`c ^ (m / n)` (floor division), `m` the minimum of `C`: the width of `C`, the ranges of the
components `C` does not reach, the switch and the start are arbitrary. -/
theorem exists_lt_one_forall_forcedLaw_singleton_le_pow_of_isNoChoice (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C) {B U : V}
    (hBC : B ∈ C) {q : G.Production B} (hq : IsStay G B q) (hU : U ∉ C) (hBU : G.mult B q U ≠ 0)
    (hUd : ∀ d : G.Derivation U, d.prob P ≠ 1) :
    ∃ (c : ℝ) (n : ℕ), 0 ≤ c ∧ c < 1 ∧ 0 < n ∧ ∀ σ : DecoratedSkeleton G,
      (∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
        (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1) →
      ∀ (s : V) (τ : G.Derivation s), (∃ n : DerivationNodes.Node τ, n.rule ∈ C) →
        σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal (c ^ (σ.minimum ⟨C, hC⟩ / n)) := by
  obtain ⟨d₀, hd₀, hmax⟩ := exists_pos_forall_prob_le hPp hPsub U
  obtain ⟨f, hf, n, hn, hhit⟩ := exists_iterate_eq_of_isNoChoice hC hnc hBC
  refine ⟨d₀.prob P, n, hd₀.le, lt_of_le_of_ne (EntropyLedger.prob_le_one hPp d₀) (hUd d₀), hn,
    fun σ hbelow s τ hent => ?_⟩
  have hB : ∀ q' : G.Production B, IsStay G B q' → ∃ U ∉ C, G.mult B q' U ≠ 0 ∧
      ∀ d : G.Derivation U,
        ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P d w ≤ d₀.prob P := by
    intro q' hq'
    obtain rfl := (hnc B hBC).1.unique hq' hq
    refine ⟨U, hU, hBU, fun d => ?_⟩
    rw [sum_entryFactor_mul_eq_prob_of_below hPp hC hbelow hBC hU ⟨q', hBU⟩]
    exact hmax d
  have key : ∀ j : ℕ, ∀ S ∈ C, ∀ v : σ.Label, v.2 = false → n * j ≤ (v.1 : ℕ) →
      ∀ τ : G.Derivation S, σ.decorationMass P τ v ≤ d₀.prob P ^ j := by
    intro j
    induction j with
    | zero => exact fun S _ v _ _ τ => by rw [pow_zero]; exact decorationMass_le_one hPp τ v
    | succ j ih =>
      intro S hS v hv hj τ
      rw [Nat.mul_succ] at hj
      rw [pow_succ']
      exact (decorationMass_le_of_iterate hPp hC hnc hf hd₀.le hB (pow_nonneg hd₀.le j) n S hS v hv
        (by omega) fun T hT w hw hle => ih T hT w hw (by omega)).2 (hhit S hS) τ
  refine forcedLaw_singleton_le_of_entryAverage_le hPp hPsub hC (fun R hR τ' => ?_) τ hent
  refine sum_mul_le_of_ne_zero _ _ (fun w => labelWindow_nonneg _ _ _ _)
    (sum_labelWindow _ (σ.entryWidth_pos R) (σ.entryMin_add_entryWidth_le R)) fun w hw => ?_
  obtain ⟨h1, h2, -⟩ := (labelWindow_ne_zero_iff _ _ _ _).mp hw
  rw [entryMin_of_mem hC rfl hR] at h2
  exact key _ R hR w h1 ((Nat.mul_div_le _ _).trans h2) τ'

open Classical in
/-- The setting with minimum `m` on `C`, minimum `0` elsewhere, width one everywhere and the switch
off. The minimum is `0` everywhere when `C` is not a cyclic component. -/
def minimumOn (G : Skeleton V) (C : Finset V) (m : ℕ) : DecoratedSkeleton G :=
  ⟨fun D => if D.1 = C then m else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩

/-- **When the heaviest mass of a no-choice component keeps a floor.** Let `P` be a proper
subcritical law and `C` a no-choice cyclic component. Some `κ > 0` is, at every minimum of `C` and
from every rule of `C`, at most the forced mass of some derivation (width one, the other minima `0`,
the switch off) exactly when every reference of a stay of `C` to a rule outside `C` has a derivation
of probability one. In particular it is so when no stay of `C` has a child outside `C`. -/
theorem exists_pos_forall_exists_le_forcedLaw_minimumOn_iff (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ m : ℕ, ∀ R ∈ C, ∃ τ : G.Derivation R,
      ENNReal.ofReal κ ≤ (minimumOn G C m).forcedLaw P hPp R {τ}) ↔
    ∀ S ∈ C, ∀ q : G.Production S, IsStay G S q → ∀ U ∉ C, G.mult S q U ≠ 0 →
      ∃ d : G.Derivation U, d.prob P = 1 := by
  have hbelow : ∀ m, ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) →
        (minimumOn G C m).minimum D = 0 ∧ (minimumOn G C m).width D = 1 :=
    fun m D hD _ => ⟨if_neg fun h => hD (Subtype.ext h), rfl⟩
  constructor
  · rintro ⟨κ, hκ, h⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨S, hS, q, hq, U, hU, hSU, hd⟩ := hcon
    obtain ⟨c, n, hc0, hc1, hn, H⟩ :=
      exists_lt_one_forall_forcedLaw_singleton_le_pow_of_isNoChoice hPp hPsub hC hnc hS hq hU hSU hd
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hκ hc1
    obtain ⟨τ, hτ⟩ := h (n * j) S hS
    have h1 := hτ.trans (H (minimumOn G C (n * j)) (hbelow _) S τ ⟨.root τ, hS⟩)
    rw [show (minimumOn G C (n * j)).minimum ⟨C, hC⟩ = n * j from if_pos rfl,
      Nat.mul_div_cancel_left _ hn, ENNReal.ofReal_le_ofReal_iff (pow_nonneg hc0 _)] at h1
    linarith
  · intro hside
    obtain ⟨κ, hκ, H⟩ := exists_pos_forall_exists_le_forcedLaw_singleton hPp hPsub hC hnc hside
    refine ⟨κ, hκ, fun m R hR => ?_⟩
    obtain ⟨τ, hτ⟩ := H (minimumOn G C m) (hbelow m) R hR
    refine ⟨τ, ?_⟩
    rwa [show (minimumOn G C m).width ⟨C, hC⟩ = 1 from rfl, Nat.cast_one, div_one] at hτ

/-- Under a proper, strictly positive and subcritical law a rule has a derivation of probability one
exactly when it has one derivation only. -/
theorem exists_prob_eq_one_iff_nonempty_unique (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (U : V) :
    (∃ d : G.Derivation U, d.prob P = 1) ↔ Nonempty (Unique (G.Derivation U)) := by
  classical
  have h1 := tsum_ofReal_prob_eq_one hPp hPsub U
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨⟨⟨d⟩, fun τ => ?_⟩⟩
    by_contra hτ
    have hne : τ ≠ d := hτ
    have h2 := ENNReal.sum_le_tsum (f := fun τ : G.Derivation U => ENNReal.ofReal (τ.prob P)) {d, τ}
    rw [h1, Finset.sum_pair hne.symm, hd, ENNReal.ofReal_one] at h2
    have h3 : ENNReal.ofReal (τ.prob P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hPpos τ)).ne'
    have h4 : (1 : ℝ≥0∞) + ENNReal.ofReal (τ.prob P) ≤ 1 + 0 := by rwa [add_zero]
    exact h3 (nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h4))
  · rintro ⟨h⟩
    refine ⟨h.default, ?_⟩
    rw [tsum_eq_single h.default fun τ hτ => absurd (h.uniq τ) hτ] at h1
    simpa using h1

/-- **The components whose heaviest mass keeps a floor are the rigid ones.** Let `P` be a proper,
strictly positive and subcritical law and `C` a no-choice cyclic component. Some `κ > 0` is, at
every minimum of `C` and from every rule of `C`, at most the forced mass of some derivation (width
one, the other minima `0`, the switch off) exactly when `C` is rigid: every rule outside `C` that a
stay of `C` references has one derivation only. -/
theorem exists_pos_forall_exists_le_forcedLaw_minimumOn_iff_isRigid (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G)
    (hnc : IsNoChoice G C) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ m : ℕ, ∀ R ∈ C, ∃ τ : G.Derivation R,
      ENNReal.ofReal κ ≤ (minimumOn G C m).forcedLaw P hPp R {τ}) ↔ IsRigid G C := by
  rw [exists_pos_forall_exists_le_forcedLaw_minimumOn_iff hPp hPsub hC hnc]
  have hU := exists_prob_eq_one_iff_nonempty_unique hPp hPpos hPsub
  refine ⟨fun h => ⟨hC, fun R hR => ⟨CensusShape.not_isAcyclicComponent_of_mem_cycComponents hC hR,
    fun S hS q => ?_⟩, fun R hR => (hnc R hR).1, fun S hS q hq U hUC hSU =>
      (hU U).1 (h S hS q hq U hUC hSU)⟩, fun h S hS q hq U hUC hSU =>
      (hU U).2 (h.2.2.2 S hS q hq U hUC hSU)⟩
  rw [CensusShape.component_eq_of_mem_cycComponents hC hR] at hS
  have h1 := inComponentChildren_le_one_of_isNoChoice hC hnc hS q
  rwa [inComponentChildren, ← CensusShape.component_eq_of_mem_cycComponents hC hS] at h1

/-! ### Derivations that meet no forced component -/

/-- **The settings move only the derivations that meet a forced component.** With the switch off, a
derivation all of whose nodes carry a rule of an acyclic component, or of a cyclic component of
minimum `0` and width one, has its probability under `P` as forced mass, whatever the other minima
and widths. Here `P` is proper and subcritical; from a start in a cyclic component the switch may be
on. -/
theorem forcedLaw_singleton_eq_prob_of_forall_rule (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} (hsw : σ.switch = false ∨ ¬ IsAcyclicComponent G s)
    (τ : G.Derivation s)
    (hτ : ∀ n : DerivationNodes.Node τ, σ.entryMin n.rule = 0 ∧ σ.entryWidth n.rule = 1) :
    σ.forcedLaw P hPp s {τ} = ENNReal.ofReal (τ.prob P) := by
  classical
  have hent : ∀ {U : V}, σ.entryMin U = 0 ∧ σ.entryWidth U = 1 → ∀ w : σ.Label,
      σ.entryFactor U w = if w = ((0 : Fin (σ.bound + 1)), false) then 1 else 0 := by
    intro U hU w
    unfold entryFactor
    rw [hU.1, hU.2, labelWindow_false_zero_one]
  have key : ∀ {R : V} (τ : G.Derivation R),
      (∀ n : DerivationNodes.Node τ, σ.entryMin n.rule = 0 ∧ σ.entryWidth n.rule = 1) →
      σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false) = τ.prob P := by
    intro R τ
    induction τ with
    | @node T p ch ih =>
      intro h
      rw [decorationMass_node_of_spent hPp (by
        by_cases hT : IsAcyclicComponent G T
        · exact Or.inr ⟨hT, rfl⟩
        · exact Or.inl ⟨hT, rfl⟩), Derivation.prob_node]
      congr 1
      refine Finset.prod_congr rfl fun o _ => ?_
      rw [← ih o.1 o.2 fun n => h (.child o.1 o.2 n)]
      have ho : σ.entryMin o.1 = 0 ∧ σ.entryWidth o.1 = 1 := h (.child o.1 o.2 (.root _))
      simp_rw [hent ho, ite_self, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  have hstart : ∀ v : σ.Label,
      σ.startLaw s v = if v = ((0 : Fin (σ.bound + 1)), false) then 1 else 0 := by
    intro v
    unfold startLaw
    by_cases hs : IsAcyclicComponent G s
    · rw [if_pos hs, hsw.resolve_right (not_not.2 hs), labelWindow_false_zero_one]
    · rw [if_neg hs]
      exact hent (hτ (.root τ)) v
  rw [forcedLaw_singleton_eq_decorationMass hPp hPsub,
    Fintype.sum_eq_single ((0 : Fin (σ.bound + 1)), false) fun v hv => by
      rw [hstart, if_neg hv, ENNReal.ofReal_zero, zero_mul],
    hstart, if_pos rfl, ENNReal.ofReal_one, one_mul, key τ hτ]

/-- **Two derivations share the mass**: when one derivation has forced mass at least `x ≥ 0`, every
other has at most `1 − x`. Here `P` is proper and subcritical. -/
theorem forcedLaw_singleton_le_one_sub_of_ne (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    {s : V} {τ τ' : G.Derivation s} (hne : τ' ≠ τ) {x : ℝ} (hx : 0 ≤ x)
    (h : ENNReal.ofReal x ≤ σ.forcedLaw P hPp s {τ}) :
    σ.forcedLaw P hPp s {τ'} ≤ ENNReal.ofReal (1 - x) := by
  have := σ.isProbabilityMeasure_forcedLaw hPp s (isSubcriticalLaw_rows hPp hPsub)
  rw [ENNReal.ofReal_sub _ hx, ENNReal.ofReal_one]
  refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
  calc σ.forcedLaw P hPp s {τ'} + ENNReal.ofReal x
      ≤ σ.forcedLaw P hPp s {τ'} + σ.forcedLaw P hPp s {τ} := by gcongr
    _ = σ.forcedLaw P hPp s ({τ'} ∪ {τ}) :=
        (measure_union (Set.disjoint_singleton.2 hne) MeasurableSet.of_discrete).symm
    _ ≤ 1 := prob_le_one

end DecoratedSkeleton

end Laps

end PricedGrammars
