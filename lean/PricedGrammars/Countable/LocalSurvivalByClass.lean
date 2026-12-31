/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.CommunicatingClass
public import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KilledTree
public import PricedGrammars.Countable.SupportSkeleton
import PricedGrammars.Classical.NonnegKernel.FirstEntranceClass
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.FirstReturnRadius
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.LocalExtinctionEntrances
import PricedGrammars.Countable.ComponentLocalExtinction
import PricedGrammars.Countable.CoreRuleSetEvents
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.LocalSurvivalSpreads
import PricedGrammars.Countable.OpenBlockMoments

/-!
# Local survival from the first-entrance means, class by class, at a reducible law

Let `Q` be a proper law under which every rule finishes with positive probability (`q > 0`), and
`V₀` a set of rules; `M_Q` need not be irreducible. A rule `o` of `V₀` is visited from itself at
infinitely many depths with positive probability exactly when the class of `o` in the first-entrance
means `M^{V₀}` has local rate above one, `V₀` finite or not. From another start `R` a second number
enters, with countably many rules: at a finite `V₀` containing `o` whose rules all reach `o`, the
visits to `o` from `R` are at finitely many depths almost surely exactly when every rule of `V₀`
that `R` reaches has local rate at most one in `M^{V₀}` and the pieces at `R` and at such a rule
almost surely have finitely many leaves in `V₀`. Where the pieces are finite, or where no infinite
entry of `M^{V₀}` leaves its class, the classes of `M^{V₀}` between `R` and `o` decide.

## Main results

* `CountableSkeleton.localExtinctionProb_singleton_self_lt_one_iff_one_lt_localRate`,
  `CountableSkeleton.localExtinctionProb_singleton_self_lt_one_iff_exists_truncation` — `q > 0`:
  `q(o, {o}) < 1` iff `ρ_loc(o) > 1`, iff a finite truncation of `M_Q` has local rate above one
  at `o`.
* `CountableSkeleton.localExtinctionProb_singleton_self_lt_one_iff_one_lt_convergenceNorm` —
  `q > 0`, any set `V₀`, `o ∈ V₀`: `q(o, {o}) < 1` iff the class block of `o` in `M^{V₀}` has local
  rate above one.
* `CountableSkeleton.localExtinctionProb_singleton_self_lt_one_iff_realRadius` — `q > 0`, the class
  of `o` in `M^{V₀}` finite: iff an entry of the class block is infinite or its spectral radius
  exceeds one.
* `CountableSkeleton.localExtinctionProb_singleton_eq_one_iff_core` — `q > 0`, countably many rules,
  `V₀` finite, every rule of `V₀` reaching `o ∈ V₀`: from any `R`, `q(R, {o}) = 1` iff
  `em^∞_{V₀}(R) = 0` and, at every rule of `V₀` reached from `R`, `em^∞_{V₀} = 0` and the local rate
  of `M^{V₀}` is at most one.
* `CountableSkeleton.localExtinctionProb_singleton_lt_one_iff_of_rowMass_eq_one`,
  `CountableSkeleton.localExtinctionProb_singleton_lt_one_iff_of_infiniteLeafUnfinishedMass_eq_zero`
  — `q > 0`, countably many rules, `V₀` finite, `o ∈ V₀`, and row mass one, or only
  `em^∞_{V₀} = 0`, at `R` and at the rules of `V₀` between `R` and `o`: `q(R, {o}) < 1` iff some
  rule of `V₀` between has local rate above one in `M^{V₀}`.
* `CountableSkeleton.localExtinctionProb_singleton_lt_one_iff_of_firstEntranceKernel` — `q > 0`,
  countably many rules, `V₀` finite, `R, o ∈ V₀`, every infinite entry between them inside a class:
  the same criterion, read on `M^{V₀}` alone.

## Modeling decisions

* `M^{V₀}` is `NonnegKernel.firstEntranceKernel` of the mean matrix, its classes
  `NonnegKernel.communicatingClass`, its local rate at a rule the convergence norm. `q(R, {o})` is
  `CountableSkeleton.localExtinctionProb`, for countably many rules the probability that `o` is
  visited at finitely many depths (`CountableSkeleton.productionArrayLaw_locallyExtinct`).
* Reach is read on the nonzero entries of the mean matrix, so a production of probability zero does
  not count; for a strictly positive law it is reach on the skeleton
  (`CountableSkeleton.reflTransGen_meanMatrix_iff_reach`). A rule is between `R` and `o` when `R`
  reaches it and it reaches `o`.
* `q > 0` at every rule is what a strictly positive law on a productive skeleton gives
  (`CountableSkeleton.extinctionVector_pos`).
* `em^∞_{V₀}` is `CountableSkeleton.infiniteLeafUnfinishedMass`, the probability that a piece has
  infinitely many leaves in `V₀`.

## Scope

* `CountableSkeleton.HasLocalSurvival` asks for some start and is not characterised here at a
  reducible law; the results from a start name the start.
* The hypothesis `q > 0`, the finiteness of `V₀` and the condition on the infinite entries are each
  needed: `CountableSkeleton.LocalSurvivalByClassWitness.stayLaw_not_iff`,
  `CountableSkeleton.LocalSurvivalByClassWitness.hubFloorChain_univ` and
  `CountableSkeleton.LocalSurvivalByClassWitness.one_table_two_fates`.
* The value of the local rate of `M^{V₀}` away from one is not compared with `ρ_loc`.

## Tags

countable skeleton, local survival, local extinction, first-entrance means, core rule set,
communicating class, local rate
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson

open scoped ENNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### From the rule itself -/

/-- **Local survival at `o` from `o` is the local rate above one, where every rule can finish**: for
a proper law with `q > 0` at every rule, `q(o, {o}) < 1` iff `ρ_loc(o) > 1`. -/
theorem localExtinctionProb_singleton_self_lt_one_iff_one_lt_localRate {Q : G.ProperLaw}
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) (o : V) :
    G.localExtinctionProb Q.rows {o} o < 1 ↔ 1 < G.localRate Q.rows o := by
  have h := localExtinctionProb_singleton_self_eq_one_iff (Q.productive_supportSkeleton hq)
    Q.isPositiveLaw_supportLaw o
  rw [Q.localExtinctionProb_supportLaw, localRate_eq, Q.meanMatrix_supportLaw, ← localRate_eq] at h
  rw [← not_le (a := G.localRate Q.rows o), ← h, lt_iff_le_and_ne]
  exact and_iff_right (localExtinctionProb_le_one Q {o} o)

/-- **The core-rule means decide local survival rule by rule**: for a proper law with `q > 0` at
every rule and any set `V₀` of rules, finite or not, a rule `o` of `V₀` is visited from itself at
infinitely many depths with positive probability iff the class block of `o` in the first-entrance
means `M^{V₀}` has local rate above one. -/
theorem localExtinctionProb_singleton_self_lt_one_iff_one_lt_convergenceNorm {Q : G.ProperLaw}
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) (V₀ : Set V) (o : V₀) :
    G.localExtinctionProb Q.rows {(o : V)} o < 1 ↔
      1 < (((G.meanMatrix Q.rows).firstEntranceKernel V₀).restrict
        (((G.meanMatrix Q.rows).firstEntranceKernel V₀).communicatingClass o)).convergenceNorm
          ⟨o, NonnegKernel.self_mem_communicatingClass _ o⟩ := by
  rw [localExtinctionProb_singleton_self_lt_one_iff_one_lt_localRate hq,
    NonnegKernel.convergenceNorm_restrict_communicatingClass, ← not_le, ← not_le,
    NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff, localRate_eq]

/-- **The finite form**: for a proper law with `q > 0` at every rule, where the class of `o` in
`M^{V₀}` is finite, in particular at a core rule set, `o` is visited from itself at infinitely many
depths with positive probability iff an entry of the class block is infinite or its spectral radius
exceeds one. -/
theorem localExtinctionProb_singleton_self_lt_one_iff_realRadius {Q : G.ProperLaw}
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) (V₀ : Set V) (o : V₀)
    [Fintype (((G.meanMatrix Q.rows).firstEntranceKernel V₀).communicatingClass o)]
    [DecidableEq (((G.meanMatrix Q.rows).firstEntranceKernel V₀).communicatingClass o)] :
    G.localExtinctionProb Q.rows {(o : V)} o < 1 ↔
      (∃ a b : ((G.meanMatrix Q.rows).firstEntranceKernel V₀).communicatingClass o,
        (G.meanMatrix Q.rows).firstEntranceKernel V₀ a b = ⊤) ∨
        1 < (NonnegKernel.toMatrix (((G.meanMatrix Q.rows).firstEntranceKernel V₀).restrict
          (((G.meanMatrix Q.rows).firstEntranceKernel V₀).communicatingClass o))).realRadius := by
  rw [localExtinctionProb_singleton_self_lt_one_iff_one_lt_convergenceNorm hq,
    NonnegKernel.convergenceNorm_restrict_communicatingClass,
    NonnegKernel.one_lt_convergenceNorm_iff_realRadius]

/-- **Finitely many rules witness local survival at `o` from `o`**: for a proper law with `q > 0` at
every rule, `q(o, {o}) < 1` iff the mean matrix truncated to some finite set of rules has local rate
above one at `o`. -/
theorem localExtinctionProb_singleton_self_lt_one_iff_exists_truncation {Q : G.ProperLaw}
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) (o : V) :
    G.localExtinctionProb Q.rows {o} o < 1 ↔
      ∃ F : Finset V, 1 < ((G.meanMatrix Q.rows).truncation F).convergenceNorm o := by
  rw [localExtinctionProb_singleton_self_lt_one_iff_one_lt_localRate hq, localRate_eq,
    NonnegKernel.convergenceNorm_eq_iSup_truncation, lt_iSup_iff]

/-- **A rule on no closed path has local rate zero.** -/
theorem localRate_eq_zero_of_not_transGen (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V}
    (h : ¬ Relation.TransGen G.Refs o o) : G.localRate Q o = 0 := by
  have h' : ¬ Relation.TransGen (fun a b => G.meanMatrix Q a b ≠ 0) o o := fun hc =>
    h (Relation.TransGen.mono (fun a b hab => by
      obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q a b).1 hab
      exact ⟨p, hp⟩) _ _ hc)
  have : Subsingleton ((G.meanMatrix Q).communicatingClass o) := ⟨fun a b => Subtype.ext
    ((NonnegKernel.eq_of_mem_communicatingClass h' a.2).trans
      (NonnegKernel.eq_of_mem_communicatingClass h' b.2).symm)⟩
  rw [localRate_eq, ← NonnegKernel.convergenceNorm_restrict_communicatingClass,
    NonnegKernel.convergenceNorm_eq_apply_of_subsingleton]
  exact not_not.1 fun h0 => h' (Relation.TransGen.single h0)

/-! ### From a start -/

/-- The rule of every node of a derivation is reached from its root. -/
theorem reach_typeAt_of_isNode {ω : Sample G.Production} :
    ∀ {u : Address V} {R : V}, IsNode G.mult R ω u → G.Reach R (typeAt R u) := by
  intro u
  induction u generalizing ω with
  | nil => exact fun _ => Relation.ReflTransGen.refl
  | cons s u ih =>
    obtain ⟨S, i⟩ := s
    intro R h
    rw [isNode_cons] at h
    exact Relation.ReflTransGen.head ⟨_, (Nat.zero_le i).trans_lt h.1 |>.ne'⟩ (ih h.2)

/-- Almost surely, below every node whose rule has no infinite-leaf unfinished mass, finitely many
nodes enter `V₀`. -/
theorem ae_forall_finite_entersAt [Countable V] (Q : G.ProperLaw) (V₀ : Set V) (R : V) :
    ∀ᵐ ω ∂Q.productionArrayLaw, ∀ v : Address V,
      G.infiniteLeafUnfinishedMass Q.rows V₀ (typeAt R v) = 0 →
        {u | EntersAt V₀ u ∧ IsNode G.mult (typeAt R v) (shift v ω) u}.Finite := by
  refine ae_all_iff.2 fun v => ?_
  by_cases h : G.infiniteLeafUnfinishedMass Q.rows V₀ (typeAt R v) = 0
  · have h0 := productionArrayLaw_compl_finite_coreLeaves Q V₀ (typeAt R v)
    rw [h] at h0
    filter_upwards [(measurePreserving_shift Q.productionMeasure v).quasiMeasurePreserving.ae
      (compl_mem_ae_iff.2 h0)] with ω hω _
    exact finite_entersAt_of_finite_coreLeaves (not_not.1 hω)
  · exact ae_of_all _ fun _ h' => absurd h' h

/-- **Local extinction at `o` through the entrances into `V₀`**: let `o ∈ V₀` and `C` be a finite
set of rules visited at finitely many depths from `S`. If the pieces at `S` and at the rules of `C`
have finitely many leaves in `V₀` almost surely, and `o` is visited at finitely many depths from
every rule of `V₀ ∖ C` that `S` reaches, then it is from `S`. -/
theorem localExtinctionProb_singleton_eq_one_of_entrances [Countable V] (Q : G.ProperLaw)
    {V₀ C : Set V} {o S : V} (ho : o ∈ V₀) (hCfin : C.Finite)
    (hC : ∀ T ∈ C, G.localExtinctionProb Q.rows {T} S = 1)
    (hS : G.infiniteLeafUnfinishedMass Q.rows V₀ S = 0)
    (hCS : ∀ T ∈ C, G.infiniteLeafUnfinishedMass Q.rows V₀ T = 0)
    (hsub : ∀ T ∈ V₀, T ∉ C → G.Reach S T → G.localExtinctionProb Q.rows {o} T = 1) :
    G.localExtinctionProb Q.rows {o} S = 1 := by
  have hae : ∀ (T A : V), G.localExtinctionProb Q.rows {A} T = 1 →
      ∀ᵐ ω ∂Q.productionArrayLaw, ω ∈ LocallyExtinct G.mult {A} T := fun T A h => by
    rw [← productionArrayLaw_locallyExtinct] at h
    exact (mem_ae_iff_prob_eq_one (measurableSet_locallyExtinct measurableChildren_mult _ _)).2 h
  have h1 : ∀ᵐ ω ∂Q.productionArrayLaw, ∀ T ∈ C, ω ∈ LocallyExtinct G.mult {T} S :=
    (ae_ball_iff hCfin.countable).2 fun T hT => hae S T (hC T hT)
  have h2 : ∀ᵐ ω ∂Q.productionArrayLaw, ∀ u : Address V,
      typeAt S u ∈ V₀ → typeAt S u ∉ C → G.Reach S (typeAt S u) →
        shift u ω ∈ LocallyExtinct G.mult {o} (typeAt S u) := by
    refine ae_all_iff.2 fun u => ?_
    by_cases hu : typeAt S u ∈ V₀ ∧ typeAt S u ∉ C ∧ G.Reach S (typeAt S u)
    · filter_upwards [(measurePreserving_shift Q.productionMeasure u).quasiMeasurePreserving.ae
        (hae _ o (hsub _ hu.1 hu.2.1 hu.2.2))] with ω hω _ _ _
      exact hω
    · exact ae_of_all _ fun _ a b c => absurd ⟨a, b, c⟩ hu
  rw [← productionArrayLaw_locallyExtinct, ← mem_ae_iff_prob_eq_one
    (measurableSet_locallyExtinct measurableChildren_mult _ _)]
  filter_upwards [h1, h2, ae_forall_finite_entersAt Q V₀ S] with ω h1 h2 h3
  refine mem_locallyExtinct_of_finite_entersAt (B := V₀) (C := C)
    (Set.singleton_subset_iff.2 ho) ?_ (fun v _ hv => h3 v ?_)
    fun u hu hT => h2 u hT.1 hT.2 (reach_typeAt_of_isNode hu)
  · refine (hCfin.biUnion fun T hT => mem_locallyExtinct_iff_finite.1 (h1 T hT)).subset ?_
    exact fun u hu => Set.mem_biUnion hu.2 ⟨hu.1, rfl⟩
  · rcases hv with rfl | hv
    · exact hS
    · exact hCS _ hv

/-- **Local extinction at `o` from `R` where the local rates between are at most one**: on a
productive skeleton, for a strictly positive law and a finite set `V₀` of rules containing `o`, if
the piece at `R` and the piece at every rule `S` of `V₀` between `R` and `o` almost surely have
finitely many leaves in `V₀`, and `ρ_loc(S) ≤ 1` at each such `S`, then `o` is visited from `R` at
finitely many depths almost surely. -/
theorem localExtinctionProb_singleton_eq_one_of_forall_localRate_le_one [Countable V]
    (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {V₀ : Set V} (hV₀ : V₀.Finite)
    {o R : V} (ho : o ∈ V₀) (hR : G.infiniteLeafUnfinishedMass Q.rows V₀ R = 0)
    (h : ∀ S ∈ V₀, G.Reach R S → G.Reach S o →
      G.infiniteLeafUnfinishedMass Q.rows V₀ S = 0 ∧ G.localRate Q.rows S ≤ 1) :
    G.localExtinctionProb Q.rows {o} R = 1 := by
  have key : ∀ (n : ℕ) (S : V), S ∈ V₀ → G.Reach R S → {T ∈ V₀ | G.Reach S T}.ncard = n →
      G.localExtinctionProb Q.rows {o} S = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS hRS hn
      by_cases hSo : G.Reach S o
      swap
      · exact localExtinctionProb_singleton_eq_one_of_not_reach Q hSo
      refine localExtinctionProb_singleton_eq_one_of_entrances Q
        (C := {T ∈ V₀ | G.Reach S T ∧ G.Reach T S}) ho (hV₀.subset fun T hT => hT.1)
        (fun T hT => ?_) (h S hS hRS hSo).1 (fun T hT => ?_) fun T hT hTC hST => ?_
      · exact localExtinctionProb_singleton_eq_one_of_reach_of_localRate_le_one hG hQ
          (h T hT.1 (hRS.trans hT.2.1) (hT.2.2.trans hSo)).2 hT.2.2
      · exact (h T hT.1 (hRS.trans hT.2.1) (hT.2.2.trans hSo)).1
      · refine ih _ ?_ T hT (hRS.trans hST) rfl
        rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun U hU => ⟨hU.1, hST.trans hU.2⟩, fun hsub =>
          hTC ⟨hT, hST, ?_⟩⟩ (hV₀.subset fun T hT => hT.1)
        exact (hsub ⟨hS, Relation.ReflTransGen.refl⟩).2
  exact localExtinctionProb_singleton_eq_one_of_entrances Q (C := ∅) ho Set.finite_empty
    (fun _ h => h.elim) hR (fun _ h => h.elim) fun S hS _ hRS => key _ S hS hRS rfl

/-- **Finitely many visits to `o` leave finitely many leaves in a set of rules that reach `o`**:
for a strictly positive law, a finite set `V₀` of rules each of which reaches `o` and a rule `R`
from which `o` is almost surely visited at finitely many depths, the piece at `R` cut at `V₀` almost
surely has finitely many leaves in `V₀`. -/
theorem infiniteLeafUnfinishedMass_eq_zero_of_localExtinctionProb_eq_one [Countable V]
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {V₀ : Set V} (hV₀ : V₀.Finite) {o R : V}
    (hreach : ∀ S ∈ V₀, G.Reach S o) (h : G.localExtinctionProb Q.rows {o} R = 1) :
    G.infiniteLeafUnfinishedMass Q.rows V₀ R = 0 := by
  classical
  rw [← productionArrayLaw_locallyExtinct, ← mem_ae_iff_prob_eq_one
    (measurableSet_locallyExtinct measurableChildren_mult _ _)] at h
  rw [← productionArrayLaw_compl_finite_coreLeaves, ← mem_ae_iff]
  filter_upwards [h, ae_mem_locallyExtinct_union_of_avoid_lt_one Q.productionMeasure
    measurableChildren_mult hV₀ (A := {o}) (fun T hT => (productionArrayLaw_avoidsFrom_zero Q _
      T).trans_lt (avoidanceVector_lt_one_of_reach hQ (hreach T hT))) R] with ω h1 h2
  refine finite_coreLeaves_of_finite_entersAt ((mem_locallyExtinct_iff_finite.1 (h2 h1)).subset ?_)
  exact fun u hu => ⟨hu.2, Or.inr (hu.1.typeAt_mem R)⟩

/-- **A rule between a start and `o` with local rate above one carries local survival to `o`**: on a
productive skeleton, for a strictly positive law, if `R` reaches `S`, `S` reaches `o` and
`ρ_loc(S) > 1`, then `q(R, {o}) < 1`. -/
theorem localExtinctionProb_singleton_lt_one_of_reach_of_reach [Countable V] (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {o R S : V} (hRS : G.Reach R S) (hSo : G.Reach S o)
    (hloc : 1 < G.localRate Q.rows S) : G.localExtinctionProb Q.rows {o} R < 1 := by
  obtain ⟨k, hk⟩ := (NonnegKernel.exists_pow_apply_ne_zero_iff (G.meanMatrix Q.rows) S o).2
    (Relation.ReflTransGen.mono (fun a b h => (meanMatrix_ne_zero_iff_refs hQ a b).2 h) _ _ hSo)
  exact (localExtinctionProb_le_singleton_of_pow_ne_zero Q (Set.mem_singleton o) hk R).trans_lt
    (localExtinctionProb_singleton_lt_one_of_one_lt_localRate_of_reach hG hQ hloc hRS)

/-- For a strictly positive law, reach through the mean matrix is reach. -/
theorem reflTransGen_meanMatrix_iff_reach {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (R S : V) :
    Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) R S ↔ G.Reach R S :=
  ⟨Relation.ReflTransGen.mono (fun a b h => (meanMatrix_ne_zero_iff_refs hQ a b).1 h) R S,
    Relation.ReflTransGen.mono (fun a b h => (meanMatrix_ne_zero_iff_refs hQ a b).2 h) R S⟩

/-- Reach on the support skeleton of a law is reach through its mean matrix. -/
theorem reach_supportSkeleton_iff (Q : G.ProperLaw) (R S : V) :
    Q.supportSkeleton.Reach R S ↔
      Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) R S := by
  rw [← reflTransGen_meanMatrix_iff_reach Q.isPositiveLaw_supportLaw, Q.meanMatrix_supportLaw]

/-- The infinite-leaf unfinished mass is the same on the support skeleton. -/
theorem infiniteLeafUnfinishedMass_supportLaw (Q : G.ProperLaw) (V₀ : Set V) :
    Q.supportSkeleton.infiniteLeafUnfinishedMass Q.supportLaw.rows V₀ =
      G.infiniteLeafUnfinishedMass Q.rows V₀ := by
  funext S
  rw [infiniteLeafUnfinishedMass, infiniteLeafUnfinishedMass,
    finiteLeafMass_eq_of_generatingMap_eq Q.generatingMap_supportLaw]

/-- **A rule that does not reach `o` through the mean matrix visits it finitely often**: for a law,
`q(R, {o}) = 1` at every rule `R` from which no path of nonzero means leads to `o`. -/
theorem localExtinctionProb_singleton_eq_one_of_not_reflTransGen (Q : G.ProperLaw) {R o : V}
    (h : ¬ Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) R o) :
    G.localExtinctionProb Q.rows {o} R = 1 := by
  rw [← Q.localExtinctionProb_supportLaw]
  exact localExtinctionProb_singleton_eq_one_of_not_reach _ fun h' =>
    h ((reach_supportSkeleton_iff Q R o).1 h')

/-- **What the tables at finitely many core rules decide, exactly**: let `Q` be a proper law with
`q > 0` at every rule, `V₀` a finite set of rules each of which reaches `o`, and `o ∈ V₀`. From any
rule `R`, `o` is visited at finitely many depths almost surely iff the piece at `R` has finitely
many leaves in `V₀` almost surely (`em^∞_{V₀}(R) = 0`) and, at every rule `S` of `V₀` reached from
`R`, so has the piece at `S` and the local rate of `M^{V₀}` is at most one. -/
theorem localExtinctionProb_singleton_eq_one_iff_core [Countable V] {Q : G.ProperLaw}
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) {V₀ : Set V} (hV₀ : V₀.Finite) {o : V}
    (ho : o ∈ V₀)
    (hreach : ∀ S ∈ V₀, Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) S o)
    (R : V) :
    G.localExtinctionProb Q.rows {o} R = 1 ↔
      G.infiniteLeafUnfinishedMass Q.rows V₀ R = 0 ∧
        ∀ S : V₀, Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) R S →
          G.infiniteLeafUnfinishedMass Q.rows V₀ S = 0 ∧
            ((G.meanMatrix Q.rows).firstEntranceKernel V₀).convergenceNorm S ≤ 1 := by
  have hG := Q.productive_supportSkeleton hq
  have hQ := Q.isPositiveLaw_supportLaw
  have hem := infiniteLeafUnfinishedMass_supportLaw Q V₀
  have hr := reach_supportSkeleton_iff Q
  simp only [NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff, ← hr] at hreach ⊢
  rw [← Q.meanMatrix_supportLaw, ← Q.localExtinctionProb_supportLaw, ← hem]
  constructor
  · intro h
    refine ⟨infiniteLeafUnfinishedMass_eq_zero_of_localExtinctionProb_eq_one hQ hV₀ hreach h,
      fun S hRS => ⟨infiniteLeafUnfinishedMass_eq_zero_of_localExtinctionProb_eq_one hQ hV₀ hreach
        (eq_one_of_reach_of_generatingMap_eq hQ (fun S => localExtinctionProb_le_one _ {o} S)
          (generatingMap_localExtinctionProb _ {o}) hRS h), not_lt.1 fun hlt => ?_⟩⟩
    exact (localExtinctionProb_singleton_lt_one_of_reach_of_reach hG hQ hRS (hreach S S.2)
      hlt).ne h
  · exact fun h => localExtinctionProb_singleton_eq_one_of_forall_localRate_le_one hG hQ hV₀ ho
      h.1 fun S hS hRS _ => h.2 ⟨S, hS⟩ hRS

/-- **Local survival from a start, by the classes of the core rules between**: let `Q` be a proper
law with `q > 0` at every rule, `V₀` a finite set of rules, `o ∈ V₀` and `R` any rule. If the pieces
at `R` and at the rules of `V₀` between `R` and `o` have finitely many leaves in `V₀` almost surely
(`em^∞_{V₀} = 0` there), then `o` is visited from `R` at infinitely many depths with positive
probability iff some rule `S` of `V₀` between `R` and `o` has local rate above one in `M^{V₀}`. -/
theorem localExtinctionProb_singleton_lt_one_iff_of_infiniteLeafUnfinishedMass_eq_zero
    [Countable V] {Q : G.ProperLaw} (hq : ∀ R, 0 < G.extinctionVector Q.rows R) {V₀ : Set V}
    (hV₀ : V₀.Finite) {o R : V} (ho : o ∈ V₀)
    (hR : G.infiniteLeafUnfinishedMass Q.rows V₀ R = 0)
    (h : ∀ S ∈ V₀, Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) R S →
      Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) S o →
        G.infiniteLeafUnfinishedMass Q.rows V₀ S = 0) :
    G.localExtinctionProb Q.rows {o} R < 1 ↔
      ∃ S : V₀, Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) R S ∧
        Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) S o ∧
          1 < ((G.meanMatrix Q.rows).firstEntranceKernel V₀).convergenceNorm S := by
  have hG := Q.productive_supportSkeleton hq
  have hQ := Q.isPositiveLaw_supportLaw
  have hem := infiniteLeafUnfinishedMass_supportLaw Q V₀
  have hr := reach_supportSkeleton_iff Q
  simp only [← hr] at h ⊢
  rw [← hem] at hR h
  rw [← Q.meanMatrix_supportLaw, ← Q.localExtinctionProb_supportLaw]
  constructor
  · intro hlt
    by_contra hne
    refine hlt.ne (localExtinctionProb_singleton_eq_one_of_forall_localRate_le_one hG hQ hV₀ ho hR
      fun S hS hRS hSo => ⟨h S hS hRS hSo, ?_⟩)
    exact (NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff _ V₀ ⟨S, hS⟩).1
      (not_lt.1 fun hS1 => hne ⟨⟨S, hS⟩, hRS, hSo, hS1⟩)
  · rintro ⟨S, hRS, hSo, hS1⟩
    exact localExtinctionProb_singleton_lt_one_of_reach_of_reach hG hQ hRS hSo (not_le.1 fun hle =>
      (not_le.2 hS1) ((NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff _ V₀ S).2 hle))

/-- **Local survival from a start where the pieces are finite**: for a proper law with `q > 0` at
every rule, a finite set `V₀` of rules, `o ∈ V₀`, and row mass one at `R` and at the rules of `V₀`
between `R` and `o`, `o` is visited from `R` at infinitely many depths with positive probability iff
some rule of `V₀` between `R` and `o` has local rate above one in `M^{V₀}`. -/
theorem localExtinctionProb_singleton_lt_one_iff_of_rowMass_eq_one [Countable V] {Q : G.ProperLaw}
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) {V₀ : Set V} (hV₀ : V₀.Finite) {o R : V}
    (ho : o ∈ V₀) (hR : G.rowMass Q.rows V₀ R = 1)
    (h : ∀ S ∈ V₀, Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) R S →
      Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) S o →
        G.rowMass Q.rows V₀ S = 1) :
    G.localExtinctionProb Q.rows {o} R < 1 ↔
      ∃ S : V₀, Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) R S ∧
        Relation.ReflTransGen (fun a b => G.meanMatrix Q.rows a b ≠ 0) S o ∧
          1 < ((G.meanMatrix Q.rows).firstEntranceKernel V₀).convergenceNorm S := by
  have hem : ∀ S, G.rowMass Q.rows V₀ S = 1 → G.infiniteLeafUnfinishedMass Q.rows V₀ S = 0 :=
    fun S hS => tsub_eq_zero_of_le (hS ▸ rowMass_le_finiteLeafMass Q V₀ S)
  exact localExtinctionProb_singleton_lt_one_iff_of_infiniteLeafUnfinishedMass_eq_zero hq hV₀ ho
    (hem R hR) fun S hS hRS hSo => hem S (h S hS hRS hSo)

/-- **The first-entrance means alone, where no infinite entry leaves its class**: let `Q` be a
proper law with `q > 0` at every rule, `V₀` a finite set of rules, and `R`, `o` rules of `V₀`. If
every infinite entry `M^{V₀}(S, T)` with `S` reached from `R` and `T` reaching `o` has `T` reaching
`S`, then `o` is visited from `R` at infinitely many depths with positive probability iff some rule
`S` of `V₀` between `R` and `o` has local rate above one in `M^{V₀}`. Every reach is read on the
nonzero entries of `M^{V₀}`; the pieces may be infinite with positive probability. -/
theorem localExtinctionProb_singleton_lt_one_iff_of_firstEntranceKernel [Countable V]
    {Q : G.ProperLaw} (hq : ∀ R, 0 < G.extinctionVector Q.rows R) {V₀ : Set V} (hV₀ : V₀.Finite)
    (R o : V₀)
    (htop : ∀ S T : V₀,
      Relation.ReflTransGen
        (fun a b => (G.meanMatrix Q.rows).firstEntranceKernel V₀ a b ≠ 0) R S →
      Relation.ReflTransGen
        (fun a b => (G.meanMatrix Q.rows).firstEntranceKernel V₀ a b ≠ 0) T o →
      (G.meanMatrix Q.rows).firstEntranceKernel V₀ S T = ⊤ →
        Relation.ReflTransGen
          (fun a b => (G.meanMatrix Q.rows).firstEntranceKernel V₀ a b ≠ 0) T S) :
    G.localExtinctionProb Q.rows {(o : V)} R < 1 ↔
      ∃ S : V₀,
        Relation.ReflTransGen
          (fun a b => (G.meanMatrix Q.rows).firstEntranceKernel V₀ a b ≠ 0) R S ∧
        Relation.ReflTransGen
          (fun a b => (G.meanMatrix Q.rows).firstEntranceKernel V₀ a b ≠ 0) S o ∧
          1 < ((G.meanMatrix Q.rows).firstEntranceKernel V₀).convergenceNorm S := by
  set K := G.meanMatrix Q.rows with hK
  simp only [NonnegKernel.reflTransGen_firstEntranceKernel_iff] at htop ⊢
  -- the rules of `V₀` that reach `o`
  set H : Set V := {S ∈ V₀ | Relation.ReflTransGen (fun a b => K a b ≠ 0) S o} with hH
  have hHV : H ⊆ V₀ := fun S hS => hS.1
  have hHfin : H.Finite := hV₀.subset hHV
  have hcore := localExtinctionProb_singleton_eq_one_iff_core hq hHfin (o := (o : V))
    ⟨o.2, Relation.ReflTransGen.refl⟩ (fun S hS => hS.2) R
  have hconv : ∀ (S : V) (h1 : S ∈ H) (h2 : S ∈ V₀),
      (K.firstEntranceKernel H).convergenceNorm ⟨S, h1⟩ ≤ 1 ↔
        (K.firstEntranceKernel V₀).convergenceNorm ⟨S, h2⟩ ≤ 1 := fun S h1 h2 => by
    rw [NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff,
      NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff]
  constructor
  · intro hlt
    by_contra hne
    have hle : ∀ S : V₀, Relation.ReflTransGen (fun a b => K a b ≠ 0) R S →
        Relation.ReflTransGen (fun a b => K a b ≠ 0) S o →
          (K.firstEntranceKernel V₀).convergenceNorm S ≤ 1 := fun S h1 h2 =>
      not_lt.1 fun h3 => hne ⟨S, h1, h2, h3⟩
    have hRo : Relation.ReflTransGen (fun a b => K a b ≠ 0) (R : V) o := by
      by_contra hRo
      exact hlt.ne (localExtinctionProb_singleton_eq_one_of_not_reflTransGen Q hRo)
    have hem : ∀ S : V₀, Relation.ReflTransGen (fun a b => K a b ≠ 0) R S →
        Relation.ReflTransGen (fun a b => K a b ≠ 0) S o →
          G.infiniteLeafUnfinishedMass Q.rows H S = 0 := by
      intro S hRS hSo
      have hS : (S : V) ∈ H := ⟨S.2, hSo⟩
      refine infiniteLeafUnfinishedMass_eq_zero Q H ?_
      rw [NonnegKernel.potential_smul,
        NonnegKernel.green_taboo_mul_smul_indicator_apply K H 1 ⟨S, hS⟩, NonnegKernel.smul_apply]
      have := hHfin.to_subtype
      have := Fintype.ofFinite H
      rw [tsum_fintype]
      refine ENNReal.sum_ne_top.2 fun T _ => ?_
      rw [Pi.one_apply, mul_one, NonnegKernel.firstEntranceKernel_apply_eq_of_subset K hHV _ T
        fun k hk hkH hkT => hkH ⟨hk, hkT.trans T.2.2⟩]
      intro hST
      have hTS := htop S ⟨T, T.2.1⟩ hRS T.2.2 hST
      have hST0 : (K.firstEntranceKernel V₀) S ⟨T, T.2.1⟩ ≠ 0 := fun h0 => by
        rw [h0] at hST
        exact ENNReal.zero_ne_top hST
      exact (not_lt.2 (hle S hRS hSo)) (NonnegKernel.one_lt_convergenceNorm_of_apply_eq_top _
        (NonnegKernel.self_mem_communicatingClass _ S)
        ⟨Relation.ReflTransGen.single hST0,
          (NonnegKernel.reflTransGen_firstEntranceKernel_iff K V₀ _ _).2 hTS⟩ hST)
    exact hlt.ne (hcore.2 ⟨hem R Relation.ReflTransGen.refl hRo, fun S hRS =>
      ⟨hem ⟨S, S.2.1⟩ hRS S.2.2, (hconv S S.2 S.2.1).2 (hle ⟨S, S.2.1⟩ hRS S.2.2)⟩⟩)
  · rintro ⟨S, hRS, hSo, hS1⟩
    refine lt_of_le_of_ne (localExtinctionProb_le_one Q _ _) fun h1 => ?_
    exact (not_le.2 hS1) ((hconv S ⟨S.2, hSo⟩ S.2).1 ((hcore.1 h1).2 ⟨S, S.2, hSo⟩ hRS).2)

end CountableSkeleton

end PricedGrammars

end
