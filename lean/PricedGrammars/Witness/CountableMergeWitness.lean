/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.AddStartMerge
public import PricedGrammars.Countable.CoarsestMerge
public import PricedGrammars.Witness.CountableBoundaryWalkWitness
public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountableDoublingResetWitness
public import PricedGrammars.Witness.CountableSurvivingOutputWitness
import Mathlib.Algebra.Order.Star.Real

/-!
# Which countable skeletons merge onto a finite one

Under a fresh start `s → ⟨R_0⟩`, three skeletons with infinitely many rules merge onto finite
one-rule grammars with that start:
* the binary walk `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n−1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩`
  (`n ∈ ℤ`), the skeleton of the walk family, of the third-fixed-point walk and of the branching
  walk on `ℤ`, onto `R → ε | ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩`;
* the doubling-reset skeleton `R_i → ⟨R_{i+1}⟩⟨R_{i+1}⟩ | ⟨R_0⟩⟨R_0⟩ | ε` onto
  `R → ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩ | ε`;
* the pass-stop chain `R_n → a | ⟨R_{n+1}⟩` onto `R → a | ⟨R⟩`, with the classes `{s}` and
  `{R_n : n ≥ 0}`.
The inexact profile `sp(a at R_n) = 1/(2(2 + 2^n))` of the chain is not share-consistent along
that merge; more strongly, along no merge of the chain onto finitely many rules at the pulled-back
unit charge is it share-consistent, since a share-consistent profile there is exact.

The boundary walk `R_0 → a | ⟨R_1⟩ | ⟨R_2⟩`, `R_n → ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩ | ⟨R_{n+2}⟩` merges onto
no skeleton with finitely many rules, with or without a fresh start: `R_n` lies in the stage
`prodStage k` exactly when `n < k`, and a merge keeps the stages, so its rule map is injective. Its
coarsest merge separates every two rules.

## Main definitions

* `CountableSkeleton.MergeWitness.binaryRule`, `CountableSkeleton.MergeWitness.doublingRule`,
  `CountableSkeleton.MergeWitness.passRule` — the one-rule targets.

## Main results

* `CountableSkeleton.MergeWitness.isBisimulationMerge_binaryWalk`,
  `CountableSkeleton.MergeWitness.isBisimulationMerge_doublingReset`,
  `CountableSkeleton.MergeWitness.isBisimulationMerge_passStop` — the three merges under fresh
  starts.
* `CountableSkeleton.MergeWitness.not_shareConsistent_passStop` — the chain's profile is not
  share-consistent along its merge;
  `CountableSkeleton.MergeWitness.not_shareConsistent_passStop_of_finite` — nor along any merge
  of the chain onto finitely many rules at the pulled-back unit charge.
* `CountableSkeleton.MergeWitness.mem_prodStage_boundaryWalk_iff` — `R_n ∈ Prod_k ↔ n < k`.
* `CountableSkeleton.MergeWitness.injective_of_isBisimulationMerge_boundaryWalk`,
  `CountableSkeleton.MergeWitness.infinite_of_isBisimulationMerge_boundaryWalk`,
  `CountableSkeleton.MergeWitness.infinite_of_isBisimulationMerge_boundaryWalk_addStart` — every
  merge of the boundary walk, with any start or under a fresh start, is injective on its rules and
  onto infinitely many rules.
* `CountableSkeleton.MergeWitness.merges_onto_finite` — the merges, the chain's profile and the
  boundary walk together.
* `CountableSkeleton.MergeWitness.coarsestMerge_boundaryWalk_iff`,
  `CountableSkeleton.MergeWitness.infinite_coarsestMerge_boundaryWalk` — its coarsest merge, for
  every datum and start, is the identity, with infinitely many classes.
* `CountableSkeleton.OneProductionWitness.passRule_isProductive_and_exists_refs_path` — on the
  one-rule target `R → a | ⟨R⟩` the rule has two productions, is productive, and starts an
  infinite path of references: the criterion
  `CountableSkeleton.isProductive_iff_not_exists_refs_path` needs one production per rule in the
  direction "productive implies every path ends".

## Modeling decisions

* The fresh start has one production (`ι = Unit`) aimed at `R_0`.
* The merges are of skeletons; a charge constant on matched productions (the unit charge, as
  in the chain's profile) is pulled back along them.

## Scope

Witness facts on four skeletons. The rounds at which the splitting of the boundary walk separates
each rule are not stated; only that the coarsest merge separates every two rules.
The converse direction of the productivity criterion ("every path ends implies productive") holds
on every countable skeleton (`CountableSkeleton.isProductive_of_acc_refs`); the target
`R → a | ⟨R⟩` witnesses only the hypothesis of the other direction.

## Tags

witness, merge, coarsest merge, fresh start, walk, chain, boundary walk, productive, path of
references
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace MergeWitness

/-! ### The one-rule targets -/

/-- **One binary rule** `R → ε | ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩`. -/
abbrev binaryRule : CountableSkeleton Unit where
  Production _ := Fin 4
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ := ![0, Finsupp.single () 2, Finsupp.single () 2, Finsupp.single () 2]

/-- **One doubling rule** `R → ⟨R⟩⟨R⟩ | ⟨R⟩⟨R⟩ | ε`. -/
abbrev doublingRule : CountableSkeleton Unit where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ := ![Finsupp.single () 2, Finsupp.single () 2, 0]

/-- **One pass rule** `R → a | ⟨R⟩`: production `false` is `a`, `true` references `R`. -/
abbrev passRule : CountableSkeleton Unit where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ b := Finsupp.single () b.toNat

/-! ### The merges -/

open SurvivingOutputWitness in
/-- **The binary walk merges onto one binary rule** under fresh starts aimed at `R_0`. -/
theorem isBisimulationMerge_binaryWalk :
    (binaryWalk.addStart fun _ : Unit => (0 : ℤ)).IsBisimulationMerge
      (binaryRule.addStart ((fun _ : ℤ => ()) ∘ fun _ : Unit => (0 : ℤ))) none
      (Option.map fun _ => ()) (addStartMap _ fun _ p => p) := by
  refine isBisimulationMerge_addStart _ (fun _ => ⟨0, rfl⟩) (fun _ => Function.bijective_id)
    fun n p => ?_
  change _ = (Finsupp.equivMapDomain (Equiv.addLeft n) (shift p)).mapDomain fun _ => ()
  rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  fin_cases p <;>
    simp [shift, Finsupp.mapDomain_single, Finsupp.mapDomain_add, ← Finsupp.single_add]

open DoublingResetWitness in
/-- **The doubling-reset skeleton merges onto one doubling rule** under fresh starts aimed at
`R_0`. -/
theorem isBisimulationMerge_doublingReset :
    (doublingReset.addStart fun _ : Unit => (0 : ℕ)).IsBisimulationMerge
      (doublingRule.addStart ((fun _ : ℕ => ()) ∘ fun _ : Unit => (0 : ℕ))) none
      (Option.map fun _ => ()) (addStartMap _ fun _ p => p) := by
  refine isBisimulationMerge_addStart _ (fun _ => ⟨0, rfl⟩) (fun _ => Function.bijective_id)
    fun n p => ?_
  fin_cases p <;> simp [Finsupp.mapDomain_single]

open InexactChainWitness in
/-- **The pass-stop chain merges onto one pass rule** under fresh starts aimed at `R_0`: the
classes are the fresh start and all the rules of the chain. -/
theorem isBisimulationMerge_passStop :
    (passStop.addStart fun _ : Unit => (0 : ℕ)).IsBisimulationMerge
      (passRule.addStart ((fun _ : ℕ => ()) ∘ fun _ : Unit => (0 : ℕ))) none
      (Option.map fun _ => ()) (addStartMap _ fun _ p => p) :=
  isBisimulationMerge_addStart _ (fun _ => ⟨0, rfl⟩) (fun _ => Function.bijective_id)
    fun _ _ => by simp [Finsupp.mapDomain_single]

open InexactChainWitness in
/-- **The chain's profile is not share-consistent** along its merge onto one pass rule: the
share of `a` is `1/6` at `R_0` and `1/8` at `R_1`, while a share-consistent profile gives both the
share of `a` at the one rule. -/
theorem not_shareConsistent_passStop
    (sp' : ∀ a, (passRule.addStart ((fun _ : ℕ => ()) ∘ fun _ : Unit => (0 : ℕ))).Production a →
      ℝ≥0∞) :
    ¬ ∀ (x : Option ℕ) (p : (passStop.addStart fun _ : Unit => (0 : ℕ)).Production x),
      passStop.addStartRows (fun _ : Unit => (0 : ℕ)) shares (fun _ => 1) x p =
        sp' (Option.map (fun _ => ()) x) (addStartMap (G := passStop) (G' := passRule)
          (π := fun _ : ℕ => ()) (fun _ : Unit => (0 : ℕ)) (fun _ p => p) x p) := by
  intro h
  have h0 := h (some 0) false
  have h1 := h (some 1) false
  change shares 0 false = sp' (some ()) false at h0
  change shares 1 false = sp' (some ()) false at h1
  have h01 := h0.trans h1.symm
  simp only [shares, Bool.false_eq_true, if_false] at h01
  rw [inv_inj] at h01
  norm_num at h01

open InexactChainWitness in
/-- **No merge of the chain onto finitely many rules makes its profile share-consistent** at the
pulled-back unit charge: such a profile would be exact, and the chain's profile is not. -/
theorem not_shareConsistent_passStop_of_finite {W : Type*} [Finite W] {G' : CountableSkeleton W}
    {s : ℕ} {π : ℕ → W} {f : ∀ R, passStop.Production R → G'.Production (π R)}
    (h : passStop.IsBisimulationMerge G' s π f) {γ' : ∀ a, G'.Production a → ℝ≥0}
    (hγ : ∀ R p, passStop.unitCharge R p = γ' (π R) (f R p))
    (sp' : ∀ a, G'.Production a → ℝ≥0∞) : ¬ ∀ R p, shares R p = sp' (π R) (f R p) := by
  intro hcons
  refine not_isExactProfile (h.isExactProfile_of_hasChargeFloor hγ hcons isShareProfile_shares ?_)
  exact (h.hasChargeFloor_iff hγ).1 ⟨1, one_pos, fun _ _ => le_rfl⟩

/-! ### The boundary walk merges onto no finite skeleton -/

open BoundaryWalkWitness in
/-- **The stages of the boundary walk**: `R_n ∈ Prod_k` exactly when `n < k`. -/
theorem mem_prodStage_boundaryWalk_iff (k n : ℕ) : n ∈ boundaryWalk.prodStage k ↔ n < k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [mem_prodStage_succ]
    constructor
    · rintro ⟨p, hp⟩
      rcases n with _ | m
      · exact Nat.succ_pos k
      · have hd := hp (dest (m + 1) p) (by simp)
        rw [ih] at hd
        have : m ≤ dest (m + 1) p := by
          unfold dest
          split_ifs <;> omega
        omega
    · intro hn
      refine ⟨0, fun S hS => ?_⟩
      rcases n with _ | m
      · simp at hS
      · have hS' : S = m := by
          by_contra hne
          exact hS (by simp [dest, Ne.symm hne])
        rw [ih, hS']
        omega

/-- Two rules with the same stages are equal. -/
theorem eq_of_forall_lt_iff {m n : ℕ} (h : ∀ k, m < k ↔ n < k) : m = n := by
  have h1 := (h (m + 1)).1 (Nat.lt_succ_self m)
  have h2 := (h (n + 1)).2 (Nat.lt_succ_self n)
  omega

open BoundaryWalkWitness in
/-- **Every merge of the boundary walk is injective on its rules**, with any start. -/
theorem injective_of_isBisimulationMerge_boundaryWalk {W : Type*} {G' : CountableSkeleton W}
    {s : ℕ} {π : ℕ → W} {f : ∀ R, boundaryWalk.Production R → G'.Production (π R)}
    (h : boundaryWalk.IsBisimulationMerge G' s π f) : Function.Injective π := by
  intro m n hmn
  refine eq_of_forall_lt_iff fun k => ?_
  rw [← mem_prodStage_boundaryWalk_iff, ← mem_prodStage_boundaryWalk_iff,
    h.mem_prodStage_iff, h.mem_prodStage_iff, hmn]

open BoundaryWalkWitness in
/-- **The boundary walk merges onto no skeleton with finitely many rules.** -/
theorem infinite_of_isBisimulationMerge_boundaryWalk {W : Type*} {G' : CountableSkeleton W}
    {s : ℕ} {π : ℕ → W} {f : ∀ R, boundaryWalk.Production R → G'.Production (π R)}
    (h : boundaryWalk.IsBisimulationMerge G' s π f) : Infinite W :=
  Infinite.of_injective π (injective_of_isBisimulationMerge_boundaryWalk h)

open BoundaryWalkWitness in
/-- **Under a fresh start the boundary walk still merges onto no skeleton with finitely many
rules**: every merge is injective on the old rules. -/
theorem infinite_of_isBisimulationMerge_boundaryWalk_addStart {W : Type} {G' : CountableSkeleton W}
    (target : Unit → ℕ) {s : Option ℕ} {π : Option ℕ → W}
    {f : ∀ R, (boundaryWalk.addStart target).Production R → G'.Production (π R)}
    (h : (boundaryWalk.addStart target).IsBisimulationMerge G' s π f) :
    Function.Injective (π ∘ some) ∧ Infinite W := by
  have hinj : Function.Injective (π ∘ some) := by
    intro m n hmn
    refine eq_of_forall_lt_iff fun k => ?_
    rw [← mem_prodStage_boundaryWalk_iff, ← mem_prodStage_boundaryWalk_iff,
      ← mem_prodStage_addStart_some target, ← mem_prodStage_addStart_some target,
      h.mem_prodStage_iff, h.mem_prodStage_iff]
    exact iff_of_eq (congrArg (· ∈ G'.prodStage k) hmn)
  exact ⟨hinj, Infinite.of_injective _ hinj⟩

open BoundaryWalkWitness in
/-- **The coarsest merge of the boundary walk is the identity**, for every datum and start. -/
theorem coarsestMerge_boundaryWalk_iff {D : Type*} (d : ∀ R, boundaryWalk.Production R → D)
    (s m n : ℕ) : boundaryWalk.coarsestMerge d s m n ↔ m = n :=
  ⟨fun hmn => injective_of_isBisimulationMerge_boundaryWalk (isBisimulationMerge_coarsestMerge s)
    (Quotient.sound hmn), fun h => h ▸ (boundaryWalk.coarsestMerge d s).iseqv.refl _⟩

open BoundaryWalkWitness in
/-- **The coarsest merge of the boundary walk has infinitely many classes.** -/
theorem infinite_coarsestMerge_boundaryWalk {D : Type*} (d : ∀ R, boundaryWalk.Production R → D)
    (s : ℕ) : Infinite (Quotient (boundaryWalk.coarsestMerge d s)) :=
  infinite_of_isBisimulationMerge_boundaryWalk (isBisimulationMerge_coarsestMerge (d := d) s)

open SurvivingOutputWitness DoublingResetWitness InexactChainWitness BoundaryWalkWitness in
/-- **Which of the witnesses merge onto a finite skeleton**: under fresh starts aimed at `R_0` the
binary walk, the doubling-reset skeleton and the pass-stop chain merge onto one binary rule, one
doubling rule and one pass rule, each under a fresh start; the chain's profile, `1/(2(2 + 2^n))` at
the terminal of `R_n`, is share-consistent along no merge onto finitely many rules at the
pulled-back unit charge; the boundary walk merges onto no skeleton with finitely many rules. -/
theorem merges_onto_finite :
    (binaryWalk.addStart fun _ : Unit => (0 : ℤ)).IsBisimulationMerge
      (binaryRule.addStart ((fun _ : ℤ => ()) ∘ fun _ : Unit => (0 : ℤ))) none
      (Option.map fun _ => ()) (addStartMap _ fun _ p => p) ∧
    (doublingReset.addStart fun _ : Unit => (0 : ℕ)).IsBisimulationMerge
      (doublingRule.addStart ((fun _ : ℕ => ()) ∘ fun _ : Unit => (0 : ℕ))) none
      (Option.map fun _ => ()) (addStartMap _ fun _ p => p) ∧
    (passStop.addStart fun _ : Unit => (0 : ℕ)).IsBisimulationMerge
      (passRule.addStart ((fun _ : ℕ => ()) ∘ fun _ : Unit => (0 : ℕ))) none
      (Option.map fun _ => ()) (addStartMap _ fun _ p => p) ∧
    (∀ {W : Type} [Finite W] {G' : CountableSkeleton W} {s : ℕ} {π : ℕ → W}
      {f : ∀ R, passStop.Production R → G'.Production (π R)},
      passStop.IsBisimulationMerge G' s π f → ∀ {γ' : ∀ a, G'.Production a → ℝ≥0},
      (∀ R p, passStop.unitCharge R p = γ' (π R) (f R p)) →
      ∀ sp' : ∀ a, G'.Production a → ℝ≥0∞, ¬ ∀ R p, shares R p = sp' (π R) (f R p)) ∧
    (∀ {W : Type} {G' : CountableSkeleton W} {s : ℕ} {π : ℕ → W}
      {f : ∀ R, boundaryWalk.Production R → G'.Production (π R)},
      boundaryWalk.IsBisimulationMerge G' s π f → Infinite W) :=
  ⟨isBisimulationMerge_binaryWalk, isBisimulationMerge_doublingReset,
    isBisimulationMerge_passStop, fun h _ hγ sp' => not_shareConsistent_passStop_of_finite h hγ sp',
    fun h => infinite_of_isBisimulationMerge_boundaryWalk h⟩

end MergeWitness

section

open PricedGrammars.CountableSkeleton.MergeWitness (passRule)

/-- **On `R → a | ⟨R⟩` the rule is productive and starts an infinite path of references**, and
it has two productions: one production per rule is needed for "productive iff no infinite path
of references". -/
theorem OneProductionWitness.passRule_isProductive_and_exists_refs_path :
    ¬ Subsingleton (passRule.Production ()) ∧ passRule.IsProductive () ∧
      ∃ f : ℕ → Unit, f 0 = () ∧ ∀ i, passRule.Refs (f i) (f (i + 1)) := by
  refine ⟨fun h => Bool.false_ne_true (h.elim false true), ?_, fun _ => (), rfl, fun _ => ?_⟩
  · exact IsProductive.step (G := passRule) false fun _ h => absurd (by simp) h
  · exact ⟨true, by simp⟩

end

end CountableSkeleton

end PricedGrammars
