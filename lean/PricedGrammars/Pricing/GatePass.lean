/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargeCeiling
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Pricing.PricingOutput

/-!
# The gate as one pass over the references

The gate of a skeleton, written as a run with counters. Every production carries the number of
its references not read yet and the charge accumulated along the references read so far. A round
reads the references to the rules admitted in the round before, and to no other rule; it admits
the rules at which some production has just had its last reference read, and records for each the
round, that production, and a bound, the value along it of the recursion that defines the
structural bound; the structural bound itself follows depth-lowering productions of its own choice.
After as many rounds as there are rules the run has admitted exactly the productive rules, at their
productive depths, each with a depth-lowering production, and has read every reference to a
productive rule exactly once and no other reference: each reference is read at most once, and on a
productive skeleton exactly once.

## Main definitions

* `Skeleton.GatePass` — the state of the run.
* `Skeleton.gatePassStart`, `Skeleton.gatePassRound`, `Skeleton.gatePass` — the state before the
  first reference is read, one round, and the state after a number of rounds.
* `Skeleton.totalReferences` — the number of references of a skeleton, with multiplicity.

## Main results

* `Skeleton.gatePass_isGatePassAt` — the state after `k` rounds, field by field.
* `Skeleton.gatePass_card` — after `|V|` rounds: the admitted rules are the productive ones, the
  recorded round is the productive depth, the recorded production is depth-lowering, the recorded
  bound satisfies the recursion of the structural bound along it, nothing is left to read, and
  the number of references read is the number of references to productive rules.
* `Skeleton.reads_gatePass_le` — at every round count, at most `totalReferences` references have
  been read.
* `Skeleton.reads_gatePass_card_of_productive` — on a productive skeleton the pass reads exactly
  `totalReferences` references.
* `Skeleton.bound_gatePass_card_pos` — at a positive charge and unnormalised shares the recorded
  bound is positive at every productive rule.
* `Skeleton.isSupersolution_bound_gatePass_card` — on a productive skeleton, at a positive charge
  and unnormalised shares, the recorded bound is a supersolution of the charged operator.
* `Skeleton.le_bound_gatePass_card_of_isNonnegFixedPoint` — there every nonnegative fixed point of
  the charged operator, the solved charge, lies below the recorded bound.

## Modeling decisions

* **What a read is.** A reference is an occurrence of a rule in a production, so a production
  `p` has `Σ_S c_p(S)` references. The field `reads` grows in a round by the number of
  occurrences, over all productions, of the rules admitted in the round before: these are the
  only entries of the reference table the round uses, both for the counters and for the
  accumulated charges.
* **The start.** Before the first round the run reads, once at each production, its number of
  references and its charge; the rules with a production referencing no rule are admitted. These
  readings are one per production and are not counted in `reads`.
* **Any charge and shares.** The accumulated charge and the recorded bound are defined for every
  pair of tables `γ`, `m`; the recursion of `Skeleton.gatePass_card` is an identity of real
  numbers and asks no sign of them.
* **Choice.** Where several productions of a rule are completed in one round, one of them is
  recorded by a choice; every statement holds for whichever is recorded.

## Scope

* The count is a count of references read. No machine model is fixed, and the cost of holding the
  counters and the sets is not stated.
* The recorded bound follows the productions this run records. Where a rule has several
  depth-lowering productions it need not be `Skeleton.structuralBound`, whose recursion follows
  the productions `Skeleton.witnessProduction` chooses. Each of the two lies above the solved
  charge; neither is compared with the other.

## Tags

skeleton, gate, productive rule, productive depth, structural bound, worklist
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- The number of references of a skeleton: the occurrences of rules in productions, counted with
multiplicity. -/
def totalReferences : ℕ := ∑ S, ∑ R, ∑ p : G.Production R, G.mult R p S

/-- The state of the gate's pass: for each production, how many of its references are not read
yet and the charge accumulated so far; the rules admitted, those admitted in the last round, and
for each admitted rule the round, a completed production and the bound along it; and the number
of references read. -/
structure GatePass where
  /-- The number of references of a production that have not been read. -/
  unread : ∀ R, G.Production R → ℕ
  /-- The charge of a production plus the bounds of its references read so far. -/
  accumulated : ∀ R, G.Production R → ℝ
  /-- The rules admitted so far. -/
  admitted : Finset V
  /-- The rules admitted in the last round. -/
  fresh : Finset V
  /-- The round in which a rule was admitted (`0` before it is). -/
  stage : V → ℕ
  /-- The completed production recorded at a rule when it is admitted (an arbitrary one before it
is). -/
  chosen : ∀ R, G.Production R
  /-- The bound recorded at a rule when it is admitted (`0` before it is). -/
  bound : V → ℝ
  /-- The number of the next round; the admissions at the start count as round one. -/
  round : ℕ
  /-- The number of references read so far. -/
  reads : ℕ

open Classical in
/-- The state before any reference is read: the rules with a production referencing no rule are
admitted. -/
noncomputable def gatePassStart (γ m : G.ProdFun) : G.GatePass where
  unread R p := ∑ S, G.mult R p S
  accumulated R p := γ R p
  admitted := {R | ∃ p : G.Production R, ∑ S, G.mult R p S = 0}
  fresh := {R | ∃ p : G.Production R, ∑ S, G.mult R p S = 0}
  stage R := if ∃ p : G.Production R, ∑ S, G.mult R p S = 0 then 1 else 0
  chosen R := if h : ∃ p : G.Production R, ∑ S, G.mult R p S = 0 then h.choose
    else Classical.arbitrary _
  bound R := if h : ∃ p : G.Production R, ∑ S, G.mult R p S = 0 then
    (G.n R : ℝ) / m R h.choose * γ R h.choose else 0
  round := 2
  reads := 0

namespace GatePass

variable {G} (st : G.GatePass)

/-- The counters after the references to the freshly admitted rules are read. -/
def unreadNext (R : V) (p : G.Production R) : ℕ :=
  st.unread R p - ∑ S ∈ st.fresh, G.mult R p S

/-- The accumulated charges after the references to the freshly admitted rules are read. -/
def accumulatedNext (R : V) (p : G.Production R) : ℝ :=
  st.accumulated R p + ∑ S ∈ st.fresh, (G.mult R p S : ℝ) * st.bound S

/-- A rule is admitted in this round: it was not admitted before, and one of its productions has
its last reference read in this round. -/
def Completed (R : V) : Prop :=
  R ∉ st.admitted ∧ ∃ p : G.Production R, st.unread R p ≠ 0 ∧ st.unreadNext R p = 0

end GatePass

open Classical in
/-- One round of the pass: it reads the references to the freshly admitted rules, and admits the
rules at which a production has just been completed. -/
noncomputable def gatePassRound (m : G.ProdFun) (st : G.GatePass) : G.GatePass where
  unread := st.unreadNext
  accumulated := st.accumulatedNext
  admitted := st.admitted ∪ ({R | st.Completed R} : Finset V)
  fresh := {R | st.Completed R}
  stage R := if st.Completed R then st.round else st.stage R
  chosen R := if h : st.Completed R then h.2.choose else st.chosen R
  bound R := if h : st.Completed R then
    (G.n R : ℝ) / m R h.2.choose * st.accumulatedNext R h.2.choose else st.bound R
  round := st.round + 1
  reads := st.reads + ∑ S ∈ st.fresh, ∑ R, ∑ p : G.Production R, G.mult R p S

/-- The state of the pass after `k` rounds. -/
noncomputable def gatePass (γ m : G.ProdFun) (k : ℕ) : G.GatePass :=
  (G.gatePassRound m)^[k] (G.gatePassStart γ m)

theorem gatePass_zero (γ m : G.ProdFun) : G.gatePass γ m 0 = G.gatePassStart γ m := rfl

theorem gatePass_succ (γ m : G.ProdFun) (k : ℕ) :
    G.gatePass γ m (k + 1) = G.gatePassRound m (G.gatePass γ m k) := by
  rw [gatePass, Function.iterate_succ_apply', ← gatePass]

open Classical in
/-- What the state holds after `k` rounds: the rules admitted are the productive ones of productive
depth at most `k + 1`, the fresh ones those of depth exactly `k + 1`; the references read are those
to the productive rules of depth at most `k`; and each admitted rule carries its depth, a
depth-lowering production and the bound along it. -/
structure IsGatePassAt (γ m : G.ProdFun) (k : ℕ) (st : G.GatePass) : Prop where
  /-- The number of the next round is `k + 2`: the admissions at the start count as round one. -/
  round_eq : st.round = k + 2
  /-- The admitted rules are the stage `k + 1`. -/
  mem_admitted : ∀ R, R ∈ st.admitted ↔ R ∈ G.prodStage (k + 1)
  /-- The fresh rules are those of the stage `k + 1` outside the stage `k`. -/
  mem_fresh : ∀ R, R ∈ st.fresh ↔ R ∈ G.prodStage (k + 1) ∧ R ∉ G.prodStage k
  /-- The references read at a production are those to the rules of the stage `k`. -/
  unread_add : ∀ R p, st.unread R p + ∑ S with S ∈ G.prodStage k, G.mult R p S =
    ∑ S, G.mult R p S
  /-- The accumulated charge of a production is its charge plus the recorded bounds of its
references to the rules of the stage `k`. -/
  accumulated_eq : ∀ R p, st.accumulated R p =
    γ R p + ∑ S with S ∈ G.prodStage k, (G.mult R p S : ℝ) * st.bound S
  /-- The references read in all are those to the rules of the stage `k`, with multiplicity. -/
  reads_eq : st.reads = ∑ S with S ∈ G.prodStage k, ∑ R, ∑ p : G.Production R, G.mult R p S
  /-- The recorded round is the productive depth. -/
  stage_eq : ∀ R ∈ st.admitted, st.stage R = G.depth R
  /-- The recorded production is depth-lowering. -/
  chosen_isWitness : ∀ R ∈ st.admitted, G.IsWitnessProduction (st.chosen R)
  /-- The recorded bound follows the recorded production. -/
  bound_eq : ∀ R ∈ st.admitted, st.bound R = (G.n R : ℝ) / m R (st.chosen R) *
    (γ R (st.chosen R) + ∑ S, (G.mult R (st.chosen R) S : ℝ) * st.bound S)

variable {G}

theorem depth_eq_of_mem_of_not_mem {R : V} {k : ℕ} (h : R ∈ G.prodStage (k + 1))
    (h' : R ∉ G.prodStage k) : G.depth R = k + 1 := by
  refine le_antisymm (G.depth_le h) ?_
  by_contra hlt
  exact h' (G.prodStage_mono (by omega)
    (G.mem_prodStage_depth (G.isProductive_of_mem_prodStage h)))

theorem isWitnessProduction_of_forall_mem {R : V} {k : ℕ} {p : G.Production R}
    (hR : G.depth R = k + 1) (hp : ∀ S, G.mult R p S ≠ 0 → S ∈ G.prodStage k) :
    G.IsWitnessProduction p := fun S hS =>
  ⟨G.isProductive_of_mem_prodStage (hp S hS), by have := G.depth_le (hp S hS); omega⟩

variable (G)

theorem isGatePassAt_start (γ m : G.ProdFun) :
    G.IsGatePassAt γ m 0 (G.gatePassStart γ m) := by
  classical
  have hstage : ∀ R, (∃ p : G.Production R, ∑ S, G.mult R p S = 0) ↔ R ∈ G.prodStage 1 := by
    intro R
    simp [prodStage]
  have hdepth : ∀ R, R ∈ G.prodStage 1 → G.depth R = 0 + 1 := fun R hR =>
    depth_eq_of_mem_of_not_mem hR (by simp [prodStage])
  have hchosen : ∀ R (h : ∃ p : G.Production R, ∑ S, G.mult R p S = 0),
      (G.gatePassStart γ m).chosen R = h.choose := fun R h => by
    simp only [gatePassStart, dif_pos h]
  constructor
  · rfl
  · intro R; simp only [gatePassStart, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hstage R
  · intro R
    simp only [gatePassStart, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [prodStage]
  · intro R p; simp [gatePassStart, prodStage]
  · intro R p; simp [gatePassStart, prodStage]
  · simp [gatePassStart, prodStage]
  · intro R hR
    simp only [gatePassStart, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
    rw [if_pos hR, hdepth R ((hstage R).1 hR)]
  · intro R hR
    simp only [gatePassStart, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    rw [hchosen R hR]
    refine isWitnessProduction_of_forall_mem (hdepth R ((hstage R).1 hR)) fun S hS => ?_
    exact absurd ((Finset.sum_eq_zero_iff.1 hR.choose_spec) S (Finset.mem_univ S)) hS
  · intro R hR
    simp only [gatePassStart, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    rw [hchosen R hR]
    have h0 : ∀ S, G.mult R hR.choose S = 0 := fun S =>
      (Finset.sum_eq_zero_iff.1 hR.choose_spec) S (Finset.mem_univ S)
    simp only [h0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    simp only [gatePassStart, dif_pos hR]

theorem IsGatePassAt.next {γ m : G.ProdFun} {k : ℕ} {st : G.GatePass}
    (h : G.IsGatePassAt γ m k st) : G.IsGatePassAt γ m (k + 1) (G.gatePassRound m st) := by
  classical
  have hfilter : (Finset.univ.filter fun S => S ∈ G.prodStage (k + 1)) =
      (Finset.univ.filter fun S => S ∈ G.prodStage k) ∪ st.fresh := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, h.mem_fresh]
    exact ⟨fun hS => (Classical.em _).imp_right fun h' => ⟨hS, h'⟩,
      fun hS => hS.elim (fun h' => G.prodStage_subset_succ k h') fun h' => h'.1⟩
  have hdisj : Disjoint (Finset.univ.filter fun S => S ∈ G.prodStage k) st.fresh := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    exact ((h.mem_fresh S).1 hS').2 (Finset.mem_filter.1 hS).2
  have hunread : ∀ R p, st.unreadNext R p + ∑ S with S ∈ G.prodStage (k + 1), G.mult R p S =
      ∑ S, G.mult R p S := by
    intro R p
    have h1 := h.unread_add R p
    have h2 : ∑ S with S ∈ G.prodStage (k + 1), G.mult R p S ≤ ∑ S, G.mult R p S :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [hfilter, Finset.sum_union hdisj] at h2 ⊢
    rw [GatePass.unreadNext]
    omega
  have hzero : ∀ {j : ℕ} {u : ℕ} {R : V} {p : G.Production R},
      u + ∑ S with S ∈ G.prodStage j, G.mult R p S = ∑ S, G.mult R p S →
      (u = 0 ↔ ∀ S, G.mult R p S ≠ 0 → S ∈ G.prodStage j) := by
    intro j u R p hu
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => S ∈ G.prodStage j),
      add_comm u, Nat.add_left_cancel_iff] at hu
    rw [hu, Finset.sum_eq_zero_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' fun S => ⟨fun hS h0 => by by_contra hc; exact h0 (hS hc),
      fun hS hc => by by_contra h0; exact hc (hS h0)⟩
  have hcompl : ∀ R, st.Completed R ↔ R ∈ G.prodStage (k + 2) ∧ R ∉ G.prodStage (k + 1) := by
    intro R
    rw [GatePass.Completed, h.mem_admitted, and_comm]
    refine and_congr_left fun hR => ?_
    constructor
    · rintro ⟨p, -, hp⟩
      exact Or.inr ⟨p, (hzero (hunread R p)).1 hp⟩
    · rintro (hR' | ⟨p, hp⟩)
      · exact absurd hR' hR
      · refine ⟨p, fun h0 => hR ?_, (hzero (hunread R p)).2 hp⟩
        exact Or.inr ⟨p, (hzero (h.unread_add R p)).1 h0⟩
  have hadm : ∀ R, R ∈ (G.gatePassRound m st).admitted ↔ R ∈ G.prodStage (k + 2) := by
    intro R
    simp only [gatePassRound, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      h.mem_admitted, hcompl]
    exact ⟨fun hR => hR.elim (fun h' => G.prodStage_subset_succ (k + 1) h') fun h' => h'.1,
      fun hR => (Classical.em _).imp_right fun h' => ⟨hR, h'⟩⟩
  have hbold : ∀ S ∈ st.admitted, (G.gatePassRound m st).bound S = st.bound S := by
    intro S hS
    have hS' : ¬ st.Completed S := fun hc => hc.1 hS
    simp only [gatePassRound, dif_neg hS']
  have hacc : ∀ R p, (G.gatePassRound m st).accumulated R p = γ R p +
      ∑ S with S ∈ G.prodStage (k + 1), (G.mult R p S : ℝ) * (G.gatePassRound m st).bound S := by
    intro R p
    rw [Finset.sum_congr rfl fun S hS => by
      rw [hbold S ((h.mem_admitted S).2 (Finset.mem_filter.1 hS).2)]]
    rw [hfilter, Finset.sum_union hdisj, ← add_assoc, ← h.accumulated_eq R p]
    rfl
  have hold : ∀ R ∈ (G.gatePassRound m st).admitted, ¬ st.Completed R → R ∈ st.admitted := by
    intro R hR hc
    rw [hadm] at hR
    rw [h.mem_admitted]
    by_contra h'
    exact hc ((hcompl R).2 ⟨hR, h'⟩)
  have hspec : ∀ R (hc : st.Completed R), ∀ S, G.mult R hc.2.choose S ≠ 0 →
      S ∈ G.prodStage (k + 1) := fun R hc =>
    (hzero (hunread R hc.2.choose)).1 hc.2.choose_spec.2
  constructor
  · simp [gatePassRound, h.round_eq]
  · exact hadm
  · intro R
    simp only [gatePassRound, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcompl R
  · exact hunread
  · exact hacc
  · rw [hfilter, Finset.sum_union hdisj, ← h.reads_eq]
    rfl
  · intro R hR
    by_cases hc : st.Completed R
    · have := (hcompl R).1 hc
      simp only [gatePassRound, if_pos hc, h.round_eq, depth_eq_of_mem_of_not_mem this.1 this.2]
    · simp only [gatePassRound, if_neg hc]
      exact h.stage_eq R (hold R hR hc)
  · intro R hR
    by_cases hc : st.Completed R
    · have := (hcompl R).1 hc
      simp only [gatePassRound, dif_pos hc]
      exact isWitnessProduction_of_forall_mem (depth_eq_of_mem_of_not_mem this.1 this.2)
        (hspec R hc)
    · simp only [gatePassRound, dif_neg hc]
      exact h.chosen_isWitness R (hold R hR hc)
  · intro R hR
    by_cases hc : st.Completed R
    · have hch : (G.gatePassRound m st).chosen R = hc.2.choose := by
        simp only [gatePassRound, dif_pos hc]
      have hbd : (G.gatePassRound m st).bound R = (G.n R : ℝ) / m R hc.2.choose *
          (G.gatePassRound m st).accumulated R hc.2.choose := by
        simp only [gatePassRound, dif_pos hc]
      rw [hch, hbd, hacc]
      congr 2
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_
      have : G.mult R hc.2.choose S = 0 := by
        by_contra h0
        exact hS (Finset.mem_filter.2 ⟨Finset.mem_univ S, hspec R hc S h0⟩)
      rw [this, Nat.cast_zero, zero_mul]
    · have hRo := hold R hR hc
      have hch : (G.gatePassRound m st).chosen R = st.chosen R := by
        simp only [gatePassRound, dif_neg hc]
      rw [hbold R hRo, hch, h.bound_eq R hRo]
      congr 2
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h0 : G.mult R (st.chosen R) S = 0
      · rw [h0, Nat.cast_zero, zero_mul, zero_mul]
      · have hw := h.chosen_isWitness R hRo S h0
        have hd := G.depth_le ((h.mem_admitted R).1 hRo)
        rw [hbold S ((h.mem_admitted S).2 (G.prodStage_mono (by omega)
          (G.mem_prodStage_depth hw.1)))]

/-- **The state of the pass after `k` rounds**, field by field. -/
theorem gatePass_isGatePassAt (γ m : G.ProdFun) (k : ℕ) :
    G.IsGatePassAt γ m k (G.gatePass γ m k) := by
  induction k with
  | zero => exact G.isGatePassAt_start γ m
  | succ k ih => rw [gatePass_succ]; exact ih.next

/-- **Each reference is read at most once**: after any number of rounds the pass has read at most
as many references as the skeleton has. -/
theorem reads_gatePass_le (γ m : G.ProdFun) (k : ℕ) :
    (G.gatePass γ m k).reads ≤ G.totalReferences := by
  classical
  rw [(G.gatePass_isGatePassAt γ m k).reads_eq]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem mem_prodStage_iff_of_card_le {R : V} {k : ℕ} (hk : Fintype.card V ≤ k) :
    R ∈ G.prodStage k ↔ G.IsProductive R :=
  ⟨G.isProductive_of_mem_prodStage, fun h =>
    G.prodStage_mono ((G.depth_le_card h).trans hk) (G.mem_prodStage_depth h)⟩

open Classical in
/-- **The gate in one pass.** After as many rounds as there are rules: the admitted rules are the
productive ones; each carries its productive depth, a depth-lowering production, and a bound
satisfying the recursion of the structural bound along that production; no rule is left whose
references are to be read; and the references read are those to productive rules, each once. -/
theorem gatePass_card (γ m : G.ProdFun) :
    (∀ R, R ∈ (G.gatePass γ m (Fintype.card V)).admitted ↔ G.IsProductive R) ∧
    (∀ R, G.IsProductive R → (G.gatePass γ m (Fintype.card V)).stage R = G.depth R) ∧
    (∀ R, G.IsProductive R →
      G.IsWitnessProduction ((G.gatePass γ m (Fintype.card V)).chosen R)) ∧
    (∀ R, G.IsProductive R → (G.gatePass γ m (Fintype.card V)).bound R =
      (G.n R : ℝ) / m R ((G.gatePass γ m (Fintype.card V)).chosen R) *
        (γ R ((G.gatePass γ m (Fintype.card V)).chosen R) +
          ∑ S, (G.mult R ((G.gatePass γ m (Fintype.card V)).chosen R) S : ℝ) *
            (G.gatePass γ m (Fintype.card V)).bound S)) ∧
    (G.gatePass γ m (Fintype.card V)).fresh = ∅ ∧
    (G.gatePass γ m (Fintype.card V)).reads =
      ∑ S with G.IsProductive S, ∑ R, ∑ p : G.Production R, G.mult R p S := by
  have h := G.gatePass_isGatePassAt γ m (Fintype.card V)
  have hadm : ∀ R, R ∈ (G.gatePass γ m (Fintype.card V)).admitted ↔ G.IsProductive R :=
    fun R => (h.mem_admitted R).trans (G.mem_prodStage_iff_of_card_le (Nat.le_succ _))
  refine ⟨hadm, fun R hR => h.stage_eq R ((hadm R).2 hR),
    fun R hR => h.chosen_isWitness R ((hadm R).2 hR),
    fun R hR => h.bound_eq R ((hadm R).2 hR), ?_, ?_⟩
  · refine Finset.eq_empty_of_forall_notMem fun R hR => ?_
    have := (h.mem_fresh R).1 hR
    exact this.2 ((G.mem_prodStage_iff_of_card_le le_rfl).2
      (G.isProductive_of_mem_prodStage this.1))
  · rw [h.reads_eq]
    simp only [G.mem_prodStage_iff_of_card_le le_rfl]

/-- On a productive skeleton the pass reads each reference exactly once. -/
theorem reads_gatePass_card_of_productive (hG : G.Productive) (γ m : G.ProdFun) :
    (G.gatePass γ m (Fintype.card V)).reads = G.totalReferences := by
  classical
  rw [(G.gatePass_card γ m).2.2.2.2.2, Finset.filter_true_of_mem fun S _ => hG S]
  rfl

variable {G} {γ m : G.ProdFun}

/-- **The recorded bound is positive.** At a positive charge and unnormalised shares, after as many
rounds as there are rules the bound recorded at a productive rule is positive. -/
theorem bound_gatePass_card_pos (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {R : V}
    (hR : G.IsProductive R) : 0 < (G.gatePass γ m (Fintype.card V)).bound R := by
  obtain ⟨-, -, hwit, hbd, -, -⟩ := G.gatePass_card γ m
  induction R using (measure G.depth).wf.induction with
  | _ R ih =>
    rw [hbd R hR]
    refine mul_pos (div_pos (Nat.cast_pos.2 (G.n_pos R)) (hm R _))
      (add_pos_of_pos_of_nonneg (hγ R _) (Finset.sum_nonneg fun S _ => ?_))
    by_cases hS : G.mult R ((G.gatePass γ m (Fintype.card V)).chosen R) S = 0
    · rw [hS, Nat.cast_zero, zero_mul]
    · exact mul_nonneg (Nat.cast_nonneg _) (ih S (hwit R hR S hS).2 (hwit R hR S hS).1).le

/-- **The recorded bound is a supersolution** of the charged operator on a productive skeleton, at a
positive charge and unnormalised shares: keeping only the recorded production in the harmonic sum
at a rule gives `Φ_{γ,m}(b)(R) ≤ (n_R/m_p)·γ_b(p) = b(R)`, where `b` is the recorded bound and `p`
the production recorded at `R`. -/
theorem isSupersolution_bound_gatePass_card (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) :
    G.IsSupersolution γ m (G.gatePass γ m (Fintype.card V)).bound := by
  have h0 : ∀ R, 0 ≤ (G.gatePass γ m (Fintype.card V)).bound R := fun R =>
    (bound_gatePass_card_pos hγ hm (hG R)).le
  refine ⟨h0, fun R => ?_⟩
  exact (chargedPhiAtShares_le_div_mul_prodChargeFun hm
    (fun _ p => prodCharge_pos_of_pos_charge hγ h0 p) _).trans_eq
      ((G.gatePass_card γ m).2.2.2.1 R (hG R)).symm

/-- **The recorded bound lies above the solved charge**: on a productive skeleton, at a positive
charge and unnormalised shares, every nonnegative fixed point of the charged operator is at most
the bound the pass records, at every rule. -/
theorem le_bound_gatePass_card_of_isNonnegFixedPoint (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    Γ R ≤ (G.gatePass γ m (Fintype.card V)).bound R :=
  ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hΓ.isSubsolution
    (isSupersolution_bound_gatePass_card hG hγ hm) R

end Skeleton

end PricedGrammars
