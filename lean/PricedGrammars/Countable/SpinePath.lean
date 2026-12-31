/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.ChainPathLaw
public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Countable.ComponentFirstReturnFinishing
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SpineLaw

/-!
# The spine's path law

At a share profile `sp`, a nonnegative function `γ` in place of the charge and a solved charge `x`
(a fixed point of the charged operator finite and positive at every rule), the spine kernel
`𝔎_x(R, S) = M_x(R, S)·x(S)/x(R)` moves from a rule with total mass one minus its killing
`d_x(R)/x(R)`. This module reads the spine as a random path: the spine's path law from a rule `s` is
the chain's path law of `𝔎_x` on paths `ℕ → Option V`, the cemetery `none` reached when the spine
stops. The facts the spine's kernel gives as sums become statements about this law: the spine
escapes (never stops) with probability `esc(s) = 𝔥(s)/x(s)`, stops with probability `y(s)/x(s)`
(`y = Γ̄^γ_{P_x}`), stops from the rule `R` with the mass of the Green identity, is alive after `n`
steps with the row mass of `𝔎_x^n`, and carries every harmonic function of `𝔎_x` finite at `s` as a
martingale that converges to a finite limit along almost every path. The law is read from the
pricing output at `x`; nothing here forms or installs a law.

## Main definitions

* `CountableSkeleton.spinePathLaw` — the spine's path law from a rule.

## Main results

* `CountableSkeleton.countable_of_forall_reach`,
  `CountableSkeleton.countable_of_forall_treeLawVisitation_ne_zero` — when every rule is reachable
  from one rule (or the tree-law visitation of a row function is nonzero from it to every rule), the
  type of rules is countable.
* `CountableSkeleton.IsSolvedCharge.isSubstochastic_spineKernel`,
  `CountableSkeleton.IsSolvedCharge.stepKernel_spineKernel_some_apply_none` — at a solved charge of
  a closed share profile (any `γ`) the spine kernel is substochastic and its step to the
  cemetery from `R` is the killing `d_x(R)/x(R)`.
* `CountableSkeleton.IsSolvedCharge.spinePathLaw_escape_eq` — the spine's path from `s` never
  stops with probability `esc(s)`; `CountableSkeleton.spinePathLaw_escape_eq_of_isSubstochastic`
  asks only a substochastic spine kernel and `x` positive and finite.
* `CountableSkeleton.IsSolvedCharge.spinePathLaw_stop_eq` — it stops with probability
  `y(s)/x(s)`.
* `CountableSkeleton.IsSolvedCharge.spinePathLaw_stop_at_time_eq`,
  `CountableSkeleton.IsSolvedCharge.spinePathLaw_stop_at_eq`,
  `CountableSkeleton.IsSolvedCharge.spinePathLaw_stop_at_eq_treeLawVisitation`,
  `CountableSkeleton.IsSolvedCharge.tsum_spinePathLaw_stop_at` — it stops from `R` at time `n`
  with probability `𝔎_x^n(s, R)·d_x(R)/x(R)`, from `R` at some time with probability
  `Gr_{P_x}(s, R)·d_x(R)/x(s)` (`Gr_{P_x}(s, ·)` the tree-law visitation of the pricing output), and
  these sum to the probability that the spine stops.
* `CountableSkeleton.IsSolvedCharge.spinePathLaw_alive_eq`,
  `CountableSkeleton.IsSolvedCharge.spinePathLaw_alive_le` — it is alive after `n` steps with
  probability `Σ_S 𝔎_x^n(s, S)`, at most `(1 − 𝔨_x)^n` with `𝔨_x` the least killing.
* `CountableSkeleton.IsSolvedCharge.martingale_spinePathLaw_eval_elim`,
  `CountableSkeleton.IsSolvedCharge.ae_tendsto_spinePathLaw_eval_elim` — for `u` harmonic for
  `𝔎_x` and finite at `s`, `u(X_n)` (zero at the cemetery) is a martingale and converges almost
  surely to a finite limit;
  `CountableSkeleton.IsSolvedCharge.lintegral_spinePathLaw_le_of_tendsto` and
  `CountableSkeleton.IsSolvedCharge.lintegral_spinePathLaw_eq_of_tendsto` — its limit integrates
  to at most `u(s)`, and to `u(s)` when `u` is bounded.
* `CountableSkeleton.IsSolvedCharge.spinePathLaw_escape_stop`,
  `CountableSkeleton.IsSolvedCharge.spinePathLaw_harmonic` — the packaged statements.

The statements from the absorption of the cemetery on assume `[Countable V]` (the cylinder masses do
not); the solved-charge statements assume a closed share profile and hold at every `γ` (positivity
is not used).

## Modeling decisions

* **A total definition.** As the other objects of the spine (`spineKernel`, `spineKilling`,
  `escapeProbability`), `spinePathLaw` is defined at every share vector, charge and vector `x`:
  where the spine kernel is substochastic it is `NonnegKernel.pathLaw` of the spine kernel from
  the point mass at `some s`; elsewhere it is the point mass at the path that stops after `s`, so
  that it is a probability measure starting at `s` in every case. The theorems carry their
  hypotheses in full and reach the path law through `IsSolvedCharge.spinePathLaw_eq`.
* **The cemetery.** A path is `ℕ → Option V`; `none` is the cemetery, absorbing almost surely
  (`IsSolvedCharge.ae_spinePathLaw_eq_none`). "Stops" is `∃ n, ω n = none`, "escapes" is
  `∀ n, ω n ≠ none`, "stops from `R` at time `n`" is `ω n = some R ∧ ω (n + 1) = none`. The
  σ-algebra on `Option V` is the discrete one of `NonnegKernel.instMeasurableSpaceOption`
  (scoped: `open scoped NonnegKernel`).
* **Functions along the path.** A function `u : V → [0, ∞]` is read on a path as `(ω n).elim 0 u`,
  zero at the cemetery, so a harmonic function of the spine kernel finite at the start is a
  martingale although the spine kernel loses mass.
* **Countably many rules.** The chain's path-law theorems take `[Countable V]` from its Markov
  property on; the skeleton carries none. When every rule is reachable from the start, which is
  the case after the standard removal of unreachable rules, countability is a theorem
  (`countable_of_forall_reach`): every rule has countably many productions with finitely many
  references per production.

## Scope

* The path law is of the rules visited by the spine; the productions applied along the way are
  not recorded, so the root choice given a stop or an escape is not read on paths here.
* Where an escaping path goes (its limit in a boundary) and the law of that limit are not
  treated in this module; they are
  `CountableSkeleton.IsSolvedCharge.spinePath_escape_of_treeLawVisitation_ne_top`.
* The limit of a harmonic function along the path integrates to `u(s)` only for bounded `u`;
  for unbounded `u` only the inequality is proved.
* Countability of the rules is assumed where the classical path-law theorems assume it; whether
  it can be dropped is not addressed.

## References

W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 1 and 7.

## Tags

countable skeleton, spine, path law, cemetery, escape probability, stopping law, Green kernel,
martingale, harmonic function
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal NonnegKernel
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-! ### Countably many rules from reach -/

/-- The rules referenced by a rule form a countable set. -/
theorem countable_setOf_refs (G : CountableSkeleton V) (R : V) : {S | G.Refs R S}.Countable := by
  have : {S | G.Refs R S} = ⋃ p : G.Production R, ((G.mult R p).support : Set V) := by
    ext S; simp [Refs]
  rw [this]
  exact Set.countable_iUnion fun p => (G.mult R p).support.countable_toSet

/-- The reach of a rule is countable. -/
theorem countable_reachSet (G : CountableSkeleton V) (s : V) : (G.reachSet s).Countable := by
  let A : ℕ → Set V := fun n => Nat.rec {s} (fun _ B => ⋃ R ∈ B, {S | G.Refs R S}) n
  have hA : ∀ n, (A n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton s
    | succ n ih => exact ih.biUnion fun R _ => countable_setOf_refs G R
  have hsub : G.reachSet s ⊆ ⋃ n, A n := by
    intro R hR
    induction hR with
    | refl => exact Set.mem_iUnion.2 ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ih
      exact Set.mem_iUnion.2 ⟨n + 1, Set.mem_biUnion hn hbc⟩
  exact (Set.countable_iUnion hA).mono hsub

/-- **Reach from one rule makes the rules countable**: when every rule is reachable from `s`, the
type of rules is countable. -/
theorem countable_of_forall_reach (G : CountableSkeleton V) {s : V} (hs : ∀ R, G.Reach s R) :
    Countable V := by
  have h : G.reachSet s = Set.univ := Set.eq_univ_of_forall hs
  have := countable_reachSet G s
  rw [h] at this
  exact Set.countable_univ_iff.1 this

/-- When the tree-law visitation of a row function is nonzero from `s` to every rule, the type of
rules is countable. -/
theorem countable_of_forall_treeLawVisitation_ne_zero (G : CountableSkeleton V)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {s : V} (hs : ∀ R, (G.meanMatrix Q).green s R ≠ 0) :
    Countable V := by
  refine G.countable_of_forall_reach (s := s) fun R => ?_
  have h := hs R
  rw [NonnegKernel.green_apply] at h
  obtain ⟨n, hn⟩ := not_forall.1 fun h' => h (ENNReal.tsum_eq_zero.2 h')
  exact reach_of_meanMatrix_pow_ne_zero Q hn

/-! ### The spine kernel is substochastic -/

variable {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- At a solved charge of a closed share profile (any nonnegative function in place of the charge),
the spine kernel's row mass at a rule plus its killing there is one. The lemma
`tsum_spineKernel_add_spineKilling` states the same identity at a closed share profile for any `x`
finite at every rule and nonzero at the rule, under a charge positive on every production; this form
asks no positivity of the function in place of the charge and takes `x` a solved charge instead. -/
theorem IsSolvedCharge.tsum_spineKernel_add_spineKilling (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (R : V) :
    ∑' S, G.spineKernel γ m x R S + G.spineKilling γ m x R = 1 :=
  NonnegKernel.tsum_doobTransform_add_div (hx.eq_chargePerNode_add_meanMatrix_smul hm)
    (hx.pos R).ne' (hx.ne_top R)

/-- **The spine kernel is substochastic** at a solved charge of a closed share profile. -/
theorem IsSolvedCharge.isSubstochastic_spineKernel (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) : (G.spineKernel γ m x).IsSubstochastic := fun R =>
  (hx.tsum_spineKernel_add_spineKilling hm R).symm ▸ le_self_add

/-- **One minus the row sum of the spine kernel is its killing**, at a solved charge of a
closed share profile. -/
theorem IsSolvedCharge.one_sub_tsum_spineKernel (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (R : V) :
    1 - ∑' S, G.spineKernel γ m x R S = G.spineKilling γ m x R := by
  rw [← hx.tsum_spineKernel_add_spineKilling hm R]
  exact ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top
    (hx.isSubstochastic_spineKernel hm R))

/-- **The step to the cemetery is the killing**: at a solved charge `x` of a closed share profile,
from a rule `R`, the step kernel of the spine kernel moves to the cemetery with probability
`d_x(R)/x(R)`. -/
theorem IsSolvedCharge.stepKernel_spineKernel_some_apply_none (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (R : V) :
    NonnegKernel.stepKernel (G.spineKernel γ m x) (hx.isSubstochastic_spineKernel hm) (some R)
      {none} = G.spineKilling γ m x R := by
  rw [NonnegKernel.stepKernel_some_apply_none, hx.one_sub_tsum_spineKernel hm]

/-! ### The spine's path law -/

variable (G) in
open Classical in
/-- **The spine's path law** from the rule `s`: the law on paths `ℕ → Option V` of the chain of
the spine kernel `𝔎_x` started at `s`, the cemetery `none` reached when the spine stops
(`NonnegKernel.pathLaw`). It is the object named where the spine kernel is substochastic (at a
solved charge of a closed share profile: `IsSolvedCharge.spinePathLaw_eq`); elsewhere it is the
law of the path that stops after its first rule. -/
def spinePathLaw (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (s : V) : Measure (ℕ → Option V) :=
  if h : (G.spineKernel γ m x).IsSubstochastic then
    NonnegKernel.pathLaw (G.spineKernel γ m x) h (Measure.dirac (some s))
  else Measure.dirac fun n => if n = 0 then some s else none

/-- Where the spine kernel is substochastic, the spine's path law is its path law from `s`. -/
theorem spinePathLaw_of_isSubstochastic (h : (G.spineKernel γ m x).IsSubstochastic) (s : V) :
    G.spinePathLaw γ m x s =
      NonnegKernel.pathLaw (G.spineKernel γ m x) h (Measure.dirac (some s)) := by
  rw [spinePathLaw, dif_pos h]

/-- At a solved charge of a closed share profile the spine's path law is the path law of the
spine kernel started at `s`. -/
theorem IsSolvedCharge.spinePathLaw_eq (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (s : V) :
    G.spinePathLaw γ m x s = NonnegKernel.pathLaw (G.spineKernel γ m x)
      (hx.isSubstochastic_spineKernel hm) (Measure.dirac (some s)) :=
  spinePathLaw_of_isSubstochastic _ s

/-- The spine's path law is a probability measure. -/
instance isProbabilityMeasure_spinePathLaw (s : V) :
    IsProbabilityMeasure (G.spinePathLaw γ m x s) := by
  unfold spinePathLaw
  split_ifs <;> infer_instance

/-- The spine's path starts at its rule. -/
@[simp]
theorem spinePathLaw_map_eval_zero (s : V) :
    (G.spinePathLaw γ m x s).map (fun ω => ω 0) = Measure.dirac (some s) := by
  unfold spinePathLaw
  split_ifs with h
  · exact NonnegKernel.pathLaw_map_eval_zero h _
  · rw [Measure.map_dirac' (measurable_pi_apply 0)]
    simp

/-- Almost every path of the spine's path law from `s` starts at `s`. -/
theorem ae_spinePathLaw_eval_zero (s : V) :
    ∀ᵐ ω ∂G.spinePathLaw γ m x s, ω 0 = some s := by
  have h := spinePathLaw_map_eval_zero (G := G) (γ := γ) (m := m) (x := x) s
  have hae : ∀ᵐ o ∂(G.spinePathLaw γ m x s).map (fun ω => ω 0), o = some s := by
    rw [h]
    rw [ae_dirac_eq]
    rfl
  exact ae_of_ae_map (measurable_pi_apply (0 : ℕ)).aemeasurable hae

/-! ### Paths, stops and escape -/

/-- **The mass of a finite path**: at a solved charge of a closed share profile, the spine from
`s` follows the rules `s = p 0, p 1, …, p n` with probability `∏_{i < n} 𝔎_x(p i, p (i + 1))`. -/
theorem IsSolvedCharge.spinePathLaw_setOf_forall_le_eq_some (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) {s : V} (n : ℕ) {p : ℕ → V} (hp : p 0 = s) :
    G.spinePathLaw γ m x s {ω | ∀ i ≤ n, ω i = some (p i)} =
      ∏ i ∈ range n, G.spineKernel γ m x (p i) (p (i + 1)) := by
  rw [hx.spinePathLaw_eq hm, NonnegKernel.pathLaw_setOf_forall_le_eq_some, hp,
    Measure.dirac_apply_of_mem (Set.mem_singleton _), one_mul]

/-- At a solved charge of a closed share profile, the cemetery is absorbing along almost every path
of the spine. -/
theorem IsSolvedCharge.ae_spinePathLaw_eq_none [Countable V] (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (s : V) :
    ∀ᵐ ω ∂G.spinePathLaw γ m x s, ∀ j k, j ≤ k → ω j = none → ω k = none := by
  rw [hx.spinePathLaw_eq hm]
  filter_upwards [NonnegKernel.ae_pathLaw_eval_succ_eq_none (hx.isSubstochastic_spineKernel hm)
    (Measure.dirac (some s))] with ω hω
  intro j k hjk hj
  induction k, hjk using Nat.le_induction with
  | base => exact hj
  | succ k _ ih => exact hω k ih

/-- **The spine is alive after `n` steps** with probability `Σ_S 𝔎_x^n(s, S)`, at a solved charge
of a closed share profile. -/
theorem IsSolvedCharge.spinePathLaw_alive_eq [Countable V] (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (s : V) (n : ℕ) :
    G.spinePathLaw γ m x s {ω | ω n ≠ none} = ∑' S, (G.spineKernel γ m x ^ n) s S := by
  have hmeas : MeasurableSet {ω : ℕ → Option V | ω n ≠ none} :=
    (measurable_pi_apply (n : ℕ) (measurableSet_singleton _)).compl
  have h := NonnegKernel.lintegral_pathLaw_eval_elim (hx.isSubstochastic_spineKernel hm)
    (Measure.dirac (some s)) n 1
  rw [lintegral_dirac, Option.elim_some, NonnegKernel.smul_apply] at h
  simp only [Pi.one_apply, mul_one] at h
  rw [hx.spinePathLaw_eq hm, ← h, ← lintegral_indicator_one hmeas]
  refine lintegral_congr fun ω => ?_
  cases hω : ω n <;> simp [Set.indicator, hω]

/-- **The geometric bound on survival**: at a solved charge of a closed share profile, the spine
is alive after `n` steps with probability at most `(1 − 𝔨_x)^n`, `𝔨_x` the least killing. -/
theorem IsSolvedCharge.spinePathLaw_alive_le [Countable V] (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (s : V) (n : ℕ) :
    G.spinePathLaw γ m x s {ω | ω n ≠ none} ≤ (1 - G.leastSpineKilling γ m x) ^ n := by
  rw [hx.spinePathLaw_alive_eq hm]
  exact hx.tsum_spineKernel_pow_le hm n s

/-- **The spine escapes with probability `esc(s) = 𝔥(s)/x(s)`**, wherever the spine kernel is
substochastic and `x` is positive and finite at every rule: the spine's path from `s` never stops
with the escape probability. -/
theorem spinePathLaw_escape_eq_of_isSubstochastic [Countable V]
    (h : (G.spineKernel γ m x).IsSubstochastic) (hpos : ∀ S, x S ≠ 0) (hfin : ∀ S, x S ≠ ⊤)
    (s : V) :
    G.spinePathLaw γ m x s {ω | ∀ n, ω n ≠ none} = G.escapeProbability γ m x s := by
  rw [spinePathLaw_of_isSubstochastic h, NonnegKernel.pathLaw_dirac_some_survives,
    escapeProbability_eq_iInf hpos hfin, NonnegKernel.harmonicPart_apply]
  simp only [NonnegKernel.smul_apply, Pi.one_apply, mul_one]

/-- **The spine escapes with probability `esc(s) = 𝔥(s)/x(s)`**: at a solved charge of a closed
share profile, the spine's path from `s` never stops with the escape probability. -/
theorem IsSolvedCharge.spinePathLaw_escape_eq [Countable V] (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (s : V) :
    G.spinePathLaw γ m x s {ω | ∀ n, ω n ≠ none} = G.escapeProbability γ m x s :=
  spinePathLaw_escape_eq_of_isSubstochastic (hx.isSubstochastic_spineKernel hm)
    (fun S => (hx.pos S).ne') hx.ne_top s

/-- **The spine stops with probability `y(s)/x(s)`**: at a solved charge of a closed share
profile, the spine's path from `s` reaches the cemetery with probability `Γ̄^γ_{P_x}(s)/x(s)`. -/
theorem IsSolvedCharge.spinePathLaw_stop_eq [Countable V] (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (s : V) :
    G.spinePathLaw γ m x s {ω | ∃ n, ω n = none} =
      G.expectedCharge γ (G.pricingOutput γ m x) s / x s := by
  have hset : {ω : ℕ → Option V | ∃ n, ω n = none} = {ω | ∀ n, ω n ≠ none}ᶜ := by
    ext ω; simp
  have hmeas : MeasurableSet {ω : ℕ → Option V | ∀ n, ω n ≠ none} := by
    have : {ω : ℕ → Option V | ∀ n, ω n ≠ none} = ⋂ n, {ω | ω n ≠ none} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun n =>
      (measurable_pi_apply (n : ℕ) (measurableSet_singleton _)).compl
  have h := hx.expectedCharge_div_add_escapeProbability hm s
  rw [hset, measure_compl hmeas (measure_ne_top _ _), measure_univ,
    hx.spinePathLaw_escape_eq hm, ← h]
  exact ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top
    (h ▸ le_add_self))

/-- **The spine stops from `R` at time `n`**: at a solved charge of a closed share profile, the
spine's path from `s` is at `R` at time `n` and stops at the next step with probability
`𝔎_x^n(s, R)·d_x(R)/x(R)`. -/
theorem IsSolvedCharge.spinePathLaw_stop_at_time_eq [Countable V] (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (s R : V) (n : ℕ) :
    G.spinePathLaw γ m x s {ω | ω n = some R ∧ ω (n + 1) = none} =
      (G.spineKernel γ m x ^ n) s R * G.spineKilling γ m x R := by
  set hK := hx.isSubstochastic_spineKernel hm
  have hB : MeasurableSet {η : ℕ → Option V | η 1 = none} :=
    measurable_pi_apply (1 : ℕ) (measurableSet_singleton _)
  have hset : {ω : ℕ → Option V | ω n = some R ∧ ω (n + 1) = none} =
      {ω | ω n = some R} ∩ (fun ω k => ω (n + k)) ⁻¹' {η | η 1 = none} := by
    ext ω; simp
  rw [hx.spinePathLaw_eq hm, hset, NonnegKernel.pathLaw_eval_eq_inter_shift hK _ n _ hB,
    NonnegKernel.pathLaw_dirac_some_eval_eq_some]
  congr 1
  rw [show {η : ℕ → Option V | η 1 = none} = (fun η => η 1) ⁻¹' {none} from rfl,
    ← Measure.map_apply (measurable_pi_apply (1 : ℕ)) (measurableSet_singleton none),
    NonnegKernel.map_eval_one_pathLaw_dirac, hx.stepKernel_spineKernel_some_apply_none hm]

/-- **The spine stops from `R`**: at a solved charge of a closed share profile, the spine's path
from `s` stops from the rule `R` (at some time) with probability `Σ_n 𝔎_x^n(s, R)·d_x(R)/x(R)`,
the Green kernel of the spine kernel times the killing. -/
theorem IsSolvedCharge.spinePathLaw_stop_at_eq [Countable V] (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (s R : V) :
    G.spinePathLaw γ m x s {ω | ∃ n, ω n = some R ∧ ω (n + 1) = none} =
      (G.spineKernel γ m x).green s R * G.spineKilling γ m x R := by
  have hset : {ω : ℕ → Option V | ∃ n, ω n = some R ∧ ω (n + 1) = none} =
      ⋃ n, {ω | ω n = some R ∧ ω (n + 1) = none} := by
    ext ω; simp
  have hmeas : ∀ n, MeasurableSet {ω : ℕ → Option V | ω n = some R ∧ ω (n + 1) = none} :=
    fun n => (measurable_pi_apply (n : ℕ) (measurableSet_singleton _)).inter
      (measurable_pi_apply (n + 1 : ℕ) (measurableSet_singleton _))
  rw [hset, measure_iUnion₀ ?_ fun n => (hmeas n).nullMeasurableSet]
  · simp_rw [hx.spinePathLaw_stop_at_time_eq hm]
    rw [ENNReal.tsum_mul_right, NonnegKernel.green_apply]
  · intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.1 hlt) hjk.symm)).symm
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hx.ae_spinePathLaw_eq_none hm s))
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq, not_forall]
    exact ⟨j + 1, k, hlt, hω.1.2, by simp [hω.2.1]⟩

/-- **The stop law on rules in the mean matrix's terms**: at a solved charge of a closed share
profile, the spine's path from `s` stops from `R` with probability `Gr_{P_x}(s, R)·d_x(R)/x(s)`,
`Gr_{P_x}(s, ·)` the tree-law visitation from `s` of the pricing output at `x`. -/
theorem IsSolvedCharge.spinePathLaw_stop_at_eq_treeLawVisitation [Countable V]
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m) (s R : V) :
    G.spinePathLaw γ m x s {ω | ∃ n, ω n = some R ∧ ω (n + 1) = none} =
      (G.meanMatrix (G.pricingOutput γ m x)).green s R *
        G.chargePerNode γ (G.pricingOutput γ m x) R / x s := by
  rw [hx.spinePathLaw_stop_at_eq hm,
    green_spineKernel_mul_spineKilling γ m (fun S => (hx.pos S).ne') hx.ne_top]

/-- **The stop law sums to the probability that the spine stops**: at a solved charge of a closed
share profile,
the probabilities that the spine's path from `s` stops from each rule sum to the probability that
it stops, `y(s)/x(s)`. -/
theorem IsSolvedCharge.tsum_spinePathLaw_stop_at [Countable V] (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (s : V) :
    ∑' R, G.spinePathLaw γ m x s {ω | ∃ n, ω n = some R ∧ ω (n + 1) = none} =
      G.spinePathLaw γ m x s {ω | ∃ n, ω n = none} := by
  simp_rw [hx.spinePathLaw_stop_at_eq hm]
  rw [hx.spinePathLaw_stop_eq hm, hx.tsum_green_spineKernel_mul_spineKilling s]

/-! ### Harmonic functions along the spine's path -/

/-- **The `n`-step law of the spine**: at a solved charge of a closed share profile, a function `u`
of the rule at time `n` (zero at the cemetery) integrates to `(𝔎_x^n u)(s)`. -/
theorem IsSolvedCharge.lintegral_spinePathLaw_eval_elim [Countable V]
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m) (s : V) (n : ℕ)
    (u : V → ℝ≥0∞) :
    ∫⁻ ω, (ω n).elim 0 u ∂G.spinePathLaw γ m x s = (G.spineKernel γ m x ^ n • u) s := by
  rw [hx.spinePathLaw_eq hm, NonnegKernel.lintegral_pathLaw_eval_elim, lintegral_dirac,
    Option.elim_some]

/-- **A harmonic function of the spine kernel along the spine's path is a martingale**: at a
solved charge of a closed share profile, for `u` harmonic for `𝔎_x` and finite at `s`, the real
values `n ↦ u(X_n)` (zero once the spine has stopped) form a martingale for the natural
filtration of the spine's path law from `s`. -/
theorem IsSolvedCharge.martingale_spinePathLaw_eval_elim [Countable V]
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m) {u : V → ℝ≥0∞}
    (hu : (G.spineKernel γ m x).IsHarmonic u) {s : V} (hus : u s ≠ ⊤) :
    Martingale (fun n (ω : ℕ → Option V) => ((ω n).elim 0 u).toReal) Filtration.piLE
      (G.spinePathLaw γ m x s) := by
  rw [hx.spinePathLaw_eq hm]
  refine NonnegKernel.martingale_pathLaw_eval_elim _ hu _ ?_
  rwa [lintegral_dirac, Option.elim_some]

/-- **A harmonic function of the spine kernel converges along the spine's path**: at a solved
charge of a closed share profile, for `u` harmonic for `𝔎_x` and finite at `s`, along almost every
path of the spine from `s` the values `u(X_n)` (zero once the spine has stopped) converge to a
finite limit. -/
theorem IsSolvedCharge.ae_tendsto_spinePathLaw_eval_elim [Countable V]
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m) {u : V → ℝ≥0∞}
    (hu : (G.spineKernel γ m x).IsHarmonic u) {s : V} (hus : u s ≠ ⊤) :
    ∀ᵐ ω ∂G.spinePathLaw γ m x s,
      ∃ c, c ≠ ⊤ ∧ Tendsto (fun n => (ω n).elim 0 u) atTop (𝓝 c) := by
  set μ := G.spinePathLaw γ m x s
  have hmeas : ∀ n, Measurable fun ω : ℕ → Option V => (ω n).elim 0 u := fun n =>
    (Measurable.of_discrete (f := fun o : Option V => o.elim 0 u)).comp (measurable_pi_apply n)
  have hint : ∀ n, ∫⁻ ω, (ω n).elim 0 u ∂μ = u s := fun n => by
    rw [hx.lintegral_spinePathLaw_eval_elim hm, hu.pow_smul]
  have hbdd : ∀ n, eLpNorm (fun ω : ℕ → Option V => ((ω n).elim 0 u).toReal) 1 μ ≤
      (u s).toNNReal := fun n => by
    rw [eLpNorm_one_eq_lintegral_enorm, ENNReal.coe_toNNReal hus, ← hint n]
    refine lintegral_mono fun ω => ?_
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hfin : ∀ᵐ ω ∂μ, ∀ n, (ω n).elim 0 u ≠ ⊤ := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_lt_top (hmeas n) (by rw [hint n]; exact hus)] with ω hω
    exact hω.ne
  filter_upwards [(hx.martingale_spinePathLaw_eval_elim hm hu hus).submartingale
    |>.ae_tendsto_limitProcess hbdd, hfin] with ω hω hωf
  refine ⟨ENNReal.ofReal (Filtration.piLE.limitProcess
    (fun n (ω : ℕ → Option V) => ((ω n).elim 0 u).toReal) μ ω), ENNReal.ofReal_ne_top, ?_⟩
  have h := (ENNReal.continuous_ofReal.tendsto _).comp hω
  refine h.congr fun n => ?_
  exact ENNReal.ofReal_toReal (hωf n)

/-- **Fatou along the spine's path**: at a solved charge of a closed share profile, for `u`
harmonic for `𝔎_x`, an almost-sure limit `L` of `u(X_n)` along the spine's path from `s`
integrates to at most `u(s)`. -/
theorem IsSolvedCharge.lintegral_spinePathLaw_le_of_tendsto [Countable V]
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m) {u : V → ℝ≥0∞}
    (hu : (G.spineKernel γ m x).IsHarmonic u) {s : V} {L : (ℕ → Option V) → ℝ≥0∞}
    (hL : ∀ᵐ ω ∂G.spinePathLaw γ m x s, Tendsto (fun n => (ω n).elim 0 u) atTop (𝓝 (L ω))) :
    ∫⁻ ω, L ω ∂G.spinePathLaw γ m x s ≤ u s := by
  have hmeas : ∀ n, AEMeasurable (fun ω : ℕ → Option V => (ω n).elim 0 u)
      (G.spinePathLaw γ m x s) := fun n =>
    ((Measurable.of_discrete (f := fun o : Option V => o.elim 0 u)).comp
      (measurable_pi_apply n)).aemeasurable
  calc ∫⁻ ω, L ω ∂G.spinePathLaw γ m x s
      = ∫⁻ ω, liminf (fun n => (ω n).elim 0 u) atTop ∂G.spinePathLaw γ m x s :=
        lintegral_congr_ae (hL.mono fun ω hω => hω.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, (ω n).elim 0 u ∂G.spinePathLaw γ m x s) atTop :=
        lintegral_liminf_le' hmeas
    _ = u s := by
        simp_rw [hx.lintegral_spinePathLaw_eval_elim hm, hu.pow_smul]
        exact liminf_const _

/-- **A bounded harmonic function keeps its value at the limit**: at a solved charge of a closed
share profile, for `u` harmonic for `𝔎_x` and bounded by a finite constant, an almost-sure limit
`L` of `u(X_n)` along the spine's path from `s` integrates to `u(s)`. -/
theorem IsSolvedCharge.lintegral_spinePathLaw_eq_of_tendsto [Countable V]
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m) {u : V → ℝ≥0∞}
    (hu : (G.spineKernel γ m x).IsHarmonic u) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hb : ∀ R, u R ≤ C)
    {s : V} {L : (ℕ → Option V) → ℝ≥0∞}
    (hL : ∀ᵐ ω ∂G.spinePathLaw γ m x s, Tendsto (fun n => (ω n).elim 0 u) atTop (𝓝 (L ω))) :
    ∫⁻ ω, L ω ∂G.spinePathLaw γ m x s = u s := by
  have hmeas : ∀ n, Measurable fun ω : ℕ → Option V => (ω n).elim 0 u := fun n =>
    (Measurable.of_discrete (f := fun o : Option V => o.elim 0 u)).comp (measurable_pi_apply n)
  have h := tendsto_lintegral_of_dominated_convergence (fun _ => C) hmeas
    (fun n => Eventually.of_forall fun ω => by
      change (ω n).elim 0 u ≤ C
      cases ω n with
      | none => exact zero_le
      | some R => exact hb R)
    (by rw [lintegral_const, measure_univ, mul_one]; exact hC) hL
  simp_rw [hx.lintegral_spinePathLaw_eval_elim hm, hu.pow_smul] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-! ### Packaged statements -/

/-- **The spine's path: escape and stops**: at a solved charge of a closed share profile (any
charge), the spine's path from `s` never stops with probability `esc(s) = 𝔥(s)/x(s)`, stops with
probability `y(s)/x(s)`, stops from each rule `R` with probability `Gr_{P_x}(s, R)·d_x(R)/x(s)`, and
is alive after `n` steps with probability `Σ_S 𝔎_x^n(s, S) ≤ (1 − 𝔨_x)^n`. -/
theorem IsSolvedCharge.spinePathLaw_escape_stop [Countable V] (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (s : V) :
    G.spinePathLaw γ m x s {ω | ∀ n, ω n ≠ none} = G.escapeProbability γ m x s ∧
      G.spinePathLaw γ m x s {ω | ∃ n, ω n = none} =
        G.expectedCharge γ (G.pricingOutput γ m x) s / x s ∧
      (∀ R, G.spinePathLaw γ m x s {ω | ∃ n, ω n = some R ∧ ω (n + 1) = none} =
        (G.meanMatrix (G.pricingOutput γ m x)).green s R *
          G.chargePerNode γ (G.pricingOutput γ m x) R / x s) ∧
      ∀ n, G.spinePathLaw γ m x s {ω | ω n ≠ none} = ∑' S, (G.spineKernel γ m x ^ n) s S ∧
        ∑' S, (G.spineKernel γ m x ^ n) s S ≤ (1 - G.leastSpineKilling γ m x) ^ n :=
  ⟨hx.spinePathLaw_escape_eq hm s, hx.spinePathLaw_stop_eq hm s,
    fun R => hx.spinePathLaw_stop_at_eq_treeLawVisitation hm s R,
    fun n => ⟨hx.spinePathLaw_alive_eq hm s n, hx.tsum_spineKernel_pow_le hm n s⟩⟩

/-- **A harmonic function along the spine's path**: at a solved charge of a closed share profile,
for `u` harmonic for `𝔎_x` and finite at `s`, the real values `u(X_n)` (zero once the spine has
stopped) form a martingale along the spine's path from `s`, and `u(X_n)` converges to a finite limit
along almost every path. -/
theorem IsSolvedCharge.spinePathLaw_harmonic [Countable V] (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) {u : V → ℝ≥0∞} (hu : (G.spineKernel γ m x).IsHarmonic u)
    {s : V} (hus : u s ≠ ⊤) :
    Martingale (fun n (ω : ℕ → Option V) => ((ω n).elim 0 u).toReal) Filtration.piLE
        (G.spinePathLaw γ m x s) ∧
      ∀ᵐ ω ∂G.spinePathLaw γ m x s,
        ∃ c, c ≠ ⊤ ∧ Tendsto (fun n => (ω n).elim 0 u) atTop (𝓝 c) :=
  ⟨hx.martingale_spinePathLaw_eval_elim hm hu hus, hx.ae_tendsto_spinePathLaw_eval_elim hm hu hus⟩

end CountableSkeleton

end PricedGrammars

end
