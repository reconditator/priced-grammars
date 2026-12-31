/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.LawExponent
public import PricedGrammars.Estimation.ProductionBodies
public import PricedGrammars.Witness.LargestDerivationWitness
import PricedGrammars.Classical.Probability.DistinctCountPowerBounds
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.Census.SizeTailReducible
import PricedGrammars.Witness.CriticalDistinctCountWitness

/-!
# A critical law with unbounded ambiguity and as many words as an unambiguous one

One rule, `o → x⟨o⟩⟨o⟩ | ⟨o⟩ | y`, at even odds. The production `⟨o⟩` writes no token, so every word
has derivations of every larger size and no number bounds the derivations of a word. Leaving out the
uses of that production maps a derivation to one of `o → ⟨o⟩⟨o⟩ | a`, the word determines the image,
and the image has the law of `o → ⟨o⟩⟨o⟩ | a` at even odds. So the number of distinct words among
`N` independent derivations, times `√(ln N) / N`, tends to `√(2 ln 2 / π)`. The grammar
`o → ⟨o⟩⟨o⟩ | a` over one token at even odds has, among `N` independent derivations and from some
`N` on, at most `C N^{2/3}` distinct words, in mean and almost surely
(`PricedGrammars.CriticalDistinctCountWitness.distinctCount_yield_branchOrHalt`) and is also
critical with no bound on the derivations of a word: that property does not decide the order.

## Main results

* `PricedGrammars.SilentLoopWordCountWitness.tendsto_distinctCount_yield` — the limit of the number
  of distinct words, in mean and almost surely.
* `PricedGrammars.SilentLoopWordCountWitness.not_boundedFibers_yield` — for no `K` do at most `K`
  derivations of positive probability share a word.
* `PricedGrammars.SilentLoopWordCountWitness.isProperLaw_evenLaw`,
  `PricedGrammars.SilentLoopWordCountWitness.spectralRadius_meanMatrix_evenLaw`,
  `PricedGrammars.SilentLoopWordCountWitness.mass_evenLaw`,
  `PricedGrammars.SilentLoopWordCountWitness.isCriticalClass_univ`,
  `PricedGrammars.SilentLoopWordCountWitness.eq_univ_of_isCriticalClass` — the law is proper and
  critical, every derivation finishes, and the one rule is the only critical class.

## Modeling decisions

* The tokens are `Bool`, `true` for `x` and `false` for `y`.
* The derivation without the uses of the silent production is
  `PricedGrammars.SilentLoopWordCountWitness.core`, a derivation of
  `PricedGrammars.CriticalPair.branchOrHalt`.

## Scope

One hand-built grammar at one law.

## Tags

witness, distinct count, critical class, ambiguity, silent production
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Occupancy Filter Topology
open PricedGrammars.DepthTail
open scoped ENNReal

namespace PricedGrammars.SilentLoopWordCountWitness

open Skeleton CriticalPair LargestDerivationWitness

/-! ### The grammar, its bodies and its law -/

/-- **The one-rule skeleton "branch, pass or halt"**: production `0` refers to the rule twice,
production `1` once, production `2` to nothing. -/
@[reducible] def branchPassHalt : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := 2 - (p : ℕ)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The bodies** `o → x⟨o⟩⟨o⟩ | ⟨o⟩ | y`, with `x = true` and `y = false`. -/
def prefixBodies : branchPassHalt.BodyAssignment Bool where
  body {R} p := match R, p with
    | (), ⟨0, h⟩ => ⟨[.token true,
        .ref ⟨(), (⟨0, by decide +revert⟩ : Fin (branchPassHalt.mult () ⟨0, h⟩ ()))⟩,
        .ref ⟨(), (⟨1, by decide +revert⟩ : Fin (branchPassHalt.mult () ⟨0, h⟩ ()))⟩],
        by decide +revert, by decide +revert⟩
    | (), ⟨1, h⟩ =>
        ⟨[.ref ⟨(), (⟨0, by decide +revert⟩ : Fin (branchPassHalt.mult () ⟨1, h⟩ ()))⟩],
        by decide +revert, by decide +revert⟩
    | (), ⟨2, h⟩ => ⟨[.token false], by decide +revert, by decide +revert⟩

/-- The bodies read `x⟨o⟩⟨o⟩`, `⟨o⟩` and `y`. -/
theorem word_prefixBodies :
    (prefixBodies.body (R := ()) ⟨0, by decide⟩).word = [.token true, .ref (), .ref ()] ∧
    (prefixBodies.body (R := ()) ⟨1, by decide⟩).word = [.ref ()] ∧
    (prefixBodies.body (R := ()) ⟨2, by decide⟩).word = [.token false] := ⟨rfl, rfl, rfl⟩

/-- **The law at even odds**: each of the three productions has probability one third. -/
@[reducible] noncomputable def evenLaw : branchPassHalt.ProdFun := fun _ _ => 1 / 3

/-- **The law at even odds is proper** on "branch, pass or halt". -/
theorem isProperLaw_evenLaw : branchPassHalt.IsProperLaw evenLaw := by
  refine ⟨fun R p => by norm_num [evenLaw], fun R => ?_⟩
  change ∑ _p : Fin 3, (1 / 3 : ℝ) = 1
  norm_num

/-- The mean number of references is one. -/
theorem meanMatrix_evenLaw :
    branchPassHalt.meanMatrix evenLaw = Matrix.of fun _ _ => (1 : ℝ) := by
  funext R S
  rw [meanMatrix_apply]
  change ∑ p : Fin 3, (1 / 3 : ℝ) * ((2 - (p : ℕ) : ℕ) : ℝ) = 1
  rw [Fin.sum_univ_three]
  norm_num

/-- **The law is critical.** -/
theorem spectralRadius_meanMatrix_evenLaw :
    spectralRadius ℂ ((branchPassHalt.meanMatrix evenLaw).map Complex.ofReal) = 1 := by
  rw [meanMatrix_evenLaw, ← meanMatrix_branchOrHaltLaw]
  exact spectralRadius_meanMatrix_branchOrHaltLaw

/-- The one rule is a critical class. -/
theorem isCriticalClass_univ :
    IsCriticalClass (branchPassHalt.meanMatrix evenLaw) Set.univ := by
  rw [meanMatrix_evenLaw, ← meanMatrix_branchOrHaltLaw]
  exact isCriticalClass_univ_branchOrHalt

/-- It is the only critical class, so no critical class reaches another. -/
theorem eq_univ_of_isCriticalClass {C : Set Unit}
    (h : IsCriticalClass (branchPassHalt.meanMatrix evenLaw) C) : C = Set.univ := by
  obtain ⟨c, hc⟩ := h.1.nonempty
  exact Set.eq_univ_of_forall fun _ => hc

/-- **At even odds every derivation finishes.** -/
theorem mass_evenLaw (R : Unit) :
    DerivationLaw.mass (branchPassHalt.rowsLaw evenLaw isProperLaw_evenLaw) R = 1 := by
  refine (forall_mass_rowsLaw_eq_one_iff_forall_branching isProperLaw_evenLaw).2
    ⟨spectralRadius_meanMatrix_evenLaw.le, fun C hC => ?_⟩ R
  rw [eq_univ_of_isCriticalClass hC]
  exact ⟨(), trivial, (0 : Fin 3), by norm_num [evenLaw], by simp⟩

/-! ### Leaving out the silent production -/

/-- **The derivation without the uses of the silent production.** -/
def core : {R : Unit} → branchPassHalt.Derivation R → branchOrHalt.Derivation R
  | _, .node ⟨0, _⟩ ch => .node (0 : Fin 2) fun _ i => core (ch () i)
  | _, .node ⟨1, _⟩ ch => core (ch () (0 : Fin 1))
  | _, .node ⟨2, _⟩ _ => .node (1 : Fin 2) fun _ i => i.elim0

/-- The word `x` for a branching node and `y` for a leaf, read in order. -/
def prefixWord : {R : Unit} → branchOrHalt.Derivation R → List Bool
  | _, .node ⟨0, _⟩ ch => true :: (prefixWord (ch () (0 : Fin 2)) ++ prefixWord (ch () (1 : Fin 2)))
  | _, .node ⟨1, _⟩ _ => [false]

/-- **The word depends on the derivation without the silent production only.** -/
theorem yield_eq_prefixWord_core {R : Unit} (τ : branchPassHalt.Derivation R) :
    prefixBodies.yield τ = prefixWord (core τ) := by
  induction τ with
  | node p ch ih =>
    match p, ch, ih with
    | ⟨0, _⟩, ch, ih =>
      change _ = true :: (prefixWord (core (ch () (0 : Fin 2)))
        ++ prefixWord (core (ch () (1 : Fin 2))))
      rw [prefixBodies.yield_node, ← ih () (0 : Fin 2), ← ih () (1 : Fin 2)]
      simp [prefixBodies, Body.fill, BodyItem.fill]
    | ⟨1, _⟩, ch, ih =>
      rw [prefixBodies.yield_node, core, ← ih () (0 : Fin 1)]
      simp [prefixBodies, Body.fill, BodyItem.fill]
    | ⟨2, _⟩, ch, ih => rfl

/-- The words form a prefix code. -/
theorem prefixWord_append_inj {R : Unit} (σ : branchOrHalt.Derivation R) :
    ∀ (σ' : branchOrHalt.Derivation R) (w w' : List Bool),
      prefixWord σ ++ w = prefixWord σ' ++ w' → σ = σ' ∧ w = w' := by
  induction σ with
  | node p ch ih =>
    intro σ' w w' h
    cases σ' with
    | node p' ch' =>
      match p, p', ch, ch', ih, h with
      | ⟨0, _⟩, ⟨0, _⟩, ch, ch', ih, h =>
        simp only [prefixWord, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
        obtain ⟨h0, h1⟩ := ih () (0 : Fin 2) _ _ _ h
        obtain ⟨h2, h3⟩ := ih () (1 : Fin 2) _ _ _ h1
        refine ⟨?_, h3⟩
        congr 1
        funext S i
        match i with
        | ⟨0, _⟩ => exact h0
        | ⟨1, _⟩ => exact h2
      | ⟨0, _⟩, ⟨1, _⟩, ch, ch', ih, h => simp [prefixWord] at h
      | ⟨1, _⟩, ⟨0, _⟩, ch, ch', ih, h => simp [prefixWord] at h
      | ⟨1, _⟩, ⟨1, _⟩, ch, ch', ih, h =>
        simp only [prefixWord, List.cons_append, List.cons.injEq, true_and, List.nil_append] at h
        refine ⟨?_, h⟩
        congr 1
        funext S i
        exact absurd i.isLt (by simp)

theorem prefixWord_injective {R : Unit} :
    Function.Injective (prefixWord : branchOrHalt.Derivation R → List Bool) := fun σ σ' h =>
  (prefixWord_append_inj σ σ' [] [] (by rw [h])).1

/-! ### The law of the derivation without the silent production -/

/-- One step of the sum over the derivations: the root's production, then the subtrees. Here `F` at
a node with root `p` is one third times the product of `g` over its subtrees. -/
theorem tsum_node_eq (p : Fin 3)
    (g : ∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () p U)),
      branchPassHalt.Derivation x.1 → ℝ≥0∞) (F : branchPassHalt.Derivation () → ℝ≥0∞)
    (hF : ∀ c : (∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () p U)),
      branchPassHalt.Derivation x.1), F (.node p fun U i => c ⟨U, i⟩)
        = ENNReal.ofReal (1 / 3) * ∏ x, g x (c x)) :
    ∑' c : (∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () p U)), branchPassHalt.Derivation x.1),
      F (.node p fun U i => c ⟨U, i⟩) = ENNReal.ofReal (1 / 3) * ∏ x, ∑' τ, g x τ := by
  rw [tsum_congr hF, ENNReal.tsum_mul_left, ENNReal.tsum_pi_prod]

theorem ofReal_prob_node (p : Fin 3) (c : ∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () p U)),
      branchPassHalt.Derivation x.1) :
    ENNReal.ofReal ((Derivation.node (G := branchPassHalt) (R := ()) p
      fun U i => c ⟨U, i⟩).prob evenLaw)
      = ENNReal.ofReal (1 / 3) * ∏ x, ENNReal.ofReal ((c x).prob evenLaw) := by
  rw [Derivation.prob_node, ENNReal.ofReal_mul (by norm_num [evenLaw]),
    ENNReal.ofReal_prod_of_nonneg fun x _ => Derivation.prob_nonneg isProperLaw_evenLaw.1 _]

open scoped Classical in
/-- The mass of the derivations over one derivation of `o → ⟨o⟩⟨o⟩ | a` is the probability of that
derivation at even odds. -/
theorem tsum_ite_core_eq {R : Unit} (σ : branchOrHalt.Derivation R) :
    ∑' τ : branchPassHalt.Derivation R, (if core τ = σ then ENNReal.ofReal (τ.prob evenLaw) else 0)
      = ENNReal.ofReal (σ.prob branchOrHaltLaw) := by
  induction σ with
  | node q ch ih =>
    set σ : branchOrHalt.Derivation () := .node q ch with hσ
    set F : branchPassHalt.Derivation () → ℝ≥0∞ :=
      fun τ => if core τ = σ then ENNReal.ofReal (τ.prob evenLaw) else 0 with hF
    set m := ∑' τ, F τ with hm
    have hmtop : m ≠ ⊤ := by
      have h1 : m ≤ ∑' τ : branchPassHalt.Derivation (), ENNReal.ofReal (τ.prob evenLaw) :=
        ENNReal.tsum_le_tsum fun τ => by simp only [hF]; split_ifs <;> simp
      have h2 : ∑' τ : branchPassHalt.Derivation (), ENNReal.ofReal (τ.prob evenLaw) = 1 := by
        rw [← mass_evenLaw ()]
        exact tsum_congr fun τ => (weight_rowsLaw evenLaw isProperLaw_evenLaw τ).symm
      exact ne_top_of_le_ne_top (h2 ▸ ENNReal.one_ne_top) h1
    have hstep : m = ∑ p : Fin 3,
        ∑' c : (∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () p U)),
          branchPassHalt.Derivation x.1), F (.node p fun U i => c ⟨U, i⟩) :=
      DerivationLaw.tsum_derivation_offspring (R := ()) F
        (fun p c => F (.node p fun U i => c ⟨U, i⟩)) fun _ _ => rfl
    have hpass : ∑' c : (∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () (1 : Fin 3) U)),
          branchPassHalt.Derivation x.1), F (.node (1 : Fin 3) fun U i => c ⟨U, i⟩)
        = ENNReal.ofReal (1 / 3) * m := by
      rw [tsum_node_eq 1 (fun _ => F) F fun c => ?_]
      · congr 1
        exact (Fintype.prod_sigma _).trans (by simp [hm])
      · have h1 : core (Derivation.node (G := branchPassHalt) (R := ()) (1 : Fin 3)
            fun U i => c ⟨U, i⟩) = core (c ⟨(), (0 : Fin 1)⟩) := rfl
        have h2 : ∀ f : (Σ U : Unit, Fin (branchPassHalt.mult () (1 : Fin 3) U)) → ℝ≥0∞,
            ∏ x, f x = f ⟨(), (0 : Fin 1)⟩ := fun f => (Fintype.prod_sigma _).trans (by simp)
        simp only [hF]
        rw [h1, ofReal_prob_node, h2, h2]
        split_ifs <;> simp
    -- the equation of the mass, solved
    have hsolve : ∀ a : ℝ, 0 ≤ a → m = ENNReal.ofReal (1 / 3 * a) + ENNReal.ofReal (1 / 3) * m →
        m = ENNReal.ofReal (1 / 2 * a) := fun a ha h => by
      have h1 := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmtop), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by norm_num)] at h1
      rw [← ENNReal.ofReal_toReal hmtop]
      congr 1
      linarith
    rw [Fin.sum_univ_three, hpass] at hstep
    match q, ch, ih, hσ with
    | ⟨0, h0⟩, ch, ih, hσ =>
      have hbranch : ∑' c : (∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () (0 : Fin 3) U)),
            branchPassHalt.Derivation x.1), F (.node (0 : Fin 3) fun U i => c ⟨U, i⟩)
          = ENNReal.ofReal (1 / 3) * ∏ x : (Σ U : Unit, Fin (branchPassHalt.mult () (0 : Fin 3) U)),
            ∑' τ : branchPassHalt.Derivation x.1,
              if core τ = ch x.1 x.2 then ENNReal.ofReal (τ.prob evenLaw) else 0 := by
        refine tsum_node_eq 0 (fun x τ => if core τ = ch x.1 x.2 then
          ENNReal.ofReal (τ.prob evenLaw) else 0) F fun c => ?_
        have h1 : core (Derivation.node (G := branchPassHalt) (R := ()) (0 : Fin 3)
            fun U i => c ⟨U, i⟩) = σ ↔
              ∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () (0 : Fin 3) U)),
                core (c x) = ch x.1 x.2 := by
          rw [hσ]
          constructor
          · intro h x
            exact congrFun (congrFun (node_children_inj _ h) x.1) x.2
          · intro h
            change Derivation.node (G := branchOrHalt) (0 : Fin 2) _ = _
            congr 1
            funext U i
            exact h ⟨U, i⟩
        simp only [hF]
        rw [ofReal_prob_node]
        by_cases h : ∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () (0 : Fin 3) U)),
            core (c x) = ch x.1 x.2
        · rw [if_pos (h1.2 h)]
          exact congrArg _ (Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm)
        · rw [if_neg (h1.not.2 h)]
          obtain ⟨x, hx⟩ := not_forall.1 h
          rw [Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx), mul_zero]
      have hhalt : ∑' c : (∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () (2 : Fin 3) U)),
            branchPassHalt.Derivation x.1), F (.node (2 : Fin 3) fun U i => c ⟨U, i⟩) = 0 := by
        refine ENNReal.tsum_eq_zero.2 fun c => if_neg fun h => ?_
        rw [hσ] at h
        injection h with _ h
        exact absurd (congrArg Fin.val h) (by simp)
      rw [hbranch, hhalt, add_zero, Finset.prod_congr rfl fun x _ => ih x.1 x.2,
        ← ENNReal.ofReal_prod_of_nonneg fun x _ =>
          Derivation.prob_nonneg isProperLaw_branchOrHaltLaw.1 _,
        ← ENNReal.ofReal_mul (by norm_num)] at hstep
      rw [hsolve _ (Finset.prod_nonneg fun x _ =>
        Derivation.prob_nonneg isProperLaw_branchOrHaltLaw.1 _) hstep, hσ, Derivation.prob_node]
      rfl
    | ⟨1, h0⟩, ch, ih, hσ =>
      have hbranch : ∑' c : (∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () (0 : Fin 3) U)),
            branchPassHalt.Derivation x.1), F (.node (0 : Fin 3) fun U i => c ⟨U, i⟩) = 0 := by
        refine ENNReal.tsum_eq_zero.2 fun c => if_neg fun h => ?_
        rw [hσ] at h
        injection h with _ h
        exact absurd (congrArg Fin.val h) (by simp)
      have hhalt : ∑' c : (∀ x : (Σ U : Unit, Fin (branchPassHalt.mult () (2 : Fin 3) U)),
            branchPassHalt.Derivation x.1), F (.node (2 : Fin 3) fun U i => c ⟨U, i⟩)
            = ENNReal.ofReal (1 / 3 * 1) := by
        have : IsEmpty (Σ U : Unit, Fin (branchPassHalt.mult () (2 : Fin 3) U)) :=
          ⟨fun x => absurd x.2.isLt (by simp)⟩
        refine (tsum_node_eq 2 (fun _ _ => 1) F fun c => ?_).trans (by
          rw [Fintype.prod_empty]; simp)
        have h1 : core (Derivation.node (G := branchPassHalt) (R := ()) (2 : Fin 3)
            fun U i => c ⟨U, i⟩) = σ := by
          rw [hσ]
          change Derivation.node (G := branchOrHalt) (1 : Fin 2) _ = _
          congr 1
          funext U i
          exact absurd i.isLt (by simp)
        simp only [hF]
        rw [if_pos h1, ofReal_prob_node, Fintype.prod_empty, Fintype.prod_empty]
      rw [hbranch, hhalt, zero_add, add_comm] at hstep
      rw [hsolve 1 zero_le_one hstep, hσ, Derivation.prob_node]
      have : IsEmpty (Σ U : Unit, Fin (branchOrHalt.mult () (⟨1, h0⟩ : Fin 2) U)) :=
        ⟨fun x => absurd x.2.isLt (by simp)⟩
      rw [Fintype.prod_empty]

/-! ### The number of distinct words -/

/-- **The image law**: leaving out the silent production maps the derivation law to that of
`o → ⟨o⟩⟨o⟩ | a` at even odds. -/
theorem map_core_derivPMF :
    (CriticalSize.derivPMFOfConsistent (branchPassHalt.rowsLaw evenLaw isProperLaw_evenLaw)
      mass_evenLaw ()).toMeasure.map core
      = (CriticalSize.derivPMFOfConsistent (branchOrHalt.rowsLaw branchOrHaltLaw
        isProperLaw_branchOrHaltLaw) mass_branchOrHaltLaw ()).toMeasure := by
  classical
  refine Measure.ext_of_singleton fun σ => ?_
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
    PMF.toMeasure_apply _ (MeasurableSet.of_discrete),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete),
    CriticalSize.derivPMFOfConsistent_apply, weight_rowsLaw _ isProperLaw_branchOrHaltLaw,
    ← tsum_ite_core_eq σ]
  refine tsum_congr fun τ => ?_
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    CriticalSize.derivPMFOfConsistent_apply, weight_rowsLaw _ isProperLaw_evenLaw]

/-- The distinct words of some derivations are as many as their distinct images without the silent
production. -/
theorem distinctCount_yield_comp {n : ℕ} (ω : Fin n → branchPassHalt.Derivation ()) :
    distinctCount (prefixBodies.yield ∘ ω) = distinctCount (core ∘ ω) := by
  rw [distinctCount, distinctCount, show prefixBodies.yield ∘ ω = prefixWord ∘ (core ∘ ω) from
    funext fun i => yield_eq_prefixWord_core _, Set.range_comp,
    Set.ncard_image_of_injective _ prefixWord_injective]

/-- **As many distinct words as on an unambiguous grammar.** Among `N` independent derivations of
`o → x⟨o⟩⟨o⟩ | ⟨o⟩ | y` at even odds the number of distinct words, times `√(ln N) / N`, tends to
`√(2 ln 2 / π)`: in mean, and almost surely. -/
theorem tendsto_distinctCount_yield :
    Tendsto (fun N : ℕ => (∫ ω, ((distinctCount (prefixBodies.yield ∘ ω) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N => (CriticalSize.derivPMFOfConsistent
          (branchPassHalt.rowsLaw evenLaw isProperLaw_evenLaw) mass_evenLaw ()).toMeasure))
            * (√(Real.log N) / N)) atTop (𝓝 √(2 * Real.log 2 / Real.pi)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (CriticalSize.derivPMFOfConsistent
        (branchPassHalt.rowsLaw evenLaw isProperLaw_evenLaw) mass_evenLaw ()).toMeasure),
      Tendsto (fun N : ℕ => distinctCountUpto N (prefixBodies.yield ∘ ω) * (√(Real.log N) / N))
        atTop (𝓝 √(2 * Real.log 2 / Real.pi)) := by
  obtain ⟨h1, h2⟩ := CriticalDistinctCountWitness.tendsto_distinctCount_branchOrHalt
  have hcore : Measurable (core : branchPassHalt.Derivation () → branchOrHalt.Derivation ()) :=
    measurable_of_countable _
  rw [← map_core_derivPMF] at h1 h2
  constructor
  · refine h1.congr fun N => ?_
    rw [← integral_distinctCount_comp_eq hcore]
    simp only [distinctCount_yield_comp]
  · rw [← Measure.infinitePi_map_pi _ fun _ => hcore] at h2
    have h3 := ae_of_ae_map (measurable_pi_lambda _ fun i =>
      hcore.comp (measurable_pi_apply i)).aemeasurable h2
    filter_upwards [h3] with ω h4
    refine h4.congr fun N => ?_
    congr 1
    simp only [distinctCountUpto]
    exact congrArg Nat.cast (distinctCount_yield_comp (prefixSample N ω)).symm

/-- The derivation of the word `y` with `k` uses of the silent production. -/
def passes : ℕ → branchPassHalt.Derivation ()
  | 0 => .node (2 : Fin 3) fun _ i => i.elim0
  | k + 1 => .node (1 : Fin 3) fun _ _ => passes k

theorem yield_passes (k : ℕ) : prefixBodies.yield (passes k) = [false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, yield_eq_prefixWord_core, yield_eq_prefixWord_core]
    rfl

theorem passes_injective : Function.Injective passes := by
  have h : ∀ k, DerivationLaw.nodeCount (passes k) = k + 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [passes, DerivationLaw.nodeCount_node_sum, Fintype.sum_unique]
      have h1 := (Fin.sum_univ_one fun _ => DerivationLaw.nodeCount (passes k)).trans ih
      exact (congrArg (1 + ·) h1).trans (by omega)
  exact fun j k hjk => by have := h j; rw [hjk, h k] at this; omega

/-- **At even odds no number bounds the derivations of a word**: the word `y` has a derivation of
positive probability of every size. -/
theorem not_boundedFibers_yield (K : ℕ) :
    ¬ BoundedFibers (prefixBodies.yield (R := ())) (CriticalSize.derivPMFOfConsistent
      (branchPassHalt.rowsLaw evenLaw isProperLaw_evenLaw) mass_evenLaw ()).toMeasure K := by
  intro h
  have hinf : (prefixBodies.yield (R := ()) ⁻¹' {[false]} ∩ {τ | (CriticalSize.derivPMFOfConsistent
      (branchPassHalt.rowsLaw evenLaw isProperLaw_evenLaw) mass_evenLaw ()).toMeasure {τ} ≠ 0}
      ).Infinite := by
    refine Set.infinite_of_injective_forall_mem passes_injective fun k => ⟨yield_passes k, ?_⟩
    change _ ≠ _
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete),
      CriticalSize.derivPMFOfConsistent_apply, weight_rowsLaw _ isProperLaw_evenLaw]
    exact (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos
      (fun _ _ => by norm_num [evenLaw]) _)).ne'
  have := h [false]
  rw [hinf.encard_eq] at this
  exact absurd this (by simp)

end PricedGrammars.SilentLoopWordCountWitness

end
