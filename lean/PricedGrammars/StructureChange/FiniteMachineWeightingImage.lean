/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.DrawLawReadings
public import PricedGrammars.StructureChange.FiniteMachineWeighting
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.StructureChange.FiniteMachineWeightingInstances
import PricedGrammars.StructureChange.LabeledCopyDoor
import PricedGrammars.StructureChange.LabeledCopyMixture
import PricedGrammars.StructureChange.LabeledCopyTotals
import PricedGrammars.StructureChange.NamedLawInstancesConditional

/-!
# The image of a finite-machine weighting: the named law on the trim part, forgotten

Let `G` be a grammar, `P ≥ 0` a production function and `(Q, α, w)` a
finite-machine weighting (`Skeleton.FiniteMachineWeighting`), with product table `P·w` on the
replicating duplication by the states, tree totals `Z_q(R)`, total `Z = Σ_q α(q)·Z_q(s)` and start
law `α(q)·Z_q(s)/Z`. The *named-law table* is the named law of `P·w`
completed at the root of the rooted labelled copy by the start law; its live part is the *trim
part*: the named law vanishes at every production with a child of total `0` or `∞`, so the trim
part keeps only copies of positive finite total. This module shows that, when `Z > 0` and the
size-weighted total `Σ_τ |τ|·P(τ)·W(τ)` is finite, the draw law of the named-law table on the
rooted labelled copy is a probability law with mass `P(τ)·W(τ)/Z` at every derivation `τ`, the runs
summed; that the table meets the entry conditions of the labelled-copy door, so the named law on
the trim part is proper, strictly positive and subcritical with exactly one door share vector at
every positive charge; that `Z = 0` is the refusal; and when the raw table `P·w` (start weights as
root row) already has the trim part as its live part.

## Main results

* `Skeleton.FiniteMachineWeighting.image_theory` — `P ≥ 0`, `Z > 0`,
  `Σ_τ |τ|·P(τ)·W(τ) < ∞`, `Q` nonempty: the door's entry conditions at the named-law table (its
  live part formed), and its draw law is a probability law with mass `P(τ)·W(τ)/Z` at `τ`.
* `Skeleton.FiniteMachineWeighting.door_theory` — same hypotheses: the start law sums to one, the
  entry conditions, and on the trim part the named law is proper, strictly positive and subcritical,
  with a unique door share vector at every positive charge.
* `Skeleton.FiniteMachineWeighting.treeTotal_ne_zero_ne_top_of_mem_reachSet` — `P ≥ 0`, any `G`:
  every copy of the trim part has a positive finite tree total.
* `Skeleton.FiniteMachineWeighting.refusal_theory` — `P ≥ 0`: `Z = 0` iff the
  live part of the raw table is refused iff `P(τ)·W(τ) = 0` for every `τ`; then the live part of
  the named-law table is refused too.
* `Skeleton.FiniteMachineWeighting.raw_image_theory` — under the hypotheses of `image_theory`, the
  live part of the raw table is formed and its draw law also gives `τ` the mass `P(τ)·W(τ)/Z`.
* `Skeleton.FiniteMachineWeighting.trim_theory` — `Q` nonempty, `P ≥ 0`: the
  raw live part is formed, coincides with the trim part (formed together, same kept copies,
  same kept productions) and drops nothing, iff `Z < ∞` and every copy reached through positive
  weight of the raw table has a nonzero total.
* `Skeleton.FiniteMachineWeighting.runMass_theory` — `P` proper and subcritical, `W ≤ 1` on the
  derivations from `s`: `Σ_τ |τ|·P(τ)·W(τ)` is at most the expected size of `P`, so finite.
* `Skeleton.FiniteMachineWeighting.density_theory` — under the hypotheses of `image_theory`, for
  `P` proper and subcritical, the density of the draw law against `P` at `τ` of positive mass is
  `W(τ)/Z`.
* `Skeleton.FiniteMachineWeighting.image_of_runWeight_eq_one` — `P` proper and
  subcritical, `W ≡ 1`: `Z = 1` and the draw law is the law of `P`.
* `PricedGrammars.StructureChange.UniqueRunDrawLaw`'s
  `ReplicatingAnnotation.treeTotal_namedRows_eq_one` — on `G`, the named law of a
  nonnegative table of the duplication has total one at every copy of positive finite total.
* `PricedGrammars.StructureChange.NamedLawInstancesConditional`'s
  `NamedLaw.treeTotal_ne_top_of_reach` — finite tree totals carry from a rule to every rule
  it reaches through positive weight, when none of those has tree total `0`.

## Modeling decisions

* **The named-law table, not the raw table.** The start law `α(q)·Z_q(s)/Z` is paired with the
  named law of `P·w`, as `LabeledCopy.drawLaw_rootTable` requires; pairing it with `P·w` itself
  would count `Z_q(s)` twice. The raw table with the start weights as root row is
  `Skeleton.FiniteMachineWeighting.rootedProductTable`, whose named law reads the start law at the
  root; its live part drops the copies from which no derivation of positive weight finishes, and
  can drop more (a copy reached only beside such a copy); `trim_theory` says exactly when it drops
  nothing and is the trim part.
* **The live part is a formed restriction.** The rooted labelled copy has a root production for
  every state; a live part is formed when the root derives within the productions of positive
  weight, and is otherwise refused. With no state the root has no production, so `trim_theory`
  assumes a state: with every rule having a value, no rule of the rooted
  labelled copy is without productions.
* **Arguments.** `P` is any nonnegative production function and `G` any grammar; the pricing
  output of an admissible grammar is one instance. Totals
  live in `[0, ∞]`; the start law is read in `ℝ` with the junk value `0` when `Z ∈ {0, ∞}`.
* **Hypotheses.** The finite size-weighted total `Σ_τ |τ|·P(τ)·W(τ)` is the hypothesis of the image
  theorem; `Z < ∞` alone does not give a subcritical named law. `Nonempty Q` (the machine has a
  state) is assumed wherever the run weight, the product table, the total or the rooted labelled
  copy with the states as values is formed (forgetting needs a label at every rule).
* Nothing here forms, installs or changes a law: the product table and its named law are read off
  `P` and `w`, and the draw law is the image under forgetting of the named law on the trim part.

## Scope

The image theorem assumes the finite size-weighted total; with `Z < ∞` only, the masses `P·W/Z` need
not be the image of any subcritical law (`LetterWeightWitness.letterAutomaton_at_wall`, in another
module), and no draw law statement is made here for that case; the converse, that masses `P·W/Z`
which are the image of any subcritical law under any map have a finite size-weighted total, is
`Skeleton.FiniteMachineWeighting.hasDoorShareVector_tfae`. The raw table's draw law is identified
under the image theorem's hypotheses alone; whether its live part keeps every copy reached through
positive weight is `trim_theory`'s criterion, not a hypothesis. The density reading is stated only
for `P` proper and subcritical and at derivations of positive `P`-mass. No statement is made about
weightings with infinitely many states.

## Tags

finite-machine weighting, named law, trim part, draw law, labelled-copy door, rooted labelled copy
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace NamedLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

end NamedLaw


namespace ReplicatingAnnotation

open ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

end ReplicatingAnnotation

namespace LabeledCopy

open Skeleton ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] (s : V) (π : Φ s → ℝ)

end LabeledCopy

namespace Skeleton

namespace FiniteMachineWeighting

open ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] (M : G.FiniteMachineWeighting Q)

open Classical in
/-- **The image of a weighting is the draw law of its named-law table.** Let `P` be a nonnegative
production function and `(Q, α, w)` a weighting with run weight `W`, total `Z > 0` and
`Σ_τ |τ|·P(τ)·W(τ) < ∞`. Complete the named law of the product table `P·w` at the root of the rooted
labelled copy by the start law. This table meets the entry conditions of the labelled-copy door
(every copy the root reaches through productions of positive weight has a nonzero total; its live
part is formed and the size-weighted total of its live table from the live start is finite), and its
draw law is a probability law giving every derivation `τ` the mass `P(τ)·W(τ)/Z`, the runs on `τ`
summed. -/
theorem image_theory [Nonempty Q] {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p)
    {s : V} (hZ : M.total P s ≠ 0)
    (hsize : ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob P * M.runWeight τ) ≠ ⊤) :
    (∀ x, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
        (fun T q => q ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) T) none x →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) x ≠ 0) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P)))) none),
      NamedLaw.sizeTotal (LabeledCopy.liveTable G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr)
        (LabeledCopy.liveStart G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr) ≠ ⊤ ∧
      ∃ (hQ : (LabeledCopy.livePart G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr)),
      IsProbabilityMeasure (LabeledCopy.drawLaw G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr hQ) ∧
      ∀ τ : G.Derivation s,
        LabeledCopy.drawLaw G (fun _ => Q) s
            (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
              ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr hQ {τ} =
          ENNReal.ofReal (τ.prob P * M.runWeight τ) / M.total P s := by
  set μ := M.productTable P with hμdef
  have hμ : ∀ x e, 0 ≤ μ x e := M.productTable_nonneg hP
  set Zf := NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) μ with hZfdef
  have htop : M.total P s ≠ ⊤ := M.total_ne_top_of_sizeTotal hP hsize
  set π := M.startLaw P s with hπdef
  have hπ0 : ∀ a, 0 ≤ π a := M.startLaw_nonneg P s
  have hπ1 : ∑ a, π a = 1 := M.sum_startLaw P s hZ htop
  set ω₀ := (replicateGraph G fun _ => Q).namedRows μ with hω₀def
  have hω₀ : ∀ x e, 0 ≤ ω₀ x e := NamedLaw.namedRows_nonneg hμ
  let I : Set (Σ _ : V, Q) := {x | Zf x ≠ 0 ∧ Zf x ≠ ⊤}
  have hpart1 : ∀ x ∈ I, NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) ω₀ x = 1 :=
    fun x hx => treeTotal_namedRows_eq_one hμ hx.1 hx.2
  have hIs : ∀ a, 0 < π a → (⟨s, a⟩ : Σ _ : V, Q) ∈ I := fun a ha =>
    ⟨(M.pos_of_startLaw_pos ha).2.1, (M.pos_of_startLaw_pos ha).2.2.1⟩
  have hIstep : ∀ x ∈ I, ∀ e : (replicateGraph G fun _ => Q).Production x, 0 < ω₀ x e →
      ∀ y, (replicateGraph G fun _ => Q).mult x e y ≠ 0 → y ∈ I := fun _ _ _ he _ hy =>
    NamedLaw.treeTotal_ne_zero_ne_top_of_namedRows_pos hμ he hy
  have hfib : ∀ (τ : G.Derivation s) (a : Q), ⟨s, a⟩ ∈ I →
      ENNReal.ofReal (fiberMass ω₀ τ a) * Zf ⟨s, a⟩ = ENNReal.ofReal (fiberMass μ τ a) := by
    intro τ a ha
    rw [← fiberMass_namedRows_mul hμ τ a ha.2, ENNReal.ofReal_mul
      (fiberMass_nonneg hω₀ τ a), ENNReal.ofReal_toReal ha.2]
  have hS : ∀ a, 0 < π a → NamedLaw.sizeTotal (G := replicateGraph G fun _ => Q) ω₀ ⟨s, a⟩ ≠ ⊤ := by
    intro a ha
    obtain ⟨hα, hZa0, hZat, -, -⟩ := M.pos_of_startLaw_pos ha
    have hc : ENNReal.ofReal (M.start a) * Zf ⟨s, a⟩ ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.2 hα).ne' hZa0
    rw [NamedLaw.sizeTotal]
    simp_rw [← nodeCount_eraseValues]
    rw [tsum_eraseValues_mul hω₀ a fun τ => (DerivationLaw.nodeCount τ : ℝ≥0∞)]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hsize (ENNReal.inv_ne_top.2 hc)) ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hc)
      (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZat)), mul_comm,
      mul_assoc, mul_comm (Zf _), hfib τ a ⟨hZa0, hZat⟩, ← ENNReal.ofReal_mul (M.start_nonneg a),
      ← M.sum_start_mul_fiberMass_productTable P τ]
    refine ENNReal.ofReal_le_ofReal ?_
    exact Finset.single_le_sum (f := fun q => M.start q * fiberMass μ τ q)
      (fun q _ => mul_nonneg (M.start_nonneg q) (fiberMass_nonneg hμ τ q)) (Finset.mem_univ a)
  have hIZ : ∀ x ∈ I, NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) ω₀ x ≠ 0 :=
    fun x hx => by rw [hpart1 x hx]; exact one_ne_zero
  have hZ1 : ∀ a, 0 < π a → NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) ω₀ ⟨s, a⟩ = 1 :=
    fun a ha => hpart1 _ (hIs a ha)
  obtain ⟨hlive, hr, hsize'⟩ := LabeledCopy.liveConditions_rootTable G (fun _ => Q) s π hπ0
    hπ1 hω₀ I hIs hIstep hIZ hZ1 hS
  obtain ⟨_, hQ, hprob, hsing⟩ := LabeledCopy.drawLaw_rootTable G (fun _ => Q) s π hπ0
    hπ1 hω₀ hZ1 hS
  refine ⟨hlive, hr, hsize', hQ, hprob, fun τ => (hsing τ).trans ?_⟩
  simp_rw [tsum_fiber_eq_fiberMass hω₀ τ]
  have hterm : ∀ a, ENNReal.ofReal (π a) * ENNReal.ofReal (fiberMass ω₀ τ a) =
      ENNReal.ofReal (M.start a * fiberMass μ τ a) / M.total P s := by
    intro a
    rcases (hπ0 a).lt_or_eq with ha | ha
    · have hI := hIs a ha
      have hπa : ENNReal.ofReal (π a) =
          ENNReal.ofReal (M.start a) * Zf ⟨s, a⟩ / M.total P s := by
        rw [hπdef, startLaw, ENNReal.ofReal_toReal]
        exact ENNReal.div_ne_top (ne_top_of_le_ne_top htop (M.start_mul_treeTotal_le_total P s a))
          hZ
      rw [hπa, ENNReal.ofReal_mul (M.start_nonneg a), ← hfib τ a hI, div_eq_mul_inv,
        div_eq_mul_inv]
      ring
    · have h0 : ENNReal.ofReal (M.start a) * Zf ⟨s, a⟩ = 0 := by
        have hπa : (ENNReal.ofReal (M.start a) * Zf ⟨s, a⟩ / M.total P s).toReal = 0 :=
          ha.symm
        rcases (ENNReal.toReal_eq_zero_iff _).1 hπa with h | h
        · rcases ENNReal.div_eq_zero_iff.1 h with h | h
          · exact h
          · exact absurd h htop
        · exact absurd h (ENNReal.div_ne_top
            (ne_top_of_le_ne_top htop (M.start_mul_treeTotal_le_total P s a)) hZ)
      rw [← ha, ENNReal.ofReal_zero, zero_mul]
      rcases mul_eq_zero.1 h0 with h | h
      · rw [ENNReal.ofReal_mul (M.start_nonneg a), h, zero_mul, ENNReal.zero_div]
      · have hf : fiberMass μ τ a = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm
          ((ofReal_fiberMass_le_treeTotal hμ τ a).trans h.le) bot_le)) (fiberMass_nonneg hμ τ a)
        rw [hf, mul_zero, ENNReal.ofReal_zero, ENNReal.zero_div]
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (M.start_nonneg a)
      (fiberMass_nonneg hμ τ a), M.sum_start_mul_fiberMass_productTable P τ]

/-- **The labelled-copy door at the named-law table of a weighting.** For a nonnegative production
function `P`, a total `Z > 0` and `Σ_τ |τ|·P(τ)·W(τ) < ∞`, with `W` the run weight, the start law
sums to one, the named-law table meets the entry conditions of the labelled-copy door, and on its
live part — the trim part, formed, productive — the named law is proper, strictly positive and
subcritical, with exactly one door share vector at every positive charge of the trim part. -/
theorem door_theory [Nonempty Q] {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p)
    {s : V} (hZ : M.total P s ≠ 0)
    (hsize : ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob P * M.runWeight τ) ≠ ⊤) :
    ∑ q, M.startLaw P s q = 1 ∧
    (∀ x, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
        (fun T q => q ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) T) none x →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) x ≠ 0) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P)))) none),
    NamedLaw.sizeTotal (LabeledCopy.liveTable G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr)
      (LabeledCopy.liveStart G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr) ≠ ⊤ ∧
    (LabeledCopy.livePart G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).Productive ∧
    (LabeledCopy.livePart G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).IsProperLaw
      (LabeledCopy.liveRows G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr) ∧
    (LabeledCopy.livePart G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).IsPositiveLaw
      (LabeledCopy.liveRows G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr) ∧
    (LabeledCopy.livePart G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).IsSubcriticalLaw
      (LabeledCopy.liveRows G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr) ∧
    ∀ γ' : (LabeledCopy.livePart G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).ProdFun,
      (LabeledCopy.livePart G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).IsPositiveCharge
        γ' →
      ∃! m' : (LabeledCopy.livePart G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).ProdFun,
        (LabeledCopy.livePart G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).IsShareVector m' ∧
        (LabeledCopy.livePart G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).chart γ' m' =
          LabeledCopy.liveRows G (fun _ => Q) s
            (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
              ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr := by
  have hπ1 := M.sum_startLaw P s hZ (M.total_ne_top_of_sizeTotal hP hsize)
  obtain ⟨hlive, hr, hsize', -⟩ := M.image_theory hP hZ hsize
  exact ⟨hπ1, hlive, hr, hsize', LabeledCopy.door_liveRows G (fun _ => Q) s _ hr hsize'⟩

/-- **The totals on the trim part are positive and finite**: for a nonnegative production function
`P`, at every copy the root reaches through productions of positive weight of the named-law table,
the tree total of the product table is neither `0` nor `∞` (when the total is `0` or `∞` the start
law vanishes and only the root is reached). -/
theorem treeTotal_ne_zero_ne_top_of_mem_reachSet [Nonempty Q] {P : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) (s : V) (y : Σ _ : V, Q)
    (hy : CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
      (fun T q => q ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) T) none (some y)) :
    NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) y ≠ 0 ∧
      NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) y ≠ ⊤ := by
  have hμ := M.productTable_nonneg hP
  rcases LabeledCopy.reach_rootTable_mem G (fun _ => Q) s (M.startLaw P s)
    {x | NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) x ≠ 0 ∧
      NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) x ≠ ⊤}
    (fun a ha => ⟨(M.pos_of_startLaw_pos ha).2.1, (M.pos_of_startLaw_pos ha).2.2.1⟩)
    (fun _ _ _ he _ hm => NamedLaw.treeTotal_ne_zero_ne_top_of_namedRows_pos hμ he hm)
    hy with h | ⟨z, hz, h⟩
  · exact absurd h (Option.some_ne_none y)
  · rw [Option.some_injective _ h]
    exact hz

/-- If the live part of the product table on the rooted labelled copy (start weights as root row) is
formed, the total is positive, at a nonnegative production function. -/
theorem total_ne_zero_of_isMaskProductive [Nonempty Q] {P : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) (s : V)
    (h : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask (M.rootedProductTable P s)) none) :
    M.total P s ≠ 0 := by
  have hα : ∃ q, 0 < M.start q :=
    LabeledCopy.exists_pos_of_isMaskProductive G (fun _ => Q) s (M.rootedProductTable P s) h
  rw [← M.treeTotal_rootedProductTable_root hP s hα]
  exact treeTotal_ne_zero_of_isMaskProductive _ _ h

/-- At a nonnegative production function, a positive total forms the live part of the product table
on the rooted labelled copy (start weights as root row): the root derives within the productions of
positive weight. -/
theorem isMaskProductive_of_total_ne_zero [Nonempty Q] {P : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) (s : V) (hZ : M.total P s ≠ 0) :
    (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask (M.rootedProductTable P s)) none := by
  refine isMaskProductive_of_treeTotal_ne_zero _ _ ?_
  rw [M.treeTotal_rootedProductTable_root hP s (M.exists_start_pos_of_total_ne_zero hZ)]
  exact hZ

/-- **`Z = 0` is the refusal.** For a nonnegative production function `P`, the total `Z` is `0`
exactly when the live part of the product table on the rooted labelled copy (start weights as root
row) is refused, and exactly when every derivation `τ` from the start `s` has `P(τ)·W(τ) = 0`, with
`W` the run weight; and then the live part of the named-law table is refused too, so no draw law is
formed. -/
theorem refusal_theory [Nonempty Q] {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p)
    (s : V) :
    (M.total P s = 0 ↔
      LabeledCopy.IsLiveRefused G (fun _ => Q) s (M.rootedProductTable P s)) ∧
    (M.total P s = 0 ↔ ∀ τ : G.Derivation s, τ.prob P * M.runWeight τ = 0) ∧
    (M.total P s = 0 → LabeledCopy.IsLiveRefused G (fun _ => Q) s
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P)))) := by
  refine ⟨⟨fun hZ hgen => M.total_ne_zero_of_isMaskProductive hP s hgen hZ, fun href => ?_⟩,
    M.total_eq_zero_iff_forall hP s, fun hZ hr => ?_⟩
  · by_contra hZ
    exact href (M.isMaskProductive_of_total_ne_zero hP s hZ)
  · obtain ⟨a, ha⟩ := LabeledCopy.exists_pos_of_isMaskProductive G (fun _ => Q) s _ hr
    exact (M.pos_of_startLaw_pos ha).2.2.2.1 hZ

/-- At a state of positive start weight, a finite `Σ_τ |τ|·P(τ)·W(τ)` over the derivations from a
start `s` makes the size-weighted total of the product table at the copy of `s` finite. Here `P` is
a nonnegative production function and `W` the run weight. -/
theorem sizeTotal_productTable_ne_top [Nonempty Q] {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p)
    {s : V} {a : Q} (hα : 0 < M.start a)
    (hsize : ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob P * M.runWeight τ) ≠ ⊤) :
    NamedLaw.sizeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) ⟨s, a⟩ ≠ ⊤ := by
  have hμ := M.productTable_nonneg hP
  have hc : ENNReal.ofReal (M.start a) ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  rw [NamedLaw.sizeTotal]
  simp_rw [← nodeCount_eraseValues]
  rw [tsum_eraseValues_mul hμ a fun τ => (DerivationLaw.nodeCount τ : ℝ≥0∞)]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hsize (ENNReal.inv_ne_top.2 hc)) ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (fiberMass_nonneg hμ τ a), ← M.sum_start_mul_fiberMass_productTable P τ]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm]
  exact Finset.single_le_sum (f := fun q => M.start q * fiberMass (M.productTable P) τ q)
    (fun q _ => mul_nonneg (M.start_nonneg q) (fiberMass_nonneg hμ τ q)) (Finset.mem_univ a)

open Classical in
/-- **The image through the raw table.** For a nonnegative production function `P`, a total `Z > 0`
and `Σ_τ |τ|·P(τ)·W(τ) < ∞`, with `W` the run weight, the live part of the product table on the
rooted labelled copy (start weights as root row) is formed, and the draw law of that table itself
gives every derivation `τ` the mass `P(τ)·W(τ)/Z`. -/
theorem raw_image_theory [Nonempty Q] {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p)
    {s : V} (hZ : M.total P s ≠ 0)
    (hsize : ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob P * M.runWeight τ) ≠ ⊤) :
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask (M.rootedProductTable P s)) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Q) s (M.rootedProductTable P s) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Q) s (M.rootedProductTable P s) hr)),
      ∀ τ : G.Derivation s,
        LabeledCopy.drawLaw G (fun _ => Q) s (M.rootedProductTable P s) hr hQ {τ} =
          ENNReal.ofReal (τ.prob P * M.runWeight τ) / M.total P s := by
  have hμ := M.productTable_nonneg hP
  have hα := M.exists_start_pos_of_total_ne_zero hZ
  have htop := M.total_ne_top_of_sizeTotal hP hsize
  set ω := M.rootedProductTable P s with hωdef
  have hω := M.isWeightTableOn_rootedProductTable hP s
  have hωnn : ∀ x p, 0 ≤ ω x p := LabeledCopy.rootTable_nonneg G _ s _ M.start_nonneg hμ
  have hsize' : NamedLaw.sizeTotal ω none ≠ ⊤ := by
    rw [NamedLaw.sizeTotal, LabeledCopy.tsum_rootedCopy G _ s]
    refine ENNReal.sum_ne_top.2 fun a _ => ?_
    have hterm : ∀ u : (replicateGraph G fun _ => Q).Derivation
        (LabeledCopy.startTarget (fun _ => Q) s a),
        (DerivationLaw.nodeCount (LabeledCopy.rootNode G (fun _ => Q) s a u) : ℝ≥0∞) *
          ENNReal.ofReal ((LabeledCopy.rootNode G (fun _ => Q) s a u).prob ω) =
        ENNReal.ofReal (M.start a) * ((DerivationLaw.nodeCount u : ℝ≥0∞) *
          ENNReal.ofReal (u.prob (M.productTable P)) +
            ENNReal.ofReal (u.prob (M.productTable P))) := by
      intro u
      rw [LabeledCopy.nodeCount_rootNode, hωdef, rootedProductTable,
        LabeledCopy.prob_rootTable_rootNode, ENNReal.ofReal_mul (M.start_nonneg _)]
      push_cast
      ring
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hμ]
    rcases (M.start_nonneg a).lt_or_eq with ha | ha
    · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
        ⟨M.sizeTotal_productTable_ne_top hP ha hsize, ?_⟩)
      have hZa : NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P)
          ⟨s, a⟩ ≠ ⊤ := fun ht => by
        have hle := M.start_mul_treeTotal_le_total P s a
        rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne', top_le_iff] at hle
        exact htop hle
      exact hZa
    · rw [← ha, ENNReal.ofReal_zero, zero_mul]
      exact ENNReal.zero_ne_top
  have hZ' : NamedLaw.treeTotal ω none ≠ 0 := by
    rw [M.treeTotal_rootedProductTable_root hP s hα]
    exact hZ
  obtain ⟨hr, hQ, -, hsing, -⟩ := LabeledCopy.drawLaw_theory G (fun _ => Q) s M.start ω
    hω hZ' hsize'
  refine ⟨hr, hQ, fun τ => (hsing τ).trans ?_⟩
  rw [M.treeTotal_rootedProductTable_root hP s hα]
  have hZpos : 0 < (M.total P s).toReal := ENNReal.toReal_pos hZ htop
  have hl : ∀ t : (LabeledCopy.livePart G (fun _ => Q) s ω hr).Derivation
      (LabeledCopy.liveStart G (fun _ => Q) s ω hr),
      (if LabeledCopy.liveForget G (fun _ => Q) s ω hr t = τ then
        ENNReal.ofReal (t.prob (LabeledCopy.liveTable G (fun _ => Q) s ω hr) /
          (M.total P s).toReal)
        else 0) =
      (if LabeledCopy.forget G (fun _ => Q) s
          (LabeledCopy.liveLift G (fun _ => Q) s ω hr t) = τ then 1 else 0) *
        ENNReal.ofReal (t.prob (LabeledCopy.liveTable G (fun _ => Q) s ω hr)) *
          (M.total P s)⁻¹ := fun t => by
    have e : LabeledCopy.liveForget G (fun _ => Q) s ω hr t =
        LabeledCopy.forget G (fun _ => Q) s
          (LabeledCopy.liveLift G (fun _ => Q) s ω hr t) := rfl
    rw [ENNReal.ofReal_div_of_pos hZpos, ENNReal.ofReal_toReal htop, div_eq_mul_inv, e]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, zero_mul]
  simp_rw [hl]
  rw [ENNReal.tsum_mul_right, LabeledCopy.tsum_liveLift G (fun _ => Q) s ω hωnn hr
    (fun T => if LabeledCopy.forget G (fun _ => Q) s T = τ then 1 else 0),
    div_eq_mul_inv]
  congr 1
  let M' : G.FiniteMachineWeighting Q :=
    ⟨M.start, M.start_nonneg, fun R q p c => P R p * M.weight R q p c,
      fun R q p c => mul_nonneg (hP R p) (M.weight_nonneg R q p c)⟩
  have hrun : M'.runWeight τ = τ.prob P * M.runWeight τ :=
    M.sum_start_mul_fiberMass_productTable P τ
  rw [← hrun, M'.ofReal_runWeight_eq_tsum_rootedCopy s τ]
  refine tsum_congr fun T => ?_
  split_ifs <;> simp only [one_mul, zero_mul]
  rfl

/-- **When the raw live part is the trim part.** For a nonnegative production function `P`: the live
part of the raw product table (start weights as root row) on the rooted labelled copy is formed, is
formed together with the live part of the named-law table, keeps the same copies and the same
productions at every kept copy as that live part (the trim part), and drops nothing — it keeps every
copy the root reaches through productions of positive weight of the raw table — if and only if the
total is finite and every copy the root reaches through productions of positive weight of the raw
table has a nonzero tree total. -/
theorem trim_theory [Nonempty Q] {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p)
    (s : V) :
    ((LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask (M.rootedProductTable P s))
          none ∧
      (((LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask (M.rootedProductTable P s))
            none ↔
        (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
              ((replicateGraph G fun _ => Q).namedRows (M.productTable P)))) none) ∧
      (∀ x, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
          (fun T q => q ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).keptProductiveMask
            ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
              (M.rootedProductTable P s)) T) none x ↔
        CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
          (fun T q => q ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).keptProductiveMask
            ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
              (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
                ((replicateGraph G fun _ => Q).namedRows (M.productTable P)))) T) none x) ∧
      (∀ x, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
          (fun T q => q ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).keptProductiveMask
            ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
              (M.rootedProductTable P s)) T) none x →
        ∀ p : (LabeledCopy.rootedCopy G (fun _ => Q) s).Production x,
          p ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).keptProductiveMask
              ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
                (M.rootedProductTable P s)) x ↔
            p ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).keptProductiveMask
              ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
                (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
                  ((replicateGraph G fun _ => Q).namedRows (M.productTable P)))) x)) ∧
      ∀ x, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
          (fun T q => q ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).keptProductiveMask
            ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
              (M.rootedProductTable P s)) T) none x ↔
        CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
          (fun T q => q ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
            (M.rootedProductTable P s) T) none x) ↔
    (M.total P s ≠ ⊤ ∧
      ∀ x, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
          (fun T q => q ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
            (M.rootedProductTable P s) T) none x →
        NamedLaw.treeTotal (M.rootedProductTable P s) x ≠ 0) := by
  have hμ := M.productTable_nonneg hP
  have hnn : ∀ x p, 0 ≤ M.rootedProductTable P s x p :=
    LabeledCopy.rootTable_nonneg G (fun _ => Q) s M.start M.start_nonneg hμ
  have hsome : ∀ y, NamedLaw.treeTotal (M.rootedProductTable P s) (some y) =
      NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) y :=
    fun y => LabeledCopy.treeTotal_rootTable_some G _ s _ hμ y
  have hroot : NamedLaw.treeTotal (M.rootedProductTable P s) none = M.total P s := by
    rw [LabeledCopy.treeTotal_root G _ s _ (M.isWeightTableOn_rootedProductTable hP s)]
    simp_rw [hsome]
    rfl
  -- the named-law table is the named law of the raw table
  have heq : LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
        ((replicateGraph G fun _ => Q).namedRows (M.productTable P)) =
      (LabeledCopy.rootedCopy G (fun _ => Q) s).namedRows (M.rootedProductTable P s) := by
    funext x p
    cases x with
    | none => exact (M.namedRows_rootedProductTable_root hP s p).symm
    | some y =>
      rw [NamedLaw.namedRows_apply_treeTotal _ hnn]
      have key : ∀ e : (replicateGraph G fun _ => Q).Production y,
          (replicateGraph G fun _ => Q).namedRows (M.productTable P) y e =
            M.productTable P y e * (∏ S, NamedLaw.treeTotal (M.rootedProductTable P s) S ^
              (LabeledCopy.rootedCopy G (fun _ => Q) s).mult (some y) e S).toReal /
              (NamedLaw.treeTotal (M.rootedProductTable P s) (some y)).toReal := by
        intro e
        rw [NamedLaw.namedRows_apply_treeTotal _ hμ, hsome, Fintype.prod_option]
        change _ = _ * (NamedLaw.treeTotal (M.rootedProductTable P s) none ^ 0 * _).toReal / _
        rw [pow_zero, one_mul]
        congr 3
        refine Fintype.prod_congr _ _ fun z => ?_
        rw [hsome]
        rfl
      exact key p
  have hT := narrow_namedRows_iff _ hnn none
  rw [← heq, hroot] at hT
  constructor
  · rintro ⟨hr, htrim, hall⟩
    refine ⟨hT.1 htrim, (keptReachSet_eq_reach_iff _ hr).1 fun R => ?_⟩
    rw [(LabeledCopy.rootedCopy G (fun _ => Q) s).mem_keptReachSet _ hr]
    exact hall R
  · rintro ⟨htop, hall⟩
    have hr := isMaskProductive_of_treeTotal_ne_zero _ _ (hall none .refl)
    refine ⟨hr, hT.2 htop, fun R => ?_⟩
    rw [← (LabeledCopy.rootedCopy G (fun _ => Q) s).mem_keptReachSet _ hr]
    exact (keptReachSet_eq_reach_iff _ hr).2 hall R

/-- **Run mass at most one bounds the size**: for a nonnegative production function `P`, if the run
weight `W(τ)` is at most `1` for every derivation `τ` from a start `s`, then `Σ_τ |τ|·P(τ)·W(τ)` is
at most the size-weighted total of `P` from `s`. -/
theorem sizeTotal_le_of_runWeight_le_one [Nonempty Q] {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p)
    {s : V} (hrun : ∀ τ : G.Derivation s, M.runWeight τ ≤ 1) :
    ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob P * M.runWeight τ) ≤ NamedLaw.sizeTotal P s := by
  refine ENNReal.tsum_le_tsum fun τ => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_of_le_one_right (Derivation.prob_nonneg hP τ) (hrun τ)

/-- For a proper subcritical law `P` and a weighting with run weight `W(τ) ≤ 1` on every derivation
`τ` from a start `s`, `Σ_τ |τ|·P(τ)·W(τ)` is at most the expected size of `P` from `s`, hence
finite. -/
theorem runMass_theory [Nonempty Q] {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) {s : V} (hrun : ∀ τ : G.Derivation s, M.runWeight τ ≤ 1) :
    ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
        ENNReal.ofReal (τ.prob P * M.runWeight τ) ≤ NamedLaw.sizeTotal P s ∧
      ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
        ENNReal.ofReal (τ.prob P * M.runWeight τ) ≠ ⊤ :=
  ⟨M.sizeTotal_le_of_runWeight_le_one hP.1 hrun, ne_top_of_le_ne_top
    (tsum_nodeCount_mul_ofReal_prob_ne_top hP hsub s)
    (M.sizeTotal_le_of_runWeight_le_one hP.1 hrun)⟩

/-- **The density reading**: for a proper subcritical law `P`, a total `Z > 0` and
`Σ_τ |τ|·P(τ)·W(τ) < ∞`, with `W` the run weight, the density of the draw law of the named-law table
against the law of `P` at a derivation of positive `P`-mass is `W(τ)/Z`. -/
theorem density_theory [Nonempty Q] {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) {s : V} (hZ : M.total P s ≠ 0)
    (hsize : ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob P * M.runWeight τ) ≠ ⊤) :
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr)),
      ∀ τ : G.Derivation s, G.derivationMeasure P hP s {τ} ≠ 0 →
        drawDensity (LabeledCopy.drawLaw G (fun _ => Q) s
            (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
              ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr hQ)
          (G.derivationMeasure P hP s) τ =
          ENNReal.ofReal (M.runWeight τ) / M.total P s := by
  obtain ⟨-, hr, -, hQ, -, hsing⟩ := M.image_theory hP.1 hZ hsize
  refine ⟨hr, hQ, fun τ hτ => ?_⟩
  rw [drawDensity, hsing τ, RootConditioning.derivationMeasure_singleton G hP hsub] at *
  rw [ENNReal.ofReal_mul (Derivation.prob_nonneg hP.1 τ), div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv, mul_comm (ENNReal.ofReal _) (ENNReal.ofReal _), mul_assoc, mul_assoc,
    mul_comm _ (ENNReal.ofReal (τ.prob P))⁻¹, ← mul_assoc (ENNReal.ofReal (τ.prob P)),
    ENNReal.mul_inv_cancel hτ ENNReal.ofReal_ne_top, one_mul]

/-- **Run weight one forgets to `P`**: for a proper subcritical law `P` and a weighting whose run
weight is `1` on every derivation from a start `s`, the total is `1` and the draw law of the
named-law table is the law of `P`. -/
theorem image_of_runWeight_eq_one [Nonempty Q] {P : G.ProdFun}
    (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P) {s : V}
    (hW : ∀ τ : G.Derivation s, M.runWeight τ = 1) :
    M.total P s = 1 ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr)),
      LabeledCopy.drawLaw G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) hr hQ =
        G.derivationMeasure P hP s := by
  have hZ : M.total P s = 1 := by
    rw [M.total_eq_tsum hP.1 s]
    simp_rw [hW, mul_one]
    exact tsum_ofReal_prob_eq_one hP hsub s
  obtain ⟨-, hr, -, hQ, -, hsing⟩ := M.image_theory hP.1 (by rw [hZ]; exact one_ne_zero)
    (M.runMass_theory hP hsub fun τ => (hW τ).le).2
  refine ⟨hZ, hr, hQ, Measure.ext_iff_singleton.2 fun τ => ?_⟩
  rw [hsing τ, hZ, hW τ, mul_one, div_one, RootConditioning.derivationMeasure_singleton G hP hsub]

end FiniteMachineWeighting

end Skeleton

end PricedGrammars
