/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.StructureChange.DrawLawInstances
public import PricedGrammars.StructureChange.DrawLawReadings
import PricedGrammars.StructureChange.AutomatonDrawLaws
import PricedGrammars.StructureChange.QuotaLaw
import PricedGrammars.Sweep.Ramp.StageDrawLaw

/-!
# The stage law, the quota law and the conditional law are regular mixtures

Let `G` be admissible with start `s` and `P = G.chart γ m` its pricing output at the charge `γ` and
a share vector `m`. The regular mixture of `P` by a tree automaton at a factor `w`
(`TreeAutomaton.regularMixture`) specialises to three draw laws met elsewhere:

* at the node counter with frontier `J` and the factor `k ↦ f(k + 1)` of a class factor `f > 0`,
  it is the stage law, the law of the class factor `f` on the truncated sizes;
* at the node counter and the factor `k ↦ q_k / P_𝒜(s, k)` of quotas `q` (zero quotas allowed),
  it is the quota law `LabeledCopy.quotaLaw`;
* at an automaton not refused at `s` and the factor `1`, it is the law of `P` conditioned on
  acceptance.

## Main results

* `Skeleton.stage_regularMixture` — the regular mixture of the node counter at the factor
  of a class factor `f > 0` exists and equals `ClassInvariantLaw.factorLaw` of `P` at the
  truncated node count and `f`.
* `LabeledCopy.quota_regularMixture` — for quotas `q ≥ 0` summing to one and positive only on
  classes of positive base mass, the regular mixture of the node counter at the quota factor exists
  and equals the quota law.
* `Skeleton.TreeAutomaton.cond_regularMixture` — for an automaton not refused at `s`, the
  regular mixture at the factor `1` exists and equals `P` conditioned on acceptance.

## Modeling decisions

* The node counter's state `k : Fin J` is the size class `k + 1`, so the factor of a class factor
  `f` is `k ↦ f(k + 1)`, and the quota factor is `k ↦ quotaFactor P s J q (k + 1)`, which is
  `q_k / P_𝒜(s, k)` and `0` on a class of zero base mass (by `x / 0 = 0`).
* The regular mixture and the quota law each carry their own two arguments (the live part formed
  — the root derives within the productions of positive weight — and a proper named law there);
  they are existentials, and the two draw laws are compared after
  the start law at the quota factor is identified with `q`
  (`LabeledCopy.startLaw_nodeCounter_quotaFactor`).
* The conditional law is Mathlib's `ProbabilityTheory.cond` at the accepted derivations.

## Scope

The three identities are stated at the pricing output of an admissible grammar at a share vector.
The stage identity needs `f > 0` at every class; the quota identity needs `q ≥ 0`, `Σ q = 1` and
`q_i > 0` only on classes of positive base mass, and allows zero quotas. Nothing here identifies
the door share vector of these laws.

## Tags

regular mixture, stage law, quota law, conditional law, node counter
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

open ReplicatingDuplication LabeledCopy

namespace Skeleton

/-- **The stage law is a regular mixture.** Let `G` be admissible with start `s`, `P = G.chart γ m`
its pricing output at the charge `γ` and a share vector `m`, `J ≥ 1` a frontier and `f > 0` a class
factor. The regular mixture of `P` by the node counter at the factor `k ↦ f(k + 1)` exists and is
the law of the class factor `f` on the sizes truncated at `J`. -/
theorem stage_regularMixture {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (J : ℕ) [NeZero J] (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((rootedCopy G (fun _ => Fin J) s).supportMask
            (rootTable G (fun _ => Fin J) s
              ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
              ((G.nodeCounter J).conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr)),
      (G.nodeCounter J).regularMixture (fun k => f ((k : ℕ) + 1)) (G.chart γ m) s hr hQ =
        ClassInvariantLaw.factorLaw (G.derivationMeasure (G.chart γ m) hP s)
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
          (fun c => (f c.toNat).toNNReal) := by
  obtain ⟨hP, hr, hQ, h, -⟩ := G.stage_drawLaw_theory s γ m hadm hm J f hf
  exact ⟨hP, hr, hQ, h⟩

end Skeleton

namespace LabeledCopy

open Skeleton TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The quota law is a regular mixture.** Let `G` be admissible with start `s`, `P = G.chart γ m`
its pricing output at the charge `γ` and a share vector `m`, `J ≥ 1` a frontier and `q` quotas on
the size classes, nonnegative, summing to one and positive only on classes of positive base mass
(zero quotas allowed). The regular mixture of `P` by the node counter at the factor
`k ↦ q_k / P_𝒜(s, k)`, `P_𝒜(s, k)` the base mass of the class `k`, and the quota law both exist and
are equal. -/
theorem quota_regularMixture (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (J : ℕ) [NeZero J] (q : Fin J → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1)
    (hqpos : ∀ i, 0 < q i → 0 < (G.nodeCounter J).evalProb (G.chart γ m) s i) :
    ∃ (hr : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((rootedCopy G (fun _ => Fin J) s).supportMask
            (rootTable G (fun _ => Fin J) s
              ((G.nodeCounter J).startLaw s (G.chart γ m)
                fun k => quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1))
              ((G.nodeCounter J).conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m)
              fun k => quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m)
              fun k => quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr)),
    ∃ (hr' : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((rootedCopy G (fun _ => Fin J) s).supportMask (quotaRootTable G (G.chart γ m) s J q))
          none)
      (hQ' : (livePart G (fun _ => Fin J) s (quotaRootTable G (G.chart γ m) s J q) hr').IsProperLaw
        (liveRows G (fun _ => Fin J) s (quotaRootTable G (G.chart γ m) s J q) hr')),
      (G.nodeCounter J).regularMixture
          (fun k => quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1))
          (G.chart γ m) s hr hQ =
        quotaLaw G (G.chart γ m) s J q hr' hQ' := by
  obtain ⟨-, hr, hQ, -⟩ := quota_drawLaw_theory G s γ m hadm hm J q hq0 hq1 hqpos
  unfold regularMixture quotaLaw quotaRootTable at *
  rw [startLaw_nodeCounter_quotaFactor G (G.chart γ m) s J q hq0 hq1 hqpos]
  exact ⟨hr, hQ, hr, hQ, rfl⟩

end LabeledCopy

namespace Skeleton

namespace TreeAutomaton

/-- **The conditional law given acceptance is a regular mixture.** Let `G` be admissible with start
`s`, `P = G.chart γ m` its pricing output at the charge `γ` and a share vector `m`, and `𝒜` a tree
automaton not refused at `s`. The regular mixture of `P` by `𝒜` at the factor `1` exists and is `P`
conditioned on acceptance. -/
theorem cond_regularMixture {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s
              (𝒜.startLaw s (G.chart γ m) fun _ => 1)
              (𝒜.conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s
            (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s
            (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr)),
      𝒜.regularMixture (fun _ => 1) (G.chart γ m) s hr hQ =
        ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
          {τ | 𝒜.IsAcceptedBy τ} := by
  obtain ⟨hP, hr, hQ, h, -⟩ := conditional_drawLaw_theory G s 𝒜 γ m hadm hm hrefuse
  exact ⟨hP, hr, hQ, h⟩

end TreeAutomaton

end Skeleton

end PricedGrammars
