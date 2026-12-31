/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.StructureChange.ConstraintProduct
public import PricedGrammars.StructureChange.CounterAutomata
public import PricedGrammars.StructureChange.DrawLawReadings
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.RegularMixture
import PricedGrammars.StructureChange.RegularMixtureTheory

/-!
# A window at the caller's own odds

Let `G` be an admissible grammar with start `s` and `P_x = G.chart γ m` its pricing output at a
share vector `m`, equal to the size-tilt rows `G.sizeTiltRows ω x` of a caller's table `ω` at a
size variable `x` (the pricing of the recast table: the reading's rows, imported exactly). A
derivation `τ` then has `P_x(τ) = x^{|τ|}·Π_τ ω / Z^x_s`. This module reads the regular mixture of
`P_x` by the node counter whose accepting states are cut to a size window `[a, b]` below the
counter's cap `J`, at the factor `x^{−(k+1)}` on the window's state `k`: the factor cancels
`x^{|τ|}` class by class, so the draw law is the caller's table restricted to the window. It meets
the entry conditions of the labelled-copy door, is a probability law of finite expected size, and
gives every derivation with `a ≤ |τ| ≤ b` the mass `Π_τ ω / W_[a,b]` (`W_[a,b]` the sum of `Π_τ ω`
over the window) and every other derivation `0`. Nothing about `x`, `γ` or `m` survives: two such
pricings give the same law. A window of one size is the conditional law of `P_x` given that size,
and the same readings hold on the derivations accepted by any tree automaton, through the product of
that automaton with the windowed node counter.

## Main definitions

* `Skeleton.windowedNodeCounter` — the node counter of cap `J` with its accepting states cut
  to the classes in `[a, b]`.
* `Skeleton.windowSizeFactor` — the factor `x^{−(k+1)}` on the window's state `k`, `0` off
  the window.
* `Skeleton.windowTableSum` — the sum of `Π_τ ω` over the derivations of an event with
  `a ≤ |τ| ≤ b`, in `[0, ∞]`.

## Main results

* `Skeleton.pos_of_isPositiveLaw_sizeTiltRows` — on a grammar with at least one
  rule, strictly positive size-tilt rows of `ω` at `x` force `x > 0`, `ω > 0` and a finite, nonzero
  size transform at every rule.
* `Skeleton.TreeAutomaton.regularMixture_sizeTiltRows_theory` — admissible `G`, the pricing
  output equal to the size-tilt rows of `ω` at `x`, `𝒜` not refused at `s`, every accepting state
  fixing the size `n` of the derivations evaluating to it with the factor `x^{−n}` there: the
  labelled-copy door's entry conditions, a probability law of finite expected size, and the masses
  `Π_τ ω / Σ_{σ accepted} Π_σ ω` on the accepted derivations, `0` on the others. The masses are
  read off by `MeasureTheory.measure_singleton_eq_div_tsum_of_eq_ofReal_div` of
  `PricedGrammars.Classical.InformationTheory.DataProcessing`; that two factors with one
  start law give one regular mixture is `Skeleton.TreeAutomaton.regularMixture_congr_startLaw`
  of `PricedGrammars.StructureChange.DrawLawReadings`.
* `Skeleton.windowedNodeCounter_isAcceptedBy_iff`,
  `Skeleton.nodeCount_eq_of_windowedNodeCounter_evalState`, `Skeleton.windowSizeFactor_spec` — below
  the cap (`b < J`), the windowed node counter accepts exactly `a ≤ |τ| ≤ b`, and a derivation
  evaluating to its accepting state `k` has the size `k + 1`.
* `Skeleton.regularMixture_windowedNodeCounter_theory` — the window law (admissible `G`, the
  pricing output equal to the size-tilt rows of `ω` at `x`, `b < J`, the window holding a
  derivation of positive `ω`-weight).
* `Skeleton.regularMixture_windowedNodeCounter_eq` — the window law is one measure at two pricings
  (two admissible charges, share vectors and size variables) of the size-tilt rows of `ω`, for
  `b < J` and a window holding a derivation of positive `ω`-weight.
* `Skeleton.regularMixture_windowedNodeCounter_eq_cond` — at `a = b < J`, with a derivation of size
  `a` of positive `ω`-weight, the conditional law of `P_x` given `|τ| = a`.
* `Skeleton.regularMixture_prod_windowedNodeCounter_theory` — for any tree automaton `𝒜` whose
  acceptance meets the window, `b < J`, in a derivation of positive weight, the regular mixture by
  `𝒜` times the windowed node counter: the labelled-copy door's entry conditions, a probability law
  of finite expected size, the masses `Π_τ ω / W` on the accepted derivations of the window, `0`
  elsewhere.

## Modeling decisions

* **The caller's table** `ω` is any real production function, read through `Π_τ ω = τ.prob ω`; no
  sign is assumed. The hypothesis is that the pricing output equals its size-tilt rows at `x`;
  since a pricing output of an admissible grammar is proper, strictly positive and subcritical
  (`ChargedChartBijection.chart_mem`), this forces `x > 0`, `ω > 0` and `Z^x` finite and nonzero
  (`pos_of_isPositiveLaw_sizeTiltRows`). A table with zero entries is read on the grammar of its
  support.
* **The window** is a set of states of the node counter (`G.nodeCounter J`, state `k` the class
  `k + 1`, the class of `τ` being `min(|τ|, J)`), cut by `TreeAutomaton.keepAccepting`. Below the
  cap (`b < J`) the class of a window derivation is its size. `a = 0` is allowed and reads as
  `a = 1`, every derivation having a node.
* **The factor** is `x^{−(k+1)}` on the window's states and `0` off them; the regular mixture reads
  a factor only on accepting states, so the value off the window is never used.
* **Masses** are in `[0, ∞]`, `Π_τ ω` carried by `ENNReal.ofReal`; `windowTableSum` is a sum in
  `[0, ∞]` (its finiteness and positivity are part of the mass identity, since the masses sum to
  one). Expected size is the lower integral of the node count, finite meaning `≠ ⊤`.
* The two proof arguments of a regular mixture (the live part formed — the root derives within the
  productions of positive weight — and a proper named law there) are existentials where a
  statement asserts the law, and hypotheses where it reads a law already given; the measure does
  not depend on them.
* The door's entry conditions are stated in the form
  `TreeAutomaton.regularMixture_theory_chart` gives them: the copies the root reaches are those
  reached through productions of positive weight of the completed table (`CountFlow.UsedReaches`
  along its support), and the size-weighted total is that of the live part, which is formed.

## Scope

* Every statement assumes a pricing output equal to the size-tilt rows of `ω` at `x`; that such a
  pricing exists for a given table and size variable is not proved here.
* The window lies below the cap (`b < J`); a window reaching the cap class `J`, which collects
  every larger size, is not covered.
* The window (or, for an automaton, its accepted part) must hold a derivation of positive
  `ω`-weight; otherwise the automaton is refused and the regular mixture is not formed.
* The equal-law statement compares two pricings of the size-tilt rows of one table on one window
  and one cap; laws on different windows are not compared.
* The door share vector of the window law is not formed here.

## Tags

regular mixture, size window, node counter, draw law, labelled-copy door
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open LabeledCopy DerivationLaw BranchingGap

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **Strictly positive size-tilt rows have a positive size variable and a finite, nonzero
transform.** On a grammar with at least one rule, if the size-tilt rows of `ω` at
`x` are strictly positive, then `x > 0`, the size transform `Z^x` of `ω` is finite and nonzero at
every rule, and `ω > 0`. -/
theorem pos_of_isPositiveLaw_sizeTiltRows [Nonempty V] {G : Skeleton V}
    {ω : G.ProdFun} {x : ℝ} (hpos : G.IsPositiveLaw (G.sizeTiltRows ω x)) :
    0 < x ∧ (∀ S, sizeTransform G ω x S ≠ ⊤) ∧ (∀ S, sizeTransform G ω x S ≠ 0) ∧
      ∀ S (p : G.Production S), 0 < ω S p := by
  have hprod : ∀ S, Nonempty (G.Production S) := fun S =>
    Fintype.card_pos_iff.1 (G.n_pos S)
  have hZ : ∀ S, (sizeTransform G ω x S).toReal ≠ 0 := by
    intro S hS
    obtain ⟨p⟩ := hprod S
    have := hpos S p
    rw [sizeTiltRows_apply, hS, div_zero] at this
    exact lt_irrefl 0 this
  have hfin : ∀ S, sizeTransform G ω x S ≠ ⊤ := fun S h => hZ S (by rw [h, ENNReal.toReal_top])
  have hne : ∀ S, sizeTransform G ω x S ≠ 0 := fun S h => hZ S (by rw [h, ENNReal.toReal_zero])
  have hx : 0 < x := by
    by_contra hx
    obtain ⟨S⟩ := (inferInstance : Nonempty V)
    refine hne S ?_
    rw [sizeTransform, ENNReal.ofReal_of_nonpos (not_lt.1 hx)]
    refine ENNReal.tsum_eq_zero.2 fun τ => ?_
    rw [zero_pow (Nat.one_le_iff_ne_zero.1 (one_le_nodeCount τ)), zero_mul]
  refine ⟨hx, hfin, hne, fun S p => ?_⟩
  have h := hpos S p
  rw [sizeTiltRows_apply] at h
  have hZpos : 0 < (sizeTransform G ω x S).toReal := ENNReal.toReal_pos (hne S) (hfin S)
  have hprodnn : 0 ≤ ∏ T, (sizeTransform G ω x T).toReal ^ G.mult S p T :=
    Finset.prod_nonneg fun T _ => pow_nonneg ENNReal.toReal_nonneg _
  by_contra hω
  have : ω S p * x * ∏ T, (sizeTransform G ω x T).toReal ^ G.mult S p T ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hω) hx.le) hprodnn
  exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg this hZpos.le))

namespace TreeAutomaton

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

open scoped Classical in
/-- **The regular mixture of size-tilt rows at the factor `x^{−n}` is the caller's table on the
accepted derivations.** Let `G` be admissible with start `s`, `P = G.chart γ m` its pricing
output at a share vector `m`, equal to the size-tilt rows of a table `ω` at `x`; let `𝒜` be not
refused at `s` and `w` a factor such that every accepting state `q` fixes the node count `n` of
the derivations evaluating to it and `w(q) = x^{−n}`. The regular mixture of `P` by `𝒜` at `w`
meets the labelled-copy door's entry conditions, is a probability law of finite expected size, and
gives every accepted derivation `τ` the mass `Π_τ ω / Σ_{σ accepted} Π_σ ω` and every rejected one
`0`. -/
theorem regularMixture_sizeTiltRows_theory (G : Skeleton V) (s : V) (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (ω : G.ProdFun) (x : ℝ) (hchart : G.chart γ m = G.sizeTiltRows ω x)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) (w : Q → ℝ)
    (hw : ∀ q ∈ 𝒜.accepting, ∃ n : ℕ, w q = (x ^ n)⁻¹ ∧
      ∀ τ : G.Derivation s, 𝒜.evalState τ = some q → nodeCount τ = n) :
    (∑ q, 𝒜.startLaw s (G.chart γ m) w q = 1 ∧
      (∀ y, CountFlow.UsedReaches (rootedCopy G (fun _ => Q) s)
          (fun T e => e ∈ (rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m))) T) none y →
        NamedLaw.treeTotal
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
            (𝒜.conditionalTable (G.chart γ m))) y ≠ 0) ∧
      ∃ hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m)))) none,
        NamedLaw.sizeTotal
          (liveTable G (fun _ => Q) s
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m))) hr)
          (liveStart G (fun _ => Q) s
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m))) hr) ≠ ⊤) ∧
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
            (𝒜.conditionalTable (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
            (𝒜.conditionalTable (G.chart γ m))) hr)),
      IsProbabilityMeasure (𝒜.regularMixture w (G.chart γ m) s hr hQ) ∧
      (∀ τ : G.Derivation s, 𝒜.regularMixture w (G.chart γ m) s hr hQ {τ} =
        if 𝒜.IsAcceptedBy τ then
          ENNReal.ofReal (τ.prob ω) /
            ∑' σ : G.Derivation s, (if 𝒜.IsAcceptedBy σ then ENNReal.ofReal (σ.prob ω) else 0)
        else 0) ∧
      ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂𝒜.regularMixture w (G.chart γ m) s hr hQ ≠ ⊤ := by
  have : Nonempty V := ⟨s⟩
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨hx, hfin, hne, -⟩ := pos_of_isPositiveLaw_sizeTiltRows (hchart ▸ hpos)
  have hwpos : ∀ q ∈ 𝒜.accepting, 0 < w q := fun q hq => by
    obtain ⟨n, hn, -⟩ := hw q hq
    rw [hn]
    exact inv_pos.2 (pow_pos hx n)
  obtain ⟨door, hr, hQ, hprob, hmass, hsize⟩ :=
    regularMixture_theory_chart G s 𝒜 γ m hadm hm hrefuse w hwpos
  refine ⟨door, hr, hQ, hprob, fun τ => ?_, hsize⟩
  set N := ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q' * w q' with hN_def
  have hN : 0 < N := 𝒜.sum_evalProb_mul_accepting_pos hP hsub hpos hrefuse hwpos
  have hZ : 0 < (sizeTransform G ω x s).toReal := ENNReal.toReal_pos (hne s) (hfin s)
  refine MeasureTheory.measure_singleton_eq_div_tsum_of_eq_ofReal_div _ (𝒜.IsAcceptedBy ·)
    (fun σ => σ.prob ω) (mul_pos hZ hN) (fun σ => ?_) τ
  rw [hmass σ]
  split_ifs with hacc
  · obtain ⟨q, hq, hev⟩ := hacc
    rw [Finset.sum_eq_single_of_mem q hq fun q' _ hne' => if_neg fun h =>
      hne' (Option.some_inj.1 (hev.symm.trans h)).symm, if_pos hev]
    obtain ⟨n, hwq, hn⟩ := hw q hq
    rw [hchart, prob_sizeTiltRows hfin hne σ, hwq, hn σ hev]
    congr 1
    have hxn : x ^ n ≠ 0 := pow_ne_zero n hx.ne'
    field_simp
  · refine Finset.sum_eq_zero fun q hq => if_neg fun hev => hacc ⟨q, hq, hev⟩

end TreeAutomaton

/-! ### The window on the node counter -/

/-- **The node counter cut to a window**: the node counter of cap `J` (state `k` the class
`k + 1`, the class of `τ` being `min(|τ|, J)`) whose accepting states are the classes in `[a, b]`.
-/
def windowedNodeCounter {V : Type} [Fintype V] (G : Skeleton V) (J : ℕ) [NeZero J]
    (a b : ℕ) : G.TreeAutomaton (Fin J) :=
  (G.nodeCounter J).keepAccepting
    (Finset.univ.filter fun k : Fin J => a ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ b)

/-- **The window factor**: on the state `k` of the node counter (the class `k + 1`), `x^{−(k+1)}`
when the class lies in `[a, b]`, and `0` otherwise. JUNK VALUE: `0` at `x = 0`. -/
noncomputable def windowSizeFactor (J a b : ℕ) (x : ℝ) (k : Fin J) : ℝ :=
  if a ≤ (k : ℕ) + 1 ∧ (k : ℕ) + 1 ≤ b then (x ^ ((k : ℕ) + 1))⁻¹ else 0

open scoped Classical in
/-- **The caller's table summed over an event in a size window**: `Σ Π_τ ω` over the derivations `τ`
from `s` in `A` with `a ≤ |τ| ≤ b`, in `[0, ∞]`; a negative product `Π_τ ω` counts as `0`. -/
noncomputable def windowTableSum {V : Type} [Fintype V] (G : Skeleton V) (s : V)
    (ω : G.ProdFun) (A : Set (G.Derivation s)) (a b : ℕ) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s,
    if τ ∈ A ∧ a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b then
      ENNReal.ofReal (τ.prob ω)
    else 0

omit [DecidableEq V] in
/-- **A derivation evaluating to a window state has the size of that state**: for a window `[a, b]`
below the cap `J` (`b < J`), on a grammar, a derivation evaluating to an accepting state `k` of the
windowed node counter has `k + 1` nodes. -/
theorem nodeCount_eq_of_windowedNodeCounter_evalState {G : Skeleton V}
    (J : ℕ) [NeZero J] {a b : ℕ} (hbJ : b < J) {R : V} (τ : G.Derivation R) {k : Fin J}
    (hk : k ∈ (G.windowedNodeCounter J a b).accepting)
    (hev : (G.windowedNodeCounter J a b).evalState τ = some k) :
    nodeCount τ = (k : ℕ) + 1 := by
  rw [windowedNodeCounter, TreeAutomaton.keepAccepting_accepting, Finset.mem_inter,
    Finset.mem_filter] at hk
  rw [windowedNodeCounter, TreeAutomaton.evalState_keepAccepting,
    nodeCounter_evalState_eq_some_iff J] at hev
  rcases le_total (nodeCount τ) J with h | h
  · rwa [min_eq_left h] at hev
  · rw [min_eq_right h] at hev
    omega

omit [DecidableEq V] in
/-- **The windowed node counter accepts exactly the window**: for a window `[a, b]` below the cap
`J` (`b < J`), on a grammar, a derivation is accepted iff `a ≤ |τ| ≤ b`. -/
theorem windowedNodeCounter_isAcceptedBy_iff {G : Skeleton V}
    (J : ℕ) [NeZero J] {a b : ℕ} (hbJ : b < J) {R : V} (τ : G.Derivation R) :
    (G.windowedNodeCounter J a b).IsAcceptedBy τ ↔ a ≤ nodeCount τ ∧ nodeCount τ ≤ b := by
  constructor
  · rintro ⟨k, hk, hev⟩
    have hn := nodeCount_eq_of_windowedNodeCounter_evalState J hbJ τ hk hev
    rw [windowedNodeCounter, TreeAutomaton.keepAccepting_accepting, Finset.mem_inter,
      Finset.mem_filter] at hk
    rw [hn]
    exact hk.2.2
  · rintro ⟨ha, hb⟩
    have h1 := one_le_nodeCount τ
    refine ⟨⟨nodeCount τ - 1, by omega⟩, ?_, ?_⟩
    · rw [windowedNodeCounter, TreeAutomaton.keepAccepting_accepting, nodeCounter_accepting]
      simp only [Finset.mem_inter, Finset.mem_univ, Finset.mem_filter, true_and]
      omega
    · rw [windowedNodeCounter, TreeAutomaton.evalState_keepAccepting,
        nodeCounter_evalState_eq_some_iff J]
      simp only
      omega


omit [DecidableEq V] in
/-- **The window factor is `x^{−|τ|}` on the window**: every accepting state `k` of the windowed
node counter fixes the size `k + 1` of the derivations evaluating to it (for a window `[a, b]` below
the cap `J`, on a grammar), and the window factor there is `x^{−(k+1)}`. -/
theorem windowSizeFactor_spec {G : Skeleton V} (J : ℕ) [NeZero J]
    {a b : ℕ} (hbJ : b < J) (x : ℝ) {R : V} :
    ∀ k ∈ (G.windowedNodeCounter J a b).accepting, ∃ n : ℕ,
      windowSizeFactor J a b x k = (x ^ n)⁻¹ ∧
        ∀ τ : G.Derivation R, (G.windowedNodeCounter J a b).evalState τ = some k →
          nodeCount τ = n := by
  intro k hk
  refine ⟨(k : ℕ) + 1, ?_, fun τ hev =>
    nodeCount_eq_of_windowedNodeCounter_evalState J hbJ τ hk hev⟩
  rw [windowedNodeCounter, TreeAutomaton.keepAccepting_accepting, Finset.mem_inter,
    Finset.mem_filter] at hk
  rw [windowSizeFactor, if_pos hk.2.2]

open scoped Classical in
omit [DecidableEq V] in
/-- **The caller's table summed over the window's accepted derivations** is the window sum
`W_[a,b]`: for a window `[a, b]` below the cap `J` (`b < J`), the sum of `Π_τ ω` over the
derivations from `s` that the windowed node counter accepts is the sum over those with
`a ≤ |τ| ≤ b`. -/
theorem tsum_isAcceptedBy_windowedNodeCounter {G : Skeleton V} (J : ℕ)
    [NeZero J] {a b : ℕ} (hbJ : b < J) {s : V} (ω : G.ProdFun) :
    (∑' σ : G.Derivation s,
      if (G.windowedNodeCounter J a b).IsAcceptedBy σ then ENNReal.ofReal (σ.prob ω) else 0) =
      G.windowTableSum s ω Set.univ a b := by
  rw [windowTableSum]
  refine tsum_congr fun σ => ?_
  by_cases h : a ≤ DerivationLaw.nodeCount σ ∧ DerivationLaw.nodeCount σ ≤ b
  · rw [if_pos ((windowedNodeCounter_isAcceptedBy_iff J hbJ σ).2 h),
      if_pos ⟨Set.mem_univ σ, h⟩]
  · rw [if_neg (mt (windowedNodeCounter_isAcceptedBy_iff J hbJ σ).1 h),
      if_neg fun h' => h h'.2]

/-- **The window's regular mixture is the caller's table on the window.** Let `G` be admissible
with start `s`, `P = G.chart γ m` its pricing output at a share vector `m`, equal to the size-tilt
rows of a table `ω` at `x`, and `[a, b]` a window below the cap `J` holding a derivation of positive
`ω`-weight. The regular mixture of `P` by the windowed node counter at the factor `x^{−(k+1)}` on
the window's states meets the entry conditions of the labelled-copy door, is a probability law of
finite expected size, and gives every derivation `τ` with `a ≤ |τ| ≤ b` the mass
`Π_τ ω / W_[a,b]` (`W_[a,b] = windowTableSum G s ω Set.univ a b`) and every other one `0`.

Kept, though the proof does not read it: that the derivation in the window has positive `ω`-weight.
The law on the window is normalised by the weight of the window. That weight is positive here by the
other hypotheses: the output of the pricing is a size tilt of `ω`, so every entry of `ω` is
positive, and with it the weight of every derivation. -/
theorem regularMixture_windowedNodeCounter_theory (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (ω : G.ProdFun) (x : ℝ) (hchart : G.chart γ m = G.sizeTiltRows ω x)
    (J : ℕ) [NeZero J] (a b : ℕ) (hbJ : b < J)
    (hW : ∃ τ : G.Derivation s, a ≤ DerivationLaw.nodeCount τ ∧
      DerivationLaw.nodeCount τ ≤ b ∧ 0 < τ.prob ω) :
      (∑ k, (G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x) k =
        1 ∧
      (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Fin J) s)
          (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
              ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m))) T) none y →
        NamedLaw.treeTotal
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
            ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m))) y ≠ 0) ∧
      ∃ hr : (LabeledCopy.rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
              ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m)))) none,
        NamedLaw.sizeTotal
          (LabeledCopy.liveTable G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
              ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m))) hr)
          (LabeledCopy.liveStart G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
              ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m))) hr) ≠ ⊤) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
              ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
            ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
            ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m))) hr)),
      IsProbabilityMeasure
          ((G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m) s
            hr hQ) ∧
      (∀ τ : G.Derivation s,
        (G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m) s hr
            hQ {τ} =
          if a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b then
            ENNReal.ofReal (τ.prob ω) / G.windowTableSum s ω Set.univ a b
          else 0) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂(G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m) s
            hr hQ ≠ ⊤ := by
  have hacc := fun τ : G.Derivation s =>
    windowedNodeCounter_isAcceptedBy_iff (a := a) J hbJ τ
  have hrefuse : ¬ (G.windowedNodeCounter J a b).IsConstrainRefused s := by
    rw [TreeAutomaton.isConstrainRefused_iff, not_not]
    obtain ⟨τ, ha, hb, -⟩ := hW
    exact ⟨τ, (hacc τ).2 ⟨ha, hb⟩⟩
  obtain ⟨door, hr, hQ, hprob, hmass, hfin⟩ :=
    TreeAutomaton.regularMixture_sizeTiltRows_theory G s _ γ m hadm hm ω x hchart hrefuse _
      (windowSizeFactor_spec J hbJ x)
  refine ⟨door, hr, hQ, hprob, fun τ => ?_, hfin⟩
  rw [hmass τ, tsum_isAcceptedBy_windowedNodeCounter J hbJ]
  by_cases h : a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b
  · rw [if_pos ((hacc τ).2 h), if_pos h]
  · rw [if_neg (mt (hacc τ).1 h), if_neg h]

/-- **The window law is one law at every pricing of the size-tilt rows of one table.** At two
pricing outputs `P_x` and `P_{x′}` of admissible charges and share vectors, equal to the size-tilt
rows of one table `ω` at `x` and at `x′`, the regular mixtures of `P_x` at the window factor of
`x` and of `P_{x′}` at the window factor of `x′`, on a window below the cap holding a derivation of
positive `ω`-weight, are the same measure.

Kept, though the proof does not read it: that the derivation in the window has positive `ω`-weight.
The law on the window is normalised by the weight of the window. That weight is positive here by the
other hypotheses: the output of the pricing is a size tilt of `ω`, so every entry of `ω` is
positive, and with it the weight of every derivation. -/
theorem regularMixture_windowedNodeCounter_eq (G : Skeleton V) (s : V)
    (γ m γ' m' : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hadm' : G.IsAdmissibleGrammar s γ') (hm' : G.IsShareVector m')
    (ω : G.ProdFun) (x x' : ℝ) (hchart : G.chart γ m = G.sizeTiltRows ω x)
    (hchart' : G.chart γ' m' = G.sizeTiltRows ω x')
    (J : ℕ) [NeZero J] (a b : ℕ) (hbJ : b < J)
    (hW : ∃ τ : G.Derivation s, a ≤ DerivationLaw.nodeCount τ ∧
      DerivationLaw.nodeCount τ ≤ b ∧ 0 < τ.prob ω)
    (hr : (LabeledCopy.rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
              ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m)))) none)
    (hQ : (LabeledCopy.livePart G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
            ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x))
            ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ m))) hr))
    (hr' : (LabeledCopy.rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((G.windowedNodeCounter J a b).startLaw s (G.chart γ' m')
                (windowSizeFactor J a b x'))
              ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ' m')))) none)
    (hQ' : (LabeledCopy.livePart G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a b).startLaw s (G.chart γ' m') (windowSizeFactor J a b x'))
            ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ' m'))) hr').IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a b).startLaw s (G.chart γ' m') (windowSizeFactor J a b x'))
            ((G.windowedNodeCounter J a b).conditionalTable (G.chart γ' m'))) hr')) :
    (G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x) (G.chart γ m) s hr
        hQ =
      (G.windowedNodeCounter J a b).regularMixture (windowSizeFactor J a b x') (G.chart γ' m') s
        hr' hQ' := by
  obtain ⟨-, hr₁, hQ₁, -, hmass₁, -⟩ :=
    regularMixture_windowedNodeCounter_theory G s γ m hadm hm ω x hchart J a b hbJ hW
  obtain ⟨-, hr₂, hQ₂, -, hmass₂, -⟩ :=
    regularMixture_windowedNodeCounter_theory G s γ' m' hadm' hm' ω x' hchart' J a b hbJ hW
  exact Measure.ext_iff_singleton.2 fun τ => (hmass₁ τ).trans (hmass₂ τ).symm

/-- **A window of one size is the conditional law given that size.** Let `G` be admissible with
start `s` and `P_x = G.chart γ m` its pricing output at a share vector `m`, equal to the size-tilt
rows of a table `ω` at `x`. For a size `a` below the cap `J` and a derivation of size `a` of
positive `ω`-weight, the regular mixture of `P_x` by the node counter cut to the window `[a, a]`, at
the factor `x^{−a}` on the one window state, is the conditional law of `P_x` given `|τ| = a`.

Kept, though the proof does not read it: that the derivation in the window has positive `ω`-weight.
The law on the window is normalised by the weight of the window. That weight is positive here by the
other hypotheses: the output of the pricing is a size tilt of `ω`, so every entry of `ω` is
positive, and with it the weight of every derivation. -/
theorem regularMixture_windowedNodeCounter_eq_cond (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (ω : G.ProdFun) (x : ℝ) (hchart : G.chart γ m = G.sizeTiltRows ω x)
    (J : ℕ) [NeZero J] (a : ℕ) (haJ : a < J)
    (hW : ∃ τ : G.Derivation s, DerivationLaw.nodeCount τ = a ∧ 0 < τ.prob ω) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((G.windowedNodeCounter J a a).startLaw s (G.chart γ m) (windowSizeFactor J a a x))
              ((G.windowedNodeCounter J a a).conditionalTable (G.chart γ m)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a a).startLaw s (G.chart γ m) (windowSizeFactor J a a x))
            ((G.windowedNodeCounter J a a).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((G.windowedNodeCounter J a a).startLaw s (G.chart γ m) (windowSizeFactor J a a x))
            ((G.windowedNodeCounter J a a).conditionalTable (G.chart γ m))) hr)),
      (G.windowedNodeCounter J a a).regularMixture (windowSizeFactor J a a x) (G.chart γ m) s hr
          hQ =
        ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
          {τ | DerivationLaw.nodeCount τ = a} := by
  have hacc := fun τ : G.Derivation s =>
    windowedNodeCounter_isAcceptedBy_iff (a := a) (b := a) J haJ τ
  obtain ⟨τ₀, hτ₀, hpos₀⟩ := hW
  have hrefuse : ¬ (G.windowedNodeCounter J a a).IsConstrainRefused s := by
    rw [TreeAutomaton.isConstrainRefused_iff, not_not]
    exact ⟨τ₀, (hacc τ₀).2 ⟨hτ₀.ge, hτ₀.le⟩⟩
  obtain ⟨hP, hr₁, hQ₁, hcond⟩ :=
    TreeAutomaton.cond_regularMixture G s (G.windowedNodeCounter J a a) γ m hadm hm hrefuse
  obtain ⟨-, hr, hQ, -⟩ := regularMixture_windowedNodeCounter_theory G s γ m hadm hm ω x hchart
    J a a haJ ⟨τ₀, hτ₀.ge, hτ₀.le, hpos₀⟩
  refine ⟨hP, hr, hQ, ?_⟩
  have hset : {τ : G.Derivation s | DerivationLaw.nodeCount τ = a} =
      {τ | (G.windowedNodeCounter J a a).IsAcceptedBy τ} :=
    Set.ext fun τ => ⟨fun h => (hacc τ).2 ⟨h.ge, h.le⟩,
      fun h => le_antisymm ((hacc τ).1 h).2 ((hacc τ).1 h).1⟩
  rw [hset, ← hcond]
  refine TreeAutomaton.regularMixture_congr_startLaw _ ?_ _ _ _ _
  have : Nonempty V := ⟨s⟩
  obtain ⟨hP', hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨hx, -⟩ := pos_of_isPositiveLaw_sizeTiltRows (hchart ▸ hpos)
  have hone : ∀ q ∈ (G.windowedNodeCounter J a a).accepting, ∀ q' ∈
      (G.windowedNodeCounter J a a).accepting, q' = q := by
    intro q hq q' hq'
    rw [windowedNodeCounter, TreeAutomaton.keepAccepting_accepting, Finset.mem_inter,
      Finset.mem_filter] at hq hq'
    exact Fin.ext (by omega)
  have hN := (G.windowedNodeCounter J a a).sum_evalProb_mul_accepting_pos hP' hsub
    hpos hrefuse (f := fun _ => 1) fun _ _ => one_pos
  funext q
  rw [TreeAutomaton.startLaw_apply, TreeAutomaton.startLaw_apply]
  split_ifs with hq
  · rw [Finset.sum_eq_single_of_mem q hq fun q' hq' hne => absurd (hone q hq q' hq') hne,
      Finset.sum_eq_single_of_mem q hq fun q' hq' hne => absurd (hone q hq q' hq') hne] at *
    have hw : windowSizeFactor J a a x q ≠ 0 := by
      have hq' := hq
      rw [windowedNodeCounter, TreeAutomaton.keepAccepting_accepting, Finset.mem_inter,
        Finset.mem_filter] at hq'
      rw [windowSizeFactor, if_pos hq'.2.2]
      exact inv_ne_zero (pow_ne_zero _ hx.ne')
    rw [div_self (mul_ne_zero (by simpa using hN.ne') hw), div_self hN.ne']
  · rfl

open scoped Classical in
/-- **An automaton event on a window at the caller's own odds.** Let `G` be admissible with start
`s` and `P_x = G.chart γ m` its pricing output at a share vector `m`, equal to the size-tilt rows of
a table `ω` at `x`, let `𝒜` be any tree automaton, and `[a, b]` a window below the cap `J` holding
an `𝒜`-accepted derivation of positive `ω`-weight. The regular mixture of `P_x` by the product of
`𝒜` with the windowed node counter, at the factor `x^{−(k+1)}` on the pairs `(q, k)`, meets the
entry conditions of the labelled-copy door, is a probability law of finite expected size, and gives
every accepted `τ` with `a ≤ |τ| ≤ b` the mass `Π_τ ω / W` (`W = windowTableSum G s ω A a b`, `A`
the accepted derivations) and every other derivation `0`.

Kept, though the proof does not read it: that the derivation in the window has positive `ω`-weight.
The law is normalised by the weight of the accepted derivations in the window. That weight is
positive here by the other hypotheses: the output of the pricing is a size tilt of `ω`, so every
entry of `ω` is positive, and with it the weight of every derivation. -/
theorem regularMixture_prod_windowedNodeCounter_theory (G : Skeleton V) (s : V)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (ω : G.ProdFun) (x : ℝ) (hchart : G.chart γ m = G.sizeTiltRows ω x)
    (J : ℕ) [NeZero J] (a b : ℕ) (hbJ : b < J)
    (hW : ∃ τ : G.Derivation s, 𝒜.IsAcceptedBy τ ∧ a ≤ DerivationLaw.nodeCount τ ∧
      DerivationLaw.nodeCount τ ≤ b ∧ 0 < τ.prob ω) :
    (∑ qk, (𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
        (fun qk => windowSizeFactor J a b x qk.2) qk = 1 ∧
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q × Fin J) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Q × Fin J) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
            ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m))) T) none y →
      NamedLaw.treeTotal
        (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
          ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
            (fun qk => windowSizeFactor J a b x qk.2))
          ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m))) y ≠ 0) ∧
    ∃ hr : (LabeledCopy.rootedCopy G (fun _ => Q × Fin J) s).IsMaskProductive
        ((LabeledCopy.rootedCopy G (fun _ => Q × Fin J) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
            ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m)))) none,
      NamedLaw.sizeTotal
        (LabeledCopy.liveTable G (fun _ => Q × Fin J) s
          (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
            ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m))) hr)
        (LabeledCopy.liveStart G (fun _ => Q × Fin J) s
          (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
            ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m))) hr) ≠ ⊤) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Q × Fin J) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Q × Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
              ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
                (fun qk => windowSizeFactor J a b x qk.2))
              ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Q × Fin J) s
          (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
            ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Q × Fin J) s
          (LabeledCopy.rootTable G (fun _ => Q × Fin J) s
            ((𝒜.prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            ((𝒜.prod (G.windowedNodeCounter J a b)).conditionalTable (G.chart γ m))) hr)),
      IsProbabilityMeasure
          ((𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
              (fun qk => windowSizeFactor J a b x qk.2)
            (G.chart γ m) s hr hQ) ∧
      (∀ τ : G.Derivation s,
        (𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
              (fun qk => windowSizeFactor J a b x qk.2)
            (G.chart γ m) s hr hQ {τ} =
          if 𝒜.IsAcceptedBy τ ∧ a ≤ DerivationLaw.nodeCount τ ∧
              DerivationLaw.nodeCount τ ≤ b then
            ENNReal.ofReal (τ.prob ω) / G.windowTableSum s ω {τ | 𝒜.IsAcceptedBy τ} a b
          else 0) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂(𝒜.prod (G.windowedNodeCounter J a b)).regularMixture
              (fun qk => windowSizeFactor J a b x qk.2)
            (G.chart γ m) s hr hQ ≠ ⊤ := by
  have hacc : ∀ τ : G.Derivation s, (𝒜.prod (G.windowedNodeCounter J a b)).IsAcceptedBy τ ↔
      𝒜.IsAcceptedBy τ ∧ a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b :=
    fun τ => by
      rw [TreeAutomaton.isAcceptedBy_prod_iff,
        windowedNodeCounter_isAcceptedBy_iff J hbJ τ]
  have hrefuse : ¬ (𝒜.prod (G.windowedNodeCounter J a b)).IsConstrainRefused s := by
    rw [TreeAutomaton.isConstrainRefused_iff, not_not]
    obtain ⟨τ, hτ, ha, hb, -⟩ := hW
    exact ⟨τ, (hacc τ).2 ⟨hτ, ha, hb⟩⟩
  have hw : ∀ qk ∈ (𝒜.prod (G.windowedNodeCounter J a b)).accepting, ∃ n : ℕ,
      windowSizeFactor J a b x qk.2 = (x ^ n)⁻¹ ∧ ∀ τ : G.Derivation s,
        (𝒜.prod (G.windowedNodeCounter J a b)).evalState τ = some qk → nodeCount τ = n := by
    rintro ⟨q, k⟩ hqk
    obtain ⟨n, hn, hcount⟩ := windowSizeFactor_spec J hbJ x (R := s) k
      (Finset.mem_product.1 hqk).2
    exact ⟨n, hn, fun τ hev =>
      hcount τ ((TreeAutomaton.evalState_prod_eq_some_iff _ _ τ q k).1 hev).2⟩
  obtain ⟨door, hr, hQ, hprob, hmass, hfin⟩ :=
    TreeAutomaton.regularMixture_sizeTiltRows_theory G s _ γ m hadm hm ω x hchart hrefuse _ hw
  refine ⟨door, hr, hQ, hprob, fun τ => ?_, hfin⟩
  have hsum : (∑' σ : G.Derivation s, if (𝒜.prod (G.windowedNodeCounter J a b)).IsAcceptedBy σ
      then ENNReal.ofReal (σ.prob ω) else 0) =
      G.windowTableSum s ω {τ | 𝒜.IsAcceptedBy τ} a b := by
    rw [windowTableSum]
    refine tsum_congr fun σ => ?_
    simp only [Set.mem_ofPred_eq]
    by_cases h : 𝒜.IsAcceptedBy σ ∧ a ≤ DerivationLaw.nodeCount σ ∧
      DerivationLaw.nodeCount σ ≤ b
    · rw [if_pos ((hacc σ).2 h), if_pos h]
    · rw [if_neg (mt (hacc σ).1 h), if_neg h]
  rw [hmass τ, hsum]
  by_cases h : 𝒜.IsAcceptedBy τ ∧ a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b
  · rw [if_pos ((hacc τ).2 h), if_pos h]
  · rw [if_neg (mt (hacc τ).1 h), if_neg h]

end Skeleton

end PricedGrammars
