/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.ComponentExitDecomposition
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Census.GradedMass

/-!
# The graded sums at a rule of a set, against the runs inside it and the derivations leaving it

Cutting every complete derivation from a rule of a set of rules at the point where it leaves the set
turns a graded sum into a double sum: over the rule the cut sits at and over the size the run inside
the set takes, of the weighted sum of the runs of that size times the weighted sum of the
derivations of the remaining size whose root production leaves the set. Splicing recovers the
derivation, so the double sum dominates the graded sum.

Both factors are then bounded. The run sums are bounded by the weighted return sums, by composing a
run with a fixed run back to the rule — injectively, where no production of a rule of the set
carries two distinct child occurrences inside the set. The leaving part is bounded by the rates of
the rules the set references from outside it: one production is applied and the rest of the
derivation is an offspring tuple of derivations of rules outside the set, so a constant, a
polynomial in the size and the exponential of that rate suffice.

Hence one rate above both the run sums' growth and the rates outside the set is at least the growth
rate at the rule itself.

## Main definitions

* `Skeleton.runSum` — the weighted sum of the completed runs of one size from one rule to
  another inside a set of rules, read at an order.
* `Skeleton.exitSum` — the weighted sum of the complete derivations of one size whose root
  production references no rule of the set, read at an order.
* `Skeleton.offspringCap` — the greatest number of child occurrences a production of the skeleton
  carries.

## Main results

* `Skeleton.runSum_eq_zero_of_not_mem`, `Skeleton.exitSum_zero` — the run sums vanish at a target
  outside the set and the exit sums vanish at size zero.
* `Skeleton.runSum_mul_le_returnSum` — **the run sums are under the return sums**: where no
  production of the set re-enters it twice, composing with a fixed run back multiplies the own
  factors and adds the sizes.
* `Skeleton.card_le_offspringCap` — every production has at most the largest number of references.
* `Skeleton.exitSum_root_split` — the root split of an exit sum over the productions that
  leave the set.
* `Skeleton.strataSum_le_sum_runSum_mul_exitSum` — **the split at the exit**: the graded sum
  at a size is at most the double sum of run sums times exit sums.
* `Skeleton.exitSum_le_of_strataSum_le` — the exit sums are under a constant times a polynomial
  times the exponential of a rate at which the graded sums of the rules referenced from outside the
  set are bounded.
* `Skeleton.pressure_le_of_runSum_le` — **the conclusion**: the growth rate at a rule of the
  set is at most any rate that bounds the run sums exponentially and strictly exceeds the growth
  rate of every rule the set references from outside it.

## Modeling decisions

* **Pricing coordinates.** Every quantity is a graded sum of derivation likelihoods at an order, or
  a sum of fragment own factors at an order; the rows are the caller's and the only hypotheses on
  them are nonnegativity and, where a growth rate is read, strict positivity. No row is edited, no
  row is mixed or floored, and no family of laws is indexed by the order.
* **Branching inside the set is not restricted by the split.** The decomposition at the exit holds
  at every set of rules; the hypothesis that no production of the set carries two distinct child
  occurrences inside it is used only where the run sums are compared with the return sums, because
  that comparison needs the cut of a given depth to be unique.
* **Only the rules the set actually references from outside it are bounded.** A rule outside the set
  that the set never references contributes nothing to a derivation from a rule of the set, and no
  hypothesis is placed on it; the hypothesis is stated for the rules named by a production of a rule
  of the set.
* **The count of the split and the offspring profiles are a polynomial, absorbed into the rate.**
  The split is over at most one plus the size many run sizes and the offspring profiles totalling a
  size are polynomially many, so the two together contribute a polynomial factor, whose exponential
  growth rate is zero.
* **The order is nonnegative where a power of a product is split**, which is the nonnegative-order
  rule in the extended nonnegative reals.

## Scope

Not proved here: any lower bound on a graded sum, on a run sum or on an exit sum; that the run sums
or the return sums have a Fekete limit, and no growth rate is attributed to them; that the cut at
the exit is unique; that a rate above the run sums' growth exists — the caller supplies it. Nothing
here reads the period of a dependency graph, which ignores the finished branches a size counts, and
nothing here assumes the set is irreducible or aperiodic; that no production of the set re-enters it
twice is asked only by the comparison with the return sums. No witness grammar is built.

## Tags

graded sums, completed run, exit, offspring, growth rate, polynomial factor
-/
@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open BlockLift

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The weighted sum of the completed runs of one size** from one rule to another inside a set of
rules, read at an order: the sum, over the completed runs of that size, of the fragment's own factor
raised to the order. -/
noncomputable def runSum (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) (R T : V) (a : ℕ)
    (β : ℝ) : ℝ≥0∞ :=
  ∑' l : {l : G.CompletedRun C R T // l.size = a},
    ENNReal.ofReal (l.1.toFragment.nodeProd Q) ^ β

open Classical in
/-- **The weighted sum of the complete derivations of one size that leave a set of rules at their
root**, read at an order. -/
noncomputable def exitSum (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) (T : V) (m : ℕ)
    (β : ℝ) : ℝ≥0∞ :=
  ∑' d : G.Derivation T,
    if G.LeavesAtRoot C d ∧ DerivationLaw.nodeCount d = m then
      ENNReal.ofReal (d.prob Q) ^ β else 0

/-- **No run reaches a rule outside the set**, so the weighted run sum there vanishes. -/
theorem runSum_eq_zero_of_not_mem {C : Finset V} {R T : V} (hT : T ∉ C) (Q : G.ProdFun) (a : ℕ)
    (β : ℝ) : G.runSum Q C R T a β = 0 := by
  have : IsEmpty {l : G.CompletedRun C R T // l.size = a} := ⟨fun l => hT l.1.target_mem⟩
  exact tsum_empty

/-- **The weighted run sums are under the weighted return sums.** Composing a run from the rule with
a fixed run back adds the sizes, multiplies the own factors, and — no production of the set
re-entering it twice — determines the run, so the return sum at the total size dominates the run sum
times the fixed run's own factor. Here `Q` and the order `β` are nonnegative. -/
theorem runSum_mul_le_returnSum {C : Finset V} (hE : ¬ G.EntersTwice C)
    {Q : G.ProdFun} (hQ0 : ∀ (S : V) (q : G.Production S), 0 ≤ Q S q) {R T : V} {β : ℝ} (hβ : 0 ≤ β)
    (τ : G.Derivation R) (m : G.CompletedRun C T R) (a : ℕ) :
    ENNReal.ofReal (m.toFragment.nodeProd Q) ^ β * G.runSum Q C R T a β
      ≤ G.returnSum Q C R (a + m.size) β := by
  classical
  have hinj : Function.Injective
      (fun l : {l : G.CompletedRun C R T // l.size = a} =>
        (⟨(l.1.comp m).toCompletedReturn, by
          rw [CompletedRun.size_toCompletedReturn, CompletedRun.size_comp, l.2]⟩ :
            {ρ : G.CompletedReturn C R // ρ.size = a + m.size})) := by
    rintro ⟨l, hl⟩ ⟨l', hl'⟩ hEq
    have hsp : l.splice (m.splice τ) = l'.splice (m.splice τ) := by
      rw [← CompletedRun.splice_comp, ← CompletedRun.splice_comp]
      exact congrArg (fun ρ : G.CompletedReturn C R => ρ.splice τ) (Subtype.ext_iff.mp hEq)
    exact Subtype.ext (CompletedRun.eq_of_splice_eq hE (by rw [hl, hl']) hsp).1
  calc ENNReal.ofReal (m.toFragment.nodeProd Q) ^ β * G.runSum Q C R T a β
      = ∑' l : {l : G.CompletedRun C R T // l.size = a},
          ENNReal.ofReal ((l.1.comp m).toFragment.nodeProd Q) ^ β := by
        rw [runSum, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun l => ?_
        rw [CompletedRun.nodeProd_comp,
          ENNReal.ofReal_mul (Fragment.nodeProd_nonneg hQ0 l.1.toFragment),
          ENNReal.mul_rpow_of_nonneg _ _ hβ, mul_comm]
    _ ≤ ∑' ρ : {ρ : G.CompletedReturn C R // ρ.size = a + m.size},
          ENNReal.ofReal (ρ.1.toFragment.nodeProd Q) ^ β :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj _
    _ = G.returnSum Q C R (a + m.size) β := rfl

/-- **The largest number of references a production of the skeleton carries**: the greatest
number of child occurrences over the productions of all its rules. -/
def offspringCap (G : Skeleton V) : ℕ :=
  Finset.univ.sup fun T : V =>
    Finset.univ.sup fun p : G.Production T => Fintype.card ((U : V) × Fin (G.mult T p U))

/-- Every production has at most that largest number of references. -/
theorem card_le_offspringCap {T : V} (p : G.Production T) :
    Fintype.card ((U : V) × Fin (G.mult T p U)) ≤ G.offspringCap :=
  le_trans (Finset.le_sup (f := fun q : G.Production T =>
      Fintype.card ((U : V) × Fin (G.mult T q U))) (Finset.mem_univ p))
    (Finset.le_sup (f := fun S : V => Finset.univ.sup fun q : G.Production S =>
      Fintype.card ((U : V) × Fin (G.mult S q U))) (Finset.mem_univ T))

/-- **At a rule no derivation has size zero**, so the exit sum at size zero vanishes. -/
theorem exitSum_zero {C : Finset V} {T : V} (Q : G.ProdFun)
    (β : ℝ) : G.exitSum Q C T 0 β = 0 := by
  classical
  rw [exitSum]
  refine (tsum_congr fun d => ?_).trans tsum_zero
  refine if_neg fun hc => ?_
  cases d with
  | node p ch =>
      rw [DerivationLaw.nodeCount_node] at hc
      omega

open Classical in
/-- **The root split of an exit sum.** At a rule, the weighted sum of the derivations of a size at
least one that leave the set of rules at their root splits over the productions that reference no
rule of the set, each contributing its own row factor times the sum over the size profiles of its
offspring of the products of the graded sums of the referenced rules. Here `Q` is nonnegative. -/
theorem exitSum_root_split (Q : G.ProdFun) (hQ0 : ∀ (S : V) (q : G.Production S), 0 ≤ Q S q) (β : ℝ)
    {C : Finset V} {T : V} {m : ℕ} (hm : 1 ≤ m) :
    G.exitSum Q C T m β
      = ∑ p : G.Production T, if ∀ U ∈ C, G.mult T p U = 0 then
          ENNReal.ofReal (Q T p) ^ β *
            ∑' f : {f : (Σ U : V, Fin (G.mult T p U)) → ℕ // ∑ i, f i = m - 1},
              ∏ i, G.strataSum Q i.1 (f.val i) β
          else 0 := by
  classical
  rw [exitSum, DerivationLaw.tsum_derivation_offspring
      (fun d => if G.LeavesAtRoot C d ∧ DerivationLaw.nodeCount d = m then
        ENNReal.ofReal (Derivation.prob Q d) ^ β else 0)
      (fun p c => if ∀ U ∈ C, G.mult T p U = 0 then
        ENNReal.ofReal (Q T p) ^ β *
          (if ∑ z, DerivationLaw.nodeCount (c z) = m - 1 then
            ∏ z, ENNReal.ofReal (Derivation.prob Q (c z)) ^ β else 0) else 0) ?_]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hav : ∀ U ∈ C, G.mult T p U = 0
    · simp only [if_pos hav]
      rw [ENNReal.tsum_mul_left]
      refine congrArg (fun y : ℝ≥0∞ => ENNReal.ofReal (Q T p) ^ β * y) ?_
      rw [ENNReal.tsum_pi_prod_graded
        (fun (z : Σ U : V, Fin (G.mult T p U)) (w : G.Derivation z.1) =>
          DerivationLaw.nodeCount w)
        (fun (z : Σ U : V, Fin (G.mult T p U)) (w : G.Derivation z.1) =>
          ENNReal.ofReal (Derivation.prob Q w) ^ β) (m - 1)]
      exact tsum_congr fun f =>
        Finset.prod_congr rfl fun i _ => (G.strataSum_eq Q i.1 (f.val i) β).symm
    · simp only [if_neg hav]
      exact tsum_zero
  · intro p ch
    by_cases hav : ∀ U ∈ C, G.mult T p U = 0
    · rw [if_pos hav]
      have hsplit : ENNReal.ofReal (Derivation.prob Q (Derivation.node p ch)) ^ β
          = ENNReal.ofReal (Q T p) ^ β *
              ∏ z : Σ U : V, Fin (G.mult T p U),
                ENNReal.ofReal (Derivation.prob Q (ch z.1 z.2)) ^ β := by
        rw [Derivation.prob_node, ENNReal.ofReal_mul (hQ0 T p),
          ENNReal.ofReal_prod_of_nonneg fun z _ =>
            Derivation.prob_nonneg hQ0 (ch z.1 z.2),
          ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
            (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top),
          ← ENNReal.prod_rpow_of_ne_top fun _ _ => ENNReal.ofReal_ne_top]
      by_cases hc : ∑ z : Σ U : V, Fin (G.mult T p U),
          DerivationLaw.nodeCount (ch z.1 z.2) = m - 1
      · have hsize : DerivationLaw.nodeCount (Derivation.node p ch) = m := by
          rw [DerivationLaw.nodeCount_node]
          omega
        rw [if_pos (⟨hav, hsize⟩ :
          G.LeavesAtRoot C (Derivation.node p ch) ∧
            DerivationLaw.nodeCount (Derivation.node p ch) = m), if_pos hc, hsplit]
      · have hsize : ¬ DerivationLaw.nodeCount (Derivation.node p ch) = m := by
          rw [DerivationLaw.nodeCount_node]
          omega
        rw [if_neg fun h => hsize h.2, if_neg hc, mul_zero]
    · rw [if_neg hav, if_neg fun h => hav h.1]

/-- **The graded sums split at the exit.** At a rule of a set of rules, the graded sum at a size is
at most the sum, over the target rules and over the sizes the run inside the set may take, of the
weighted run sum times the weighted sum of the derivations of the remaining size that leave the set
at their root. Here `Q` and the order `β` are nonnegative. -/
theorem strataSum_le_sum_runSum_mul_exitSum {C : Finset V} {R : V} (hR : R ∈ C)
    {Q : G.ProdFun} (hQ0 : ∀ (S : V) (q : G.Production S), 0 ≤ Q S q) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    G.strataSum Q R n β
      ≤ ∑ T : V, ∑ a ∈ Finset.range (n + 1),
          G.runSum Q C R T a β * G.exitSum Q C T (n - a) β := by
  classical
  set g : (Σ T : V, Σ a : ℕ, ({l : G.CompletedRun C R T // l.size = a} × G.Derivation T)) → ℝ≥0∞
    := fun y =>
      if G.LeavesAtRoot C y.2.2.2 ∧ y.2.1 + DerivationLaw.nodeCount y.2.2.2 = n then
        ENNReal.ofReal (y.2.2.1.1.toFragment.nodeProd Q) ^ β *
          ENNReal.ofReal (y.2.2.2.prob Q) ^ β else 0 with hgdef
  -- the cut of a derivation, chosen once for each derivation
  have hcut : ∀ τ : G.Derivation R,
      ∃ y : Σ T : V, Σ a : ℕ, ({l : G.CompletedRun C R T // l.size = a} × G.Derivation T),
        y.2.2.1.1.splice y.2.2.2 = τ ∧
          (if DerivationLaw.nodeCount τ = n then
            ENNReal.ofReal (τ.prob Q) ^ β else 0) ≤ g y := by
    intro τ
    obtain ⟨T, l, d, hd, hsp⟩ := exists_exitCut τ hR
    refine ⟨⟨T, l.size, ⟨⟨l, rfl⟩, d⟩⟩, hsp, ?_⟩
    by_cases hn : DerivationLaw.nodeCount τ = n
    · have hsz : l.size + DerivationLaw.nodeCount d = n := by
        rw [← hn, ← hsp, CompletedRun.nodeCount_splice]
      rw [if_pos hn, hgdef]
      simp only
      rw [if_pos ⟨hd, hsz⟩, ← hsp, CompletedRun.prob_splice,
        ENNReal.ofReal_mul (Fragment.nodeProd_nonneg hQ0 l.toFragment),
        ENNReal.mul_rpow_of_nonneg _ _ hβ]
    · rw [if_neg hn]
      exact zero_le
  choose σ hσ hσle using hcut
  have hinj : Function.Injective σ := by
    intro τ τ' h
    rw [← hσ τ, ← hσ τ', h]
  -- the inner sum at a fixed target rule and run size
  have hinner : ∀ (T : V) (a : ℕ),
      ∑' z : {l : G.CompletedRun C R T // l.size = a} × G.Derivation T,
          g ⟨T, a, z⟩
        = G.runSum Q C R T a β *
            ∑' d : G.Derivation T,
              (if G.LeavesAtRoot C d ∧ a + DerivationLaw.nodeCount d = n then
                ENNReal.ofReal (d.prob Q) ^ β else 0) := by
    intro T a
    rw [ENNReal.tsum_prod
      (f := fun (l : {l : G.CompletedRun C R T // l.size = a}) (d : G.Derivation T) =>
        g ⟨T, a, ⟨l, d⟩⟩), runSum, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun l => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun d => ?_
    rw [hgdef]
    simp only
    by_cases hc : G.LeavesAtRoot C d ∧ a + DerivationLaw.nodeCount d = n
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc, mul_zero]
  -- off the range of sizes the inner sum vanishes
  have hvanish : ∀ (T : V) (a : ℕ), n < a →
      ∑' z : {l : G.CompletedRun C R T // l.size = a} × G.Derivation T, g ⟨T, a, z⟩ = 0 := by
    intro T a ha
    have hz : ∀ d : G.Derivation T,
        (if G.LeavesAtRoot C d ∧ a + DerivationLaw.nodeCount d = n then
          ENNReal.ofReal (d.prob Q) ^ β else 0) = 0 :=
      fun d => if_neg fun hc => absurd hc.2 (by omega)
    rw [hinner T a, tsum_congr hz, tsum_zero, mul_zero]
  -- the inner sum at a size the run may take
  have hle : ∀ (T : V) (a : ℕ), a ≤ n →
      ∑' z : {l : G.CompletedRun C R T // l.size = a} × G.Derivation T, g ⟨T, a, z⟩
        = G.runSum Q C R T a β * G.exitSum Q C T (n - a) β := by
    intro T a ha
    rw [hinner T a, exitSum]
    refine congrArg (fun y : ℝ≥0∞ => G.runSum Q C R T a β * y) (tsum_congr fun d => ?_)
    by_cases hd : G.LeavesAtRoot C d
    · by_cases hc : DerivationLaw.nodeCount d = n - a
      · rw [if_pos ⟨hd, by omega⟩, if_pos ⟨hd, hc⟩]
      · rw [if_neg (fun hcc => hc (by omega)), if_neg fun hcc => hc hcc.2]
    · rw [if_neg fun hcc => hd hcc.1, if_neg fun hcc => hd hcc.1]
  calc G.strataSum Q R n β
      = ∑' τ : G.Derivation R,
          (if DerivationLaw.nodeCount τ = n then
            ENNReal.ofReal (τ.prob Q) ^ β else 0) := G.strataSum_eq Q R n β
    _ ≤ ∑' τ : G.Derivation R, g (σ τ) := ENNReal.tsum_le_tsum hσle
    _ ≤ ∑' y : Σ T : V, Σ a : ℕ,
            ({l : G.CompletedRun C R T // l.size = a} × G.Derivation T), g y :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj g
    _ = ∑ T : V, ∑ a ∈ Finset.range (n + 1),
          G.runSum Q C R T a β * G.exitSum Q C T (n - a) β := by
        rw [ENNReal.tsum_sigma' g, tsum_fintype]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [ENNReal.tsum_sigma' fun z => g ⟨T, z⟩]
        rw [tsum_eq_sum (s := Finset.range (n + 1))
          (f := fun a : ℕ => ∑' z : {l : G.CompletedRun C R T // l.size = a} ×
            G.Derivation T, g ⟨T, a, z⟩)
          (fun a ha => hvanish T a (by simpa using Finset.mem_range.not.mp ha))]
        exact Finset.sum_congr rfl fun a ha => hle T a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))

/-- **The exit sums are under a polynomial times an exponential.** At a rule, where the graded sums
of every rule it references from outside the set are at most `K·e^(bj)` at every size `j`, with
`K ≥ 1`, the weighted sum of the derivations of a size `m ≥ 1` leaving the set at their root is at
most the row mass of the rule at order `β` times a power of `m`, a power of `K` and `e^(b(m−1))`.
Here `Q` is nonnegative. -/
theorem exitSum_le_of_strataSum_le {C : Finset V} {Q : G.ProdFun}
    (hQ0 : ∀ (S : V) (q : G.Production S), 0 ≤ Q S q) {β b : ℝ} {K : ℝ≥0∞} (h1K : 1 ≤ K) {T : V}
    (hKb : ∀ U : V, U ∉ C → Condensation.Refs G T U → ∀ j : ℕ,
      G.strataSum Q U j β ≤ K * ENNReal.ofReal (Real.exp (b * j)))
    {m : ℕ} (hm : 1 ≤ m) :
    G.exitSum Q C T m β
      ≤ (∑ p : G.Production T, ENNReal.ofReal (Q T p) ^ β) *
          ((m : ℝ≥0∞) ^ G.offspringCap * (K ^ G.offspringCap *
            (ENNReal.ofReal (Real.exp (b * m)) * ENNReal.ofReal (Real.exp (-b))))) := by
  classical
  rw [exitSum_root_split Q hQ0 β hm]
  have hcast : ((m - 1 : ℕ) : ℝ≥0∞) + 1 = (m : ℝ≥0∞) := by
    have hm' : m - 1 + 1 = m := by omega
    rw [← hm']
    push_cast
    ring
  have hexp : ENNReal.ofReal (Real.exp (b * ((m - 1 : ℕ) : ℝ)))
      = ENNReal.ofReal (Real.exp (b * m)) * ENNReal.ofReal (Real.exp (-b)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    have hc1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      push_cast [Nat.cast_sub hm]
      ring
    rw [hc1]
    ring
  have hm1 : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hm
  have hstep : ∀ p : G.Production T,
      (if ∀ U ∈ C, G.mult T p U = 0 then
        ENNReal.ofReal (Q T p) ^ β *
          ∑' f : {f : (Σ U : V, Fin (G.mult T p U)) → ℕ // ∑ i, f i = m - 1},
            ∏ i, G.strataSum Q i.1 (f.val i) β else 0)
        ≤ ENNReal.ofReal (Q T p) ^ β *
            ((m : ℝ≥0∞) ^ G.offspringCap * (K ^ G.offspringCap *
              (ENNReal.ofReal (Real.exp (b * m)) * ENNReal.ofReal (Real.exp (-b))))) := by
    intro p
    by_cases hav : ∀ U ∈ C, G.mult T p U = 0
    · rw [if_pos hav]
      refine mul_le_mul' (le_refl (ENNReal.ofReal (Q T p) ^ β)) ?_
      have hfac : ∀ (i : Σ U : V, Fin (G.mult T p U)) (j : ℕ),
          G.strataSum Q i.1 j β ≤ K * ENNReal.ofReal (Real.exp (b * j)) := by
        intro i j
        have h1 := i.2.isLt
        refine hKb i.1 (fun hmem => ?_) ⟨p, fun h0 => ?_⟩ j
        · have h0 := hav i.1 hmem
          omega
        · omega
      refine (OffspringProfile.tsum_profile_le (m - 1)
        (fun (i : Σ U : V, Fin (G.mult T p U)) (j : ℕ) => G.strataSum Q i.1 j β) K b hfac).trans ?_
      rw [hcast, hexp]
      exact mul_le_mul (pow_le_pow_right' hm1 (card_le_offspringCap p))
        (mul_le_mul (pow_le_pow_right' h1K (card_le_offspringCap p)) le_rfl zero_le zero_le)
        zero_le zero_le
    · rw [if_neg hav]
      exact zero_le
  refine (Finset.sum_le_sum fun p _ => hstep p).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]

/-- **The growth rate at a rule of a set is at most any rate above both the rates outside the set
and the growth of the weighted run sums inside it.** The derivations split at the exit into a run
inside the set and a derivation leaving it; the run sums carry the given rate by hypothesis and the
leaving part carries it because every rule the set references from outside it does, the count of the
split and the offspring profiles contributing only a polynomial. Here `Q` is strictly positive and
the order `β` is nonnegative. -/
theorem pressure_le_of_runSum_le {C : Finset V} {R : V} (hR : R ∈ C)
    {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {β : ℝ} (hβ : 0 ≤ β) {b : ℝ}
    (hout : ∀ U : V, U ∉ C → (∃ X ∈ C, Condensation.Refs G X U) → G.pressure Q U β < (b : EReal))
    {K₂ : ℝ≥0∞} (hK₂ : K₂ ≠ ⊤)
    (hrun : ∀ (T : V) (a : ℕ), G.runSum Q C R T a β ≤ K₂ * ENNReal.ofReal (Real.exp (b * a))) :
    G.pressure Q R β ≤ (b : EReal) := by
  classical
  obtain ⟨K, h1K, hKtop, hKb0⟩ := exists_const_strataSum_le hQ β b
    (Finset.univ.filter fun U => U ∉ C ∧ ∃ X ∈ C, Condensation.Refs G X U)
    fun U hU => hout U (Finset.mem_filter.mp hU).2.1 (Finset.mem_filter.mp hU).2.2
  have hKb : ∀ (T : V), T ∈ C → ∀ U : V, U ∉ C → Condensation.Refs G T U → ∀ j : ℕ,
      G.strataSum Q U j β ≤ K * ENNReal.ofReal (Real.exp (b * j)) :=
    fun T hTC U hU href j =>
      hKb0 U (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU, T, hTC, href⟩) j
  have hEtop : (∑ S : V, ∑ p : G.Production S, ENNReal.ofReal (Q S p) ^ β) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun S _ => ENNReal.sum_ne_top.mpr fun p _ =>
      ENNReal.ofReal_rpow_ne_top (hQ S p) β
  set E' : ℝ≥0∞ := (∑ S : V, ∑ p : G.Production S, ENNReal.ofReal (Q S p) ^ β) * K ^ G.offspringCap
      *
    ENNReal.ofReal (Real.exp (-b)) with hE'
  have hE'top : E' ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hEtop (ENNReal.pow_ne_top hKtop))
      ENNReal.ofReal_ne_top
  have hexit : ∀ (T : V), T ∈ C → ∀ mm : ℕ, G.exitSum Q C T mm β
      ≤ E' * (((mm : ℝ≥0∞) + 1) ^ G.offspringCap * ENNReal.ofReal (Real.exp (b * mm))) := by
    intro T hTC mm
    rcases Nat.eq_zero_or_pos mm with rfl | hmm
    · rw [exitSum_zero]
      exact zero_le
    · refine (exitSum_le_of_strataSum_le (fun S q => (hQ S q).le) h1K (hKb T hTC)
        hmm).trans ?_
      have h1 : (∑ p : G.Production T, ENNReal.ofReal (Q T p) ^ β)
          ≤ ∑ S : V, ∑ p : G.Production S, ENNReal.ofReal (Q S p) ^ β :=
        Finset.single_le_sum (f := fun S : V => ∑ p : G.Production S, ENNReal.ofReal (Q S p) ^ β)
          (fun _ _ => zero_le) (Finset.mem_univ T)
      have h2 : (mm : ℝ≥0∞) ^ G.offspringCap ≤ ((mm : ℝ≥0∞) + 1) ^ G.offspringCap :=
        ENNReal.pow_le_pow_left (self_le_add_right _ _)
      calc (∑ p : G.Production T, ENNReal.ofReal (Q T p) ^ β) *
            ((mm : ℝ≥0∞) ^ G.offspringCap * (K ^ G.offspringCap *
              (ENNReal.ofReal (Real.exp (b * mm)) * ENNReal.ofReal (Real.exp (-b)))))
          ≤ (∑ S : V, ∑ p : G.Production S, ENNReal.ofReal (Q S p) ^ β) *
              (((mm : ℝ≥0∞) + 1) ^ G.offspringCap * (K ^ G.offspringCap *
                (ENNReal.ofReal (Real.exp (b * mm)) * ENNReal.ofReal (Real.exp (-b))))) :=
            mul_le_mul' h1 (mul_le_mul' h2 le_rfl)
        _ = E' * (((mm : ℝ≥0∞) + 1) ^ G.offspringCap * ENNReal.ofReal (Real.exp (b * mm))) := by
            rw [hE']
            ring
  have hterm : ∀ (n a : ℕ), a ≤ n → ∀ T : V,
      G.runSum Q C R T a β * G.exitSum Q C T (n - a) β
        ≤ (K₂ * E') * (((n : ℝ≥0∞) + 1) ^ G.offspringCap * ENNReal.ofReal (Real.exp (b * n))) := by
    intro n a ha T
    by_cases hTC : T ∈ C
    swap
    · rw [runSum_eq_zero_of_not_mem hTC, zero_mul]
      exact zero_le
    have hexp : ENNReal.ofReal (Real.exp (b * a)) *
        ENNReal.ofReal (Real.exp (b * ((n - a : ℕ) : ℝ)))
          = ENNReal.ofReal (Real.exp (b * n)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      have hc : ((n - a : ℕ) : ℝ) = (n : ℝ) - a := by
        push_cast [Nat.cast_sub ha]
        ring
      rw [hc]
      ring
    have hpow : (((n - a : ℕ) : ℝ≥0∞) + 1) ^ G.offspringCap ≤ ((n : ℝ≥0∞) + 1) ^ G.offspringCap
        := by
      have hna : (((n - a : ℕ) : ℝ≥0∞)) ≤ (n : ℝ≥0∞) := by
        exact_mod_cast Nat.cast_le.mpr (Nat.sub_le n a)
      exact ENNReal.pow_le_pow_left (add_le_add_left hna 1)
    calc G.runSum Q C R T a β * G.exitSum Q C T (n - a) β
        ≤ (K₂ * ENNReal.ofReal (Real.exp (b * a))) *
            (E' * ((((n - a : ℕ) : ℝ≥0∞) + 1) ^ G.offspringCap *
              ENNReal.ofReal (Real.exp (b * ((n - a : ℕ) : ℝ))))) :=
          mul_le_mul' (hrun T a) (hexit T hTC (n - a))
      _ ≤ (K₂ * ENNReal.ofReal (Real.exp (b * a))) *
            (E' * (((n : ℝ≥0∞) + 1) ^ G.offspringCap *
              ENNReal.ofReal (Real.exp (b * ((n - a : ℕ) : ℝ))))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hpow le_rfl))
      _ = (K₂ * E') * (((n : ℝ≥0∞) + 1) ^ G.offspringCap *
            (ENNReal.ofReal (Real.exp (b * a)) *
              ENNReal.ofReal (Real.exp (b * ((n - a : ℕ) : ℝ))))) := by ring
      _ = (K₂ * E') * (((n : ℝ≥0∞) + 1) ^ G.offspringCap *
            ENNReal.ofReal (Real.exp (b * n))) := by rw [hexp]
  have hbnd : ∀ n : ℕ, G.strataSum Q R n β
      ≤ ((Fintype.card V : ℝ≥0∞) * (K₂ * E')) *
          (((n : ℝ≥0∞) + 1) ^ (G.offspringCap + 1) * ENNReal.ofReal (Real.exp (b * n))) := by
    intro n
    refine (strataSum_le_sum_runSum_mul_exitSum hR (fun S q => (hQ S q).le) hβ n).trans ?_
    calc ∑ T : V, ∑ a ∈ Finset.range (n + 1),
          G.runSum Q C R T a β * G.exitSum Q C T (n - a) β
        ≤ ∑ _T : V, ∑ _a ∈ Finset.range (n + 1),
            (K₂ * E') * (((n : ℝ≥0∞) + 1) ^ G.offspringCap * ENNReal.ofReal (Real.exp (b * n))) :=
          Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun a ha =>
            hterm n a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) T
      _ = ((Fintype.card V : ℝ≥0∞) * (K₂ * E')) *
            (((n : ℝ≥0∞) + 1) ^ (G.offspringCap + 1) * ENNReal.ofReal (Real.exp (b * n))) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          push_cast
          ring
  have hCtop : ((Fintype.card V : ℝ≥0∞) * (K₂ * E')) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hK₂ hE'top)
  have hpoly : ExpGrowth.expGrowthSup (fun n : ℕ => ((n : ℝ≥0∞) + 1) ^ (G.offspringCap + 1)) ≤ 0 :=
    PolynomialExpGrowth.expGrowthSup_le_zero_of_le_poly ENNReal.one_ne_top (G.offspringCap + 1)
      fun n => le_of_eq (one_mul _).symm
  have hexpsup : ExpGrowth.expGrowthSup (fun n : ℕ => ENNReal.ofReal (Real.exp (b * n)))
      = (b : EReal) := expGrowthSup_ofReal_exp b
  rw [G.pressure_eq Q R β]
  refine le_trans (ExpGrowth.expGrowthSup_le_of_eventually_le
    (b := (Fintype.card V : ℝ≥0∞) * (K₂ * E'))
    (v := (fun n : ℕ => ((n : ℝ≥0∞) + 1) ^ (G.offspringCap + 1)) *
      fun n : ℕ => ENNReal.ofReal (Real.exp (b * n)))
    hCtop (Filter.eventually_atTop.mpr ⟨0, fun n _ => hbnd n⟩)) ?_
  refine le_trans (ExpGrowth.expGrowthSup_mul_le (Or.inr ?_) (Or.inr ?_)) ?_
  · rw [hexpsup]
    exact EReal.coe_ne_top b
  · rw [hexpsup]
    exact EReal.coe_ne_bot b
  · rw [hexpsup]
    exact le_of_le_of_eq (add_le_add_left hpoly _) (zero_add _)

end Skeleton

end PricedGrammars
