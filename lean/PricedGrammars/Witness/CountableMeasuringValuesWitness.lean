/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RowEntropy
public import PricedGrammars.Witness.CountableChainFlowWitness
public import PricedGrammars.Witness.CountableFlatCapWitness
public import PricedGrammars.Witness.CountableHeavyTerminalProductionsWitness
public import PricedGrammars.Witness.CountableRootlessFlowWitness

/-!
# Witness values for measuring on countable skeletons: the rootless flow, the chain's refusal
certificate, a row of infinite entropy, and the flat-capped level tree

Values of four witness skeletons, each stated as one theorem. On the rootless flow skeleton
(`s → ⟨R_n⟩` at `2^{−n−1}`, `R_n → a | ⟨R_{n−1}⟩` at `(1/2, 1/2)`, `R_0 → a`) the tree-law
visitation from `s` is `1` at `s` and `(2/3)·2^{−n}` at `R_n`; that no law has finished uses
`(Gr_Q(s, ·) + ϰ_c)·Q` for `0 < c < ∞` is
`PricedGrammars.CountableSkeleton.RootlessFlowWitness.not_forall_tsum_useCount_eq_flow_all_laws`.
On the pass/stop chain the certificate `ζ ≡ 1`, `π ≡ −1`
has every reduced cost zero and value `−1`. The Bertrand law `Q(a_k) ∝ 1/((k+1)ln²(k+1))` on one
rule has infinite row entropy. On the flat-capped level tree the cap engages at `wd = 16` and
not at `wd = 2`, and the level tree's structural facts hold at every `wd ≥ 2`.

## Main results

* `PricedGrammars.CountableSkeleton.RootlessFlowWitness.treeLawVisitation_rootlessLaw_values` — the
  tree-law visitation values.
* `PricedGrammars.CountableSkeleton.ChainFlowWitness.refusalCertificate_values` — the reduced
  costs and the value of the certificate.
* `PricedGrammars.CountableSkeleton.HeavyTerminalProductionsWitness.rowEntropy_lawA` — infinite row
  entropy.
* `PricedGrammars.CountableSkeleton.FlatCapWitness.flatLaw_cap_engages_readings` — where the cap
  engages, with the mean-size bound on the whole interval `(0, 1/16]`.
* `PricedGrammars.CountableSkeleton.FlatCapWitness.levelTree_readings` — the level tree's
  structure, shares and bounds at every `wd ≥ 2`.

## Modeling decisions

* Each statement reads the objects of the witness module it extends; the values are in `[0, ∞]`
  except the certificate's, which are real.

## Scope

* Witness facts only; nothing general.

## Tags

witness, tree-law visitation, refusal certificate, row entropy, flat cap
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RootlessFlowWitness

/-- **The tree-law visitation of the rootless flow law**: `1` at `s`, `(2/3)·2^{−n}` at `R_n`. -/
theorem treeLawVisitation_rootlessLaw_values :
    rootlessSkeleton.treeLawVisitation rootlessLaw.rows none none = 1 ∧
    ∀ n : ℕ, rootlessSkeleton.treeLawVisitation rootlessLaw.rows none (some n) = 2 / 3 * 2⁻¹ ^ n
        := by
  rw [treeLawVisitation_rootlessLaw]
  exact ⟨rfl, fun _ => rfl⟩

end RootlessFlowWitness

namespace ChainFlowWitness

open InexactChainWitness

/-- **The refusal certificate's values**: at `ζ ≡ 1`, `π ≡ −1` every reduced cost of the chain's
terminal conditions is `0`, and the value is `−1`. -/
theorem refusalCertificate_values :
    (∀ n (b : passStop.Production n),
      passStop.refusalReducedCost terminalConditions (fun _ => 1) (fun _ => -1) n b = 0) ∧
    Skeleton.refusalValue (0 : Fin 2 → ℝ) (fun _ => 1) (fun _ : ℕ => -1) 0 = -1 := by
  refine ⟨fun n b => ?_, by simp [Skeleton.refusalValue]⟩
  rw [refusalReducedCost, Fin.sum_univ_two]
  cases b
  · have hbody : passStop.mult n false = 0 := by simp
    rw [hbody, Finsupp.sum_zero_index]
    by_cases h : n = 0 <;> simp [terminalConditions, h]
  · have hbody : passStop.mult n true = Finsupp.single (n + 1) 1 := by simp
    rw [hbody, Finsupp.sum_single_index (by simp)]
    simp [terminalConditions]

end ChainFlowWitness

namespace HeavyTerminalProductionsWitness

open LeastFixedPointWitness

/-- **The Bertrand law at `(1, 2)` has infinite row entropy.** -/
theorem rowEntropy_lawA : terminalSkeleton.rowEntropy lawA.rows () = ⊤ := by
  have h : 1 < (1 : ℝ) ∨ ((1 : ℝ) = 1 ∧ 1 < (2 : ℝ)) := Or.inr ⟨rfl, by norm_num⟩
  have h0 : ∀ j, 0 ≤ bertrandMass 1 2 j := fun j =>
    div_nonneg (bertrandWeight_pos 1 2 j).le (tsum_bertrandWeight_pos h).le
  have h1 : ∀ j, bertrandMass 1 2 j ≤ 1 := fun j =>
    ((hasSum_bertrandMass h).summable.le_tsum j fun i _ => h0 i).trans_eq
      (hasSum_bertrandMass h).tsum_eq
  by_contra hne
  have heq : terminalSkeleton.rowEntropy lawA.rows () =
      ∑' j : ℕ, ENNReal.ofReal (Real.negMulLog (bertrandMass 1 2 j)) := by
    unfold rowEntropy
    exact tsum_congr fun j => by
      rw [show lawA.rows () j = ENNReal.ofReal (bertrandMass 1 2 j) from rfl,
        ENNReal.toReal_ofReal (h0 j)]
  rw [heq] at hne
  exact not_summable_negMulLog_lawA
    ((tsum_ofReal_ne_top_iff fun j => Real.negMulLog_nonneg (h0 j) (h1 j)).1 hne)

end HeavyTerminalProductionsWitness

namespace FlatCapWitness

/-- **Where the cap engages on the level tree**, read whole: at the tree's parameter `wd = 2` the
solved charge at the root is at most `2`, below the flat mean size at `1/2`, so the minimum is the
solved charge; at `wd = 16` the flat mean size stays below `21/13` on all of `(0, 1/16]`, the solved
charge is at least `21/13`, the minimum is the flat mean size, the flat law at `1/16` is the chart
of an exact share profile, and that profile is the only exact share profile charting to it. Here the
charge is the unit charge, and the solved charge is taken at equal shares. -/
theorem flatLaw_cap_engages_readings :
    ((flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares (root 2) ≤
        2 ∧
      2 < (flatCap 2).flatMeanSize ((2 : ℕ) : ℝ≥0∞)⁻¹ (root 2) ∧
      min ((flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares
          (root 2)) ((flatCap 2).flatMeanSize ((2 : ℕ) : ℝ≥0∞)⁻¹ (root 2)) =
        (flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares
          (root 2)) ∧
    ((∀ x : ℝ≥0∞, x ≠ 0 → x ≤ ((16 : ℕ) : ℝ≥0∞)⁻¹ →
        (flatCap 16).flatMeanSize x (root 16) < ENNReal.ofReal (21 / 13)) ∧
      ENNReal.ofReal (21 / 13) ≤
        (flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
          (root 16) ∧
      min ((flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
          (root 16)) ((flatCap 16).flatMeanSize ((16 : ℕ) : ℝ≥0∞)⁻¹ (root 16)) =
        (flatCap 16).flatMeanSize ((16 : ℕ) : ℝ≥0∞)⁻¹ (root 16) ∧
      ((flatCap 16).IsShareProfile ((flatCap 16).chartInv (flatCap 16).unitCharge
          ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num)))) ∧
        (flatCap 16).IsExactProfile (flatCap 16).unitCharge ((flatCap 16).chartInv
          (flatCap 16).unitCharge ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹
            countingSeries_inv_ne_zero (countingSeries_inv_ne_top (by norm_num)))) ∧
        (flatCap 16).chart (flatCap 16).unitCharge ((flatCap 16).chartInv (flatCap 16).unitCharge
          ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num)))) =
          ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num))).rows) ∧
      ∀ m, (flatCap 16).IsShareProfile m →
        (flatCap 16).IsExactProfile (flatCap 16).unitCharge m →
        (flatCap 16).chart (flatCap 16).unitCharge m =
          ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num))).rows →
        m = (flatCap 16).chartInv (flatCap 16).unitCharge ((flatCap 16).flatLaw
          ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num)))) := by
  obtain ⟨⟨-, a1, a2, a3⟩, ⟨-, b1, b2, -, b4, -, b67, -⟩⟩ := flatLaw_cap_engages_bounds
  obtain ⟨-, -, -, hle, -⟩ := flatLaw_singularPoint_bounded (wd := 16) (by norm_num)
  exact ⟨⟨a1, a2, a3⟩, ⟨fun x hx0 hx => (hle x hx0 hx).trans_lt b1, b2, b4, b67⟩⟩

/-- **The level tree**, read whole at every `wd ≥ 2`: the level sizes grow by a factor at most `wd`;
every rule has between one and `wd` children; the skeleton is productive and every rule is reached
from the root; every rule of level `n + 1` has exactly one parent; the exact counts are the level
sizes; the equal share of the terminal production is at least `1/(wd + 1)`; and at the unit charge
and equal shares the solved charge is at most `wd + 1` and the least killing along a spine at least
`1/(wd + 1)`. -/
theorem levelTree_readings {wd : ℕ} (hwd : 2 ≤ wd) :
    (∀ n, levelCount wd n ≤ levelCount wd (n + 1) ∧
      levelCount wd (n + 1) ≤ wd * levelCount wd n) ∧
    (∀ r : Rule wd, 1 ≤ Fintype.card (Child wd r) ∧ Fintype.card (Child wd r) ≤ wd) ∧
    (flatCap wd).Productive ∧ (∀ r, (flatCap wd).Reach (root wd) r) ∧
    (∀ (r : Rule wd) (n : ℕ) (i : Fin (levelCount wd (n + 1))),
      (flatCap wd).Refs r ⟨n + 1, i⟩ ↔ r = parent (by omega) n i) ∧
    (∀ k, (flatCap wd).exactCount (root wd) (k + 1) = levelCount wd k) ∧
    (∀ r, (ENNReal.ofReal ((wd : ℝ) + 1))⁻¹ ≤
      (flatCap wd).equalShares r (none : (flatCap wd).Production r)) ∧
    (∀ r, (flatCap wd).chargedLfp (flatCap wd).unitCharge (flatCap wd).equalShares r ≤
      ENNReal.ofReal ((wd : ℝ) + 1)) ∧
    (ENNReal.ofReal ((wd : ℝ) + 1))⁻¹ ≤ (flatCap wd).leastSpineKilling (flatCap wd).unitCharge
      (flatCap wd).equalShares
      ((flatCap wd).chargedLfp (flatCap wd).unitCharge (flatCap wd).equalShares) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -, h10, h11, h12⟩ := flatCap_witness hwd
  exact ⟨h1, h2, h3, h4, h5, h6, h10, h11, h12⟩

end FlatCapWitness

end CountableSkeleton

end PricedGrammars
