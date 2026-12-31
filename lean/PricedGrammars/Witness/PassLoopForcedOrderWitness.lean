/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.LapsDecorationSum
public import PricedGrammars.Witness.PassLoopWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobianInstances
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Sweep.Laps.LapsAtomBound
import PricedGrammars.Sweep.Laps.LapsEntryCutLaw
import PricedGrammars.Sweep.Laps.LapsSubcritical
import PricedGrammars.Sweep.LawPoweredSumOrder

/-!
# Witness: forcing an exit-free cycle raises the exponent toward one

On the grammar `PassLoopWitness.skeleton` (`X → ⟨X⟩⟨Y⟩ | ⟨Y⟩`, `Y → ⟨X⟩ | e`) with rows
`(3/10, 7/10)` at `X` and `(1/2, 1/2)` at `Y`, the forced law of the setting with minimum `L` on
the component `{X, Y}` (`PassLoopWitness.setting`, width one, switch off) has a law-level critical
order that tends to `1` as `L` grows, and so lies strictly above the base's for every large
enough `L`.

## Main results

* `PassLoopWitness.forced_limit` — the law-level critical order of the forced law from `X`
  tends to `1` as `L → ∞`.
* `PassLoopWitness.forced_exponent` — there is `L₀` such that for every `L ≥ L₀` the forced
  law's critical order is strictly above the base law's.
* `PassLoopWitness.eventually_tsum_forcedLaw_rpow_eq_top` — for every order `β ∈ [0, 1)` the
  powered sum `Σ_τ μ_L{τ}^β` of the forced law diverges for all large `L`.
* The general facts the witness reads live beside their subjects:
  `PricedGrammars.DerivationLaw.BranchingProcess.Extinction`'s
  `Skeleton.sum_le_tsum_of_le_node`,
  `PricedGrammars.DerivationLaw.Collision.PoweredSystemReal`'s
  `ENNReal.sum_ofReal_mul_rpow_le` and
  `PricedGrammars.Sweep.Laps.LapsAtomBound`'s
  `Laps.DecoratedSkeleton.le_tsum_decorationMass_rpow`.

## Modeling decisions

* **Level sums.** `PassLoopWitness.levelSum` is the powered sum of the decoration sums
  (`Laps.DecoratedSkeleton.decorationMass`) over the derivations from a rule at a fixed label; at
  the entry label `(L, off)` from `X` it is the forced law's powered sum
  (`PassLoopWitness.tsum_forcedLaw_rpow`), at count `0` the base law's
  (`PassLoopWitness.levelSum_base`).
* **One level at a time.** Jensen's inequality over the designations and the counts drawn below
  the parent's gives, at every count `m ≥ 1`, the inequality
  `s_m ≥ (3/10)^β·½·(s_m·F_Y + F_X·t_m) + (7/10)^β·t_m` (`PassLoopWitness.levelSum_zero_ge`)
  and `t_m ≥ s_{m−1}` (`PassLoopWitness.levelSum_one_ge`), `s`, `t` the level sums at `X`, `Y`
  and `F` their averages over the counts below `m`; it is a lower bound, not an identity.
* **Growth, then divergence.** These give `s_m ≥ ρ(β)^m` with
  `ρ(β) = ((3/10)^β/2 + (7/10)^β)/(1 − (3/10)^β/2) > 1` for `β < 1`
  (`PassLoopWitness.growth`); once the average `F_Y` reaches `2·(10/3)^β` the self-term forces
  `s_m = ⊤` (`PassLoopWitness.levelSum_eq_top`), and divergence propagates to every larger count.
* **Orders and conventions.** Powered sums are in `ℝ≥0∞` with `ENNReal.rpow`; the exponent is
  `StageClock.lawCriticalOrder`, in `EReal`; the upper side of the limit is
  `StageClock.lawCriticalOrder_le_one` for the forced law, a probability law
  (`Laps.DecoratedSkeleton.isProbabilityMeasure_forcedLaw`).

## Scope

The witness results are about one grammar at one row assignment and one family of settings
(width one, minimum on the one component, switch off). The threshold `L₀` of
`PassLoopWitness.forced_exponent` is shown to exist, not computed; monotonicity of the forced
exponent in `L` is not stated, only its limit; no value of the forced exponent at a given `L`
is stated. The general facts are stated in general; everything else is about the witness.

## Tags

forced law, decorated skeleton, Jensen inequality, powered sum, critical order, witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter

namespace ENNReal

end ENNReal


namespace PricedGrammars

/-! ### General facts -/

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

end Skeleton

namespace Laps.DecoratedSkeleton

open Skeleton Condensation ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {σ : DecoratedSkeleton G}
  {P : G.ProdFun}

end Laps.DecoratedSkeleton

namespace PassLoopWitness

open Skeleton Condensation Laps

variable (L : ℕ)

/-- The powered sum of order `β` of the decoration sums at the setting of minimum `L` on the
pass-loop witness grammar, over the derivations from the rule `S`, at the label `w`. -/
def levelSum (P : skeleton.ProdFun) (β : ℝ) (S : Fin 2) (w : (setting L).Label) : ℝ≥0∞ :=
  ∑' x : skeleton.Derivation S, ENNReal.ofReal ((setting L).decorationMass P x w) ^ β

theorem tsum_eq_levelSum (P : skeleton.ProdFun) (β : ℝ) (S : Fin 2) (w : (setting L).Label) :
    ∑' x : skeleton.Derivation S, ENNReal.ofReal ((setting L).decorationMass P x w) ^ β =
      levelSum L P β S w := rfl

theorem target_zero {m : ℕ} (hm : m ≤ L) : (setting L).target 0 (lab L hm) = m := by
  simp [DecoratedSkeleton.target, not_hasExit_zero, lab]

theorem keepRow_zero {P : skeleton.ProdFun}
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (j : (setting L).Label) (p : skeleton.Production 0) :
    keepRow (P 0) ((setting L).keptSet 0 j) p = P 0 p := by
  have hX' : ∀ e : Fin 2, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10 := hX
  have hs : ∑ k : Fin 2, P 0 k = 1 := by simp [Fin.sum_univ_two, hX']; norm_num
  rw [keptSet_zero, keepRow]
  simp only [Finset.mem_univ, if_true]
  change (if ∑ k : Fin 2, P 0 k = 0 then _ else P 0 p / ∑ k : Fin 2, P 0 k) = _
  rw [hs]
  simp

theorem designations_eq {S : Fin 2} (j : (setting L).Label) (hj : (j.1 : ℕ) ≠ 0)
    (p : skeleton.Production S) (h : Nonempty (Σ T, Fin (skeleton.mult S p T))) :
    (setting L).designations S j p = Finset.univ.image some := by
  classical
  unfold DecoratedSkeleton.designations
  have hall : (Finset.univ.filter fun o : Σ T, Fin (skeleton.mult S p T) =>
      (setting L).IsDesignable S j o) = Finset.univ := by
    refine Finset.filter_true_of_mem fun o _ => Or.inr ⟨not_isAcyclicComponent S, hj, ?_⟩
    rw [component_eq]; exact mem_pair _
  rw [hall, if_pos]
  obtain ⟨o⟩ := h
  exact ⟨o, Finset.mem_univ _⟩

theorem occFactor_some {S : Fin 2} (j : (setting L).Label) (hj : (j.1 : ℕ) ≠ 0)
    {p : skeleton.Production S} (o' o : Σ T, Fin (skeleton.mult S p T)) (w : (setting L).Label) :
    (setting L).occFactor S j (some o') o w = if o' = o then
      labelWindow false ((setting L).target S j) 1 w else labelWindow false 0 (j.1 : ℕ) w := by
  unfold DecoratedSkeleton.occFactor
  rw [if_neg (not_isAcyclicComponent S), if_pos (by rw [component_eq]; exact mem_pair _), if_neg hj]
  simp only [Option.some.injEq]

theorem sum_ofReal_window_one {a : ℕ} (ha : a < (setting L).bound + 1)
    (F : (setting L).Label → ℝ≥0∞) :
    ∑ w, ENNReal.ofReal (labelWindow false a 1 w) * F w = F (⟨a, ha⟩, false) := by
  rw [Fintype.sum_eq_single ((⟨a, ha⟩ : Fin ((setting L).bound + 1)), false)]
  · rw [labelWindow, if_pos ⟨rfl, le_rfl, by simp⟩]; simp
  · intro w hw
    rw [labelWindow, if_neg, ENNReal.ofReal_zero, zero_mul]
    rintro ⟨h1, h2, h3⟩
    exact hw (Prod.ext (Fin.ext (by simp only; omega)) h1)

theorem one_le_sum_ofReal_window {m : ℕ} (hm0 : 0 < m) (hm : m ≤ L)
    (F : (setting L).Label → ℝ≥0∞) (hF : ∀ k (hk : k < m), 1 ≤ F (lab L (by omega : k ≤ L))) :
    1 ≤ ∑ w, ENNReal.ofReal (labelWindow false 0 m w) * F w := by
  have h1 : ∑ w : (setting L).Label, ENNReal.ofReal (labelWindow false 0 m w) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => labelWindow_nonneg _ _ _ _,
      sum_labelWindow false hm0 (by rw [bound_eq]; omega), ENNReal.ofReal_one]
  rw [← h1]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hw : labelWindow false 0 m w = 0
  · rw [hw]; simp
  · obtain ⟨h2, -, h3⟩ := (labelWindow_ne_zero_iff _ _ _ _).1 hw
    have hwl : w = lab L (by omega : (w.1 : ℕ) ≤ L) := Prod.ext (Fin.ext rfl) h2
    calc ENNReal.ofReal (labelWindow false 0 m w) = ENNReal.ofReal (labelWindow false 0 m w) * 1 :=
          (mul_one _).symm
      _ ≤ _ := by
        gcongr
        rw [hwl]
        exact hF _ (by omega)

theorem le_sum_ofReal_window {m k : ℕ} (hk : k < m) (hm : m ≤ L)
    (F : (setting L).Label → ℝ≥0∞) :
    ENNReal.ofReal (m : ℝ)⁻¹ * F (lab L (by omega : k ≤ L)) ≤
      ∑ w, ENNReal.ofReal (labelWindow false 0 m w) * F w := by
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun w _ => zero_le)
    (Finset.mem_univ (lab L (by omega : k ≤ L))))
  rw [labelWindow, if_pos ⟨rfl, Nat.zero_le _, by simp [lab]; omega⟩]

/-- The average of `F` over the counts below `m` with the switch bit off, `F` a function on the
labels of the setting of minimum `L` of the pass-loop witness grammar, for `1 ≤ m ≤ L + 1`: each
count is weighted `1/m`, in `ℝ≥0∞`. The value is `0` at `m = 0`. -/
def windowAvg {m : ℕ} (F : (setting L).Label → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ w, ENNReal.ofReal (labelWindow false 0 m w) * F w

theorem levelSum_zero_ge {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : m ≤ L) (hm1 : m ≠ 0) :
    ENNReal.ofReal (3 / 10) ^ β * (ENNReal.ofReal 2⁻¹ *
        (levelSum L P β 0 (lab L hm) * windowAvg L (m := m) (levelSum L P β 1) +
          windowAvg L (m := m) (levelSum L P β 0) * levelSum L P β 1 (lab L hm))) +
      ENNReal.ofReal (7 / 10) ^ β * levelSum L P β 1 (lab L hm) ≤
      levelSum L P β 0 (lab L hm) := by
  refine le_trans (le_of_eq ?_)
    (DecoratedSkeleton.le_tsum_decorationMass_rpow hPp.1 (lab L hm) hβ0 hβ1)
  have hX' : ∀ e : Fin 2, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10 := hX
  change _ = ∑ p : Fin 2, _
  have hj : ((lab L hm).1 : ℕ) ≠ 0 := by simpa [lab] using hm1
  rw [Fin.sum_univ_two, keepRow_zero L hX, keepRow_zero L hX, hX', hX',
    designations_eq L _ hj _ ⟨⟨1, ⟨0, by decide⟩⟩⟩, designations_eq L _ hj _ ⟨⟨1, ⟨0, by decide⟩⟩⟩,
    Finset.card_image_of_injective _ (Option.some_injective _),
    Finset.card_image_of_injective _ (Option.some_injective _),
    Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h),
    Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
  simp_rw [tsum_eq_levelSum, occFactor_some L _ hj, target_zero]
  rw [show (Finset.univ : Finset (Σ S, Fin (skeleton.mult 0 (0 : Fin 2) S))) =
      {⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩} by decide,
    show (Finset.univ : Finset (Σ S, Fin (skeleton.mult 0 (1 : Fin 2) S))) =
      {⟨1, ⟨0, by decide⟩⟩} by decide]
  have hne : (⟨0, ⟨0, by decide⟩⟩ : Σ S, Fin (skeleton.mult 0 (0 : Fin 2) S)) ≠
      ⟨1, ⟨0, by decide⟩⟩ := by decide
  rw [Finset.sum_pair hne, Finset.prod_pair hne, Finset.prod_pair hne, Finset.card_pair hne,
    Finset.sum_singleton, Finset.prod_singleton, Finset.card_singleton]
  have hlab : ((lab L hm).1 : ℕ) = m := rfl
  simp [hlab, sum_ofReal_window_one L (lt_bound L hm), windowAvg]
  rfl

theorem keepRow_one {P : skeleton.ProdFun} (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2)
    (j : (setting L).Label) (hj : (j.1 : ℕ) ≠ 0) :
    keepRow (P 1) ((setting L).keptSet 1 j) 0 = 1 := by
  classical
  have hf : (Finset.univ.filter fun q => IsStay skeleton 1 q) = {0} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      fin_cases q
      · rfl
      · exact absurd h not_isStay_one_one
    · rintro rfl
      exact isStay 1 0 ⟨0, by decide⟩
  have hk : (setting L).keptSet 1 j = {0} := by
    rw [DecoratedSkeleton.keptSet_eq_ite_keptCandidates]
    unfold DecoratedSkeleton.keptCandidates
    have hc : ¬ IsAcyclicComponent skeleton 1 ∧ (j.1 : ℕ) ≠ 0 ∧ HasExit skeleton 1 :=
      ⟨not_isAcyclicComponent 1, hj, isCyclicExitRule_one.2⟩
    rw [if_pos hc, hf, if_pos (Finset.singleton_nonempty _)]
  rw [hk, keepRow, if_pos (Finset.mem_singleton_self _), Finset.sum_singleton, hY]
  norm_num

theorem target_one {m : ℕ} (hm : m ≤ L) : (setting L).target 1 (lab L hm) = m - 1 := by
  simp [DecoratedSkeleton.target, isCyclicExitRule_one.2, lab]

theorem levelSum_one_ge {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : m ≤ L) (hm1 : m ≠ 0) :
    levelSum L P β 0 (lab L (by omega : m - 1 ≤ L)) ≤ levelSum L P β 1 (lab L hm) := by
  refine le_trans (le_of_eq ?_) (le_trans le_self_add
    ((Fin.sum_univ_two _).symm.le.trans
      (DecoratedSkeleton.le_tsum_decorationMass_rpow hPp.1 (lab L hm) hβ0 hβ1)))
  have hj : ((lab L hm).1 : ℕ) ≠ 0 := by simpa [lab] using hm1
  change _ = ENNReal.ofReal (keepRow (P 1) ((setting L).keptSet 1 (lab L hm)) 0) ^ β * _
  rw [keepRow_one L hY _ hj, designations_eq L _ hj _ ⟨⟨0, ⟨0, by decide⟩⟩⟩,
    Finset.card_image_of_injective _ (Option.some_injective _),
    Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
  simp_rw [tsum_eq_levelSum, occFactor_some L _ hj, target_one]
  rw [show (Finset.univ : Finset (Σ S, Fin (skeleton.mult 1 (0 : Fin 2) S))) =
      {⟨0, ⟨0, by decide⟩⟩} by decide]
  rw [Finset.sum_singleton, Finset.prod_singleton, Finset.card_singleton]
  simp [sum_ofReal_window_one L (lt_bound L (by omega : m - 1 ≤ L))]
  rfl

theorem levelSum_base {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) (β : ℝ)
    (S : Fin 2) : levelSum L P β S (lab L (Nat.zero_le L)) = skeleton.poweredSum P β S := by
  rw [poweredSum_eq]
  refine tsum_congr fun x => ?_
  congr 2
  exact DecoratedSkeleton.decorationMass_eq_prob_of_entries_spent hPp x fun S U _ _ hU =>
    absurd (by rw [component_eq]; exact mem_pair U) hU

theorem one_le_levelSum_base {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hsub : skeleton.IsSubcriticalLaw P) {β : ℝ} (hβ1 : β ≤ 1) (S : Fin 2) :
    1 ≤ levelSum L P β S (lab L (Nat.zero_le L)) := by
  rw [levelSum_base L hPp]
  exact one_le_poweredSum_of_finishProb_eq_one _ hPp
    (Skeleton.tsum_ofReal_prob_eq_one hPp hsub S) hβ1

/-! ### The level sums grow -/

/-- The growth ratio `ρ(β) = (a/2 + b)/(1 − a/2)`, `a = (3/10)^β`, `b = (7/10)^β`. At the one
(negative) `β` with `a = 2` the division by zero gives `0`. -/
def rho (β : ℝ) : ℝ :=
  ((3 / 10 : ℝ) ^ β / 2 + (7 / 10 : ℝ) ^ β) / (1 - (3 / 10 : ℝ) ^ β / 2)

theorem half_rpow_lt {β : ℝ} (hβ : 0 ≤ β) : (3 / 10 : ℝ) ^ β / 2 < 1 := by
  have : (3 / 10 : ℝ) ^ β ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hβ
  linarith

theorem one_le_rho {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : 1 ≤ rho β := by
  have h3 : (3 / 10 : ℝ) ≤ (3 / 10 : ℝ) ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (x := 3 / 10) (by norm_num) (by norm_num) hβ1
  have h7 : (7 / 10 : ℝ) ≤ (7 / 10 : ℝ) ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (x := 7 / 10) (by norm_num) (by norm_num) hβ1
  have hpos : 0 < 1 - (3 / 10 : ℝ) ^ β / 2 := by linarith [half_rpow_lt hβ0]
  rw [rho, le_div_iff₀ hpos]
  linarith

theorem one_lt_rho {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : 1 < rho β := by
  have h3 : (3 / 10 : ℝ) < (3 / 10 : ℝ) ^ β := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (x := 3 / 10) (by norm_num) (by norm_num) hβ1
  have h7 : (7 / 10 : ℝ) < (7 / 10 : ℝ) ^ β := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (x := 7 / 10) (by norm_num) (by norm_num) hβ1
  have hpos : 0 < 1 - (3 / 10 : ℝ) ^ β / 2 := by linarith [half_rpow_lt hβ0]
  rw [rho, lt_div_iff₀ hpos]
  linarith

theorem growth_step {a b r : ℝ} (ha : 0 ≤ a) (ha1 : a / 2 < 1) (hb : 0 < b)
    {S T WX WY : ℝ≥0∞} (hWX : 1 ≤ WX) (hWY : 1 ≤ WY) (hT : ENNReal.ofReal r ≤ T)
    (h : ENNReal.ofReal a * (ENNReal.ofReal 2⁻¹ * (S * WY + WX * T)) + ENNReal.ofReal b * T ≤ S) :
    ENNReal.ofReal ((a / 2 + b) / (1 - a / 2) * r) ≤ S := by
  by_cases hS : S = ⊤
  · rw [hS]; exact le_top
  have h' : ENNReal.ofReal a * (ENNReal.ofReal 2⁻¹ * (S + T)) + ENNReal.ofReal b * T ≤ S :=
    le_trans (by gcongr <;> [exact le_mul_of_one_le_right' hWY; exact le_mul_of_one_le_left' hWX])
      h
  have hTt : T ≠ ⊤ := by
    intro hT'
    rw [hT', ENNReal.mul_top (by simpa using hb)] at h'
    exact hS (top_le_iff.1 (le_trans le_add_self h'))
  set s := S.toReal
  set t := T.toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_toReal hTt] at h'
  rw [← ENNReal.ofReal_toReal hTt] at hT
  rw [← ENNReal.ofReal_toReal hS]
  rw [← ENNReal.ofReal_add hs0 ht0, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff hs0] at h'
  rw [ENNReal.ofReal_le_ofReal_iff ht0] at hT
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 < 1 - a / 2 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith

theorem eq_top_of_mul_add_le {κ c S : ℝ≥0∞} (h : κ * S + c ≤ S) (hκ : 1 ≤ κ) (hc : c ≠ 0) :
    S = ⊤ := by
  by_contra hS
  have h1 : S + c ≤ S + 0 := by
    calc S + c ≤ κ * S + c := by gcongr; exact le_mul_of_one_le_left' hκ
      _ ≤ S + 0 := by rw [add_zero]; exact h
  exact hc (le_antisymm ((ENNReal.add_le_add_iff_left hS).1 h1) bot_le)

theorem growth {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∀ m (hm : m ≤ L), ∀ k (hk : k ≤ m),
      ENNReal.ofReal (rho β ^ k) ≤ levelSum L P β 0 (lab L (hk.trans hm)) ∧
        1 ≤ levelSum L P β 1 (lab L (hk.trans hm)) := by
  have hsub := isSubcriticalLaw hX hY
  have hρ := one_le_rho hβ0 hβ1
  intro m
  induction m with
  | zero =>
    intro hm k hk
    obtain rfl : k = 0 := by omega
    rw [pow_zero, ENNReal.ofReal_one]
    exact ⟨one_le_levelSum_base L hPp hsub hβ1 0, one_le_levelSum_base L hPp hsub hβ1 1⟩
  | succ m ih =>
    intro hm k hk
    rcases Nat.lt_or_ge k (m + 1) with hk' | hk'
    · exact ih (by omega) k (by omega)
    obtain rfl : k = m + 1 := by omega
    have IH : ∀ k (hk : k ≤ m), ENNReal.ofReal (rho β ^ k) ≤ levelSum L P β 0 (lab L
        (by omega : k ≤ L)) ∧ 1 ≤ levelSum L P β 1 (lab L (by omega : k ≤ L)) :=
      fun k hk => ih (by omega) k hk
    have hT : levelSum L P β 0 (lab L (by omega : m ≤ L)) ≤ levelSum L P β 1 (lab L hm) :=
      levelSum_one_ge L hPp hY hβ0 hβ1 hm (by omega)
    have hT1 : 1 ≤ levelSum L P β 1 (lab L hm) :=
      le_trans (by simpa using ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ (n := m)))
        ((IH m le_rfl).1.trans hT)
    refine ⟨?_, hT1⟩
    have hWY : 1 ≤ windowAvg L (m := m + 1) (levelSum L P β 1) :=
      one_le_sum_ofReal_window L (by omega) hm _ fun k hk => (IH k (by omega)).2
    have hWX : 1 ≤ windowAvg L (m := m + 1) (levelSum L P β 0) :=
      one_le_sum_ofReal_window L (by omega) hm _ fun k hk =>
        le_trans (by simpa using ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ (n := k)))
          (IH k (by omega)).1
    have h := levelSum_zero_ge L hPp hX hβ0 hβ1 hm (by omega)
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num)] at h
    have := growth_step (Real.rpow_nonneg (by norm_num) β) (half_rpow_lt hβ0)
      (Real.rpow_pos_of_pos (by norm_num) β) hWX hWY ((IH m le_rfl).1.trans hT) h
    rw [pow_succ, mul_comm]
    exact this

theorem levelSum_eq_top {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓ : ℓ ≤ L)
    (hbig : 1 ≤ (3 / 10 : ℝ) ^ β / 2 * ((ℓ : ℝ)⁻¹ * rho β ^ (ℓ - 2))) :
    levelSum L P β 0 (lab L hℓ) = ⊤ := by
  have hG := growth L hPp hX hY hβ0 hβ1 ℓ hℓ
  have h := levelSum_zero_ge L hPp hX hβ0 hβ1 hℓ (by omega)
  have hs2 := (hG (ℓ - 2) (by omega)).1
  have ht1 : levelSum L P β 0 (lab L (by omega : ℓ - 2 ≤ L)) ≤
      levelSum L P β 1 (lab L (by omega : ℓ - 1 ≤ L)) := by
    have := levelSum_one_ge L hPp hY hβ0 hβ1 (by omega : ℓ - 1 ≤ L) (by omega)
    exact this
  have hWY : ENNReal.ofReal (ℓ : ℝ)⁻¹ * ENNReal.ofReal (rho β ^ (ℓ - 2)) ≤
      windowAvg L (m := ℓ) (levelSum L P β 1) :=
    le_trans (by gcongr; exact hs2.trans ht1)
      (le_sum_ofReal_window L (by omega : ℓ - 1 < ℓ) hℓ (levelSum L P β 1))
  have hT1 := (hG ℓ le_rfl).2
  refine eq_top_of_mul_add_le (κ := ENNReal.ofReal (3 / 10) ^ β * (ENNReal.ofReal 2⁻¹ *
      windowAvg L (m := ℓ) (levelSum L P β 1)))
    (c := ENNReal.ofReal (7 / 10) ^ β * levelSum L P β 1 (lab L hℓ)) (le_trans ?_ h) ?_ ?_
  · refine add_le_add ?_ le_rfl
    calc ENNReal.ofReal (3 / 10) ^ β * (ENNReal.ofReal 2⁻¹ *
          windowAvg L (m := ℓ) (levelSum L P β 1)) * levelSum L P β 0 (lab L hℓ)
        = ENNReal.ofReal (3 / 10) ^ β * (ENNReal.ofReal 2⁻¹ * (levelSum L P β 0 (lab L hℓ) *
          windowAvg L (m := ℓ) (levelSum L P β 1))) := by ring
      _ ≤ _ := by gcongr; exact le_self_add
  · calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((3 / 10 : ℝ) ^ β * (2⁻¹ * ((ℓ : ℝ)⁻¹ * rho β ^ (ℓ - 2)))) :=
          ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv] at hbig; linarith)
      _ = ENNReal.ofReal (3 / 10) ^ β * (ENNReal.ofReal 2⁻¹ *
          (ENNReal.ofReal (ℓ : ℝ)⁻¹ * ENNReal.ofReal (rho β ^ (ℓ - 2)))) := by
          rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by gcongr
  · refine mul_ne_zero ?_ (ne_of_gt (lt_of_lt_of_le one_pos hT1))
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem levelSum_top_mono {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {ℓ : ℕ} (hℓ : ℓ ≤ L) (htop : levelSum L P β 0 (lab L hℓ) = ⊤) :
    ∀ d (hd : ℓ + d ≤ L), levelSum L P β 0 (lab L hd) = ⊤ := by
  intro d
  induction d with
  | zero => intro hd; exact htop
  | succ d ih =>
    intro hd
    have h := levelSum_zero_ge L hPp hX hβ0 hβ1 hd (by omega)
    have ht := levelSum_one_ge L hPp hY hβ0 hβ1 hd (by omega)
    have hprev : levelSum L P β 0 (lab L (by omega : ℓ + (d + 1) - 1 ≤ L)) = ⊤ :=
      ih (by omega)
    rw [hprev, top_le_iff] at ht
    have hb : ENNReal.ofReal (7 / 10) ^ β ≠ 0 := by
      rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [ht, ENNReal.mul_top hb] at h
    exact top_le_iff.1 (le_trans le_add_self h)

theorem exists_big {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ 1 ≤ (3 / 10 : ℝ) ^ β / 2 * ((ℓ : ℝ)⁻¹ * rho β ^ (ℓ - 2)) := by
  have hρ := one_lt_rho hβ0 hβ1
  have hρ0 : 0 < rho β := by linarith
  set c := (3 / 10 : ℝ) ^ β / 2 with hc
  have hc0 : 0 < c := by positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 hρ
  obtain ⟨N, hN⟩ := (hlim.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < c / rho β ^ 2))).exists_forall_of_atTop
  refine ⟨max N 2 + 1, by omega, ?_⟩
  set n := max N 2 + 1 with hn
  have h := hN n (by omega)
  simp only [pow_one] at h
  have hn0 : (0 : ℝ) < n := by positivity
  have hpow : rho β ^ n = rho β ^ (n - 2) * rho β ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, div_lt_div_iff₀ (by positivity) (by positivity)] at h
  rw [← mul_assoc, mul_comm c, mul_assoc, le_inv_mul_iff₀ hn0, mul_one]
  have hr2 : 0 < rho β ^ 2 := by positivity
  nlinarith

/-! ### The forced law -/

theorem forcedLaw_atom {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hsub : skeleton.IsSubcriticalLaw P) (τ : skeleton.Derivation 0) :
    (setting L).forcedLaw P hPp 0 {τ} =
      ENNReal.ofReal ((setting L).decorationMass P τ (lab L le_rfl)) := by
  rw [← DecoratedSkeleton.ofReal_sum_entryFactor_mul_decorationMass hPp hsub
      (not_isAcyclicComponent 0)]
  unfold DecoratedSkeleton.entryFactor
  rw [entryMin_eq, DecoratedSkeleton.entryWidth_eq_one (fun _ => rfl),
    DecoratedSkeleton.sum_labelWindow_one_mul (lt_bound L le_rfl)]
  rfl

theorem tsum_forcedLaw_rpow {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hsub : skeleton.IsSubcriticalLaw P) (β : ℝ) :
    ∑' τ, (setting L).forcedLaw P hPp 0 {τ} ^ β = levelSum L P β 0 (lab L le_rfl) := by
  simp_rw [forcedLaw_atom L hPp hsub]
  rfl

/-- **For every order below one the forced powered sum diverges once the minimum is large.** Here
`P` is proper with rows `(3/10, 7/10)` at the first rule and `(1/2, 1/2)` at the second, and `0 ≤
β`. -/
theorem eventually_tsum_forcedLaw_rpow_eq_top {P : skeleton.ProdFun}
    (hPp : skeleton.IsProperLaw P)
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ ℓ : ℕ, ∀ L, ℓ ≤ L → ∑' τ, (setting L).forcedLaw P hPp 0 {τ} ^ β = ⊤ := by
  obtain ⟨ℓ, hℓ2, hbig⟩ := exists_big hβ0 hβ1
  refine ⟨ℓ, fun L hL => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, L = ℓ + d := ⟨L - ℓ, by omega⟩
  rw [tsum_forcedLaw_rpow _ hPp (isSubcriticalLaw hX hY)]
  exact levelSum_top_mono (ℓ + d) hPp hX hY hβ0 hβ1.le (by omega : ℓ ≤ ℓ + d)
    (levelSum_eq_top (ℓ + d) hPp hX hY hβ0 hβ1.le hℓ2 (by omega) hbig) d le_rfl

theorem le_lawCriticalOrder_forcedLaw {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hsub : skeleton.IsSubcriticalLaw P) {β : ℝ}
    (htop : ∑' τ, (setting L).forcedLaw P hPp 0 {τ} ^ β = ⊤) :
    (β : EReal) ≤ StageClock.lawCriticalOrder ((setting L).forcedLaw P hPp 0) := by
  have hprob := DecoratedSkeleton.isProbabilityMeasure_forcedLaw (σ := setting L) hPp 0
    (DecoratedSkeleton.isSubcriticalLaw_rows hPp hsub)
  rw [StageClock.lawCriticalOrder_eq]
  refine le_sInf ?_
  rintro _ ⟨γ, hγ, rfl⟩
  refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun h => hγ (eq_top_iff.2 ?_))
  rw [← htop]
  exact ENNReal.tsum_le_tsum fun τ =>
    ENNReal.rpow_le_rpow_of_exponent_ge prob_le_one h.le

/-- **The exponent tends to one**: as the minimum `L` grows, the law-level critical order of the
forced law from `X` tends to `1`. Here the grammar is the pass-loop witness grammar
`X → ⟨X⟩⟨Y⟩ | ⟨Y⟩`, `Y → ⟨X⟩ | e`, the setting has minimum `L` on its one cyclic component, width
one and the switch off, and `P` is proper with the rows `(3/10, 7/10)` at `X` and `(1/2, 1/2)` at
`Y`. -/
theorem forced_limit (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) :
    Tendsto (fun L : ℕ =>
        StageClock.lawCriticalOrder ((setting L).forcedLaw P hPp 0))
      atTop (𝓝 (1 : EReal)) := by
  have hsub := isSubcriticalLaw hX hY
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun L => ?_⟩
  · obtain ⟨β, haβ, hβ1⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    have hβ1' : β < 1 := EReal.coe_lt_coe_iff.1 hβ1
    set γ := max β (1 / 2) with hγ
    have hγ0 : 0 ≤ γ := le_trans (by norm_num) (le_max_right _ _)
    have hγ1 : γ < 1 := max_lt hβ1' (by norm_num)
    obtain ⟨ℓ, hℓ⟩ := eventually_tsum_forcedLaw_rpow_eq_top hPp hX hY hγ0 hγ1
    filter_upwards [eventually_ge_atTop ℓ] with L hL
    exact haβ.trans_le ((EReal.coe_le_coe_iff.2 (le_max_left _ _)).trans
      (le_lawCriticalOrder_forcedLaw L hPp hsub (hℓ L hL)))
  · have hprob := DecoratedSkeleton.isProbabilityMeasure_forcedLaw (σ := setting L) hPp 0
      (DecoratedSkeleton.isSubcriticalLaw_rows hPp hsub)
    exact (StageClock.lawCriticalOrder_le_one _).trans_lt ha

/-- **One entry can raise the exponent**: for every large enough minimum `L`, the law-level critical
order of the forced law from `X` is strictly above that of the base law. Here the grammar is the
pass-loop witness grammar `X → ⟨X⟩⟨Y⟩ | ⟨Y⟩`, `Y → ⟨X⟩ | e`, the setting has minimum `L` on its one
cyclic component, width one and the switch off, and `P` is proper with the rows `(3/10, 7/10)` at
`X` and `(1/2, 1/2)` at `Y`. -/
theorem forced_exponent (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hX : ∀ e : skeleton.Production 0, P 0 e = if e.val = 0 then 3 / 10 else 7 / 10)
    (hY : ∀ e : skeleton.Production 1, P 1 e = 1 / 2) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) <
        StageClock.lawCriticalOrder ((setting L).forcedLaw P hPp 0) := by
  have hb := (base_value P hPp hX hY).2
  have hev := (tendsto_order.1 (forced_limit P hPp hX hY)).1 ((9693 / 10000 : ℝ) : EReal)
    (by exact_mod_cast (by norm_num : (9693 / 10000 : ℝ) < 1))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hev
  exact ⟨L₀, fun L hL => hb.trans (hL₀ L hL)⟩

end PassLoopWitness

end PricedGrammars
