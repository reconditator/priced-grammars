/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.PathProbability
public import PricedGrammars.Countable.CoreLeafCount
import PricedGrammars.Classical.Probability.SecondMomentOnSet

/-!
# A witness: the number of hub leaves of a block with infinite second moment

The skeleton `o → ⟨o⟩⟨o⟩ | ⟨C_1⟩ | a`; `C_k → ⟨C_{k+1}⟩ | ⟨T_{k,0}⟩ | a` (`k ≥ 1`);
`T_{k,i} → ⟨T_{k,i+1}⟩⟨T_{k,i+1}⟩ | a` (`i < k²`); `T_{k,k²} → ⟨o⟩ | a`, under the law
`(t, (1 − t)/2, (1 − t)/2)` at `o`, `(1/2, 2^{−k²}, 1/2 − 2^{−k²})` at `C_k`, `(3/4, 1/4)` below the
top of a tower and `(1/2, 1/2)` at its top, with `t = (2 − S)/(4 − S)`,
`S = Σ_{k ≥ 1} 2^{−k}(3/4)^{k²}`. Every production has at most two references, and the only
production of probability zero is the terminal production of `C_1`.

Read on the law of the derivation tree from `o`, the number `N` of `o`-leaves of the `o`-block
(the `o`-holes of the piece of the derivation cut at `o`) has infinite second moment: the tower of
`C_k` is entered with probability of order `2^{−k}2^{−k²}`, and given that, it holds on average
`(3/2)^{k²}/2` tops writing `⟨o⟩`; the Cauchy–Schwarz inequality on the entry event gives
`𝔼[N²] ≥ c 2^{−k}(9/8)^{k²}` for every `k`.

## Main definitions

* `CountableSkeleton.LightBlockTowerWitness.Rule`,
  `CountableSkeleton.LightBlockTowerWitness.skeleton`,
  `CountableSkeleton.LightBlockTowerWitness.law` — the rules (`climb k` is `C_{k+1}`,
  `tower k i` is `T_{k+1,i}`), the skeleton and the law;
  `CountableSkeleton.LightBlockTowerWitness.towerSum`,
  `CountableSkeleton.LightBlockTowerWitness.hubShare` — `S` and `t`.
* `CountableSkeleton.LightBlockTowerWitness.entryEvent`,
  `CountableSkeleton.LightBlockTowerWitness.topNodeEvent`,
  `CountableSkeleton.LightBlockTowerWitness.towerLeafCount` — entering a tower, a top of a tower
  being an `o`-leaf of the block, and the number of such tops.

## Main results

* `CountableSkeleton.LightBlockTowerWitness.lintegral_coreLeafCount_sq_eq_top` — `𝔼[N²] = ∞` for
  the number `N` of `o`-leaves of the `o`-block (`CountableSkeleton.coreLeafCount {o} o`) under
  the law of the derivation tree from `o`.
* `CountableSkeleton.LightBlockTowerWitness.ofReal_towerBound_le` — the bound
  `𝔼[N²] ≥ (1 − t)/8 · 2^{−k}(9/8)^{(k+1)²}` from the tower of `C_{k+1}`.
* `CountableSkeleton.LightBlockTowerWitness.refsBoundedBy_two`,
  `CountableSkeleton.LightBlockTowerWitness.law_rows_eq_zero_iff`,
  `CountableSkeleton.LightBlockTowerWitness.not_isPositiveLaw` — at most two references per
  production; the one zero entry.

## Modeling decisions

* The rules are an inductive type with the tower levels `i ≤ (k+1)²` as `Fin ((k+1)² + 1)`, so the
  skeleton has exactly the rules of the grammar and no unreachable rule.
* The count `N` is `CountableSkeleton.coreLeafCount` at `V₀ = {o}`, whose mean is the first-return
  mass `frm_o(1)` (`CountableSkeleton.lintegral_coreLeafCount_singleton`); the second moment is read
  on the tree law, not through a kernel.
* Probabilities of single addresses come from `MarkedGaltonWatson.markArrayLaw_isNode_shift_mem`.

## Scope

A witness at one law. Criticality (`frm_o(1) = 1`, local rate one), irreducibility, a bound `7/8` on
the block growth rate and the light-block property at `o` are proved in
`PricedGrammars/Witness/CountableLightBlockTowerRatesWitness.lean`; the block growth rate's exact
value, the radius of the first-return series and the unboundedness of the right eigenvector are not
proved.

## Tags

witness, countable skeleton, light-block, second moment, block, leaves, derivation tree
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson Filter Topology
open scoped ENNReal NNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

namespace LightBlockTowerWitness

/-- The rules: the hub `o`, the climb `C_{k+1}` (`climb k`) and the tower rules `T_{k+1,i}`
(`tower k i`, `i ≤ (k+1)²`). -/
inductive Rule
  | hub
  | climb (k : ℕ)
  | tower (k : ℕ) (i : Fin ((k + 1) ^ 2 + 1))
  deriving DecidableEq

/-- The rules are countably many. -/
instance : Countable Rule := by
  let f : Rule → Unit ⊕ ℕ ⊕ (Σ k : ℕ, Fin ((k + 1) ^ 2 + 1)) := fun R => match R with
    | .hub => Sum.inl ()
    | .climb k => Sum.inr (Sum.inl k)
    | .tower k i => Sum.inr (Sum.inr ⟨k, i⟩)
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp_all [f]
  exact hf.countable

/-- The height `(k + 1)²` of the tower entered from `C_{k+1}`. -/
abbrev height (k : ℕ) : ℕ := (k + 1) ^ 2

/-- **The skeleton**: `o → ⟨o⟩⟨o⟩ | ⟨C_1⟩ | a`; `C_{k+1} → ⟨C_{k+2}⟩ | ⟨T_{k+1,0}⟩ | a`;
`T_{k+1,i} → ⟨T_{k+1,i+1}⟩⟨T_{k+1,i+1}⟩ | a` below the top of the tower and
`T_{k+1,(k+1)²} → ⟨o⟩ | a` at the top. -/
abbrev skeleton : CountableSkeleton Rule where
  Production R := match R with
    | .hub => Fin 3
    | .climb _ => Fin 3
    | .tower _ _ => Fin 2
  countable R := match R with
    | .hub => inferInstance
    | .climb _ => inferInstance
    | .tower _ _ => inferInstance
  nonempty R := match R with
    | .hub => inferInstance
    | .climb _ => inferInstance
    | .tower _ _ => inferInstance
  mult R := match R with
    | .hub => ![Finsupp.single .hub 2, Finsupp.single (.climb 0) 1, 0]
    | .climb k => ![Finsupp.single (.climb (k + 1)) 1, Finsupp.single (.tower k 0) 1, 0]
    | .tower k i => if h : (i : ℕ) < (k + 1) ^ 2 then
        ![Finsupp.single (.tower k ⟨i + 1, by omega⟩) 2, 0] else ![Finsupp.single .hub 1, 0]

/-- The tower sum `S = Σ_{k ≥ 0} 2^{−(k+1)} (3/4)^{(k+1)²}`. -/
def towerSum : ℝ := ∑' k : ℕ, (1 / 2) ^ (k + 1) * (3 / 4) ^ height k

theorem summable_towerSum : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (3 / 4) ^ height k :=
  Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    ((summable_geometric_two).mul_left (1 / 2) |>.congr fun k => by ring)

theorem towerSum_nonneg : 0 ≤ towerSum := tsum_nonneg fun k => by positivity

theorem towerSum_le_one : towerSum ≤ 1 := by
  calc towerSum ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
        summable_towerSum.tsum_le_tsum
          (fun k => mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (by norm_num) (by norm_num)))
          ((summable_geometric_two).mul_left (1 / 2) |>.congr fun k => by ring)
    _ = 1 := by
        rw [show (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => 1 / 2 * (1 / 2) ^ k from
          funext fun k => by ring, tsum_mul_left, tsum_geometric_two]
        norm_num

/-- The share `t = (2 − S)/(4 − S)` of `⟨o⟩⟨o⟩` at the hub. Here `S` is the tower sum `towerSum`. -/
def hubShare : ℝ := (2 - towerSum) / (4 - towerSum)

theorem hubShare_pos : 0 < hubShare := by
  have := towerSum_le_one
  unfold hubShare
  exact div_pos (by linarith) (by linarith)

theorem hubShare_lt_one : hubShare < 1 := by
  have := towerSum_le_one
  unfold hubShare
  rw [div_lt_one (by linarith)]
  linarith

/-- The productions of each rule form a finite type. -/
instance instFintypeProduction (R : Rule) : Fintype (skeleton.Production R) := match R with
  | .hub => inferInstanceAs (Fintype (Fin 3))
  | .climb _ => inferInstanceAs (Fintype (Fin 3))
  | .tower _ _ => inferInstanceAs (Fintype (Fin 2))

/-- The real row `(t, (1 − t)/2, (1 − t)/2)` of the hub. Here `t` is the hub share `hubShare`. -/
def hubRow : Fin 3 → ℝ := ![hubShare, (1 - hubShare) / 2, (1 - hubShare) / 2]

/-- The real row `(1/2, 2^{−(k+1)²}, 1/2 − 2^{−(k+1)²})` of `C_{k+1}`. -/
def climbRow (k : ℕ) : Fin 3 → ℝ := ![1 / 2, (1 / 2) ^ height k, 1 / 2 - (1 / 2) ^ height k]

/-- The real row of `T_{k+1,i}`: `(3/4, 1/4)` below the top, `(1/2, 1/2)` at the top. -/
def towerRow (k : ℕ) (i : Fin ((k + 1) ^ 2 + 1)) : Fin 2 → ℝ :=
  if (i : ℕ) < height k then ![3 / 4, 1 / 4] else ![1 / 2, 1 / 2]

theorem half_pow_height_le (k : ℕ) : (1 / 2 : ℝ) ^ height k ≤ 1 / 2 :=
  pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)

theorem hubRow_nonneg (p : Fin 3) : 0 ≤ hubRow p := by
  have h1 := hubShare_lt_one
  have h2 := hubShare_pos
  fin_cases p <;> simp [hubRow] <;> linarith

theorem climbRow_nonneg (k : ℕ) (p : Fin 3) : 0 ≤ climbRow k p := by
  have := half_pow_height_le k
  fin_cases p
  · simp [climbRow]
  · change (0 : ℝ) ≤ (1 / 2) ^ height k; positivity
  · change (0 : ℝ) ≤ 1 / 2 - (1 / 2) ^ height k; linarith

theorem towerRow_nonneg (k : ℕ) (i : Fin ((k + 1) ^ 2 + 1)) (p : Fin 2) : 0 ≤ towerRow k i p := by
  unfold towerRow
  split_ifs <;> fin_cases p <;> norm_num

/-- **The law** of the witness: the row `hubRow` at `o`, `climbRow k` at `C_{k+1}` and `towerRow k
i` at `T_{k+1,i}`. -/
def law : skeleton.ProperLaw where
  productionLaw R := match R with
    | .hub => PMF.ofFintype (fun p => ENNReal.ofReal (hubRow p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => hubRow_nonneg p]
        simp only [hubRow, Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [← ENNReal.ofReal_one]
        congr 1
        ring)
    | .climb k => PMF.ofFintype (fun p => ENNReal.ofReal (climbRow k p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => climbRow_nonneg k p]
        simp only [climbRow, Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [← ENNReal.ofReal_one]
        congr 1
        ring)
    | .tower k i => PMF.ofFintype (fun p => ENNReal.ofReal (towerRow k i p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => towerRow_nonneg k i p]
        unfold towerRow
        split_ifs <;> simp [Fin.sum_univ_two] <;> norm_num)

theorem law_rows_hub (p : Fin 3) : law.rows .hub p = ENNReal.ofReal (hubRow p) := rfl

theorem law_rows_climb (k : ℕ) (p : Fin 3) :
    law.rows (.climb k) p = ENNReal.ofReal (climbRow k p) := rfl

theorem law_rows_tower (k : ℕ) (i : Fin ((k + 1) ^ 2 + 1)) (p : Fin 2) :
    law.rows (.tower k i) p = ENNReal.ofReal (towerRow k i p) := rfl

/-! ### Addresses along the climb and up a tower -/

/-- The tower rule `T_{k+1,i}`, the level read below the top `(k+1)²`. A level `i` above the top is
read as the top. -/
abbrev towerRule (k i : ℕ) : Rule := .tower k ⟨min i ((k + 1) ^ 2), by omega⟩

/-- The address of the climb from `C_{j+1}` up `m` steps: `C_{j+2}, …, C_{j+m+1}`, each the only
child of the production `⟨C_{·+1}⟩`. -/
def climbPath : ℕ → ℕ → Address Rule
  | _, 0 => []
  | j, m + 1 => (.climb (j + 1), 0) :: climbPath (j + 1) m

/-- The address up a tower from level `i` following the bits `bs` (which of the two children). -/
def towerPath (k : ℕ) : ℕ → List (Fin 2) → Address Rule
  | _, [] => []
  | i, b :: bs => (towerRule k (i + 1), (b : ℕ)) :: towerPath k (i + 1) bs

/-- The address of the root `T_{k+1,0}` of the tower entered from `C_{k+1}`, in the derivation
from `o`: `o → ⟨C_1⟩`, the climb to `C_{k+1}`, then `⟨T_{k+1,0}⟩`. -/
def towerRootAddress (k : ℕ) : Address Rule :=
  ((.climb 0, 0) :: climbPath 0 k) ++ [(towerRule k 0, 0)]

/-- The address of the top node of the tower entered from `C_{k+1}` reached along the bits `b`. -/
def towerTopAddress (k : ℕ) (b : Fin (height k) → Fin 2) : Address Rule :=
  towerRootAddress k ++ towerPath k 0 (List.ofFn b)

theorem typeAt_climbPath (j m : ℕ) : typeAt (Rule.climb j) (climbPath j m) = .climb (j + m) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [climbPath, typeAt_cons, ih, show j + 1 + m = j + (m + 1) by omega]

theorem typeAt_towerRootAddress (k : ℕ) : typeAt Rule.hub (towerRootAddress k) = towerRule k 0 := by
  rw [towerRootAddress, typeAt_append]; rfl

theorem typeAt_towerPath (k i : ℕ) (bs : List (Fin 2)) :
    typeAt (towerRule k i) (towerPath k i bs) = towerRule k (i + bs.length) := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    rw [towerPath, typeAt_cons, ih, List.length_cons, show i + 1 + bs.length = i + (bs.length + 1)
      by omega]

theorem typeAt_towerTopAddress (k : ℕ) (b : Fin (height k) → Fin 2) :
    typeAt Rule.hub (towerTopAddress k b) = towerRule k (height k) := by
  rw [towerTopAddress, typeAt_append, typeAt_towerRootAddress, typeAt_towerPath, List.length_ofFn,
    zero_add]

theorem length_towerTopAddress (k : ℕ) (b : Fin (height k) → Fin 2) :
    (towerTopAddress k b).length = k + 2 + height k := by
  have h1 : ∀ j m, (climbPath j m).length = m := fun j m => by
    induction m generalizing j with
    | zero => rfl
    | succ m ih => simp [climbPath, ih]
  have h2 : ∀ i (bs : List (Fin 2)), (towerPath k i bs).length = bs.length := fun i bs => by
    induction bs generalizing i with
    | nil => rfl
    | cons b bs ih => simp [towerPath, ih]
  simp [towerTopAddress, towerRootAddress, h1, h2]
  ring

theorem towerPath_injective (k i : ℕ) : Function.Injective (towerPath k i) := by
  intro as bs h
  induction as generalizing i bs with
  | nil => cases bs with
    | nil => rfl
    | cons b bs => simp [towerPath] at h
  | cons a as ih => cases bs with
    | nil => simp [towerPath] at h
    | cons b bs =>
      simp only [towerPath, List.cons.injEq, Prod.mk.injEq, true_and] at h
      rw [Fin.val_injective h.1, ih (i + 1) h.2]

theorem towerTopAddress_injective (k : ℕ) : Function.Injective (towerTopAddress k) := by
  intro b c h
  exact List.ofFn_injective (towerPath_injective k 0 (List.append_cancel_left h))

/-! ### One step at a time -/

theorem measure_step_hub :
    law.productionMeasure .hub
        {x | 0 < (skeleton.killedRegion {Rule.hub}).mult .hub x (.climb 0)} =
      ENNReal.ofReal ((1 - hubShare) / 2) := by
  have h : {x : skeleton.Production .hub |
      0 < (skeleton.killedRegion {Rule.hub}).mult .hub x (.climb 0)} = {1} := by
    ext x; fin_cases x <;> simp
  rw [h, ProperLaw.productionMeasure_singleton]
  rfl

theorem measure_step_climb (j : ℕ) :
    law.productionMeasure (.climb j)
        {x | 0 < (skeleton.killedRegion {Rule.hub}).mult (.climb j) x (.climb (j + 1))} =
      ENNReal.ofReal (1 / 2) := by
  have h : {x : skeleton.Production (.climb j) |
      0 < (skeleton.killedRegion {Rule.hub}).mult (.climb j) x (.climb (j + 1))} = {0} := by
    ext x; fin_cases x <;> simp
  rw [h, ProperLaw.productionMeasure_singleton]
  rfl

theorem measure_step_enter (k : ℕ) :
    law.productionMeasure (.climb k)
        {x | 0 < (skeleton.killedRegion {Rule.hub}).mult (.climb k) x (towerRule k 0)} =
      ENNReal.ofReal ((1 / 2) ^ height k) := by
  have h : {x : skeleton.Production (.climb k) |
      0 < (skeleton.killedRegion {Rule.hub}).mult (.climb k) x (towerRule k 0)} = {1} := by
    ext x; fin_cases x <;> simp [towerRule]
  rw [h, ProperLaw.productionMeasure_singleton]
  rfl

theorem measure_step_tower (k i : ℕ) (hi : i < height k) (b : Fin 2) :
    law.productionMeasure (towerRule k i)
        {x | (b : ℕ) <
          (skeleton.killedRegion {Rule.hub}).mult (towerRule k i) x (towerRule k (i + 1))} =
      ENNReal.ofReal (3 / 4) := by
  have hm : min i ((k + 1) ^ 2) = i := min_eq_left hi.le
  have hm1 : min (i + 1) ((k + 1) ^ 2) = i + 1 := min_eq_left hi
  have h : {x : skeleton.Production (towerRule k i) | (b : ℕ) <
      (skeleton.killedRegion {Rule.hub}).mult (towerRule k i) x (towerRule k (i + 1))} =
      ({(0 : Fin 2)} : Set (Fin 2)) := by
    have he : towerRule k (i + 1) = Rule.tower k ⟨i + 1, by omega⟩ := by
      simp only [towerRule, Rule.tower.injEq, heq_eq_eq, true_and]
      exact Fin.ext hm1
    ext x
    rw [he]
    fin_cases x <;> simp [hm, show i < (k + 1) ^ 2 from hi]
    omega
  rw [h, ProperLaw.productionMeasure_singleton]
  change ENNReal.ofReal (towerRow k _ 0) = _
  simp [towerRow, hm, show i < (k + 1) ^ 2 from hi]

/-! ### The probability of a path -/

/-- The discrete σ-algebra on the productions of a rule of the witness (the scoped instance of
`PricedGrammars.CountableSkeleton.ProductionSpace`, named at this skeleton). -/
instance instMeasurableSpaceProduction (R : Rule) : MeasurableSpace (skeleton.Production R) :=
  ProductionSpace.instMeasurableSpaceProduction skeleton R

/-- The row of the law at a rule is a probability measure on its productions. -/
instance instIsProbabilityMeasureProductionMeasure (R : Rule) :
    IsProbabilityMeasure (law.productionMeasure R) :=
  ProperLaw.isProbabilityMeasure_productionMeasure law R

theorem pathProb_climbPath (j m : ℕ) :
    pathProb (skeleton.killedRegion {Rule.hub}).mult law.productionMeasure (.climb j)
      (climbPath j m) = ENNReal.ofReal (1 / 2) ^ m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [climbPath.eq_2, pathProb_cons, measure_step_climb, ih, pow_succ']

theorem pathProb_towerRootAddress (k : ℕ) :
    pathProb (skeleton.killedRegion {Rule.hub}).mult law.productionMeasure .hub
      (towerRootAddress k) = ENNReal.ofReal ((1 - hubShare) / 2) * ENNReal.ofReal (1 / 2) ^ k *
        ENNReal.ofReal ((1 / 2) ^ height k) := by
  rw [towerRootAddress.eq_1, pathProb_append, pathProb_cons, measure_step_hub, pathProb_climbPath,
    typeAt_cons, typeAt_climbPath, zero_add, pathProb_cons, measure_step_enter, pathProb_nil,
    mul_one]

theorem pathProb_towerPath (k i : ℕ) (bs : List (Fin 2)) (h : i + bs.length ≤ height k) :
    pathProb (skeleton.killedRegion {Rule.hub}).mult law.productionMeasure (towerRule k i)
      (towerPath k i bs) = ENNReal.ofReal (3 / 4) ^ bs.length := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons] at h
    rw [towerPath.eq_2, pathProb_cons, measure_step_tower k i (by omega), ih (i + 1) (by omega),
      List.length_cons, pow_succ']

/-! ### The tower tops as events of the derivation tree -/

/-- The event that the root mark of the sample at the top rule `T_{k+1,(k+1)²}` is `⟨o⟩`. -/
def topEvent (k : ℕ) : Set (Sample skeleton.Production) :=
  {η | η [] (towerRule k (height k)) = (0 : Fin 2)}

/-- The event that the derivation from `o` enters the tower of `C_{k+1}`: the tower root is a node
of the piece cut at `o`. -/
def entryEvent (k : ℕ) : Set (Sample skeleton.Production) :=
  {ω | IsNode (skeleton.killedRegion {Rule.hub}).mult .hub ω (towerRootAddress k)}

/-- The event that the top of the tower of `C_{k+1}` reached along the bits `b` is a node of the
piece cut at `o` and writes `⟨o⟩`: an `o`-leaf of the `o`-block. -/
def topNodeEvent (k : ℕ) (b : Fin (height k) → Fin 2) : Set (Sample skeleton.Production) :=
  {ω | IsNode (skeleton.killedRegion {Rule.hub}).mult .hub ω (towerTopAddress k b) ∧
    shift (towerTopAddress k b) ω ∈ topEvent k}

theorem measurableSet_topEvent (k : ℕ) : MeasurableSet (topEvent k) :=
  ((measurable_pi_apply (towerRule k (height k))).comp (measurable_pi_apply []))
    (measurableSet_singleton _)

theorem measurableSet_topNodeEvent (k : ℕ) (b : Fin (height k) → Fin 2) :
    MeasurableSet (topNodeEvent k b) :=
  (filtration.le _ _ (measurableSet_isNode (measurableChildren_mult (G := skeleton.killedRegion
    {Rule.hub})) .hub (towerTopAddress k b))).inter
    (measurable_shift (towerTopAddress k b) (measurableSet_topEvent k))

theorem topNodeEvent_subset (k : ℕ) (b : Fin (height k) → Fin 2) :
    topNodeEvent k b ⊆ entryEvent k := fun _ hω =>
  isNode_of_isNode_append (by rw [← towerTopAddress]; exact hω.1)

theorem productionArrayLaw_topEvent (k : ℕ) :
    law.productionArrayLaw (topEvent k) = ENNReal.ofReal (1 / 2) := by
  have h1 := (measurePreserving_eval_infinitePi
    (fun _ : Address Rule => Measure.infinitePi law.productionMeasure) []).measure_preimage
      (((measurable_pi_apply (towerRule k (height k))) (measurableSet_singleton
        ((0 : Fin 2) : skeleton.Production (towerRule k (height k))))).nullMeasurableSet)
  have h2 := (measurePreserving_eval_infinitePi law.productionMeasure
    (towerRule k (height k))).measure_preimage
      (measurableSet_singleton ((0 : Fin 2) : skeleton.Production
        (towerRule k (height k)))).nullMeasurableSet
  rw [ProperLaw.productionArrayLaw, markArrayLaw, topEvent]
  refine (h1.trans h2).trans ?_
  rw [ProperLaw.productionMeasure_singleton]
  change ENNReal.ofReal (towerRow k _ 0) = _
  simp [towerRow]

theorem productionArrayLaw_entryEvent (k : ℕ) :
    law.productionArrayLaw (entryEvent k) = ENNReal.ofReal ((1 - hubShare) / 2) *
      ENNReal.ofReal (1 / 2) ^ k * ENNReal.ofReal ((1 / 2) ^ height k) := by
  have h := markArrayLaw_isNode_shift_mem (skeleton.killedRegion {Rule.hub}).mult
    law.productionMeasure (measurableChildren_mult (G := skeleton.killedRegion {Rule.hub})) .hub
    (towerRootAddress k) MeasurableSet.univ
  simp only [Set.mem_univ, and_true, measure_univ, mul_one] at h
  rw [ProperLaw.productionArrayLaw, entryEvent, h, pathProb_towerRootAddress]

theorem productionArrayLaw_topNodeEvent (k : ℕ) (b : Fin (height k) → Fin 2) :
    law.productionArrayLaw (topNodeEvent k b) = ENNReal.ofReal ((1 - hubShare) / 2) *
      ENNReal.ofReal (1 / 2) ^ k * ENNReal.ofReal ((1 / 2) ^ height k) *
        ENNReal.ofReal (3 / 4) ^ height k * ENNReal.ofReal (1 / 2) := by
  have h := markArrayLaw_isNode_shift_mem (skeleton.killedRegion {Rule.hub}).mult
    law.productionMeasure (measurableChildren_mult (G := skeleton.killedRegion {Rule.hub})) .hub
    (towerTopAddress k b) (measurableSet_topEvent k)
  rw [topNodeEvent, h, ← ProperLaw.productionArrayLaw, productionArrayLaw_topEvent, towerTopAddress,
    pathProb_append, pathProb_towerRootAddress, typeAt_towerRootAddress,
    pathProb_towerPath k 0 _ (by simp), List.length_ofFn]

/-! ### The leaf count and its second moment -/

/-- The number of tops of the tower of `C_{k+1}` that are `o`-leaves of the `o`-block. -/
def towerLeafCount (k : ℕ) (ω : Sample skeleton.Production) : ℝ≥0∞ :=
  ∑ b : Fin (height k) → Fin 2, (topNodeEvent k b).indicator 1 ω

theorem mult_top_hub (k : ℕ) :
    skeleton.mult (towerRule k (height k)) (0 : Fin 2) .hub = 1 := by
  simp

/-- **The tower tops are among the `o`-leaves of the `o`-block**: on every sample, the number of
tops of the tower of `C_{k+1}` that are `o`-leaves is at most the number of all `o`-leaves. Here the
skeleton is that of the tower witness. -/
theorem towerLeafCount_le_coreLeafCount (k : ℕ) (ω : Sample skeleton.Production) :
    towerLeafCount k ω ≤ skeleton.coreLeafCount {Rule.hub} .hub ω := by
  classical
  set S := Finset.univ.filter fun b : Fin (height k) → Fin 2 => ω ∈ topNodeEvent k b
  have hterm : ∀ b ∈ S, (1 : ℝ≥0∞) ≤ (skeleton.mult (typeAt .hub (towerTopAddress k b))
      (markAt .hub ω (towerTopAddress k b)) .hub : ℝ≥0∞) := fun b hb => by
    have hA := (Finset.mem_filter.1 hb).2.2
    simp only [topEvent, Set.mem_ofPred_eq, shift_apply, List.append_nil] at hA
    rw [markAt, typeAt_towerTopAddress, hA, mult_top_hub, Nat.cast_one]
  calc towerLeafCount k ω
      ≤ ∑ b ∈ S, (skeleton.mult (typeAt .hub (towerTopAddress k b))
          (markAt .hub ω (towerTopAddress k b)) .hub : ℝ≥0∞) := by
        rw [towerLeafCount, Finset.sum_filter]
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hb : ω ∈ topNodeEvent k b
        · rw [Set.indicator_of_mem hb, if_pos hb, Pi.one_apply]
          exact hterm b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
        · rw [Set.indicator_of_notMem hb, if_neg hb]
    _ = ∑ u ∈ S.image (towerTopAddress k),
          (skeleton.mult (typeAt .hub u) (markAt .hub ω u) .hub : ℝ≥0∞) :=
        (Finset.sum_image (f := fun u => (skeleton.mult (typeAt .hub u) (markAt .hub ω u) .hub :
          ℝ≥0∞)) fun b _ c _ h => towerTopAddress_injective k h).symm
    _ ≤ ∑ u ∈ generation (skeleton.killedRegion {Rule.hub}).mult (k + 2 + height k) .hub ω,
          (skeleton.mult (typeAt .hub u) (markAt .hub ω u) .hub : ℝ≥0∞) := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hu
        exact mem_generation.2 ⟨length_towerTopAddress k b, (Finset.mem_filter.1 hb).2.1⟩
    _ ≤ skeleton.coreLeafCount {Rule.hub} .hub ω := by
        rw [coreLeafCount_singleton]
        exact ENNReal.le_tsum (f := fun n => ∑ u ∈ generation
          (skeleton.killedRegion {Rule.hub}).mult n .hub ω,
          (skeleton.mult (typeAt .hub u) (markAt .hub ω u) .hub : ℝ≥0∞)) (k + 2 + height k)

/-- The lower bound `(1 − t)/8 · 2^{−k} · (9/8)^{(k+1)²}` on the second moment read at the tower of
`C_{k+1}`. Here `t` is the hub share `hubShare`. -/
def towerBound (k : ℕ) : ℝ := (1 - hubShare) / 8 * (1 / 2) ^ k * (9 / 8) ^ height k

theorem sq_towerMean (k : ℕ) :
    ((2 : ℝ) ^ height k * ((1 - hubShare) / 2 * (1 / 2) ^ k * (1 / 2) ^ height k *
      (3 / 4) ^ height k * (1 / 2))) ^ 2 =
      (1 - hubShare) / 2 * (1 / 2) ^ k * (1 / 2) ^ height k * towerBound k := by
  have h : ((2 : ℝ) ^ height k * (3 / 4) ^ height k) ^ 2 * (1 / 2) ^ height k =
      (9 / 8) ^ height k := by
    rw [← mul_pow, ← pow_mul, mul_comm (height k) 2, pow_mul, ← mul_pow]
    norm_num
  unfold towerBound
  rw [← h]
  ring

/-- The lower bound `towerBound k` on the second moment of the number of `o`-leaves of the `o`-block
grows beyond every real number. -/
theorem exists_lt_towerBound (C : ℝ) : ∃ k, C < towerBound k := by
  have ht : 0 < 1 - hubShare := by linarith [hubShare_lt_one]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C / (1 - hubShare))
  refine ⟨max 11 n, ?_⟩
  set k := max 11 n
  have hk : 12 * (k + 1) ≤ height k := by
    have : 11 ≤ k := le_max_left _ _
    simp only [height]; nlinarith
  have h1 : (4 : ℝ) ^ (k + 1) ≤ (9 / 8) ^ height k := by
    calc (4 : ℝ) ^ (k + 1) ≤ ((9 / 8) ^ 12) ^ (k + 1) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (9 / 8) ^ (12 * (k + 1)) := by rw [pow_mul]
      _ ≤ (9 / 8) ^ height k := pow_le_pow_right₀ (by norm_num) hk
  have h2 : (n : ℝ) ≤ 2 ^ k := by
    have := (Nat.lt_two_pow_self (n := k)).le
    calc (n : ℝ) ≤ k := by exact_mod_cast le_max_right 11 n
      _ ≤ 2 ^ k := by exact_mod_cast this
  have h3 : (1 - hubShare) / 2 * 2 ^ k ≤ towerBound k := by
    unfold towerBound
    have hh : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (1 - hubShare) / 2 * 2 ^ k = (1 - hubShare) / 2 * 2 ^ k * ((1 / 2) ^ k * 2 ^ k) := by
          rw [hh, mul_one]
      _ = (1 - hubShare) / 8 * (1 / 2) ^ k * 4 ^ (k + 1) := by
          rw [pow_succ, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          ring
      _ ≤ _ := by gcongr
  have h4 : C < (1 - hubShare) / 2 * n := by
    rw [div_lt_iff₀ ht] at hn
    linarith
  calc C < (1 - hubShare) / 2 * n := h4
    _ ≤ (1 - hubShare) / 2 * 2 ^ k := by gcongr
    _ ≤ towerBound k := h3

/-- **The tower of `C_{k+1}` alone forces the second moment to be at least the bound**:
`𝔼[N²] ≥ (1 − t)/8 · 2^{−k} · (9/8)^{(k+1)²}` for the number `N` of `o`-leaves of the `o`-block, by
the Cauchy–Schwarz inequality on the event that the derivation enters that tower. Here the skeleton
and the law are those of the tower witness, and `t` is the hub share `hubShare`. -/
theorem ofReal_towerBound_le (k : ℕ) :
    ENNReal.ofReal (towerBound k) ≤
      ∫⁻ ω, skeleton.coreLeafCount {Rule.hub} .hub ω ^ 2 ∂law.productionArrayLaw := by
  have ht : 0 < 1 - hubShare := by linarith [hubShare_lt_one]
  set pB : ℝ := (1 - hubShare) / 2 * (1 / 2) ^ k * (1 / 2) ^ height k with hpB
  have hpB0 : 0 < pB := by positivity
  have hB : law.productionArrayLaw (entryEvent k) = ENNReal.ofReal pB := by
    rw [productionArrayLaw_entryEvent, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hA : ∀ b, law.productionArrayLaw (topNodeEvent k b) =
      ENNReal.ofReal (pB * (3 / 4) ^ height k * (1 / 2)) := fun b => by
    rw [productionArrayLaw_topNodeEvent, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have hmeasf : Measurable (towerLeafCount k) := by
    unfold towerLeafCount
    exact Finset.measurable_sum _ fun b _ =>
      measurable_one.indicator (measurableSet_topNodeEvent k b)
  have hmean : ∫⁻ ω, towerLeafCount k ω ∂law.productionArrayLaw =
      ENNReal.ofReal (2 ^ height k * (pB * (3 / 4) ^ height k * (1 / 2))) := by
    unfold towerLeafCount
    rw [lintegral_finsetSum _ fun b _ => measurable_one.indicator (measurableSet_topNodeEvent k b)]
    simp_rw [lintegral_indicator_one (measurableSet_topNodeEvent k _), hA]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ height k),
      ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hzero : ∀ ω ∉ entryEvent k, towerLeafCount k ω = 0 := fun ω hω =>
    Finset.sum_eq_zero fun b _ =>
      Set.indicator_of_notMem (fun h => hω (topNodeEvent_subset k b h)) _
  have hentry : MeasurableSet (entryEvent k) :=
    filtration.le _ _ (measurableSet_isNode (measurableChildren_mult (G := skeleton.killedRegion
      {Rule.hub})) .hub (towerRootAddress k))
  have hcs := sq_lintegral_le_measure_mul_lintegral_sq (μ := law.productionArrayLaw)
    hmeasf.aemeasurable hentry hzero
  have hsq := sq_towerMean k
  rw [← hpB] at hsq
  rw [hmean, hB, ← ENNReal.ofReal_pow (by positivity), hsq, ENNReal.ofReal_mul hpB0.le] at hcs
  have hmono : ∫⁻ ω, towerLeafCount k ω ^ 2 ∂law.productionArrayLaw ≤
      ∫⁻ ω, skeleton.coreLeafCount {Rule.hub} .hub ω ^ 2 ∂law.productionArrayLaw :=
    lintegral_mono fun ω => by gcongr; exact towerLeafCount_le_coreLeafCount k ω
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hpB0).ne' ENNReal.ofReal_ne_top).1
    (hcs.trans (by gcongr))

/-- **The number of `o`-leaves of the `o`-block has infinite second moment**: under the law of the
derivation tree from `o`, `𝔼[N²] = ∞` for the number `N` of `o`-leaves of the piece cut at `o`. Here
the skeleton and the law are those of the tower witness. -/
theorem lintegral_coreLeafCount_sq_eq_top :
    ∫⁻ ω, skeleton.coreLeafCount {Rule.hub} .hub ω ^ 2 ∂law.productionArrayLaw = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨k, hk⟩ := exists_lt_towerBound r
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (towerBound k) := ENNReal.ofReal_le_ofReal hk.le
    _ ≤ _ := ofReal_towerBound_le k

/-! ### The shape of the law -/

/-- **At most two references per production.** Here the skeleton is that of the tower witness. -/
theorem refsBoundedBy_two : skeleton.RefsBoundedBy 2 := by
  intro R p
  match R with
  | .hub =>
    change ((![Finsupp.single .hub 2, Finsupp.single (.climb 0) 1, 0] : Fin 3 → Rule →₀ ℕ)
      p).degree ≤ 2
    fin_cases p <;> simp
  | .climb k =>
    change ((![Finsupp.single (.climb (k + 1)) 1, Finsupp.single (.tower k 0) 1, 0] :
      Fin 3 → Rule →₀ ℕ) p).degree ≤ 2
    fin_cases p <;> simp
  | .tower k i =>
    change (skeleton.mult (.tower k i) p).degree ≤ 2
    simp only
    split_ifs <;> fin_cases p <;> simp

/-- **The one zero entry**: the terminal production of `C_1` has probability zero, and every other
production has positive probability. Here the skeleton and the law are those of the tower witness.
-/
theorem law_rows_eq_zero_iff (R : Rule) (p : skeleton.Production R) :
    law.rows R p = 0 ↔ R = .climb 0 ∧ HEq p (2 : Fin 3) := by
  have h1 := hubShare_lt_one
  have h2 := hubShare_pos
  match R with
  | .hub =>
    rw [law_rows_hub, ENNReal.ofReal_eq_zero]
    simp only [reduceCtorEq, false_and, iff_false, not_le]
    fin_cases p <;> simp [hubRow] <;> linarith
  | .climb k =>
    rw [law_rows_climb, ENNReal.ofReal_eq_zero]
    simp only [Rule.climb.injEq, heq_eq_eq]
    fin_cases p
    · simp [climbRow]
    · simp [climbRow]
    · simp only [climbRow, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, and_true]
      rcases k with _ | k
      · simp [height]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, iff_false, not_le, sub_pos]
        calc (1 / 2 : ℝ) ^ height (k + 1) ≤ (1 / 2) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ k + 1 + 1) 2))
          _ < 1 / 2 := by norm_num
  | .tower k i =>
    rw [law_rows_tower, ENNReal.ofReal_eq_zero]
    simp only [reduceCtorEq, false_and, iff_false, not_le]
    unfold towerRow
    split_ifs <;> fin_cases p <;> norm_num

/-- **The law is not strictly positive** (the terminal production of `C_1`). Here the law is that of
the tower witness. -/
theorem not_isPositiveLaw : ¬ IsPositiveLaw law := fun h =>
  (h (.climb 0) (2 : Fin 3)).ne' ((law_rows_eq_zero_iff _ _).2 ⟨rfl, HEq.rfl⟩)

end LightBlockTowerWitness

end CountableSkeleton

end PricedGrammars
