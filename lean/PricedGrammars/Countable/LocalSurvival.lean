/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
public import PricedGrammars.Countable.ComponentSystem
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.Analysis.ENNRealProductBounds
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Analysis.ENNRealUnionBound
import PricedGrammars.Classical.NonnegKernel.FirstEntranceRadius
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LinearComponentFinishing

/-!
# The local extinction probability; the open-block bit at local rate at most one

For a law `Q` on a countable skeleton, the local extinction probability `q(R, {o})`
(`localExtinctionProb`, read on the tree system: the probability that `o` is visited at finitely
many depths) is studied for a strictly positive law on a productive skeleton with irreducible
mean matrix. At local rate `ρ_loc ≤ 1` there is no unfinished mass on pieces with infinitely many
core-rule leaves at any finite set, and the law finishes iff it has no open block at a core rule
set — at any one of them. Unfinished mass at `{o}` forces the block growth rate to be at least one
and the block generating function to diverge at one. The criterion that local survival and
`ρ_loc > 1` are one condition, and what follows from it, are in
`PricedGrammars.Countable.LocalSurvivalIrreducible`.

## Main results

* `CountableSkeleton.localRate_eq_iSup_truncation`,
  `CountableSkeleton.one_lt_localRate_iff_exists_finset` — any rows, `M_Q` irreducible: `ρ_loc`
  is the supremum over finite sets `F` of the largest convergence norm of `M_Q` truncated to `F`.
* `CountableSkeleton.infiniteLeafUnfinishedMass_eq_zero_of_localRate_le_one`,
  `CountableSkeleton.hasOpenBlock_iff_exists_unfinishedMass_ne_zero` — a law, `M_Q` irreducible,
  `ρ_loc ≤ 1`, `V₀` finite: `em^∞_{V₀} = 0` on `V₀`, so the open-block bit is "unfinished mass on
  `V₀`".
* `CountableSkeleton.isFinishing_iff_not_hasOpenBlock`,
  `CountableSkeleton.hasOpenBlock_iff_hasOpenBlock`,
  `CountableSkeleton.exists_unfinishedMass_ne_zero_of_not_isFinishing` — a productive skeleton, a
  strictly positive law, `M_Q` irreducible, `ρ_loc ≤ 1`, `V₀` a core rule set: finishing iff no open
  block at `V₀`; the bit is the same at any two core rule sets; a law that does not finish has
  unfinished mass at every core rule set.
* `CountableSkeleton.isCell3_iff_not_hasOpenBlock`, `CountableSkeleton.isCell4_iff_hasOpenBlock`,
  `CountableSkeleton.isCell5_iff_not_hasOpenBlock`, `CountableSkeleton.isCell6_iff_hasOpenBlock` —
  on the same hypotheses, given the global rates of the cell, the cell is read by the open-block
  bit.
* `CountableSkeleton.evalENNReal_tabooRowSumSeries_one_eq_top`,
  `CountableSkeleton.one_le_blockGrowthRate` — a law, no irreducibility: `em_{{o}}(o) ≠ 0` forces
  `bg_o(1) = ∞` and `ρ_blk(o) ≥ 1`.
* Tree-system facts used throughout, for a law: the avoidance vector is a fixed point of the tree
  system with the set killed (`CountableSkeleton.avoidanceMap_avoidanceVector`), the local
  extinction probability is a fixed point of the tree system
  (`CountableSkeleton.generatingMap_localExtinctionProb`) lying below every supersolution above
  the avoidance vector (`CountableSkeleton.localExtinctionProb_le_of_generatingMap_le`), and
  `q(·, A) + q(·, B) − 1 ≤ q(·, A ∪ B)` (`CountableSkeleton.localExtinctionProb_add_tsub_one_le`).

## Modeling decisions

* **No law on infinite derivations.** Local extinction, the avoidance vector, the block split and
  the open-block bit are the built limit objects of `PricedGrammars.Countable.LawClasses` and
  `PricedGrammars.Countable.CoreRuleSet`; every statement here is about them. Their readings as
  probabilities of events of infinite derivations are not declarations.
* **Rates.** `ρ_loc` is `CountableSkeleton.localRate` (a convergence norm); the spectral radius of
  a finite sub-skeleton is read as the largest convergence norm of the truncated mean matrix.

## Scope

* The irreducibility of `M_Q` is used throughout the open-block statements and the cells.
* At `ρ_loc > 1` the open-block bit is not related to strong local survival (the cells 7s, 7n),
  to `q(R) < q(R, V₀)`, or across core rule sets: these need a zero-one law along generations of
  the process on infinite derivations, which is not built.
* `IsCell3` and `IsCell5` are read given their rate conditions; nothing here decides those.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.3.

## Tags

countable skeleton, local survival, local extinction, local rate, open block, core rule set,
renewal, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Monotone limits through the tree system -/

/-- **The tree system commutes with increasing limits**: for any row function and a monotone
sequence of functions, `T_Q(⨆ x_n) = ⨆ T_Q(x_n)`. -/
theorem generatingMap_iSup (Q : ∀ R, G.Production R → ℝ≥0∞) {x : ℕ → V → ℝ≥0∞}
    (hx : Monotone x) : G.generatingMap Q (⨆ n, x n) = ⨆ n, G.generatingMap Q (x n) := by
  funext R
  simp only [generatingMap_apply, iSup_apply, Finsupp.prod]
  have hmono : ∀ S k, Monotone fun n => x n S ^ k := fun S k m n hmn =>
    pow_le_pow_left' (hx hmn S) k
  simp_rw [ENNReal.iSup_pow]
  rw [← ENNReal.tsum_iSup_of_monotone fun p m n hmn => ?_]
  · refine tsum_congr fun p => ?_
    rw [ENNReal.prod_iSup_of_monotone _ fun S => hmono S _, ENNReal.mul_iSup]
  · exact mul_le_mul' le_rfl (Finset.prod_le_prod' fun S _ => hmono S _ hmn)

/-- **The tree system commutes with decreasing limits in `[0, 1]^V`**, for a row function whose
rows have total at most one (a law, or a law with mass removed). -/
theorem generatingMap_iInf {Q : ∀ R, G.Production R → ℝ≥0∞} (hQ : ∀ R, ∑' p, Q R p ≤ 1)
    {x : ℕ → V → ℝ≥0∞} (hx : Antitone x) (h1 : ∀ n, x n ≤ 1) :
    G.generatingMap Q (⨅ n, x n) = ⨅ n, G.generatingMap Q (x n) := by
  funext R
  simp only [generatingMap_apply, iInf_apply]
  have hprod : ∀ p : G.Production R, Antitone fun n => (G.mult R p).prod fun S k => x n S ^ k :=
    fun p m n hmn => by
      simp only [Finsupp.prod]
      exact Finset.prod_le_prod' fun S _ => pow_le_pow_left' (hx hmn S) _
  have hfin : ∑' p, Q R p * (G.mult R p).prod (fun S k => x 0 S ^ k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' p, Q R p * (G.mult R p).prod (fun S k => x 0 S ^ k)
        ≤ ∑' p, Q R p := ENNReal.tsum_le_tsum fun p =>
          mul_le_of_le_one_right' (Finset.prod_le_one' fun S _ => pow_le_one₀ zero_le (h1 0 S))
      _ ≤ 1 := hQ R
  rw [← ENNReal.tsum_iInf_of_antitone
    (f := fun p n => Q R p * (G.mult R p).prod fun S k => x n S ^ k)
    (fun p m n hmn => mul_le_mul' le_rfl (hprod p hmn)) hfin]
  refine tsum_congr fun p => ?_
  rw [Finsupp.prod_pow_iInf_of_antitone _ hx h1]
  have hQp : Q R p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum p).trans (hQ R))
  exact tendsto_nhds_unique (ENNReal.Tendsto.const_mul (tendsto_atTop_iInf (hprod p))
    (Or.inr hQp)) (tendsto_atTop_iInf fun m n hmn => mul_le_mul' le_rfl (hprod p hmn))

/-! ### The avoidance vector and the local extinction probability as fixed points -/

theorem avoidanceMap_iterate_le_one (Q : G.ProperLaw) (A : Set V) (n : ℕ) :
    (G.avoidanceMap Q.rows A)^[n] 1 ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro R
    rw [avoidanceMap_apply]
    split_ifs
    · exact zero_le
    · calc G.generatingMap Q.rows _ R ≤ G.generatingMap Q.rows 1 R :=
            (G.generatingMap Q.rows).monotone ih R
        _ = 1 := by rw [generatingMap_one]; rfl

theorem antitone_avoidanceMap_iterate (Q : G.ProperLaw) (A : Set V) :
    Antitone fun n => (G.avoidanceMap Q.rows A)^[n] 1 := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [Function.iterate_succ_apply]
  exact (G.avoidanceMap Q.rows A).monotone.iterate n (avoidanceMap_iterate_le_one Q A 1)

/-- **The avoidance vector is a fixed point of the tree system with the set killed**, for a
law. -/
theorem avoidanceMap_avoidanceVector (Q : G.ProperLaw) (A : Set V) :
    G.avoidanceMap Q.rows A (G.avoidanceVector Q.rows A) = G.avoidanceVector Q.rows A := by
  have hT := generatingMap_iInf (fun R => (Q.tsum_rows R).le) (antitone_avoidanceMap_iterate Q A)
    (avoidanceMap_iterate_le_one Q A)
  funext R
  rw [avoidanceMap_apply]
  split_ifs with hR
  · exact (avoidanceVector_of_mem Q.rows hR).symm
  · rw [avoidanceVector, hT]
    simp only [iInf_apply]
    refine le_antisymm (le_iInf fun n => ?_) (le_iInf fun n => (iInf_le _ (n + 1)).trans_eq ?_)
    · cases n with
      | zero =>
        refine (iInf_le _ 0).trans ?_
        rw [Function.iterate_zero_apply, generatingMap_one]
      | succ n =>
        refine (iInf_le _ n).trans_eq ?_
        rw [Function.iterate_succ_apply', avoidanceMap_apply, if_neg hR]
    · rw [Function.iterate_succ_apply', avoidanceMap_apply, if_neg hR]

/-- For a law, the avoidance vector lies below its image under the tree system. -/
theorem avoidanceVector_le_generatingMap (Q : G.ProperLaw) (A : Set V) :
    G.avoidanceVector Q.rows A ≤ G.generatingMap Q.rows (G.avoidanceVector Q.rows A) := by
  intro R
  conv_lhs => rw [← avoidanceMap_avoidanceVector Q A]
  rw [avoidanceMap_apply]
  split_ifs
  · exact zero_le
  · exact le_rfl

theorem monotone_generatingMap_iterate_avoidanceVector (Q : G.ProperLaw) (A : Set V) :
    Monotone fun n => (G.generatingMap Q.rows)^[n] (G.avoidanceVector Q.rows A) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ_apply]
  exact (G.generatingMap Q.rows).monotone.iterate n (avoidanceVector_le_generatingMap Q A)

theorem localExtinctionProb_eq_iSup (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V) :
    G.localExtinctionProb Q A = ⨆ n, (G.generatingMap Q)^[n] (G.avoidanceVector Q A) := by
  funext R
  rw [iSup_apply]
  rfl

/-- **The local extinction probability is a fixed point of the tree system**, for a law. -/
theorem generatingMap_localExtinctionProb (Q : G.ProperLaw) (A : Set V) :
    G.generatingMap Q.rows (G.localExtinctionProb Q.rows A) = G.localExtinctionProb Q.rows A := by
  rw [localExtinctionProb_eq_iSup,
    generatingMap_iSup _ (monotone_generatingMap_iterate_avoidanceVector Q A)]
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => ?_)
  · have h : G.generatingMap Q.rows ((G.generatingMap Q.rows)^[n] (G.avoidanceVector Q.rows A)) =
        (G.generatingMap Q.rows)^[n + 1] (G.avoidanceVector Q.rows A) :=
      (Function.iterate_succ_apply' _ _ _).symm
    rw [h]
    exact le_iSup (fun n => (G.generatingMap Q.rows)^[n] (G.avoidanceVector Q.rows A)) (n + 1)
  · refine (monotone_generatingMap_iterate_avoidanceVector Q A n.le_succ).trans ?_
    change (G.generatingMap Q.rows)^[n + 1] (G.avoidanceVector Q.rows A) ≤ _
    rw [Function.iterate_succ_apply']
    exact le_iSup (fun n => G.generatingMap Q.rows
      ((G.generatingMap Q.rows)^[n] (G.avoidanceVector Q.rows A))) n

/-- The avoidance vector lies below the local extinction probability. -/
theorem avoidanceVector_le_localExtinctionProb (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V) :
    G.avoidanceVector Q A ≤ G.localExtinctionProb Q A :=
  fun R => le_iSup (fun n => (G.generatingMap Q)^[n] (G.avoidanceVector Q A) R) 0

/-- **A supersolution above the avoidance vector bounds the local extinction probability**: for
any row function, if `T_Q z ≤ z` and `z` lies above the avoidance vector of `A`, then
`q(·, A) ≤ z`. -/
theorem localExtinctionProb_le_of_generatingMap_le (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V)
    {z : V → ℝ≥0∞} (hz : G.generatingMap Q z ≤ z) (ha : G.avoidanceVector Q A ≤ z) :
    G.localExtinctionProb Q A ≤ z := by
  have hit : ∀ n, (G.generatingMap Q)^[n] z ≤ z := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((G.generatingMap Q).monotone ih).trans hz
  intro R
  exact iSup_le fun n => (((G.generatingMap Q).monotone.iterate n ha).trans (hit n)) R

/-! ### A fixed point equal to one at a rule is one at every rule it reaches -/

/-- For a law and a fixed point `x ≤ 1` of the tree system, `x S = 1` forces `x T = 1` at every
rule `T` of a production of `S` of positive probability. -/
theorem eq_one_of_mem_support_of_generatingMap_eq (Q : G.ProperLaw) {x : V → ℝ≥0∞}
    (hx1 : x ≤ 1) (hfix : G.generatingMap Q.rows x = x) {S : V} (hS : x S = 1)
    {p : G.Production S} (hp : Q.rows S p ≠ 0) {T : V} (hT : T ∈ (G.mult S p).support) :
    x T = 1 := by
  classical
  have hπ1 : ∀ p' : G.Production S, ((G.mult S p').prod fun U k => x U ^ k) ≤ 1 := fun p' =>
    Finset.prod_le_one' fun U _ => pow_le_one₀ zero_le (hx1 U)
  have hsum : ∑' p', Q.rows S p' * (G.mult S p').prod (fun U k => x U ^ k) = 1 := by
    have h := congrFun hfix S
    rw [generatingMap_apply] at h
    exact h.trans hS
  have hπ : (G.mult S p).prod (fun U k => x U ^ k) = 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hπ1 p) hne
    have hQtop : Q.rows S p ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw S).coe_le_one p)
    have : ∑' p', Q.rows S p' * (G.mult S p').prod (fun U k => x U ^ k) < ∑' p', Q.rows S p' :=
      ENNReal.tsum_lt_tsum (i := p) (by rw [hsum]; exact ENNReal.one_ne_top)
        (fun p' => mul_le_of_le_one_right' (hπ1 p'))
        (by simpa using ENNReal.mul_lt_mul_right hp hQtop hlt)
    rw [hsum, Q.tsum_rows] at this
    exact lt_irrefl _ this
  have hpow : 1 ≤ x T ^ G.mult S p T := by
    rw [← hπ, Finsupp.prod, ← Finset.mul_prod_erase _ _ hT]
    exact mul_le_of_le_one_right' (Finset.prod_le_one' fun U _ => pow_le_one₀ zero_le (hx1 U))
  refine le_antisymm (hx1 T) (not_lt.mp fun hlt => ?_)
  exact absurd hpow (not_le.mpr (pow_lt_one₀ zero_le hlt (Finsupp.mem_support_iff.mp hT)))

/-- **A fixed point equal to one at `R` is one at every rule `R` reaches**, for a strictly
positive law and a fixed point `x ≤ 1` of the tree system. -/
theorem eq_one_of_reach_of_generatingMap_eq {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    {x : V → ℝ≥0∞} (hx1 : x ≤ 1) (hfix : G.generatingMap Q.rows x = x) {R T : V}
    (hRT : G.Reach R T) (hR : x R = 1) : x T = 1 := by
  induction hRT with
  | refl => exact hR
  | tail _ hST ih =>
    obtain ⟨p, hp⟩ := hST
    exact eq_one_of_mem_support_of_generatingMap_eq Q hx1 hfix ih (hQ _ p).ne'
      (Finsupp.mem_support_iff.2 hp)

/-! ### The union bound at a node -/

/-- The sum over the references of a production, as a series over all rules. -/
theorem tsum_mult_mul_eq_sum {R : V} (p : G.Production R) (y : V → ℝ≥0∞) :
    ∑' S, (G.mult R p S : ℝ≥0∞) * y S = ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y S :=
  tsum_eq_sum fun S hS => by simp [Finsupp.notMem_support_iff.1 hS]

/-- **The union bound at a node**: for a law and `x ≤ 1`,
`1 ≤ T_Q(x)(R) + (M_Q • (1 − x))(R)`. -/
theorem one_le_generatingMap_add_meanMatrix_smul (Q : G.ProperLaw) {x : V → ℝ≥0∞} (hx : x ≤ 1)
    (R : V) :
    1 ≤ G.generatingMap Q.rows x R + (G.meanMatrix Q.rows • fun S => 1 - x S) R := by
  rw [generatingMap_apply, meanMatrix_smul_apply, ← ENNReal.tsum_add]
  calc (1 : ℝ≥0∞) = ∑' p, Q.rows R p * 1 := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun p => by
        rw [← mul_add, ← tsum_mult_mul_eq_sum]
        exact mul_le_mul' le_rfl (Finsupp.one_le_prod_pow_add_tsum _ hx)

/-- **The strict union bound at a node**: for a strictly positive law and `x ≤ 1`, if a
production of `R` has at least two references, all at rules with `x < 1`, then
`1 < T_Q(x)(R) + (M_Q • (1 − x))(R)`. -/
theorem one_lt_generatingMap_add_meanMatrix_smul {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    {x : V → ℝ≥0∞} (hx : x ≤ 1) {R : V} (p : G.Production R)
    (hdeg : 2 ≤ (G.mult R p).degree) (hlt : ∀ S ∈ (G.mult R p).support, x S < 1) :
    1 < G.generatingMap Q.rows x R + (G.meanMatrix Q.rows • fun S => 1 - x S) R := by
  rw [generatingMap_apply, meanMatrix_smul_apply, ← ENNReal.tsum_add]
  have hQtop : Q.rows R p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one p)
  have hfin : ∑' p, Q.rows R p * 1 ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
    exact ENNReal.one_ne_top
  calc (1 : ℝ≥0∞) = ∑' p, Q.rows R p * 1 := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
    _ < _ := ENNReal.tsum_lt_tsum (i := p) hfin
        (fun p => by
          rw [← mul_add, ← tsum_mult_mul_eq_sum]
          exact mul_le_mul' le_rfl (Finsupp.one_le_prod_pow_add_tsum _ hx))
        (by
          rw [← mul_add, ← tsum_mult_mul_eq_sum]
          have h := ENNReal.mul_lt_mul_left (hQ R p).ne' hQtop
            (Finsupp.one_lt_prod_pow_add_tsum _ hx hdeg hlt)
          simpa [mul_comm] using h)

/-! ### Local extinction at a local rate at most one -/

/-- **Hitting a rule costs at most its first-entrance mean**: for a law and a rule `R ≠ o`, the
complement `1 − a_{{o}}(R)` of the avoidance vector is at most the expected number of first
`o`-nodes below an `R`-node, the potential of the taboo kernel at `o` applied to the column of
`o`. -/
theorem one_sub_avoidanceVector_le_potential (Q : G.ProperLaw) (o : V) {R : V} (hR : R ≠ o) :
    1 - G.avoidanceVector Q.rows {o} R ≤
      ((G.meanMatrix Q.rows).taboo {o}).potential
        (G.meanMatrix Q.rows • ({o} : Set V).indicator 1) R := by
  set K := G.meanMatrix Q.rows with hK
  set E := (K.taboo {o}).potential (K • ({o} : Set V).indicator 1) with hEdef
  have hE := NonnegKernel.potential_eq (K.taboo {o}) (K • ({o} : Set V).indicator 1)
  rw [← hEdef] at hE
  have key : ∀ n, ∀ T, T ≠ o → 1 - (G.avoidanceMap Q.rows {o})^[n] 1 T ≤ E T := by
    intro n
    induction n with
    | zero => intro T _; simp
    | succ n ih =>
      intro T hT
      set x := (G.avoidanceMap Q.rows {o})^[n] 1 with hx
      have hx1 : x ≤ 1 := avoidanceMap_iterate_le_one Q {o} n
      rw [Function.iterate_succ_apply', avoidanceMap_apply,
        if_neg (show T ∉ ({o} : Set V) from hT)]
      have hub := one_le_generatingMap_add_meanMatrix_smul Q hx1 T
      have hbd : (K • fun S => 1 - x S) T ≤ E T := by
        rw [hE, Pi.add_apply, NonnegKernel.smul_apply, NonnegKernel.smul_apply,
          NonnegKernel.smul_apply, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun S => ?_
        by_cases hS : S = o
        · subst hS
          simp only [Set.indicator_of_mem (Set.mem_singleton S), Pi.one_apply, mul_one,
            NonnegKernel.taboo_apply_of_mem K (Set.mem_singleton S), zero_mul, add_zero]
          exact mul_le_of_le_one_right' tsub_le_self
        · simp only [Set.indicator_of_notMem (show S ∉ ({o} : Set V) from hS), mul_zero,
            zero_add, NonnegKernel.taboo_apply_of_notMem K (show S ∉ ({o} : Set V) from hS)]
          exact mul_le_mul' le_rfl (ih S hS)
      exact tsub_le_iff_left.2 (hub.trans (add_le_add le_rfl hbd))
  have ha : G.avoidanceVector Q.rows {o} R = ⨅ n, (G.avoidanceMap Q.rows {o})^[n] 1 R := by
    rw [avoidanceVector, iInf_apply]
  rw [ha, ENNReal.sub_iInf]
  exact iSup_le fun n => key n R hR

/-- At a rule `o` of local rate at most one, the expected number of first returns to `o` is at
most one. -/
theorem potential_taboo_singleton_le_one (Q : ∀ R, G.Production R → ℝ≥0∞) {o : V}
    (hloc : G.localRate Q o ≤ 1) :
    ((G.meanMatrix Q).taboo {o}).potential (G.meanMatrix Q • ({o} : Set V).indicator 1) o ≤ 1 := by
  have h := potential_taboo_apply_eq_firstEntranceKernel_smul Q {o} ⟨o, rfl⟩
  simp only at h
  rw [h, NonnegKernel.smul_apply, tsum_eq_single (⟨o, rfl⟩ : ({o} : Set V))
    fun j hj => absurd (Subsingleton.elim j _) hj, mul_one,
    NonnegKernel.firstEntranceKernel_singleton_apply_self, ← firstReturnMass_eq]
  exact (firstReturnMass_le_one_iff_localRate_le_one Q o).2 hloc

/-- Where some rule is productive, some rule has a production with no reference. -/
theorem exists_mult_eq_zero_of_isProductive {R : V} (h : G.IsProductive R) :
    ∃ S, ∃ p : G.Production S, G.mult S p = 0 := by
  induction h with
  | @step T p _ ih =>
    by_cases h0 : G.mult T p = 0
    · exact ⟨T, p, h0⟩
    · obtain ⟨U, hU⟩ := Finsupp.support_nonempty_iff.2 h0
      exact ih U (Finsupp.mem_support_iff.1 hU)

/-! ### Local survival above local rate one -/

/-- For a row function with rows of total at most one and `x ≤ 1`, if a production of `R` of
nonzero mass references a rule `S` with `x S < 1`, then `T_Q(x)(R) < 1`. -/
theorem generatingMap_lt_one {Q : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (hQ : ∑' p, Q R p ≤ 1) {x : V → ℝ≥0∞} (hx : x ≤ 1) {S : V} {p : G.Production R}
    (hp0 : Q R p ≠ 0) (hp : G.mult R p S ≠ 0) (hS : x S < 1) :
    G.generatingMap Q x R < 1 := by
  classical
  have hπ1 : ∀ p' : G.Production R, ((G.mult R p').prod fun U k => x U ^ k) ≤ 1 := fun p' =>
    Finset.prod_le_one' fun U _ => pow_le_one₀ zero_le (hx U)
  have hπ : ((G.mult R p).prod fun U k => x U ^ k) < 1 := by
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.2 hp)]
    calc x S ^ G.mult R p S * ∏ U ∈ (G.mult R p).support.erase S, x U ^ G.mult R p U
        ≤ x S ^ G.mult R p S :=
          mul_le_of_le_one_right' (Finset.prod_le_one' fun U _ => pow_le_one₀ zero_le (hx U))
      _ < 1 := pow_lt_one₀ zero_le hS hp
  have hQtop : Q R p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum p).trans hQ)
  rw [generatingMap_apply]
  refine lt_of_lt_of_le (ENNReal.tsum_lt_tsum (i := p) ?_
    (fun p' => mul_le_of_le_one_right' (hπ1 p')) ?_) hQ
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.tsum_le_tsum fun p' => mul_le_of_le_one_right' (hπ1 p')).trans hQ)
  · have h := ENNReal.mul_lt_mul_left hp0 hQtop hπ
    simpa [mul_comm] using h

/-- **A rule that reaches `o` avoids it with probability below one**: for a strictly positive
law, `a_{{o}}(R) < 1` at every rule `R` that reaches `o`. -/
theorem avoidanceVector_lt_one_of_reach {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {R o : V}
    (h : G.Reach R o) : G.avoidanceVector Q.rows {o} R < 1 := by
  have hfix := avoidanceMap_avoidanceVector Q {o}
  have ha1 := avoidanceVector_le_one Q.rows ({o} : Set V)
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [avoidanceVector_of_mem Q.rows (Set.mem_singleton o)]; exact zero_lt_one
  | @head T U hTU _ ih =>
    by_cases hT : T = o
    · subst hT
      rw [avoidanceVector_of_mem Q.rows (Set.mem_singleton T)]
      exact zero_lt_one
    · obtain ⟨p, hp⟩ := hTU
      rw [← hfix, avoidanceMap_apply, if_neg (show T ∉ ({o} : Set V) from hT)]
      exact generatingMap_lt_one (Q.tsum_rows T).le ha1 (hQ T p).ne' hp ih

/-- On a finite set `F` of rules, the mean matrix of the law read on `F` is the restriction of the
mean matrix. -/
theorem meanMatrix_componentSkeleton (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V) :
    (G.componentSkeleton A).meanMatrix (fun R p => Q R.1 p) = (G.meanMatrix Q).restrict A := by
  funext R S
  rw [meanMatrix_apply, NonnegKernel.restrict_apply, meanMatrix_apply]
  exact tsum_congr fun p => by rw [componentSkeleton_mult_apply]

/-! ### The local criterion -/

/-- **The local rate is the supremum of the rates of the finite sub-skeletons**: for any row
function with `M_Q` irreducible, `ρ_loc(o)` is the supremum, over the finite sets `F` of rules,
of the largest convergence norm of the mean matrix truncated to `F` (the spectral radius of
`M_Q|_F`, with `∞` on a cycle through an infinite entry). -/
theorem localRate_eq_iSup_truncation {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hirr : (G.meanMatrix Q).IsIrreducible) (o : V) :
    G.localRate Q o = ⨆ F : Finset V, ⨆ R, ((G.meanMatrix Q).truncation F).convergenceNorm R := by
  rw [localRate_eq]
  refine le_antisymm ?_ (iSup₂_le fun F R => ?_)
  · rw [NonnegKernel.convergenceNorm_eq_iSup_truncation]
    exact iSup_mono fun F => le_iSup
      (fun R => ((G.meanMatrix Q).truncation F).convergenceNorm R) o
  · exact (NonnegKernel.convergenceNorm_mono (NonnegKernel.truncation_le _ F) R).trans_eq
      (hirr.convergenceNorm_eq R o)

/-- **Local rate above one is a finite sub-skeleton's rate above one**: for any row function with
`M_Q` irreducible, `ρ_loc(o) > 1` iff the mean matrix truncated to some finite set `F` of rules
has convergence norm above one at some rule. -/
theorem one_lt_localRate_iff_exists_finset {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hirr : (G.meanMatrix Q).IsIrreducible) (o : V) :
    1 < G.localRate Q o ↔
      ∃ F : Finset V, ∃ R, 1 < ((G.meanMatrix Q).truncation F).convergenceNorm R := by
  simp only [localRate_eq_iSup_truncation hirr o, lt_iSup_iff]

/-! ### The open-block bit at local rate at most one -/

/-- **No infinite-leaf unfinished mass at local rate at most one**: for a law with `M_Q`
irreducible and `ρ_loc ≤ 1`, at every finite set `V₀` of rules and every rule of `V₀`,
`em^∞_{V₀} = 0`. -/
theorem infiniteLeafUnfinishedMass_eq_zero_of_localRate_le_one {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hloc : G.localRate Q.rows o ≤ 1)
    (V₀ : Set V) [Finite V₀] {R : V} (hR : R ∈ V₀) :
    G.infiniteLeafUnfinishedMass Q.rows V₀ R = 0 := by
  have : Fintype V₀ := Fintype.ofFinite V₀
  refine infiniteLeafUnfinishedMass_eq_zero Q V₀ ?_
  have h := potential_taboo_apply_eq_firstEntranceKernel_smul Q.rows V₀ ⟨R, hR⟩
  simp only at h
  rw [h, NonnegKernel.smul_apply, tsum_fintype]
  have hfin : ∀ S : V₀, ((G.meanMatrix Q.rows).firstEntranceKernel V₀).convergenceNorm S ≠ ⊤ :=
    fun S => ne_top_of_le_ne_top ENNReal.one_ne_top
      ((convergenceNorm_firstEntranceKernel_le_one_iff hirr V₀ S o).2 hloc)
  have hent := (hirr.firstEntranceKernel V₀).apply_ne_top_of_convergenceNorm_ne_top hfin
  exact ENNReal.sum_ne_top.2 fun S _ => by rw [mul_one]; exact hent _ _

/-- **At local rate at most one the open-block bit is the unfinished mass**: for a law with `M_Q`
irreducible and `ρ_loc ≤ 1`, at a finite set `V₀`, some block at a rule of `V₀` fails to close
with finitely many core-rule leaves iff some rule of `V₀` has unfinished mass. -/
theorem hasOpenBlock_iff_exists_unfinishedMass_ne_zero {Q : G.ProperLaw}
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hloc : G.localRate Q.rows o ≤ 1)
    (V₀ : Set V) [Finite V₀] :
    G.HasOpenBlock Q.rows V₀ ↔ ∃ R ∈ V₀, G.unfinishedMass Q.rows V₀ R ≠ 0 := by
  refine exists_congr fun R => and_congr_right fun hR => ?_
  rw [← finiteLeafUnfinishedMass_add_infiniteLeafUnfinishedMass Q V₀ R,
    infiniteLeafUnfinishedMass_eq_zero_of_localRate_le_one hirr hloc V₀ hR, add_zero]

/-- **At local rate at most one, finishing is no open block at every core rule set**: on a
productive skeleton, for a strictly positive law with `M_Q` irreducible and `ρ_loc ≤ 1`, at every
core rule set `V₀` the law finishes iff it has no open block at `V₀`. -/
theorem isFinishing_iff_not_hasOpenBlock (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀) :
    G.IsFinishing Q.rows ↔ ¬ G.HasOpenBlock Q.rows V₀ := by
  have : Finite V₀ := hV₀.finite
  refine ⟨not_hasOpenBlock_of_isFinishing Q V₀, fun h => ?_⟩
  rw [hasOpenBlock_iff_exists_unfinishedMass_ne_zero hirr hloc V₀] at h
  simp only [not_exists, not_and, not_not] at h
  have hon := (extinctionVector_eq_one_on_iff hG hQ V₀).2
    ⟨fun R hR => (rowMass_eq_one_iff_unfinishedMass_eq_zero Q V₀ R).2 (h R hR), fun S =>
      (convergenceNorm_firstEntranceKernel_le_one_iff hirr V₀ S o).2 hloc⟩
  obtain ⟨R₀, hR₀⟩ := hV₀.2
  funext T
  exact extinctionVector_eq_one_of_reach hQ
    ((isIrreducible_meanMatrix_iff hQ).1 hirr R₀ T).to_reflTransGen (hon R₀ hR₀)

/-- **At local rate at most one the open-block bit does not depend on the core rule set**: on a
productive skeleton, for a strictly positive law with `M_Q` irreducible and `ρ_loc ≤ 1`. -/
theorem hasOpenBlock_iff_hasOpenBlock (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) {V₀ V₁ : Set V} (h₀ : IsCoreRuleSet V₀)
    (h₁ : IsCoreRuleSet V₁) : G.HasOpenBlock Q.rows V₀ ↔ G.HasOpenBlock Q.rows V₁ := by
  rw [← not_iff_not, ← isFinishing_iff_not_hasOpenBlock hG hQ hirr hloc h₀,
    ← isFinishing_iff_not_hasOpenBlock hG hQ hirr hloc h₁]

/-- **A law that survives at local rate at most one has unfinished mass at every core rule
set**: on a productive skeleton, for a strictly positive law with `M_Q` irreducible, `ρ_loc ≤ 1`
and `q ≢ 1`. -/
theorem exists_unfinishedMass_ne_zero_of_not_isFinishing (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) (hnf : ¬ G.IsFinishing Q.rows) {V₀ : Set V}
    (hV₀ : IsCoreRuleSet V₀) : ∃ R ∈ V₀, G.unfinishedMass Q.rows V₀ R ≠ 0 := by
  have : Finite V₀ := hV₀.finite
  rw [← hasOpenBlock_iff_exists_unfinishedMass_ne_zero hirr hloc V₀]
  by_contra h
  exact hnf ((isFinishing_iff_not_hasOpenBlock hG hQ hirr hloc hV₀).2 h)

/-! ### Finite sets of rules -/

/-- **The tree system and the union bound**: for a law and `x, y ≤ 1`,
`T_Q(x) + T_Q(y) − 1 ≤ T_Q(x + y − 1)` at every rule (truncated subtractions). -/
theorem generatingMap_add_tsub_one_le (Q : G.ProperLaw) {x y : V → ℝ≥0∞} (hx : x ≤ 1)
    (hy : y ≤ 1) (R : V) :
    G.generatingMap Q.rows x R + G.generatingMap Q.rows y R - 1 ≤
      G.generatingMap Q.rows (fun S => x S + y S - 1) R := by
  rw [generatingMap_apply, generatingMap_apply, generatingMap_apply, tsub_le_iff_right,
    ← ENNReal.tsum_add]
  calc ∑' p, (Q.rows R p * (G.mult R p).prod (fun S k => x S ^ k) +
        Q.rows R p * (G.mult R p).prod (fun S k => y S ^ k))
      ≤ ∑' p, (Q.rows R p * (G.mult R p).prod (fun S k => (x S + y S - 1) ^ k) +
          Q.rows R p) := ENNReal.tsum_le_tsum fun p => by
        rw [← mul_add, ← mul_add_one]
        exact mul_le_mul' le_rfl (tsub_le_iff_right.1 (Finsupp.prod_pow_add_tsub_one_le _ hx hy))
    _ = _ := by rw [ENNReal.tsum_add, Q.tsum_rows]

/-- **Avoiding a union**: for a law, `a_A + a_B − 1 ≤ a_{A ∪ B}` at every rule. -/
theorem avoidanceVector_add_tsub_one_le (Q : G.ProperLaw) (A B : Set V) (R : V) :
    G.avoidanceVector Q.rows A R + G.avoidanceVector Q.rows B R - 1 ≤
      G.avoidanceVector Q.rows (A ∪ B) R := by
  set z : V → ℝ≥0∞ :=
    fun S => G.avoidanceVector Q.rows A S + G.avoidanceVector Q.rows B S - 1 with hz
  have hA1 := avoidanceVector_le_one Q.rows A
  have hB1 := avoidanceVector_le_one Q.rows B
  have hit : ∀ n, z ≤ (G.avoidanceMap Q.rows (A ∪ B))^[n] 1 := by
    intro n
    induction n with
    | zero => exact fun S => tsub_le_iff_right.2 (add_le_add (hA1 S) (hB1 S))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro S
      rw [avoidanceMap_apply]
      split_ifs with hS
      · rcases hS with hS | hS
        · have h1 : G.avoidanceVector Q.rows B S ≤ 1 := hB1 S
          simp [hz, avoidanceVector_of_mem Q.rows hS, tsub_eq_zero_of_le h1]
        · have h1 : G.avoidanceVector Q.rows A S ≤ 1 := hA1 S
          simp [hz, avoidanceVector_of_mem Q.rows hS, tsub_eq_zero_of_le h1]
      · have hA := congrFun (avoidanceMap_avoidanceVector Q A) S
        have hB := congrFun (avoidanceMap_avoidanceVector Q B) S
        rw [avoidanceMap_apply, if_neg fun h => hS (Or.inl h)] at hA
        rw [avoidanceMap_apply, if_neg fun h => hS (Or.inr h)] at hB
        calc z S = G.generatingMap Q.rows (G.avoidanceVector Q.rows A) S +
              G.generatingMap Q.rows (G.avoidanceVector Q.rows B) S - 1 := by rw [hA, hB]
          _ ≤ G.generatingMap Q.rows z S := generatingMap_add_tsub_one_le Q hA1 hB1 S
          _ ≤ _ := (G.generatingMap Q.rows).monotone ih S
  have ha : G.avoidanceVector Q.rows (A ∪ B) R =
      ⨅ n, (G.avoidanceMap Q.rows (A ∪ B))^[n] 1 R := by
    rw [avoidanceVector, iInf_apply]
  rw [ha]
  exact le_iInf fun n => hit n R

/-- **Finitely many visits to a union**: for a law, `q(·, A) + q(·, B) − 1 ≤ q(·, A ∪ B)` at every
rule. -/
theorem localExtinctionProb_add_tsub_one_le (Q : G.ProperLaw) (A B : Set V) (R : V) :
    G.localExtinctionProb Q.rows A R + G.localExtinctionProb Q.rows B R - 1 ≤
      G.localExtinctionProb Q.rows (A ∪ B) R := by
  have hle1 : ∀ (C : Set V) n, (G.generatingMap Q.rows)^[n] (G.avoidanceVector Q.rows C) ≤ 1 :=
    fun C n => by
      rw [← Function.iterate_fixed (generatingMap_one Q) n]
      exact (G.generatingMap Q.rows).monotone.iterate n (avoidanceVector_le_one Q.rows C)
  have hit : ∀ n S, (G.generatingMap Q.rows)^[n] (G.avoidanceVector Q.rows A) S +
      (G.generatingMap Q.rows)^[n] (G.avoidanceVector Q.rows B) S - 1 ≤
      (G.generatingMap Q.rows)^[n] (G.avoidanceVector Q.rows (A ∪ B)) S := by
    intro n
    induction n with
    | zero => exact avoidanceVector_add_tsub_one_le Q A B
    | succ n ih =>
      intro S
      simp only [Function.iterate_succ_apply']
      exact (generatingMap_add_tsub_one_le Q (hle1 A n) (hle1 B n) S).trans
        ((G.generatingMap Q.rows).monotone ih S)
  have hmA := monotone_generatingMap_iterate_avoidanceVector Q A
  have hmB := monotone_generatingMap_iterate_avoidanceVector Q B
  simp only [localExtinctionProb]
  rw [ENNReal.iSup_add_iSup_of_monotone (fun m n h => hmA h R) (fun m n h => hmB h R),
    ENNReal.iSup_sub]
  exact iSup_mono fun n => hit n R

/-- **Cell 4 is the open-block bit at global rate one**: on a productive skeleton, for a strictly
positive law with `M_Q` irreducible, `ρ_loc ≤ 1` and a core rule set `V₀`, if the global rate is one
at every rule, the law is in cell 4 iff it has an open block at the core rule set `V₀`. -/
theorem isCell4_iff_hasOpenBlock (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hloc : G.localRate Q.rows o ≤ 1)
    {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀) (hglob : ∀ R, G.globalRate Q.rows R = 1) :
    G.IsCell4 Q.rows ↔ G.HasOpenBlock Q.rows V₀ := by
  rw [IsCell4, isFinishing_iff_not_hasOpenBlock hG hQ hirr hloc hV₀, not_not]
  exact and_iff_right hglob

/-- **Cell 3 is the closed-block bit at global rate one, not attained**: on a productive skeleton,
for a strictly positive law with `M_Q` irreducible, `ρ_loc ≤ 1` and a core rule set `V₀`, if at
every rule the global rate is one and not attained, the law is in cell 3 iff it has no open block at
the core rule set `V₀`. -/
theorem isCell3_iff_not_hasOpenBlock (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀)
    (hglob : ∀ R, G.globalRate Q.rows R = 1 ∧ ¬ G.IsGlobalRateAttained Q.rows R) :
    G.IsCell3 Q.rows ↔ ¬ G.HasOpenBlock Q.rows V₀ := by
  rw [IsCell3, isFinishing_iff_not_hasOpenBlock hG hQ hirr hloc hV₀]
  exact and_iff_right hglob

/-- **Cell 6 is the open-block bit above global rate one**: on a productive skeleton, for a strictly
positive law with `M_Q` irreducible, `ρ_loc ≤ 1` and a core rule set `V₀`, if the global rate
exceeds one at every rule, the law is in cell 6 iff it has an open block at the core rule set `V₀`.
-/
theorem isCell6_iff_hasOpenBlock (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hloc : G.localRate Q.rows o ≤ 1)
    {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀) (hglob : ∀ R, 1 < G.globalRate Q.rows R) :
    G.IsCell6 Q.rows ↔ G.HasOpenBlock Q.rows V₀ := by
  have hall : ∀ R, G.localRate Q.rows R ≤ 1 := fun R => by
    rwa [localRate_eq, hirr.convergenceNorm_eq R o, ← localRate_eq]
  rw [IsCell6, isFinishing_iff_not_hasOpenBlock hG hQ hirr hloc hV₀, not_not]
  exact ⟨fun h => h.2.1, fun h => ⟨hglob, h, hall⟩⟩

/-- **Cell 5 is the closed-block bit above global rate one**: on a productive skeleton, for a
strictly positive law with `M_Q` irreducible, `ρ_loc ≤ 1` and a core rule set `V₀`, if the global
rate exceeds one at every rule, the law is in cell 5 iff it has no open block at the core rule set
`V₀`. -/
theorem isCell5_iff_not_hasOpenBlock (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀)
    (hglob : ∀ R, 1 < G.globalRate Q.rows R) :
    G.IsCell5 Q.rows ↔ ¬ G.HasOpenBlock Q.rows V₀ := by
  rw [IsCell5, isFinishing_iff_not_hasOpenBlock hG hQ hirr hloc hV₀]
  exact and_iff_right hglob

/-! ### The block half is not a mean: unfinished mass forces block growth -/

/-- **The mass not finished by depth `m` is at most the mean generation size at depth `m`**: for
a law, `1 − T_Q^m(0)(R) ≤ (M_Q^m • 𝟙)(R)`. -/
theorem one_sub_generatingMap_iterate_zero_le (Q : G.ProperLaw) (m : ℕ) (R : V) :
    1 - (G.generatingMap Q.rows)^[m] 0 R ≤ (G.meanMatrix Q.rows ^ m • fun _ => (1 : ℝ≥0∞)) R := by
  induction m generalizing R with
  | zero => simp
  | succ m ih =>
    have hx1 : (G.generatingMap Q.rows)^[m] 0 ≤ 1 := by
      rw [← Function.iterate_fixed (generatingMap_one Q) m]
      exact (G.generatingMap Q.rows).monotone.iterate m zero_le
    rw [Function.iterate_succ_apply', (NonnegKernel.pow_succ_smul _ m _).2]
    refine tsub_le_iff_left.2 ((one_le_generatingMap_add_meanMatrix_smul Q hx1 R).trans
      (add_le_add le_rfl ?_))
    exact NonnegKernel.smul_mono_right _ (fun S => ih S) R

/-- **The unfinished mass is at most the mean number of non-`o` nodes at every depth** of the piece
at `R` cut at `o`: for a law, `em_{{o}}(R) ≤ ((M_Q)_{taboo o}^m • 𝟙)(R)`. -/
theorem unfinishedMass_singleton_le (Q : G.ProperLaw) (o : V) (m : ℕ) (R : V) :
    G.unfinishedMass Q.rows {o} R ≤
      ((G.meanMatrix Q.rows).taboo {o} ^ m • fun _ => (1 : ℝ≥0∞)) R := by
  have h := one_sub_generatingMap_iterate_zero_le (Q.toKilledRegion {o}) m R
  rw [ProperLaw.toKilledRegion_rows, meanMatrix_killedRegion] at h
  refine le_trans ?_ h
  rw [unfinishedMass, rowMass_eq_extinctionVector, extinctionVector_apply_eq_iSup]
  exact tsub_le_tsub_left (le_iSup (fun n => ((G.killedRegion {o}).generatingMap Q.rows)^[n] 0 R)
    m) 1

/-- **Unfinished mass makes the block generating function diverge at one**: for a law, if
`em_{{o}}(o) ≠ 0` then `bg_o(1) = ∞`. -/
theorem evalENNReal_tabooRowSumSeries_one_eq_top (Q : G.ProperLaw) {o : V}
    (h : G.unfinishedMass Q.rows {o} o ≠ 0) :
    PowerSeries.evalENNReal ((G.meanMatrix Q.rows).tabooRowSumSeries o) 1 = ⊤ := by
  rw [PowerSeries.evalENNReal_apply]
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero h).symm.le.trans
    (ENNReal.tsum_le_tsum fun m => ?_))
  rw [one_pow, mul_one, NonnegKernel.tabooRowSumSeries, PowerSeries.coeff_mk]
  exact unfinishedMass_singleton_le Q o m o

/-- **Unfinished mass forces block growth rate at least one**: for a law, if `em_{{o}}(o) ≠ 0`
then `ρ_blk(o) ≥ 1`. -/
theorem one_le_blockGrowthRate (Q : G.ProperLaw) {o : V}
    (h : G.unfinishedMass Q.rows {o} o ≠ 0) : 1 ≤ G.blockGrowthRate Q.rows o := by
  set c := G.unfinishedMass Q.rows {o} o with hc
  have hc1 : c ≤ 1 := tsub_le_self
  have hctop : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  have hlim : Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
    ENNReal.tendsto_rpow_one_div_nat h hctop
  rw [blockGrowthRate_eq, PowerSeries.coeffGrowthRate, ← hlim.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_) (by isBoundedDefault)
    (by isBoundedDefault)
  dsimp only
  rw [NonnegKernel.tabooRowSumSeries, PowerSeries.coeff_mk]
  exact ENNReal.rpow_le_rpow (unfinishedMass_singleton_le Q o n o) (by positivity)

end CountableSkeleton

end PricedGrammars

end
