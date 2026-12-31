/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.VaryingEnvironment
public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.EscapeEquation
import Mathlib.Algebra.Order.Ring.Star

/-!
# Chain grammars: finishing by the chain means

On a chain grammar (`CountableSkeleton.chain`: rules `R_0, R_1, …`, every production of `R_n`
referencing only `R_{n+1}`) a law is a Galton–Watson process in a varying environment: the number of
references of the production drawn at `R_n` is the number of children of an individual of generation
`n`. This module reads the extinction criterion by the means
(`VaryingGaltonWatson.extinctionVector_eq_one_iff`) on the chain. With at most `bd` references per
production and a stop floor (the terminal productions of every rule carry probability at least
`c > 0`), a law finishes from `R_n` iff `Σ_j (mn_n⋯mn_{n+j−1})⁻¹ = ∞`, where `mn_n` is the chain
mean. When the chain means are finite and converge to `mn_∞`, a limit below one gives finite
expected size from every rule; with at most `bd` references per production a limit above one gives
survival from every rule beyond some level.

## Main definitions

* `CountableSkeleton.HasStopFloor` — a stop floor: some `c > 0` below the terminal share of the
  law at every rule, on any countable skeleton.
* `CountableSkeleton.chainRefCountLaw` — the law of the number of references at `R_n`, the
  environment the chain reads.

## Main results

* `CountableSkeleton.chain_extinctionVector_eq_one_iff_tsum_inv_eq_top` — for a law with at most
  `bd` references per production and a stop floor: `q(R_n) = 1` iff `Σ_j (Π_{i<j} mn_{n+i})⁻¹ = ∞`.
* `CountableSkeleton.chain_extinctionVector_lt_one_of_tsum_inv_ne_top` — at most `bd` references per
  production only (no floor): a finite series gives `q(R_n) < 1`.
* `CountableSkeleton.chain_isFinishing_iff_forall_tsum_inv_eq_top` — at most `bd` references per
  production and a stop floor: the law finishes from every rule iff the series diverges from every
  rule; `CountableSkeleton.chain_isFinishing_iff_tsum_inv_eq_top` — adding that every chain mean is
  nonzero, iff it diverges from `R_0`.
* `CountableSkeleton.chain_hasFiniteExpectedSize_of_tendsto_lt_one` — any row function with
  finite chain means converging to a limit below one has finite expected size from every rule;
  `CountableSkeleton.chain_isSafeLaw_of_tendsto_lt_one` — a strictly positive such law is safe.
* `CountableSkeleton.chain_exists_extinctionVector_lt_one_of_tendsto_one_lt`,
  `CountableSkeleton.chain_not_isFinishing_of_tendsto_one_lt` — a law with at most `bd` references
  per production whose chain means converge to a limit above one survives from every rule beyond
  some level.
* `CountableSkeleton.chain_extinctionVector_eq`, `CountableSkeleton.mean_chainRefCountLaw` — the
  bridge: the tree total of a row function on the chain is the extinction vector of its
  environment of numbers of references, and the chain mean is the environment's mean.

## Modeling decisions

* **The environment of a chain** at `R_n` is the law of `k n p` under `Q(·|R_n)`:
  `chainRefCountLaw k Q n j = Σ_{p : k n p = j} Q(p|R_n)`. The tree system of the chain is the
  generating map of this environment, so the finishing probabilities of the law are the extinction
  vector of the environment (`chain_extinctionVector_eq`).
* **A stop floor** (`HasStopFloor`) is stated on every countable skeleton through the
  terminal share; on a chain the terminal share at `R_n` is the environment's probability of no
  child.
* **Values in `[0, ∞]`**: a vanishing mean product contributes `0⁻¹ = ∞` to the series.

## Scope

* "Finishes" at every rule and "the series diverges from `R_0`" agree only where the chain means do
  not vanish: a law whose row at `R_0` puts all its mass on terminal productions finishes from
  `R_0` (and its series from `R_0` diverges) while it may survive from `R_1`; the pointwise
  criterion holds without that hypothesis.
* The floor is needed for the divergent half (the pass/stop chain of
  `PassStopChainsWitness.survivingLaw` survives with a divergent series; it has no floor); the
  finite half and the two limit statements use boundedly many references per production (or finite
  means) only.
* Rows converging to an end row enter only through the convergence of the chain means; at a limit
  mean equal to one nothing is decided here (the witnesses of `ChainFinishingWitness` show both
  outcomes). The conditioned law of a surviving chain is not treated.

## References

* A. Agresti, *On the extinction times of varying and random environment branching processes*,
  J. Appl. Probab. 12 (1975).
* G. Kersting, *A unifying approach to branching processes in a varying environment*,
  J. Appl. Probab. 57 (2020).

## Tags

countable skeleton, chain grammar, varying environment, finishing probabilities, chain mean, stop
floor
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CountableSkeleton

/-- **A stop floor**: some `c > 0` lies below the terminal share of `Q` at every rule — from every
rule, a node stops with probability at least `c`. -/
def HasStopFloor {V : Type*} (G : CountableSkeleton V) (Q : ∀ R, G.Production R → ℝ≥0∞) :
    Prop :=
  ∃ c : ℝ≥0∞, 0 < c ∧ ∀ R, c ≤ G.terminalShare Q R

section Chain

variable {P : ℕ → Type u} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] {k : ∀ n, P n → ℕ}

variable (k) in
/-- **The law of the number of references of a chain** at `R_n`: `Σ_{p : k n p = j} Q(p|R_n)`, the
probability that the production at `R_n` references `R_{n+1}` exactly `j` times — the environment of
generation `n` when the chain is read as a branching process in a varying environment. -/
def chainRefCountLaw (Q : ∀ n, P n → ℝ≥0∞) (n j : ℕ) : ℝ≥0∞ :=
  ∑' p, if k n p = j then Q n p else 0

omit [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] in
theorem tsum_chainRefCountLaw_mul (Q : ∀ n, P n → ℝ≥0∞) (n : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑' j, chainRefCountLaw k Q n j * g j = ∑' p, Q n p * g (k n p) := by
  simp only [chainRefCountLaw, ← ENNReal.tsum_mul_right, ite_mul, zero_mul]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  rw [tsum_eq_single (k n p) fun j hj => if_neg (Ne.symm hj), if_pos rfl]

/-- The tree system of a chain is the generating map of its environment of numbers of references. -/
theorem chain_generatingMap_eq (Q : ∀ n, P n → ℝ≥0∞) :
    (chain P k).generatingMap Q = VaryingGaltonWatson.generatingMap (chainRefCountLaw k Q) := by
  ext s n
  rw [chain_generatingMap_apply, VaryingGaltonWatson.generatingMap_apply,
    VaryingGaltonWatson.genFun, tsum_chainRefCountLaw_mul]

/-- **The tree total of a chain is the extinction vector of its environment.** -/
theorem chain_extinctionVector_eq (Q : ∀ n, P n → ℝ≥0∞) :
    (chain P k).extinctionVector Q = VaryingGaltonWatson.extinctionVector (chainRefCountLaw k Q) :=
  congrArg OrderHom.lfp (chain_generatingMap_eq Q)

omit [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] in
/-- The mean of the environment of numbers of references is the chain mean. -/
theorem mean_chainRefCountLaw (Q : ∀ n, P n → ℝ≥0∞) (n : ℕ) :
    VaryingGaltonWatson.mean (chainRefCountLaw k Q) n = chainMean k Q n := by
  rw [VaryingGaltonWatson.mean, chainMean]
  simp_rw [mul_comm ((_ : ℕ) : ℝ≥0∞)]
  exact tsum_chainRefCountLaw_mul Q n fun j => (j : ℝ≥0∞)

theorem tsum_chainRefCountLaw (Q : (chain P k).ProperLaw) (n : ℕ) :
    ∑' j, chainRefCountLaw k Q.rows n j = 1 := by
  have := tsum_chainRefCountLaw_mul (k := k) Q.rows n fun _ => 1
  simp only [mul_one] at this
  rw [this, Q.tsum_rows n]

/-- The probability of no child under the environment of numbers of references is the terminal
share. -/
theorem chainRefCountLaw_zero (Q : ∀ n, P n → ℝ≥0∞) (n : ℕ) :
    chainRefCountLaw k Q n 0 = (chain P k).terminalShare Q n := by
  rw [chainRefCountLaw, terminalShare]
  refine Eq.trans (tsum_congr fun p => ?_)
    (_root_.tsum_subtype {p : P n | (chain P k).IsTerminal p} (Q n)).symm
  by_cases h : k n p = 0 <;> simp [Set.indicator, IsTerminal, h]

theorem chain_refsBoundedBy_iff {bd : ℕ} :
    (chain P k).RefsBoundedBy bd ↔ ∀ n p, k n p ≤ bd := by
  simp [RefsBoundedBy, refCount, Finsupp.degree_single]

theorem chainRefCountLaw_eq_zero {bd : ℕ} (hbd : (chain P k).RefsBoundedBy bd)
    (Q : ∀ n, P n → ℝ≥0∞) (n j : ℕ) (hj : bd < j) : chainRefCountLaw k Q n j = 0 :=
  ENNReal.tsum_eq_zero.mpr fun p =>
    if_neg fun h => absurd (chain_refsBoundedBy_iff.mp hbd n p) (by omega)

/-- With at most `bd` references per production, the chain mean of a law is at most `bd`. -/
theorem chainMean_le_of_refsBoundedBy {bd : ℕ} (hbd : (chain P k).RefsBoundedBy bd)
    (Q : (chain P k).ProperLaw) (n : ℕ) : chainMean k Q.rows n ≤ bd :=
  calc chainMean k Q.rows n ≤ ∑' p, Q.rows n p * bd :=
        ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl
          (by exact_mod_cast chain_refsBoundedBy_iff.mp hbd n p)
    _ = bd := by rw [ENNReal.tsum_mul_right, Q.tsum_rows n, one_mul]

/-! ### The finishing criterion by the means -/

/-- **A finite series of inverse mean products gives survival**: for a law with at most `bd`
references per production, if `Σ_j (mn_n⋯mn_{n+j−1})⁻¹ < ∞` then `q(R_n) < 1`. No stop floor is
needed. -/
theorem chain_extinctionVector_lt_one_of_tsum_inv_ne_top {bd : ℕ}
    (Q : (chain P k).ProperLaw) (hbd : (chain P k).RefsBoundedBy bd) (n : ℕ)
    (hS : ∑' j, (∏ i ∈ range j, chainMean k Q.rows (n + i))⁻¹ ≠ ⊤) :
    (chain P k).extinctionVector Q.rows n < 1 := by
  rw [chain_extinctionVector_eq]
  refine VaryingGaltonWatson.extinctionVector_lt_one_of_tsum_ne_top (tsum_chainRefCountLaw Q)
    (chainRefCountLaw_eq_zero hbd Q.rows) n ?_
  simpa only [mean_chainRefCountLaw] using hS

/-- **Finishing by the means on a chain** (Agresti; Kersting): for a law with at most `bd`
references per production and a stop floor, `Q` finishes from `R_n` iff `Σ_j (mn_n⋯mn_{n+j−1})⁻¹ =
∞`. -/
theorem chain_extinctionVector_eq_one_iff_tsum_inv_eq_top {bd : ℕ}
    (Q : (chain P k).ProperLaw) (hbd : (chain P k).RefsBoundedBy bd)
    (hstop : (chain P k).HasStopFloor Q.rows) (n : ℕ) :
    (chain P k).extinctionVector Q.rows n = 1 ↔
      ∑' j, (∏ i ∈ range j, chainMean k Q.rows (n + i))⁻¹ = ⊤ := by
  obtain ⟨c, hc, hcR⟩ := hstop
  rw [chain_extinctionVector_eq]
  simp_rw [← mean_chainRefCountLaw (k := k) Q.rows]
  exact VaryingGaltonWatson.extinctionVector_eq_one_iff (tsum_chainRefCountLaw Q)
    (chainRefCountLaw_eq_zero hbd Q.rows) hc
    (fun m => (chainRefCountLaw_zero Q.rows m).symm ▸ hcR m) n

/-- **Finishing from every rule**: for a law with at most `bd` references per production and a stop
floor, `Q` finishes iff the series of inverse mean products diverges from every rule. -/
theorem chain_isFinishing_iff_forall_tsum_inv_eq_top {bd : ℕ}
    (Q : (chain P k).ProperLaw) (hbd : (chain P k).RefsBoundedBy bd)
    (hstop : (chain P k).HasStopFloor Q.rows) :
    (chain P k).IsFinishing Q.rows ↔
      ∀ n, ∑' j, (∏ i ∈ range j, chainMean k Q.rows (n + i))⁻¹ = ⊤ := by
  rw [IsFinishing, funext_iff]
  exact forall_congr' fun n => chain_extinctionVector_eq_one_iff_tsum_inv_eq_top Q hbd hstop n

/-- **Finishing read from the start**: for a law with at most `bd` references per production, a stop
floor and no vanishing chain mean, `Q` finishes iff `Σ_j (mn_0⋯mn_{j−1})⁻¹ = ∞`. -/
theorem chain_isFinishing_iff_tsum_inv_eq_top {bd : ℕ}
    (Q : (chain P k).ProperLaw) (hbd : (chain P k).RefsBoundedBy bd)
    (hstop : (chain P k).HasStopFloor Q.rows) (hpos : ∀ n, chainMean k Q.rows n ≠ 0) :
    (chain P k).IsFinishing Q.rows ↔
      ∑' j, (∏ i ∈ range j, chainMean k Q.rows i)⁻¹ = ⊤ := by
  rw [chain_isFinishing_iff_forall_tsum_inv_eq_top Q hbd hstop]
  refine ⟨fun h => by simpa using h 0, fun h n => ?_⟩
  have hfin : ∀ i, chainMean k Q.rows i ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top bd) (chainMean_le_of_refsBoundedBy hbd Q i)
  set a := ∏ i ∈ range n, chainMean k Q.rows i
  have ha0 : a ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hpos i
  have hatop : a ≠ ⊤ := ENNReal.prod_ne_top fun i _ => hfin i
  have hsplit := (ENNReal.summable (f := fun j => (∏ i ∈ range (j + n),
    chainMean k Q.rows i)⁻¹)).sum_add_tsum_nat_add'
      (f := fun j => (∏ i ∈ range j, chainMean k Q.rows i)⁻¹)
  have hhead : ∑ j ∈ range n, (∏ i ∈ range j, chainMean k Q.rows i)⁻¹ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => ENNReal.inv_ne_top.mpr
      (prod_ne_zero_iff.mpr fun i _ => hpos i)
  have htail : ∀ j, (∏ i ∈ range (j + n), chainMean k Q.rows i)⁻¹ =
      a⁻¹ * (∏ i ∈ range j, chainMean k Q.rows (n + i))⁻¹ := fun j => by
    rw [add_comm j n, prod_range_add, ENNReal.mul_inv (Or.inl ha0) (Or.inl hatop)]
  simp_rw [htail, ENNReal.tsum_mul_left] at hsplit
  by_contra hne
  rw [h] at hsplit
  exact (ENNReal.add_ne_top.mpr ⟨hhead, ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha0) hne⟩)
    hsplit

/-! ### Chain means converging to a limit -/

/-- **A limit mean below one gives finite expected size**: for any row function on a chain with
finite chain means converging to `L < 1`, the expected size is finite from every rule. -/
theorem chain_hasFiniteExpectedSize_of_tendsto_lt_one (Q : ∀ n, P n → ℝ≥0∞)
    (hfin : ∀ n, chainMean k Q n ≠ ⊤) {L : ℝ≥0∞}
    (hL : Tendsto (chainMean k Q) atTop (𝓝 L)) (hL1 : L < 1) :
    (chain P k).HasFiniteExpectedSize Q := by
  obtain ⟨θ, hθ0, hLθ, hθ1⟩ := ENNReal.lt_iff_exists_real_btwn.mp hL1
  rw [ENNReal.ofReal_lt_one] at hθ1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hL.eventually (gt_mem_nhds hLθ))
  intro n
  rw [chain_expectedSize_apply]
  set f : ℕ → ℝ := fun j => ∏ i ∈ range j, (chainMean k Q (n + i)).toReal
  have hf0 : ∀ j, 0 ≤ f j := fun j => prod_nonneg fun i _ => ENNReal.toReal_nonneg
  have hterm : ∀ j, ∏ i ∈ range j, chainMean k Q (n + i) = ENNReal.ofReal (f j) := fun j => by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => ENNReal.toReal_nonneg]
    exact prod_congr rfl fun i _ => (ENNReal.ofReal_toReal (hfin _)).symm
  have hsum : Summable f := by
    refine summable_of_ratio_norm_eventually_le hθ1 (eventually_atTop.mpr ⟨N, fun j hj => ?_⟩)
    simp only [f, prod_range_succ, Real.norm_eq_abs, abs_of_nonneg (hf0 _),
      abs_of_nonneg (mul_nonneg (hf0 j) ENNReal.toReal_nonneg)]
    rw [mul_comm θ]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal hθ0 (hN (n + j) (by omega)).le) (hf0 j)
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hsum]
  exact ENNReal.ofReal_ne_top

/-- **A strictly positive law whose chain means are finite and converge below one is safe**. -/
theorem chain_isSafeLaw_of_tendsto_lt_one (Q : (chain P k).ProperLaw) (hpos : IsPositiveLaw Q)
    (hfin : ∀ n, chainMean k Q.rows n ≠ ⊤) {L : ℝ≥0∞}
    (hL : Tendsto (chainMean k Q.rows) atTop (𝓝 L)) (hL1 : L < 1) : (chain P k).IsSafeLaw Q :=
  ⟨hpos, chain_hasFiniteExpectedSize_of_tendsto_lt_one Q.rows hfin hL hL1⟩

/-- **A limit mean above one gives survival beyond some level**: for a law with at most `bd`
references per production whose chain means converge to `L > 1`, `q(R_n) < 1` at every rule from
some level on. -/
theorem chain_exists_extinctionVector_lt_one_of_tendsto_one_lt {bd : ℕ}
    (Q : (chain P k).ProperLaw) (hbd : (chain P k).RefsBoundedBy bd) {L : ℝ≥0∞}
    (hL : Tendsto (chainMean k Q.rows) atTop (𝓝 L)) (hL1 : 1 < L) :
    ∃ N, ∀ n, N ≤ n → (chain P k).extinctionVector Q.rows n < 1 := by
  obtain ⟨θ, hθ1, hθL⟩ := exists_between hL1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hL.eventually (lt_mem_nhds hθL))
  refine ⟨N, fun n hn => chain_extinctionVector_lt_one_of_tsum_inv_ne_top Q hbd n ?_⟩
  have hθ0 : θ ≠ 0 := (zero_lt_one.trans hθ1).ne'
  have hle : ∀ j, (∏ i ∈ range j, chainMean k Q.rows (n + i))⁻¹ ≤ θ⁻¹ ^ j := fun j => by
    rw [← ENNReal.inv_pow]
    refine ENNReal.inv_le_inv.mpr ?_
    have := Finset.pow_card_le_prod (range j) (fun i => chainMean k Q.rows (n + i)) θ
      fun i _ => (hN (n + i) (by omega)).le
    simpa using this
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hθ1)).ne'

/-- **A limit mean above one gives survival**: a law with at most `bd` references per production
whose chain means converge to `L > 1` does not finish. -/
theorem chain_not_isFinishing_of_tendsto_one_lt {bd : ℕ}
    (Q : (chain P k).ProperLaw) (hbd : (chain P k).RefsBoundedBy bd) {L : ℝ≥0∞}
    (hL : Tendsto (chainMean k Q.rows) atTop (𝓝 L)) (hL1 : 1 < L) :
    ¬ (chain P k).IsFinishing Q.rows := fun h => by
  obtain ⟨N, hN⟩ := chain_exists_extinctionVector_lt_one_of_tendsto_one_lt Q hbd hL hL1
  have := hN N le_rfl
  rw [show (chain P k).extinctionVector Q.rows N = 1 from congrFun h N] at this
  exact lt_irrefl _ this

end Chain

end CountableSkeleton

end PricedGrammars
