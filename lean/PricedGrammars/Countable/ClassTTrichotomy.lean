/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale
import PricedGrammars.Countable.ClassDStructure
import PricedGrammars.Countable.DialClassT
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.ThresholdSurvival

/-!
# Class T on a countable skeleton: the critical case and the additive martingale

For a proper law `Q` on a countable skeleton, read on the law of its derivation trees, finished or
not (`PricedGrammars.CountableSkeleton.ProperLaw.productionArrayLaw`), and a bounded Perron vector
`M_Q v = ρ v`, `0 < inf v ≤ sup v < ∞` of its mean matrix (T1), with T2 (boundedly many references
per production, or a bounded second moment `Σ_p Q(p|R)|p|²` of the number of references) and T3 (a
finishing floor `Q_R(height ≤ n) ≥ c > 0`): the Perron value one is exactly finishing at infinite
expected size; above one the derivation from every rule fails to finish with positive probability,
and the additive martingale `W_n = ⟨Z_n, v⟩ / ρ ^ n` converges in `L²` to a limit `W` of mean `v(R)`
that vanishes exactly on finishing. The critical step needs only a finite eigenvector `M_Q v = v`
bounded below and a floor on the finishing probabilities; a law with T1 and T3 is never in cell 4.

## Main results

* `PricedGrammars.CountableSkeleton.isFinishing_of_meanMatrix_smul_eq_self` — a finite
  `v ≥ a > 0` with `M_Q v = v` and some `c > 0` at most every finishing probability give
  finishing; no bounded `v`, no boundedly many references per production, no second moment.
* `PricedGrammars.CountableSkeleton.isFinishing_of_radius_eq_one` — T1 and T3 at `ρ = 1` give
  finishing.
* `CountableSkeleton.radius_eq_one_iff_extinctionVector_eq_one_and_expectedSize_eq_top`,
  `PricedGrammars.CountableSkeleton.radius_eq_one_iff_isFinishing_and_expectedSize_eq_top` — under
  T1, T2 and T3: `ρ = 1` iff the derivation finishes almost surely at infinite expected size, at
  one rule and at every rule (`[Nonempty V]` for the second).
* `PricedGrammars.CountableSkeleton.one_lt_radius_iff_extinctionVector_lt_one`,
  `PricedGrammars.CountableSkeleton.one_lt_radius_iff_forall_extinctionVector_lt_one` — under T1,
  T2 and T3: `ρ > 1` iff `q_R < 1`, at one rule and at every rule (`[Nonempty V]` for the second).
* `PricedGrammars.CountableSkeleton.exists_lintegral_sq_sum_mult_le` — T1 and T2 bound the second
  moment of the children's sum of `v` by `(ρ v(R))² + K v(R)`, `K < ∞`.
* `PricedGrammars.CountableSkeleton.tendsto_eLpNorm_sum_generation_div_sub_limitProcess_mult`,
  `PricedGrammars.CountableSkeleton.integral_limitProcess_sum_generation_div_mult`,
  `PricedGrammars.CountableSkeleton.limitProcess_sum_generation_div_eq_zero_ae_eq_extinct_mult` —
  under T1 with `ρ > 1` and T2: `W_n → W` in `L²`, `𝔼 W = v(R)`, and `{W = 0}` is the event of
  finishing up to a null set.
* `PricedGrammars.CountableSkeleton.not_isCell4_of_boundedPerronVector` — T1 and T3 exclude
  cell 4.
* Tools: `PricedGrammars.CountableSkeleton.heightMass_le_extinctionVector`,
  `PricedGrammars.CountableSkeleton.HasFinishingFloor.exists_le_extinctionVector`,
  `PricedGrammars.CountableSkeleton.hasBoundedRefCountSecondMoment_of_hasBoundedRefs`,
  `PricedGrammars.CountableSkeleton.radius_ne_top_of_boundedPerronVector` (T2 makes `ρ` finite).

## Modeling decisions

* Every statement reads the law: the derivation from `R` is the tree read from the production
  array from `R`, finishing is the event `MarkedGaltonWatson.Extinct G.mult R`, and the
  probability that the tree is finite is the finishing probability (`productionArrayLaw_extinct`).
  Nothing edits a row.
* The additive martingale is written out as in the general layer: `⟨Z_n, v⟩` is the sum of
  `v` over the nodes at depth `n`, computed in `[0, ∞]` and read in `ℝ` (finite because `v`
  is bounded and `ρ ∈ (1, ∞)`); `W` is its limit process for the filtration by depth.
* T1 is a `NonnegKernel.BoundedPerronVector` of the mean matrix; its value `ρ` lies in `[0, ∞]`,
  and T2 makes it finite at any rule. T3 enters only through the floor it puts on the finishing
  probabilities (`HasFinishingFloor.exists_le_extinctionVector`).
* Countably many rules (`[Countable V]`) is assumed wherever an event of infinitely many
  generations is read, as in the law of the derivation tree.

## Scope

* No hypothesis of finitely many productions at every rule, irreducibility, productivity or strict
  positivity is used. In the critical case T2 is used only for "finishing at infinite expected size
  implies `ρ = 1`", through "`ρ > 1` implies `q < 1`"; T3 is used only at `ρ = 1`; `sup v < ∞` is
  used only through T2's bounds and the expected size.
* Below `ρ = 1` (finite expected size) the trichotomy's first phase is not restated here.
* The variance of `W`, the Kesten–Stigum `L log L` theorem and the direction of `Z_n` are not
  covered.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.

## Tags

class T, bounded Perron vector, finishing floor, critical branching, additive martingale,
Harris's theorem, countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Floors and second moments -/

/-- The mass of the derivations of height at most `n` is at most the finishing probability. -/
theorem heightMass_le_extinctionVector (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (R : V) :
    G.heightMass Q n R ≤ G.extinctionVector Q R := by
  rw [heightMass_eq_iterate]
  have h : ∀ k, (⇑(G.generatingMap Q))^[k] 0 ≤ G.extinctionVector Q := by
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc G.generatingMap Q ((⇑(G.generatingMap Q))^[k] 0)
          ≤ G.generatingMap Q (G.extinctionVector Q) := (G.generatingMap Q).mono ih
        _ = G.extinctionVector Q := OrderHom.map_lfp _
  exact h n R

/-- **A finishing floor is a floor on the finishing probabilities**: under T3 some `c > 0` is at
most the finishing probability from every rule. -/
theorem HasFinishingFloor.exists_le_extinctionVector {Q : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.HasFinishingFloor Q) : ∃ c : ℝ≥0∞, 0 < c ∧ ∀ R, c ≤ G.extinctionVector Q R := by
  obtain ⟨n, c, hc, hn⟩ := h
  exact ⟨c, hc, fun R => (hn R).trans (heightMass_le_extinctionVector Q n R)⟩

/-- Boundedly many references per production give a bounded second moment of the number of
references, for a law. -/
theorem hasBoundedRefCountSecondMoment_of_hasBoundedRefs (Q : G.ProperLaw)
    (h : G.HasBoundedRefs) : G.HasBoundedRefCountSecondMoment Q.rows := by
  obtain ⟨bd, hbd⟩ := h
  refine ⟨bd ^ 2, fun R => ?_⟩
  calc ∑' p, Q.rows R p * (G.refCount p : ℝ≥0∞) ^ 2
      ≤ ∑' p, Q.rows R p * ((bd ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl ?_
        push_cast
        exact pow_le_pow_left₀ bot_le (by exact_mod_cast hbd R p) 2
    _ = ((bd ^ 2 : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]

/-- The children's sum of a vector bounded by `b` is at most `b` times the number of references. -/
theorem tsum_mult_mul_le {v : V → ℝ≥0∞} {b : ℝ≥0∞} (hb : ∀ S, v S ≤ b) {R : V}
    (p : G.Production R) : ∑' S, (G.mult R p S : ℝ≥0∞) * v S ≤ b * G.refCount p := by
  calc ∑' S, (G.mult R p S : ℝ≥0∞) * v S ≤ ∑' S, (G.mult R p S : ℝ≥0∞) * b :=
        ENNReal.tsum_le_tsum fun S => mul_le_mul' le_rfl (hb S)
    _ = b * G.refCount p := by
        rw [ENNReal.tsum_mul_right, Finsupp.tsum_natCast_eq_degree, mul_comm, refCount]

/-- **T1 and T2 give the second-moment bound of the additive martingale**: for a law whose mean
matrix has a bounded Perron vector `M_Q v = ρ v`, under boundedly many references per production or
a bounded second moment of the number of references, some finite `K` has `𝔼_R[(Σ_S c_p(S) v(S))²] ≤
(ρ v(R))² + K v(R)` at every rule (the variance of the children's sum of `v` is at most `K
v(R)`). -/
theorem exists_lintegral_sq_sum_mult_le (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ R, ∫⁻ x, (∑' S, (G.mult R x S : ℝ≥0∞) * P.vec S) ^ 2
      ∂Q.productionMeasure R ≤ (P.radius * P.vec R) ^ 2 + K * P.vec R := by
  obtain ⟨C, hC⟩ : G.HasBoundedRefCountSecondMoment Q.rows :=
    hT2.elim (hasBoundedRefCountSecondMoment_of_hasBoundedRefs Q) id
  obtain ⟨b, hb⟩ := P.upper
  obtain ⟨a, ha, hva⟩ := P.lower
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨(b : ℝ≥0∞) ^ 2 * C / a, ENNReal.div_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.coe_ne_top) ha0,
    fun R => ?_⟩
  rw [ProperLaw.lintegral_productionMeasure]
  calc ∑' p, Q.rows R p * (∑' S, (G.mult R p S : ℝ≥0∞) * P.vec S) ^ 2
      ≤ ∑' p, Q.rows R p * ((b : ℝ≥0∞) ^ 2 * (G.refCount p : ℝ≥0∞) ^ 2) := by
        refine ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ bot_le (tsum_mult_mul_le hb p) 2
    _ = (b : ℝ≥0∞) ^ 2 * ∑' p, Q.rows R p * (G.refCount p : ℝ≥0∞) ^ 2 := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun p => by ring
    _ ≤ (b : ℝ≥0∞) ^ 2 * C := mul_le_mul' le_rfl (hC R)
    _ = (b : ℝ≥0∞) ^ 2 * C / a * a := (ENNReal.div_mul_cancel ha0 ENNReal.coe_ne_top).symm
    _ ≤ (b : ℝ≥0∞) ^ 2 * C / a * P.vec R := mul_le_mul' le_rfl (hva R)
    _ ≤ (P.radius * P.vec R) ^ 2 + (b : ℝ≥0∞) ^ 2 * C / a * P.vec R := le_add_self

/-- **Under boundedly many references per production, or a bounded second moment of their number
(T2), the Perron value of a bounded Perron vector of a law's mean matrix is finite.** -/
theorem radius_ne_top_of_boundedPerronVector (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows) (R : V) :
    P.radius ≠ ⊤ := by
  obtain ⟨C, hC⟩ : G.HasBoundedRefCountSecondMoment Q.rows :=
    hT2.elim (hasBoundedRefCountSecondMoment_of_hasBoundedRefs Q) id
  obtain ⟨b, hb⟩ := P.upper
  obtain ⟨a, ha, hva⟩ := P.lower
  have hle : P.radius * a ≤ (b : ℝ≥0∞) * C := by
    calc P.radius * a ≤ P.radius * P.vec R := mul_le_mul' le_rfl (hva R)
      _ = (G.meanMatrix Q.rows • P.vec) R := by rw [P.eq]; rfl
      _ = ∑' p, Q.rows R p * ∑' S, (G.mult R p S : ℝ≥0∞) * P.vec S := by
          rw [meanMatrix_smul_apply]
          refine tsum_congr fun p => congrArg _ ?_
          exact (tsum_eq_sum fun S hS => by simp [Finsupp.notMem_support_iff.1 hS]).symm
      _ ≤ ∑' p, Q.rows R p * ((b : ℝ≥0∞) * (G.refCount p : ℝ≥0∞) ^ 2) := by
          refine ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl ?_
          refine (tsum_mult_mul_le hb p).trans (mul_le_mul' le_rfl ?_)
          rcases Nat.eq_zero_or_pos (G.refCount p) with h0 | hpos
          · simp [h0]
          · exact_mod_cast Nat.le_self_pow two_ne_zero _
      _ = (b : ℝ≥0∞) * ∑' p, Q.rows R p * (G.refCount p : ℝ≥0∞) ^ 2 := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun p => by ring
      _ ≤ (b : ℝ≥0∞) * C := mul_le_mul' le_rfl (hC R)
  intro htop
  rw [htop, ENNReal.top_mul (by exact_mod_cast ha.ne')] at hle
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top (top_le_iff.1 hle)

/-- The finishing probabilities of a law, as real probabilities of events of its production
array, are bounded below by a floor `c ≤ q`. -/
theorem toReal_le_measureReal_extinct (Q : G.ProperLaw) {c : ℝ≥0∞}
    (hc : ∀ S, c ≤ G.extinctionVector Q.rows S) (S : V) :
    c.toReal ≤ Q.productionArrayLaw.real (Extinct G.mult S) := by
  rw [measureReal_def, productionArrayLaw_extinct]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (extinctionVector_le_one Q S)) (hc S)

/-! ### The critical case -/

/-- **A critical law with an extinction floor finishes**: if the mean matrix of a law has a finite
eigenvector `M_Q v = v` with `0 < a ≤ v`, and some `c > 0` is at most the finishing probability
from every rule, then every derivation finishes. Neither boundedly many references per production, a
second moment nor a bounded `v` is used. -/
theorem isFinishing_of_meanMatrix_smul_eq_self [Countable V] (Q : G.ProperLaw) {v : V → ℝ≥0∞}
    (hv : G.meanMatrix Q.rows • v = v) (hvtop : ∀ S, v S ≠ ⊤) {a : ℝ≥0∞} (ha : 0 < a)
    (hva : ∀ S, a ≤ v S) {c : ℝ≥0∞} (hc : 0 < c) (hfloor : ∀ S, c ≤ G.extinctionVector Q.rows S) :
    G.IsFinishing Q.rows := by
  have hv' : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) • v = v :=
    by rw [meanMatrix_offspringLaw_mult]; exact hv
  funext R
  have hct : c ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hfloor R).trans (extinctionVector_le_one Q R))
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hct
  have h := ae_mem_extinct_of_eigen_one Q.productionMeasure measurableChildren_mult hv' hvtop ha
    hva hcpos (toReal_le_measureReal_extinct Q hfloor) R
  rw [Pi.one_apply, ← productionArrayLaw_extinct]
  exact (prob_compl_eq_zero_iff (measurableSet_extinct measurableChildren_mult R)).1
    (ae_iff.1 h)

/-- **Class T at Perron value one finishes**: under a bounded Perron vector of the mean matrix (T1)
and a finishing floor (T3), if the Perron value is one then every derivation finishes (T2 is not
used). -/
theorem isFinishing_of_radius_eq_one [Countable V] (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hT3 : G.HasFinishingFloor Q.rows)
    (h1 : P.radius = 1) : G.IsFinishing Q.rows := by
  obtain ⟨c, hc, hfloor⟩ := hT3.exists_le_extinctionVector
  obtain ⟨a, ha, hva⟩ := P.lower
  refine isFinishing_of_meanMatrix_smul_eq_self Q (v := P.vec) ?_ P.vec_ne_top
    (by exact_mod_cast ha) hva hc hfloor
  rw [P.eq, h1, one_smul]

/-- **Class T, the critical case, at one rule**: under a bounded Perron vector of the mean matrix
(T1), boundedly many references per production or a bounded second moment of their number (T2), and
a finishing floor (T3), the Perron value is one iff the derivation from `R` finishes almost surely
at infinite expected size. -/
theorem radius_eq_one_iff_extinctionVector_eq_one_and_expectedSize_eq_top [Countable V]
    (Q : G.ProperLaw) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows)
    (hT3 : G.HasFinishingFloor Q.rows) (R : V) :
    P.radius = 1 ↔ G.extinctionVector Q.rows R = 1 ∧ G.expectedSize Q.rows R = ⊤ := by
  constructor
  · intro h1
    refine ⟨congrFun (isFinishing_of_radius_eq_one Q P hT3 h1) R, ?_⟩
    by_contra hs
    exact absurd ((radius_lt_one_iff_expectedSize_ne_top P R).2 hs) (by rw [h1]; exact lt_irrefl 1)
  · rintro ⟨hq, hs⟩
    refine le_antisymm (not_lt.1 fun hgt => ?_) (not_lt.1 fun hlt => ?_)
    · exact absurd hq (extinctionVector_lt_one_of_boundedPerronVector Q P hgt hT2 R).ne
    · exact (radius_lt_one_iff_expectedSize_ne_top P R).1 hlt hs

/-- **Class T, the critical case** (the trichotomy's middle phase): under a bounded Perron vector of
the mean matrix (T1), boundedly many references per production or a bounded second moment of their
number (T2), and a finishing floor (T3), the Perron value is one iff every derivation finishes
almost surely and the expected size is infinite from every rule. -/
theorem radius_eq_one_iff_isFinishing_and_expectedSize_eq_top [Countable V] [Nonempty V]
    (Q : G.ProperLaw) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows)
    (hT3 : G.HasFinishingFloor Q.rows) :
    P.radius = 1 ↔ G.IsFinishing Q.rows ∧ ∀ R, G.expectedSize Q.rows R = ⊤ := by
  constructor
  · intro h1
    exact ⟨funext fun R =>
        ((radius_eq_one_iff_extinctionVector_eq_one_and_expectedSize_eq_top Q P hT2 hT3 R).1
          h1).1,
      fun R => ((radius_eq_one_iff_extinctionVector_eq_one_and_expectedSize_eq_top Q P hT2 hT3
        R).1 h1).2⟩
  · rintro ⟨hq, hs⟩
    obtain ⟨R⟩ := ‹Nonempty V›
    exact (radius_eq_one_iff_extinctionVector_eq_one_and_expectedSize_eq_top Q P hT2 hT3 R).2
      ⟨congrFun hq R, hs R⟩

/-! ### Above Perron value one -/

/-- **Class T, survival at one rule**: under a bounded Perron vector of the mean matrix (T1),
boundedly many references per production or a bounded second moment of their number (T2), and a
finishing floor (T3), the Perron value exceeds one iff the derivation from `R` fails to finish with
positive probability. T2 is used only for "if the Perron value exceeds one, then `q_R < 1`", T3 only
for the converse. -/
theorem one_lt_radius_iff_extinctionVector_lt_one [Countable V] (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows)
    (hT3 : G.HasFinishingFloor Q.rows) (R : V) :
    1 < P.radius ↔ G.extinctionVector Q.rows R < 1 := by
  refine ⟨fun h => extinctionVector_lt_one_of_boundedPerronVector Q P h hT2 R, fun hq => ?_⟩
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with hlt | h1
  · have hfin := isFinishing_of_hasFiniteExpectedSize Q
      fun S => (radius_lt_one_iff_expectedSize_ne_top P S).1 hlt
    exact absurd (congrFun hfin R) hq.ne
  · exact absurd (congrFun (isFinishing_of_radius_eq_one Q P hT3 h1) R) hq.ne

/-- **Class T, survival** (the trichotomy's upper phase): under a bounded Perron vector of the mean
matrix (T1), boundedly many references per production or a bounded second moment of their number
(T2), and a finishing floor (T3), the Perron value exceeds one iff `q_R < 1` at every rule. -/
theorem one_lt_radius_iff_forall_extinctionVector_lt_one [Countable V] [Nonempty V]
    (Q : G.ProperLaw) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows)
    (hT3 : G.HasFinishingFloor Q.rows) :
    1 < P.radius ↔ ∀ R, G.extinctionVector Q.rows R < 1 := by
  refine ⟨fun h R => (one_lt_radius_iff_extinctionVector_lt_one Q P hT2 hT3 R).1 h, fun h => ?_⟩
  obtain ⟨R⟩ := ‹Nonempty V›
  exact (one_lt_radius_iff_extinctionVector_lt_one Q P hT2 hT3 R).2 (h R)

/-- **Harris's theorem on the derivation tree, convergence in `L²`**: under a bounded Perron vector
of the mean matrix (T1) with Perron value `ρ > 1`, and boundedly many references per production or a
bounded second moment of their number (T2), the additive martingale `W_n = ⟨Z_n, v⟩ / ρ ^ n` of the
derivation from `R` converges in `L²` to its limit `W`. -/
theorem tendsto_eLpNorm_sum_generation_div_sub_limitProcess_mult [Countable V] (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (h1 : 1 < P.radius)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows) (R : V) :
    Tendsto (fun n => eLpNorm
      ((fun ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal) -
        filtration.limitProcess
          (fun n ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal)
          Q.productionArrayLaw) 2 Q.productionArrayLaw) atTop (𝓝 0) := by
  obtain ⟨K, hK, h2⟩ := exists_lintegral_sq_sum_mult_le Q P hT2
  have hv : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) • P.vec =
      P.radius • P.vec := by rw [meanMatrix_offspringLaw_mult]; exact P.eq
  exact MarkedGaltonWatson.tendsto_eLpNorm_sum_generation_div_sub_limitProcess Q.productionMeasure
    measurableChildren_mult hv P.vec_ne_top h2 hK h1
    (radius_ne_top_of_boundedPerronVector Q P hT2 R) R

/-- **Harris's theorem on the derivation tree, the mean of the limit**: under a bounded Perron
vector of the mean matrix (T1) with Perron value `ρ > 1`, and boundedly many references per
production or a bounded second moment of their number (T2), the limit `W` of the additive martingale
of the derivation from `R` has mean `v(R)`. -/
theorem integral_limitProcess_sum_generation_div_mult [Countable V] (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (h1 : 1 < P.radius)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows) (R : V) :
    ∫ ω, filtration.limitProcess
      (fun n ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal)
      Q.productionArrayLaw ω ∂Q.productionArrayLaw = (P.vec R).toReal := by
  obtain ⟨K, hK, h2⟩ := exists_lintegral_sq_sum_mult_le Q P hT2
  have hv : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) • P.vec =
      P.radius • P.vec := by rw [meanMatrix_offspringLaw_mult]; exact P.eq
  exact MarkedGaltonWatson.integral_limitProcess_sum_generation_div Q.productionMeasure
    measurableChildren_mult hv P.vec_ne_top h2 hK h1
    (radius_ne_top_of_boundedPerronVector Q P hT2 R) R

/-- **Harris's theorem on the derivation tree, the zero set of the limit**: under a bounded Perron
vector of the mean matrix (T1) with Perron value `ρ > 1`, and boundedly many references per
production or a bounded second moment of their number (T2), the limit `W` of the additive martingale
of the derivation from `R` vanishes exactly on the event that the derivation finishes, up to a null
set; no floor on the finishing probabilities is asked, and they may be zero. -/
theorem limitProcess_sum_generation_div_eq_zero_ae_eq_extinct_mult [Countable V]
    (Q : G.ProperLaw) (P : (G.meanMatrix Q.rows).BoundedPerronVector) (h1 : 1 < P.radius)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows) (R : V) :
    {ω | filtration.limitProcess
      (fun n ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal)
      Q.productionArrayLaw ω = 0} =ᵐ[Q.productionArrayLaw] (Extinct G.mult R : Set _) := by
  obtain ⟨K, hK, h2⟩ := exists_lintegral_sq_sum_mult_le Q P hT2
  obtain ⟨a, ha, hva⟩ := P.lower
  have hv : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) • P.vec =
      P.radius • P.vec := by rw [meanMatrix_offspringLaw_mult]; exact P.eq
  exact MarkedGaltonWatson.limitProcess_sum_generation_div_eq_zero_ae_eq_extinct
    Q.productionMeasure measurableChildren_mult hv P.vec_ne_top h2 hK h1
    (radius_ne_top_of_boundedPerronVector Q P hT2 R) (by exact_mod_cast ha) hva R

/-! ### The cells of class T -/

/-- **No law with T1 and T3 lies in cell 4**: a law whose mean matrix has a bounded Perron vector
and which has a finishing floor is never of global rate one without finishing; in particular
class D and class T exclude cell 4. -/
theorem not_isCell4_of_boundedPerronVector [Countable V] (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hT3 : G.HasFinishingFloor Q.rows) :
    ¬ G.IsCell4 Q.rows := by
  rintro ⟨hrate, hnf⟩
  apply hnf
  rcases isEmpty_or_nonempty V with hV | ⟨⟨R⟩⟩
  · exact funext fun R => isEmptyElim R
  · exact isFinishing_of_radius_eq_one Q P hT3
      ((globalRate_eq_radius_of_boundedPerronVector P R).symm.trans (hrate R))

end CountableSkeleton

end PricedGrammars
