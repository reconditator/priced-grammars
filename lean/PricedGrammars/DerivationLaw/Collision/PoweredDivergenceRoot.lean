/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.Classical.NonnegMatrix.AcyclicCoordinateClass
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.DerivationLaw.Census.PathClassIdentity
import PricedGrammars.DerivationLaw.Collision.PoweredComponentRadius
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Skeleton.ComponentShape

/-!
# The divergence criterion of the powered sums, read on a cyclic component

The powered sum `Y_β(s) = Σ_τ P(τ)^β` totals the `β`-th powers of the likelihoods of the complete
derivations from a rule. This file gives the criterion that decides, from the radius of the
powered transfer matrix on one cyclic component reachable from the start, that the sum diverges.

The route is the powered system the sum solves. Suppose the sum is finite everywhere the start
reaches, and write `u = Y_β − 1`, which is nonnegative there because the sum is one at order one
and does not rise with the order. Expanding the system and bounding a product of powers from below
by Bernoulli's inequality gives `u ≥ M_β·u + c` on the component, where `c(R) = Σ_p Q(p|R)^β − 1` is
nonnegative below order one and strictly positive at any rule with two productions. Pairing
against the left Perron vector of the block turns that into `(1 − ρ)·(w·u) ≥ w·c > 0`, so the
radius is strictly below one. Contrapositively: a radius at least one at an order in `[0, 1)`
forces the sum to diverge at that order, hence at every lower order, so the discovery exponent is
at least that order.

Where every production of every rule the start reaches carries at most one reference the criterion
is sharp: the powered system is then affine, its least solution is the Neumann solve of the block on
the reach, and that solve is finite as soon as the radius of every cyclic component of the reach is
below one. So, where a cycle is reachable from the start, the discovery exponent is exactly the
largest root of the components' radii.

## Main results

* `PoweredDivergence.poweredSum_eq_top_of_one_le_componentRadius` — the criterion: a cyclic
  component reachable from the start whose block radius is at least one at an order in `[0, 1)`
  makes the powered sum from the start infinite at that order.
* `PoweredDivergence.le_discoveryExponent_of_one_le_componentRadius` — the same reading on the
  discovery exponent.
* `PoweredDivergence.poweredSum_ne_top_of_componentRadius_lt_one` — where every production of the
  reach carries at most one reference, the powered sum from the start is finite at a nonnegative
  order as soon as the block on the reach has radius below one at that order.
* `PoweredDivergence.exists_componentOrder_eq_discoveryExponent` — the sharp reading where every
  production of the reach carries at most one reference and a cycle is reachable from the start:
  the discovery exponent is an order in `[0, 1]` at which the block radius of one reachable cyclic
  component is one; that it is the largest such order is
  `Skeleton.le_discoveryExponent_of_componentRadius_eq_one` below.
* `Skeleton.le_discoveryExponent_of_componentRadius_eq_one` — at the rows of a priced law on a
  skeleton, an order in `[0, 1]` at which a reachable cyclic component has
  block radius one is at most the discovery exponent; with the criterion
  (`PoweredDivergence.poweredSum_eq_top_of_lt`,
  `PoweredDivergence.le_discoveryExponent_of_one_le_componentRadius`,
  `PoweredDivergence.poweredSum_eq_top_of_one_le_componentRadius`), the domination of the powered
  transfer matrix by the mean matrix at orders at least one
  (`PoweredComponent.poweredMatrix_le_meanMatrix`), the unique order in `[0, 1]` at which each
  reachable cyclic component has block radius one
  (`PoweredComponent.existsUnique_componentRadius_eq_one`), and the sharp reading on the path class
  (`PoweredDivergence.exists_componentOrder_eq_discoveryExponent`).
* `PoweredDivergence.poweredSum_eq_top_of_lt_of_mem_Ioo`,
  `PoweredDivergence.le_discoveryExponent_of_mem_Ioo`,
  `PoweredDivergence.poweredSum_eq_top_of_one_lt_componentRadius` — a cyclic component below the
  start whose powered radius reaches one at an order in `(0, 1)` forces the divergence below it.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms or edits a law: the rows are drawn rows
  and every object is a function of them.
* **Divergence spreads back along the references** (an infinite powered sum at a rule makes the
  sum infinite at every rule that reaches it); that is another module's lemma,
  `PoweredDivergence.poweredSum_eq_top_of_reach` of `PoweredSystemFloor`, used here.
* **The criterion is stated at an order below one**, where the slack `c` is strictly positive at a
  rule with two productions; at order one the powered sum is one and the criterion is empty.
* **The component carries the criterion, not the reach.** One cyclic component reachable from the
  start is enough to force divergence; the sharp direction needs every component of the reach.
* **The sharp direction uses the least-solution property** of the powered sum, not a bijection
  between derivations and paths: a finite supersolution of the powered system dominates the sum,
  and where each production carries at most one reference the affine Neumann solve of the block is
  such a supersolution.

## Scope

The criterion and its sharp reading on the path class, at the rows of a priced law on a skeleton.
Nothing here decides the criterion where some production carries two or more references — whether
the criterion is sharp on such a shape is not addressed — and nothing is proved about the rate at
which the sums diverge, about the counting function, or about the pressure.

## Tags

powered sum, divergence, spectral radius, cyclic component, discovery exponent, path class
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace PoweredDivergence

open Skeleton Condensation PoweredComponent

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### An infinite powered sum spreads back along the references -/

/-! ### The slack of a row below order one -/

/-! ### The powered sums on the reach, read as real numbers -/

/-! ### The criterion -/

/-- **The divergence criterion.** A cyclic component reachable from the start whose block radius is
at least one at an order in `[0, 1)` makes the powered sum from the start infinite at that order.

Were it finite, the powered sums would be finite everywhere the start reaches, and their excess over
one would be a nonnegative vector the powered system pushes up by the powered transfer matrix plus
the strictly positive slack of the rows; pairing that against the left Perron vector of the block
would force the radius strictly below one. Here `Q` is drawn rows. -/
theorem poweredSum_eq_top_of_one_le_componentRadius {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G) {s
        : V}
    (hCs : ∃ R ∈ C, R ∈ Condensation.downClosure G s) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hrho : 1 ≤ componentRadius (G.poweredMatrix Q β) C) : G.poweredSum Q β s = ⊤ := by
  classical
  by_contra hne
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hMnn : ∀ i j, 0 ≤ G.poweredMatrix Q β i j :=
    SingleReferenceStrata.poweredMatrix_nonneg (fun R p => (hQpos R p).le) β
  have hCsub : ∀ T ∈ C, T ∈ Condensation.downClosure G s := by
    obtain ⟨R, hRC, hRs⟩ := hCs
    intro T hT
    by_cases hTR : T = R
    · subst hTR; exact hRs
    · have hRT : Condensation.ReachByStep G R T :=
        PoweredComponent.reach_of_mem_cycComponents hC hRC hT
      rw [Condensation.mem_downClosure]
      rcases (Condensation.mem_downClosure G s R).1 hRs with rfl | hsR
      · exact Or.inr hRT
      · exact Or.inr (hsR.trans hRT)
  have hfin : ∀ T ∈ Condensation.downClosure G s, G.poweredSum Q β T ≠ ⊤ := fun T hT =>
    poweredSum_ne_top_of_mem_downClosure hQ hβ0 hne hT
  obtain ⟨y, hy⟩ : ∃ y : V → ℝ, ∀ T, y T =
      if T ∈ Condensation.downClosure G s then (G.poweredSum Q β T).toReal else 1 :=
    ⟨_, fun T => rfl⟩
  have hy1 : ∀ T, 1 ≤ y T := by
    intro T
    rw [hy T]
    by_cases hT : T ∈ Condensation.downClosure G s
    · rw [if_pos hT, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono (hfin T hT) (one_le_poweredSum hQ hβ1.le T)
    · rw [if_neg hT]
  have hrec : ∀ T ∈ Condensation.downClosure G s,
      y T = ∑ p : G.Production T, Q T p ^ β * ∏ S : V, y S ^ G.mult T p S := by
    intro T hT
    have hstep := congrFun (BatchCollision.poweredStep_poweredSum Q hQp hβ0) T
    rw [G.poweredStep_apply Q β _] at hstep
    have hterms : ∀ p : G.Production T,
        ENNReal.ofReal (Q T p) ^ β * ∏ S : V, G.poweredSum Q β S ^ G.mult T p S ≠ ⊤ := by
      intro p
      refine ne_top_of_le_ne_top (hfin T hT) ?_
      rw [← hstep]
      exact Finset.single_le_sum (f := fun q : G.Production T =>
        ENNReal.ofReal (Q T q) ^ β * ∏ S : V, G.poweredSum Q β S ^ G.mult T q S)
        (fun q _ => bot_le) (Finset.mem_univ p)
    have htoReal := congrArg ENNReal.toReal hstep
    rw [ENNReal.toReal_sum fun p _ => hterms p] at htoReal
    rw [hy T, if_pos hT, ← htoReal]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (hQpos T p).le,
      ENNReal.toReal_prod]
    refine congrArg _ (Finset.prod_congr rfl fun S _ => ?_)
    rw [ENNReal.toReal_pow]
    by_cases hmult : G.mult T p S = 0
    · rw [hmult, pow_zero, pow_zero]
    · rw [hy S, if_pos (mem_downClosure_of_mult hT hmult)]
  have hu0 : ∀ T, 0 ≤ y T - 1 := fun T => by linarith [hy1 T]
  have hc0 : ∀ T, 0 ≤ (∑ p : G.Production T, Q T p ^ β) - 1 := fun T => by
    linarith [one_le_sum_rpow hQp hQpos hβ1.le T]
  have hswap : ∀ T : V, ∑ p : G.Production T, Q T p ^ β * ∑ S : V, (G.mult T p S : ℝ) * (y S - 1)
      = ∑ S : V, G.poweredMatrix Q β T S * (y S - 1) := by
    intro T
    simp only [Finset.mul_sum, poweredMatrix_apply, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have haff : ∀ T ∈ Condensation.downClosure G s,
      ((∑ p : G.Production T, Q T p ^ β) - 1) + ∑ S : V, G.poweredMatrix Q β T S * (y S - 1)
        ≤ y T - 1 := by
    intro T hT
    have hbern : ∀ p : G.Production T,
        1 + ∑ S : V, (G.mult T p S : ℝ) * (y S - 1) ≤ ∏ S : V, y S ^ G.mult T p S := by
      intro p
      have h := Finset.one_add_sum_mul_le_prod_pow (z := fun S : V => y S - 1) hu0
        (fun S : V => G.mult T p S)
      have heq : ∀ S : V, (1 : ℝ) + (y S - 1) = y S := fun S => by ring
      simpa only [heq] using h
    have hle : ∑ p : G.Production T, Q T p ^ β * (1 + ∑ S : V, (G.mult T p S : ℝ) * (y S - 1))
        ≤ ∑ p : G.Production T, Q T p ^ β * ∏ S : V, y S ^ G.mult T p S :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hbern p)
        (Real.rpow_nonneg (hQpos T p).le β)
    rw [← hrec T hT] at hle
    have hexp : ∑ p : G.Production T, Q T p ^ β * (1 + ∑ S : V, (G.mult T p S : ℝ) * (y S - 1))
        = (∑ p : G.Production T, Q T p ^ β) + ∑ S : V, G.poweredMatrix Q β T S * (y S - 1) := by
      rw [← hswap T]
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
    rw [hexp] at hle
    linarith
  obtain ⟨w, -, hwpos, hwzero, -, -, hweig, -, -⟩ :=
    PoweredComponent.exists_perron_pair_componentRadius hMnn
      (PoweredComponent.isClass_poweredMatrix hQpos β hC)
  have hwnn : ∀ T, 0 ≤ w T := by
    intro T
    by_cases hT : T ∈ C
    · exact (hwpos T hT).le
    · rw [hwzero T hT]
  have hcol : ∀ S : V, componentRadius (G.poweredMatrix Q β) C * w S
      ≤ ∑ T : V, w T * G.poweredMatrix Q β T S := by
    intro S
    by_cases hS : S ∈ C
    · have h := congrFun hweig S
      rw [Pi.smul_apply, smul_eq_mul] at h
      rw [← h, Matrix.vecMul, dotProduct]
      refine le_of_eq (Finset.sum_congr rfl fun T _ => ?_)
      by_cases hT : T ∈ C
      · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hT) (Finset.mem_coe.2 hS)]
      · rw [hwzero T hT, zero_mul, zero_mul]
    · rw [hwzero S hS, mul_zero]
      exact Finset.sum_nonneg fun T _ => mul_nonneg (hwnn T) (hMnn T S)
  have hstep1 : ∑ T : V, w T * (((∑ p : G.Production T, Q T p ^ β) - 1)
      + ∑ S : V, G.poweredMatrix Q β T S * (y S - 1)) ≤ ∑ T : V, w T * (y T - 1) := by
    refine Finset.sum_le_sum fun T _ => ?_
    by_cases hT : T ∈ C
    · exact mul_le_mul_of_nonneg_left (haff T (hCsub T hT)) (hwnn T)
    · rw [hwzero T hT, zero_mul, zero_mul]
  have hstep2 : ∑ T : V, w T * (((∑ p : G.Production T, Q T p ^ β) - 1)
      + ∑ S : V, G.poweredMatrix Q β T S * (y S - 1))
      = (∑ T : V, w T * ((∑ p : G.Production T, Q T p ^ β) - 1))
        + ∑ S : V, (∑ T : V, w T * G.poweredMatrix Q β T S) * (y S - 1) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact congrArg _ Finset.sum_comm
  have hstep3 : componentRadius (G.poweredMatrix Q β) C * ∑ S : V, w S * (y S - 1)
      ≤ ∑ S : V, (∑ T : V, w T * G.poweredMatrix Q β T S) * (y S - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcol S) (hu0 S)
  obtain ⟨i₀, hi₀, p₀, j₀, -, -, hlt1⟩ := PoweredComponent.exists_stay_lt_one hQp hQpos hsub hC
  have hcpos : 0 < ∑ T : V, w T * ((∑ p : G.Production T, Q T p ^ β) - 1) := by
    refine Finset.sum_pos' (fun T _ => mul_nonneg (hwnn T) (hc0 T)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact mul_pos (hwpos i₀ hi₀) (by linarith [one_lt_sum_rpow hQp hQpos hβ1 hlt1])
  have hWnn : 0 ≤ ∑ T : V, w T * (y T - 1) :=
    Finset.sum_nonneg fun T _ => mul_nonneg (hwnn T) (hu0 T)
  have hexpand : 0 ≤ (componentRadius (G.poweredMatrix Q β) C - 1)
      * ∑ T : V, w T * (y T - 1) := mul_nonneg (by linarith) hWnn
  linarith [hstep1, hstep2, hstep3, hcpos, hexpand]

/-! ### The criterion on the discovery exponent -/

/-- **Below an order where a reachable cyclic component has block radius at least one the powered
sum is infinite.** Here `Q` is drawn rows, and the order where the radius is at least one lies in
`[0, 1)`. -/
theorem poweredSum_eq_top_of_lt {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G) {s
        : V}
    (hCs : ∃ R ∈ C, R ∈ Condensation.downClosure G s) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hrho : 1 ≤ componentRadius (G.poweredMatrix Q β) C) {β' : ℝ} (hβ' : β' < β) :
    G.poweredSum Q β' s = ⊤ := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hmax : max β' 0 ≤ β := max_le hβ'.le hβ0
  have hrho' : 1 ≤ componentRadius (G.poweredMatrix Q (max β' 0)) C :=
    hrho.trans (PoweredComponent.componentRadius_antitone hQp hQpos hC hmax)
  have hγ : G.poweredSum Q (max β' 0) s = ⊤ :=
    poweredSum_eq_top_of_one_le_componentRadius hQ hC hCs (le_max_right _ _)
      (lt_of_le_of_lt hmax hβ1) hrho'
  have hanti : G.poweredSum Q (max β' 0) s ≤ G.poweredSum Q β' s :=
    poweredSum_antitone_of_isProperLaw hQp s (le_max_left β' 0)
  rw [hγ] at hanti
  exact top_le_iff.1 hanti

/-- **The criterion, read on the discovery exponent.** An order in `[0, 1)` at which a cyclic
component reachable from the start has block radius at least one is at most the discovery exponent.
Here `Q` is drawn rows. -/
theorem le_discoveryExponent_of_one_le_componentRadius {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G) {s
        : V}
    (hCs : ∃ R ∈ C, R ∈ Condensation.downClosure G s) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hrho : 1 ≤ componentRadius (G.poweredMatrix Q β) C) : β ≤ G.discoveryExponent Q s := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  rw [Skeleton.discoveryExponent_eq]
  refine le_csInf ⟨1, zero_le_one, ?_⟩ ?_
  · rw [BatchCollision.poweredSum_one_eq_one hQ s]
    exact ENNReal.one_ne_top
  · rintro γ ⟨-, hγ⟩
    by_contra hlt
    push Not at hlt
    exact hγ (poweredSum_eq_top_of_lt hQ hC hCs hβ0 hβ1 hrho hlt)

/-! ### The radius of the block on the reach -/

/-- **The block on the reach has radius below one as soon as every reachable cyclic component
does.** Every strongly connected component of the block either lies outside the reach, where the
block vanishes, or lies inside a cyclic component the start reaches. Here `Q` is strictly positive.
-/
theorem componentRadius_downClosure_lt_one {Q : G.ProdFun} (hQpos : G.IsPositiveLaw Q) {β : ℝ}
    {s : V} (h : ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      componentRadius (G.poweredMatrix Q β) C < 1) :
    componentRadius (G.poweredMatrix Q β) (Condensation.downClosure G s) < 1 := by
  classical
  have : Nonempty V := ⟨s⟩
  have hMnn : ∀ i j, 0 ≤ G.poweredMatrix Q β i j :=
    SingleReferenceStrata.poweredMatrix_nonneg (fun R p => (hQpos R p).le) β
  have hBnn : ∀ i j, 0 ≤ (G.poweredMatrix Q β).blockOn
      ((Condensation.downClosure G s : Finset V) : Set V) i j :=
    Matrix.blockOn_nonneg hMnn _
  have hBle : ∀ i j, (G.poweredMatrix Q β).blockOn
      ((Condensation.downClosure G s : Finset V) : Set V) i j ≤ G.poweredMatrix Q β i j := by
    intro i j
    by_cases hi : i ∈ ((Condensation.downClosure G s : Finset V) : Set V)
    · by_cases hj : j ∈ ((Condensation.downClosure G s : Finset V) : Set V)
      · rw [Matrix.blockOn_of_mem hi hj]
      · rw [Matrix.blockOn_of_notMem_right hj]; exact hMnn i j
    · rw [Matrix.blockOn_of_notMem_left hi]; exact hMnn i j
  have hspec : spectralRadius ℂ (((G.poweredMatrix Q β).blockOn
      ((Condensation.downClosure G s : Finset V) : Set V)).map Complex.ofReal) < 1 := by
    rw [Matrix.spectralRadius_lt_one_iff_forall_condensationClass hBnn]
    intro x
    by_cases hx : ((G.poweredMatrix Q β).blockOn
        ((Condensation.downClosure G s : Finset V) : Set V)).Reachable x x
    · have hxD : x ∈ Condensation.downClosure G s := by
        by_contra hxD
        obtain ⟨k, hk, hkpos⟩ := hx
        rw [Matrix.pow_apply_eq_zero_of_row_eq_zero
          (fun y => Matrix.blockOn_of_notMem_left (by simpa using hxD)) k hk.ne' x] at hkpos
        exact lt_irrefl 0 hkpos
      have hReach : Condensation.ReachByStep G x x :=
        Condensation.reach_of_reaches_le_meanMatrix G
          (fun R p => Real.rpow_nonneg (hQpos R p).le β) hBnn hBle hx
      have hcyc : Condensation.component G x ∈ Condensation.cycComponents G :=
        (Condensation.mem_cycComponents G _).2
          ⟨x, fun hac => (Condensation.isAcyclicComponent_iff_not_reach_self G x).1 hac hReach, rfl⟩
      have hlt := h _ hcyc ⟨x, Condensation.mem_component_self G x, hxD⟩
      calc spectralRadius ℂ ((((G.poweredMatrix Q β).blockOn
              ((Condensation.downClosure G s : Finset V) : Set V)).blockOn
              (Matrix.condensationClass ((G.poweredMatrix Q β).blockOn
                ((Condensation.downClosure G s : Finset V) : Set V)) x)).map Complex.ofReal)
          ≤ spectralRadius ℂ ((((G.poweredMatrix Q β).blockOn
              ((Condensation.downClosure G s : Finset V) : Set V)).blockOn
              ((Condensation.component G x : Finset V) : Set V)).map Complex.ofReal) :=
            Matrix.spectralRadius_blockOn_le_of_subset hBnn
              (sccClass_subset_component (fun R p => Real.rpow_nonneg (hQpos R p).le β)
                hBnn hBle x)
        _ ≤ spectralRadius ℂ (((G.poweredMatrix Q β).blockOn
              ((Condensation.component G x : Finset V) : Set V)).map Complex.ofReal) := by
            refine Matrix.spectralRadius_le_of_entrywise_le
              (Matrix.blockOn_nonneg hBnn _) fun i j => ?_
            by_cases hi : i ∈ ((Condensation.component G x : Finset V) : Set V)
            · by_cases hj : j ∈ ((Condensation.component G x : Finset V) : Set V)
              · rw [Matrix.blockOn_of_mem hi hj, Matrix.blockOn_of_mem hi hj]
                exact hBle i j
              · rw [Matrix.blockOn_of_notMem_right hj, Matrix.blockOn_of_notMem_right hj]
            · rw [Matrix.blockOn_of_notMem_left hi, Matrix.blockOn_of_notMem_left hi]
        _ < 1 := by
            rw [← Matrix.ofReal_componentRadius]
            exact ENNReal.ofReal_lt_one.2 hlt
    · have hsingle : Matrix.condensationClass ((G.poweredMatrix Q β).blockOn
          ((Condensation.downClosure G s : Finset V) : Set V)) x = {x} :=
        Matrix.sccClass_eq_singleton_of_not_reaches hBnn hx
      rw [hsingle, Matrix.blockOn_singleton_eq_zero hBnn hx,
        Matrix.spectralRadius_zero_map_ofReal]
      exact zero_lt_one
  have hne : spectralRadius ℂ (((G.poweredMatrix Q β).blockOn
      ((Condensation.downClosure G s : Finset V) : Set V)).map Complex.ofReal) ≠ ⊤ :=
    Matrix.spectralRadius_map_ofReal_ne_top _
  rw [componentRadius_eq, realRadius, ← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).2 hspec

/-! ### The sharp direction where every production carries at most one reference -/

/-- **A finite powered sum where the block on the reach has radius below one**, when every
production of every rule the start reaches carries at most one reference: the stratum sums are then
the powers of the transfer matrix against the exit weight, and their series converges. Here `Q` is
drawn rows and the order is nonnegative. -/
theorem poweredSum_ne_top_of_componentRadius_lt_one {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hpath : Condensation.IsPathClassFrom G s)
    {β : ℝ} (hβ : 0 ≤ β)
    (hrho : componentRadius (G.poweredMatrix Q β) (Condensation.downClosure G s) < 1) :
    G.poweredSum Q β s ≠ ⊤ := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hMnn : ∀ i j, 0 ≤ G.poweredMatrix Q β i j :=
    SingleReferenceStrata.poweredMatrix_nonneg (fun R p => (hQpos R p).le) β
  have hbnn : ∀ j, 0 ≤ SingleReferenceStrata.exitWeight G Q β j :=
    fun j => SingleReferenceStrata.exitWeight_nonneg (fun R p => (hQpos R p).le) β j
  have hs : s ∈ Condensation.downClosure G s := (Condensation.mem_downClosure G s s).2 (Or.inl rfl)
  have hsum : Summable fun n : ℕ =>
      (G.poweredMatrix Q β ^ n *ᵥ SingleReferenceStrata.exitWeight G Q β) s := by
    have h := Matrix.summable_mul_pow_mulVec_of_componentRadius hMnn
      (PathClassPressure.forwardClosed_downClosure Q β s)
      (SingleReferenceStrata.exitWeight G Q β) zero_le_one (by rwa [one_mul]) hs
    simpa using h
  have hY : G.poweredSum Q β s = ∑' n : ℕ, G.strataSum Q s n β := by
    rw [BatchCollision.poweredSum_eq_derivMass Q hQp β s, GradedMass.derivMass_eq_tsum_gradedSum]
    exact tsum_congr fun n => (Skeleton.strataSum_eq_gradedSum Q hQp s n β).symm
  have hz := PathClassPressure.tsum_pow_strataSum hQp.1 hβ hpath (z := 1) zero_le_one
  simp only [ENNReal.ofReal_one, one_pow, one_mul] at hz
  rw [hY, hz, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n => Matrix.mulVec_nonneg
      (fun i j => Matrix.pow_apply_nonneg hMnn n i j) hbnn s) hsum]
  exact ENNReal.ofReal_ne_top

/-- **The sharp reading on the path class.** Where every production of every rule the start reaches
carries at most one reference and a cycle is reachable, the discovery exponent is an order in
`[0, 1]` at which the block radius of one reachable cyclic component is one. That no larger such
order exists is `Skeleton.le_discoveryExponent_of_componentRadius_eq_one`. Here `Q` is drawn rows.
-/
theorem exists_componentOrder_eq_discoveryExponent {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {s : V} (hpath : Condensation.IsPathClassFrom G s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) :
    ∃ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) ∧
      ∃ βC ∈ Set.Icc (0 : ℝ) 1, componentRadius (G.poweredMatrix Q βC) C = 1 ∧
        G.discoveryExponent Q s = βC := by
  classical
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hQpos : G.IsPositiveLaw Q := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hDne : ((Condensation.cycComponents G).filter
      fun C => ∃ R ∈ C, R ∈ Condensation.downClosure G s).Nonempty := by
    obtain ⟨S, hS, hac⟩ : ∃ S ∈ Condensation.downClosure G s, ¬ Condensation.IsAcyclicComponent G S
        := by
      by_contra hcon
      push Not at hcon
      exact hcyc hcon
    exact ⟨Condensation.component G S, Finset.mem_filter.2
      ⟨(Condensation.mem_cycComponents G _).2 ⟨S, hac, rfl⟩,
        ⟨S, Condensation.mem_component_self G S, hS⟩⟩⟩
  obtain ⟨C, hCD, hCmax⟩ := Finset.exists_max_image _ (PoweredComponent.componentOrder G Q) hDne
  rw [Finset.mem_filter] at hCD
  obtain ⟨hCcyc, hCreach⟩ := hCD
  obtain ⟨hmem, hone⟩ := PoweredComponent.componentOrder_spec hQp hQpos hsub hCcyc
  refine ⟨C, hCcyc, hCreach, PoweredComponent.componentOrder G Q C, hmem, hone, ?_⟩
  have hlt1 : PoweredComponent.componentOrder G Q C < 1 := by
    rcases lt_or_eq_of_le hmem.2 with h | h
    · exact h
    · exact absurd (h ▸ hone) (ne_of_lt (PoweredComponent.componentRadius_one_lt_one hQp hsub C))
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun β hβ => ?_)
    (le_discoveryExponent_of_one_le_componentRadius hQ hCcyc hCreach hmem.1 hlt1
      (le_of_eq hone.symm))
  have hβ0 : 0 ≤ β := le_trans hmem.1 hβ.le
  have hfin : G.poweredSum Q β s ≠ ⊤ := by
    refine poweredSum_ne_top_of_componentRadius_lt_one hQ hpath hβ0
      (componentRadius_downClosure_lt_one hQpos fun C' hC' hC'reach => ?_)
    obtain ⟨hmem', hone'⟩ := PoweredComponent.componentOrder_spec hQp hQpos hsub hC'
    have hle : PoweredComponent.componentOrder G Q C' ≤ PoweredComponent.componentOrder G Q C :=
      hCmax C' (Finset.mem_filter.2 ⟨hC', hC'reach⟩)
    have hstrict : componentRadius (G.poweredMatrix Q β) C'
        < componentRadius (G.poweredMatrix Q (PoweredComponent.componentOrder G Q C')) C' :=
      PoweredComponent.componentRadius_strictAnti hQp hQpos hsub hC' (lt_of_le_of_lt hle hβ)
    rwa [hone'] at hstrict
  rw [Skeleton.discoveryExponent_eq]
  exact csInf_le ⟨0, fun γ hγ => hγ.1⟩ ⟨hβ0, hfin⟩

end PoweredDivergence

/-! ### The packaged statement -/

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A block radius one at an order in `[0, 1]` puts the order at or below the discovery
exponent.** At the rows of a priced law on a skeleton, at every cyclic component the start reaches,
an order `β_C ∈ [0, 1]` at which the block radius of the powered transfer matrix is one is at most
the discovery exponent. -/
theorem le_discoveryExponent_of_componentRadius_eq_one {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) {s : V} {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) (hCs : ∃ R ∈ C, R ∈ Condensation.downClosure G s)
    {βC : ℝ} (hβC : βC ∈ Set.Icc (0 : ℝ) 1)
    (hone : componentRadius (G.poweredMatrix Q βC) C = 1) :
    βC ≤ G.discoveryExponent Q s := by
  have hQp : G.IsProperLaw Q := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hsub : G.IsSubcriticalLaw Q := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  have hlt1 : βC < 1 := by
    rcases lt_or_eq_of_le hβC.2 with h | h
    · exact h
    · exact absurd (h ▸ hone)
        (ne_of_lt (PoweredComponent.componentRadius_one_lt_one hQp hsub C))
  exact PoweredDivergence.le_discoveryExponent_of_one_le_componentRadius hQ hC hCs
    hβC.1 hlt1 (le_of_eq hone.symm)

end Skeleton


open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- At drawn rows, a cyclic component below the start whose powered radius at an order `β ∈ (0, 1)`
is at least one makes the powered sum from the start infinite at every order below `β`. -/
theorem PoweredDivergence.poweredSum_eq_top_of_lt_of_mem_Ioo {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {s : V}
    (hCs : ∃ R ∈ C, R ∈ PricedGrammars.Condensation.downClosure G s) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) (1 : ℝ)) (hrho : (1 : ℝ) ≤ (G.poweredMatrix Q β).componentRadius C)
    {β' : ℝ} (hβ' : β' < β) : G.poweredSum Q β' s = ⊤ :=
  poweredSum_eq_top_of_lt hQ hC hCs hβ.1.le hβ.2 hrho hβ'

open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- At drawn rows, an order `β ∈ (0, 1)` at which a cyclic component below the start has powered
radius at least one lies at or below the discovery exponent. -/
theorem PoweredDivergence.le_discoveryExponent_of_mem_Ioo {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {s : V}
    (hCs : ∃ R ∈ C, R ∈ PricedGrammars.Condensation.downClosure G s) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) (1 : ℝ)) (hrho : (1 : ℝ) ≤ (G.poweredMatrix Q β).componentRadius C) :
    β ≤ G.discoveryExponent Q s :=
  le_discoveryExponent_of_one_le_componentRadius hQ hC hCs hβ.1.le hβ.2 hrho

open PricedGrammars.Skeleton in
open Matrix (componentRadius) in
/-- At drawn rows, an order `β ∈ (0, 1)` at which a cyclic component below the start has powered
radius above one makes the powered sum from the start infinite at `β`. -/
theorem PoweredDivergence.poweredSum_eq_top_of_one_lt_componentRadius {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : PricedGrammars.Skeleton.IsDrawnRows G Q) {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {s : V}
    (hCs : ∃ R ∈ C, R ∈ PricedGrammars.Condensation.downClosure G s) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) (1 : ℝ)) (hrho : (1 : ℝ) < (G.poweredMatrix Q β).componentRadius C) :
    G.poweredSum Q β s = ⊤ :=
  poweredSum_eq_top_of_one_le_componentRadius hQ hC hCs hβ.1.le hβ.2 hrho.le

end PricedGrammars
