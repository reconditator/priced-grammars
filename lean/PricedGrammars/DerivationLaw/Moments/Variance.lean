/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment
import PricedGrammars.Classical.Topology.PiTsum


/-!
# Second moments of the random derivation

The accumulated charge of a complete derivation as a single functional, and the
affine systems its first and second moments satisfy, for a subcritical offspring law and
an arbitrary `ℝ≥0∞`-valued per-production charge.

`derivAccum r w` is the total charge collected along `w`, written `X_R`.
Unlike `derivTotalStat` (a sum over generations) it is defined by structural
recursion on the tree, so it can be squared.

## Main definitions

* `derivAccum` — the total charge accumulated along a complete derivation, `X_R`.
* `offspringAccum` — the part of it contributed by the offspring (the subtrees below the root).
* `firstMoment`, `secondMoment` — `𝔼[X_R]` and `𝔼[X_R²]`.

## Main results

* `exists_bound_of_ne_top`, `derivAccum_ne_top` — a charge finite on every production is
  bounded, and the charge one derivation accumulates is then finite.
* `firstMoment_recursion` — **the first-moment system** `m = r̄ + M·m` at a rule,
  for a subcritical law.
* `secondMoment_recursion` — the second-moment system at a rule, for a subcritical
  law, in additive form; assembled from `tsum_weight_nodeStat_sq`,
  `tsum_weight_nodeStat_offspringAccum`, `tsum_weight_offspringAccum_sq` and
  `tsum_weight_single`.

## Modeling decisions

* Moments are sums against `derivMass L` in `ℝ≥0∞`; they are expectations against a
  probability law because subcriticality gives total mass one (`mass_eq_one`), which is
  where the hypothesis `IsSubcritical L` enters.
* The charge `r` is an arbitrary `ℝ≥0∞`-valued function of the production, zero and `⊤` allowed; at
  `r p = 1 + κ_p` it is the step charge, but no particular charge is assumed.
* Since `ℝ≥0∞` truncates subtraction, the second-moment system is stated additively
  (`q + M·m² = Σ_p P(p)·Y_p² + M·q`) rather than as a variance system; the real variance
  system is in `PricedGrammars.DerivationLaw.Moments.VarianceReal`.
* `firstMoment` and `secondMoment` may be `⊤`; finiteness is not assumed here.

## Scope

* The systems are identities satisfied by the moments; this module does not prove the
  moments finite nor identify them as the least or unique solution (finiteness of the
  second moment of the accumulated charge under a subcritical proper law is
  `Skeleton.secondMoment_chargeStat_ne_top`).
* Every system statement assumes `IsSubcritical L`; the module does not treat a law that
  is not subcritical.
* Only first and second moments are treated.

## Implementation notes

The cross terms of the second moment are where independence of distinct subtrees
enters, through `tsum_weight_pair`.

## Tags

branching process, second moment, variance, accumulated charge, mean matrix
-/

@[expose] public section

open scoped ENNReal Matrix
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The total charge accumulated along a complete derivation, written `X_R`. -/
noncomputable def derivAccum (r : ∀ T : V, G.Production T → ℝ≥0∞) :
    ∀ {R : V}, G.Derivation R → ℝ≥0∞
  | R, .node p ch =>
      r R p + ∑ c : Σ U : V, Fin (G.mult R p U), derivAccum r (ch c.1 c.2)

/-- The part of the accumulated charge contributed by the offspring (the subtrees below the
root). -/
noncomputable def offspringAccum (r : ∀ T : V, G.Production T → ℝ≥0∞) :
    ∀ {R : V}, G.Derivation R → ℝ≥0∞
  | R, .node p ch => ∑ c : Σ U : V, Fin (G.mult R p U), derivAccum r (ch c.1 c.2)

omit [DecidableEq V] in
/-- Unfolding the offspring's contribution at a node: it is the sum of the accumulated
charges of the children. -/
lemma offspringAccum_node (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} (p : G.Production R)
    (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U) :
    offspringAccum r (.node p ch)
      = ∑ c : Σ U : V, Fin (G.mult R p U), derivAccum r (ch c.1 c.2) := rfl

omit [DecidableEq V] in
/-- The accumulated charge splits into the root's own charge and the offspring's. -/
lemma derivAccum_eq (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    (w : G.Derivation R) :
    derivAccum r w = nodeStat r w 0 + offspringAccum r w := by
  cases w with
  | node p ch => rfl

/-! ### Finiteness of the accumulated charge -/

omit [DecidableEq V] in
/-- A charge finite on every production is bounded: there are finitely many rules and each has
finitely many productions. -/
lemma exists_bound_of_ne_top {r : ∀ T : V, G.Production T → ℝ≥0∞} (hr : ∀ T p, r T p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (T : V) (p : G.Production T), r T p ≤ C := by
  classical
  refine ⟨Finset.univ.sup fun x : Σ T : V, G.Production T => r x.1 x.2, ?_, fun T p => ?_⟩
  · refine ne_of_lt ((Finset.sup_lt_iff (by simp)).mpr fun x _ => ?_)
    exact (hr x.1 x.2).lt_top
  · exact Finset.le_sup (f := fun x : Σ T : V, G.Production T => r x.1 x.2) (Finset.mem_univ ⟨T, p⟩)

omit [DecidableEq V] in
/-- The accumulated charge of one derivation is finite when the charge is. -/
lemma derivAccum_ne_top {r : ∀ T : V, G.Production T → ℝ≥0∞} (hr : ∀ T p, r T p ≠ ⊤)
    {R : V} (w : G.Derivation R) : derivAccum r w ≠ ⊤ := by
  induction w with
  | @node R' p ch ih =>
      have hnode : derivAccum r (.node p ch : G.Derivation R')
          = r R' p + ∑ c : Σ U : V, Fin (G.mult R' p U), derivAccum r (ch c.1 c.2) := rfl
      rw [hnode]
      exact ENNReal.add_ne_top.mpr ⟨hr R' p,
        (ENNReal.sum_lt_top.mpr fun c _ => (ih c.1 c.2).lt_top).ne⟩

/-- The expected charge, `𝔼[X_R]`. -/
noncomputable def firstMoment (L : ProperLaw G)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, derivMass L w * derivAccum r w

/-- The expected squared accumulated charge, `𝔼[X_R²]`. -/
noncomputable def secondMoment (L : ProperLaw G)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, derivMass L w * (derivAccum r w) ^ 2

/-- **The first-moment system.** `m = r̄ + M·m`: the expected charge solves the affine system with
the mean-charge source. Here `L` is subcritical. -/
theorem firstMoment_recursion (L : ProperLaw G) (hsub : IsSubcritical L)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} :
    firstMoment L r R
      = statRowMean L r R + ∑ T : V, lawMeanMatrix L R T * firstMoment L r T := by
  classical
  have hsplit : ∀ w : G.Derivation R,
      derivMass L w * derivAccum r w
        = derivMass L w * nodeStat r w 0 + derivMass L w * offspringAccum r w := by
    intro w; rw [derivAccum_eq r w, mul_add]
  rw [firstMoment, tsum_congr hsplit, ENNReal.tsum_add]
  congr 1
  · have := depthStat_eq L hsub r 0 R
    rw [pow_zero, Matrix.one_mulVec] at this
    exact this
  · exact tsum_weight_step_mulVec L hsub (fun _ w => derivAccum r w)
      (fun _ w => offspringAccum r w) (fun _ p ch => offspringAccum_node r p ch)

/-! ### The second-moment system

The cross terms are where independence of distinct subtrees enters, through
`tsum_weight_pair`. Stated additively: `ℝ≥0∞` truncates subtraction, so
`q = d_V + M·q` appears as `q + M·m² = ∑_p P(p)·Y_p² + M·q`. -/

omit [DecidableEq V] in
/-- Sigma-index bookkeeping: a sum over the offspring index of a function of the
child's type is the multiplicity-weighted sum over types. -/
lemma sum_sigma_mult {R : V} (p : G.Production R) (f : V → ℝ≥0∞) :
    ∑ y : (Σ U : V, Fin (G.mult R p U)), f y.1
      = ∑ T : V, (G.mult R p T : ℝ≥0∞) * f T := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun T _ => by
    simp [Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq V] in
/-- **One-level unfolding, in raw form over the offspring.** For any functional `F` whose
value at a node is a function `Φ p` of the offspring (indexed by the sigma type),
the weighted sum over derivations resolves into the production distribution and a sum over
the offspring. This is the first half of `tsum_weight_step`, isolated so that
integrands other than a plain sum over the offspring can be handled. -/
lemma tsum_weight_node (L : ProperLaw G) {R : V}
    (F : G.Derivation R → ℝ≥0∞)
    (Φ : ∀ p : G.Production R,
      (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.fst) → ℝ≥0∞)
    (hF : ∀ (p : G.Production R) (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U),
      F (.node p ch) = Φ p (fun x => ch x.1 x.2)) :
    (∑' w : G.Derivation R, derivMass L w * F w)
      = ∑ p : G.Production R, L.productionLaw R p *
          ∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.fst),
            (∏ z, derivMass L (c z)) * Φ p c := by
  classical
  rw [← (derivationEquiv R).symm.tsum_eq (fun w => derivMass L w * F w)]
  rw [ENNReal.tsum_sigma (fun p ch =>
        derivMass L ((derivationEquiv R).symm ⟨p, ch⟩)
          * F ((derivationEquiv R).symm ⟨p, ch⟩)), tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (∑' ch : (∀ T, Fin (G.mult R p T) → G.Derivation T),
      derivMass L (.node p ch) * F (.node p ch)) = _
  rw [← (Equiv.piCurry (fun (T : V) (_ : Fin (G.mult R p T)) =>
        G.Derivation T)).tsum_eq
        (fun ch => derivMass L (.node p ch) * F (.node p ch)),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  have hw : derivMass L (.node p ((Equiv.piCurry
        fun (T : V) (_ : Fin (G.mult R p T)) => G.Derivation T) c))
      = L.productionLaw R p * ∏ y, derivMass L (c y) :=
    congrArg _ (Finset.prod_congr rfl fun y _ => by cases y; rfl)
  have hf : F (.node p ((Equiv.piCurry
        fun (T : V) (_ : Fin (G.mult R p T)) => G.Derivation T) c))
      = Φ p c := by
    rw [hF]
    exact congrArg (Φ p) (funext fun x => by cases x; rfl)
  rw [hw, hf, mul_assoc]

/-- The total mass of the joint law of the offspring is one. Here `L` is subcritical. -/
lemma tsum_weight_offspring (L : ProperLaw G) (hsub : IsSubcritical L)
    {R : V} (p : G.Production R) :
    (∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.fst),
      ∏ z, derivMass L (c z)) = 1 := by
  rw [ENNReal.tsum_pi_prod
    (β := fun x : (Σ U : V, Fin (G.mult R p U)) => G.Derivation x.fst)
    (fun _ w => derivMass L w)]
  exact Finset.prod_eq_one fun z _ => mass_eq_one L hsub z.1

/-- **One distinguished child.** The sum over the offspring with a functional at a single
distinguished coordinate collapses to the one-child expectation; the other factors are total masses.
Here `L` is subcritical. -/
lemma tsum_weight_single (L : ProperLaw G) (hsub : IsSubcritical L)
    {R : V} (p : G.Production R) (φ : ∀ T : V, G.Derivation T → ℝ≥0∞)
    (y : Σ U : V, Fin (G.mult R p U)) :
    (∑' c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.fst),
        (∏ z, derivMass L (c z)) * φ y.1 (c y))
      = ∑' w : G.Derivation y.1, derivMass L w * φ y.1 w := by
  classical
  have hrw : ∀ c : (x : (Σ U : V, Fin (G.mult R p U))) → G.Derivation x.fst,
      (∏ z, derivMass L (c z)) * φ y.1 (c y)
        = ∏ z, (if z = y then derivMass L (c z) * φ z.1 (c z)
                else derivMass L (c z)) := by
    intro c
    rw [← Finset.mul_prod_erase _ (fun z => derivMass L (c z)) (Finset.mem_univ y),
      ← Finset.mul_prod_erase _ (fun z => if z = y then
          derivMass L (c z) * φ z.1 (c z) else derivMass L (c z))
        (Finset.mem_univ y), if_pos rfl,
      Finset.prod_congr rfl (fun z hz => if_neg (Finset.ne_of_mem_erase hz))]
    ring
  rw [tsum_congr hrw]
  rw [ENNReal.tsum_pi_prod
    (β := fun x : (Σ U : V, Fin (G.mult R p U)) => G.Derivation x.fst)
    (fun z w => if z = y then derivMass L w * φ z.1 w else derivMass L w)]
  rw [Finset.prod_eq_single y]
  · simp
  · intro z _ hz
    simp only [if_neg hz]
    exact mass_eq_one L hsub z.1
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-! ### The four pieces of the second moment -/

/-- The root's own contribution: `Σ_w derivMass(w)·(r R p)²`, `p` the production at the root of `w`.
Here `L` is subcritical. -/
lemma tsum_weight_nodeStat_sq (L : ProperLaw G) (hsub : IsSubcritical L)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} :
    (∑' w : G.Derivation R, derivMass L w * (nodeStat r w 0) ^ 2)
      = ∑ p : G.Production R, L.productionLaw R p * (r R p) ^ 2 := by
  rw [tsum_weight_node L (fun w => (nodeStat r w 0) ^ 2)
    (fun p _ => (r R p) ^ 2) (fun _ _ => rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.tsum_mul_right, tsum_weight_offspring L hsub p, one_mul]

/-- The cross term `Σ_w derivMass(w)·2·(r R p)·A(w)`, `p` the production at the root of `w`: one
distinguished child. Here `L` is subcritical. -/
lemma tsum_weight_nodeStat_offspringAccum (L : ProperLaw G)
    (hsub : IsSubcritical L) (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    :
    (∑' w : G.Derivation R,
        derivMass L w * (2 * nodeStat r w 0 * offspringAccum r w))
      = ∑ p : G.Production R, L.productionLaw R p *
          (2 * r R p * ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T) := by
  rw [tsum_weight_node L (fun w => 2 * nodeStat r w 0 * offspringAccum r w)
    (fun p c => 2 * r R p * ∑ y, derivAccum r (c y)) (fun _ _ => rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have e1 : ∀ c : (x : (Σ U : V, Fin (G.mult R p U))) → G.Derivation x.fst,
      (∏ z, derivMass L (c z)) * (2 * r R p * ∑ y, derivAccum r (c y))
        = 2 * r R p * ∑ y, (∏ z, derivMass L (c z)) * derivAccum r (c y) := by
    intro c
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [tsum_congr e1, ENNReal.tsum_mul_left, tsum_finsetSum]
  congr 1
  rw [Finset.sum_congr rfl fun y _ =>
    tsum_weight_single L hsub p (fun _ w => derivAccum r w) y]
  exact sum_sigma_mult p (fun T => firstMoment L r T)

/-- The square of the offspring's contribution `Σ_w derivMass(w)·A(w)²`, split into its diagonal
(which is the mean matrix against the second moment) and its off-diagonal (which factors, by
independence of distinct subtrees). Here `L` is subcritical. -/
lemma tsum_weight_offspringAccum_sq (L : ProperLaw G) (hsub : IsSubcritical L)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} :
    (∑' w : G.Derivation R, derivMass L w * (offspringAccum r w) ^ 2)
      = ∑ p : G.Production R, L.productionLaw R p *
          (∑ T : V, (G.mult R p T : ℝ≥0∞) * secondMoment L r T
            + ∑ y : (Σ U : V, Fin (G.mult R p U)),
                ∑ y' ∈ Finset.univ.erase y,
                  firstMoment L r y.1 * firstMoment L r y'.1) := by
  classical
  rw [tsum_weight_node L (fun w => (offspringAccum r w) ^ 2)
    (fun p c => (∑ y, derivAccum r (c y)) ^ 2) (fun _ _ => rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  -- expand the square into a diagonal term and an off-diagonal sum
  have e1 : ∀ c : (x : (Σ U : V, Fin (G.mult R p U))) → G.Derivation x.fst,
      (∏ z, derivMass L (c z)) * (∑ y, derivAccum r (c y)) ^ 2
        = ∑ y, ((∏ z, derivMass L (c z)) * (derivAccum r (c y) * derivAccum r (c y))
            + ∑ y' ∈ Finset.univ.erase y,
                (∏ z, derivMass L (c z))
                  * (derivAccum r (c y) * derivAccum r (c y'))) := by
    intro c
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
  rw [tsum_congr e1, tsum_finsetSum]
  have e2 : ∀ y : (Σ U : V, Fin (G.mult R p U)),
      (∑' c : (x : (Σ U : V, Fin (G.mult R p U))) → G.Derivation x.fst,
        ((∏ z, derivMass L (c z)) * (derivAccum r (c y) * derivAccum r (c y))
          + ∑ y' ∈ Finset.univ.erase y,
              (∏ z, derivMass L (c z))
                * (derivAccum r (c y) * derivAccum r (c y'))))
        = secondMoment L r y.1
          + ∑ y' ∈ Finset.univ.erase y,
              firstMoment L r y.1 * firstMoment L r y'.1 := by
    intro y
    rw [ENNReal.tsum_add, tsum_finsetSum]
    congr 1
    · rw [tsum_weight_single L hsub p (fun _ w => derivAccum r w * derivAccum r w) y]
      exact tsum_congr fun w => by rw [sq]
    · refine Finset.sum_congr rfl fun y' hy' => ?_
      have hne : y ≠ y' := fun e => (Finset.mem_erase.mp hy').1 e.symm
      exact tsum_weight_pair L hsub p (fun _ w => derivAccum r w)
        (fun _ w => derivAccum r w) y y' hne
  rw [Finset.sum_congr rfl fun y _ => e2 y, Finset.sum_add_distrib]
  congr 1
  exact sum_sigma_mult p (fun T => secondMoment L r T)

/-! ### Reassembly -/

/-- **Re-adding the diagonal.** The off-diagonal double sum plus the diagonal
is the square of the sum. -/
lemma sum_offDiag_add_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ≥0∞) :
    (∑ y, ∑ y' ∈ Finset.univ.erase y, f y * f y') + ∑ y, f y * f y
      = (∑ y, f y) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_erase_add _ _ (Finset.mem_univ y)

/-- The per-production algebra that turns the four pieces into a square. Here `OD + DP = Y ^ 2`. -/
lemma add_eq_add_of_add_eq_sq (e a Y SM OD DP : ℝ≥0∞) (hOD : OD + DP = Y ^ 2) :
    e * a ^ 2 + e * (2 * a * Y) + e * (SM + OD) + e * DP
      = e * (a + Y) ^ 2 + e * SM := by
  have h2 : (a + Y) ^ 2 = a ^ 2 + 2 * a * Y + (OD + DP) := by rw [hOD]; ring
  rw [h2]; ring

/-- **The second-moment system.** Stated additively, since `ℝ≥0∞` truncates subtraction: the `∑ T, M
R T · m(T)²` on the left is the diagonal that the off-diagonal cross terms are missing. Here `L` is
subcritical. -/
theorem secondMoment_recursion (L : ProperLaw G) (hsub : IsSubcritical L)
    (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} :
    secondMoment L r R + ∑ T : V, lawMeanMatrix L R T * (firstMoment L r T) ^ 2
      = ∑ p : G.Production R, L.productionLaw R p
          * (r R p + ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T) ^ 2
        + ∑ T : V, lawMeanMatrix L R T * secondMoment L r T := by
  classical
  have hsplit : ∀ w : G.Derivation R,
      derivMass L w * (derivAccum r w) ^ 2
        = derivMass L w * (nodeStat r w 0) ^ 2
          + derivMass L w * (2 * nodeStat r w 0 * offspringAccum r w)
          + derivMass L w * (offspringAccum r w) ^ 2 := by
    intro w
    rw [derivAccum_eq r w]
    ring
  rw [secondMoment, tsum_congr hsplit, ENNReal.tsum_add, ENNReal.tsum_add,
    tsum_weight_nodeStat_sq L hsub r,
    tsum_weight_nodeStat_offspringAccum L hsub r,
    tsum_weight_offspringAccum_sq L hsub r,
    ← sum_productionLaw_mul_sum L (fun T => (firstMoment L r T) ^ 2),
    ← sum_productionLaw_mul_sum L (fun T => secondMoment L r T),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hS : (∑ y : (Σ U : V, Fin (G.mult R p U)), firstMoment L r y.1)
      = ∑ T : V, (G.mult R p T : ℝ≥0∞) * firstMoment L r T := sum_sigma_mult p _
  have hd : (∑ T : V, (G.mult R p T : ℝ≥0∞) * (firstMoment L r T) ^ 2)
      = ∑ y : (Σ U : V, Fin (G.mult R p U)),
          firstMoment L r y.1 * firstMoment L r y.1 := by
    rw [← sum_sigma_mult p (fun T => (firstMoment L r T) ^ 2)]
    exact Finset.sum_congr rfl fun y _ => sq _
  rw [hd, ← hS]
  exact add_eq_add_of_add_eq_sq _ _ _ _ _ _
    (sum_offDiag_add_diag (fun y : (Σ U : V, Fin (G.mult R p U)) =>
      firstMoment L r y.1))


end PricedGrammars.DerivationLaw
