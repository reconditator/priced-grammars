/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Lumping
public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound
import PricedGrammars.Classical.Order.FixedPointSemiconj

/-!
# Lumping a law on a countable skeleton along a partition of its rules

Let `π : V → W` send each rule of a countable skeleton `G` to its class. A row function `Q'` on a
skeleton `G'` whose rules are the classes is *the lumping of `Q` along `π`* when, at every rule
`R`, the law of the vector of class counts of the references of the production drawn from `Q(·|R)`
is the law of the references of the production drawn from `Q'(·|π R)`. Then the tree system of `Q`
sends every vector constant on the classes to a vector constant on the classes, through the tree
system of `Q'`; its least fixed point, the tree total, is constant on the classes and is that
of `Q'` read through `π`. The mean matrix of `Q` lumps onto that of `Q'`, so the
generation means, the global rate, its attainment and the expected size are read at the class,
and the local rate at a rule is at most the local rate of the quotient at its class. The rows of
the conditioned law lump onto the conditioned rows of `Q'`.

On the predicate `CountableSkeleton.IsLumpable` alone, with no quotient skeleton, the
tree total is constant on the classes, the mean matrix lumps onto the mean matrix of the
class counts `CountableSkeleton.lumpedMeanMatrix` (`M_𝔓`), so the global rate at `R` is the row
growth rate of `M_𝔓` at the class of `R` — for an irreducible `M_𝔓`, its spectral radius at finite
entries on finitely many classes, and `∞` at an infinite entry — and the conditioned rows are again
lumpable.

## Main definitions

* `CountableSkeleton.IsLumpingOf G G' π Q Q'` — `Q'` on `G'` is the lumping of `Q` along `π`.

## Main results

All statements hold for row functions with values in `[0, ∞]` on skeletons of any countable size,
with no finiteness of the rules or of the rows unless stated.
* `CountableSkeleton.IsLumpingOf.tsum_mul_eq` — a mean over the drawn production of a function of
  its class counts is the mean over the quotient row of the same function of the reference multiset.
* `CountableSkeleton.IsLumpingOf.isLumpable` — a row function with a lumping is lumpable.
* `CountableSkeleton.IsLumpingOf.generatingMap_comp`,
  `CountableSkeleton.IsLumpingOf.iterate_generatingMap_comp` — `T_Q(s ∘ π) = T_{Q'}(s) ∘ π`, and
  the same for every iterate.
* `CountableSkeleton.IsLumpingOf.extinctionVector_eq_comp` — `q_Q = q_{Q'} ∘ π`;
  `CountableSkeleton.IsLumpingOf.isFinishing_iff` — for a surjective `π`, `Q` finishes iff `Q'`
  does; `CountableSkeleton.IsLumpingOf.heightMass_eq` — the height-truncated masses agree.
* `CountableSkeleton.IsLumpingOf.isLumpingOf_meanMatrix` — `M_Q` lumps onto `M_{Q'}`
  (`NonnegKernel.IsLumpingOf`); hence `CountableSkeleton.IsLumpingOf.pow_smul_comp` (generation
  means), `CountableSkeleton.IsLumpingOf.globalRate_eq`,
  `CountableSkeleton.IsLumpingOf.lowerGlobalRate_eq`,
  `CountableSkeleton.IsLumpingOf.isGlobalRateAttained_iff`,
  `CountableSkeleton.IsLumpingOf.expectedSize_eq_comp`,
  `CountableSkeleton.IsLumpingOf.hasFiniteExpectedSize_iff` (surjective `π`) and
  `CountableSkeleton.IsLumpingOf.localRate_le`.
* `CountableSkeleton.IsLumpingOf.extinctionDualRows` — the conditioned rows of `Q` lump onto the
  conditioned rows of `Q'`.
* `CountableSkeleton.IsLumpable.exists_extinctionVector_eq_comp`,
  `CountableSkeleton.IsLumpable.extinctionVector_eq_of_map_eq` — for a lumpable row function the
  tree total is constant on the classes.
* `CountableSkeleton.IsLumpable.isLumpingOf_meanMatrix` — `M_Q` lumps onto `M_𝔓`;
  `CountableSkeleton.IsLumpable.globalRate_eq` — `ρ_glob(R)` is the row growth rate of `M_𝔓` at
  `π R`; `CountableSkeleton.IsLumpable.globalRate_eq_realRadius` — with finitely many classes and
  `M_𝔓` irreducible with finite entries, `ρ_glob(R) = ρ(M_𝔓)` at every rule;
  `CountableSkeleton.IsLumpable.globalRate_eq_top` — with `M_𝔓` irreducible and an infinite entry,
  any classes, `ρ_glob(R) = ∞` at every rule;
  `CountableSkeleton.IsLumpable.localRate_le` — `ρ_loc(R)` is at most the convergence norm of
  `M_𝔓` at `π R`.
* `CountableSkeleton.lumpedMeanMatrix_ne_top` — on a skeleton with finitely many productions at
  every rule the mean matrix of the class counts of a law has finite entries.
* `CountableSkeleton.IsLumpable.isLumpable_extinctionDualRows` — the conditioned rows of a
  lumpable row function are lumpable.

## Modeling decisions

* **A partition is a map** `π : V → W`, as for `CountableSkeleton.IsLumpable`; finiteness of `W`
  and surjectivity of `π` are hypotheses of the statements that use them.
* **The quotient is any skeleton on the classes.** `IsLumpingOf` relates `Q` to a row function
  `Q'` on any countable skeleton `G'` with rule type `W`, through the masses of class-count vectors
  in `[0, ∞]`; it does not fix how the productions of `G'` are chosen (one per class-count vector,
  or several with the same reference multiset), so every quotient presentation is covered.
* **Read, not formed.** The quotient row is a reading of `Q` at the classes; no row of `Q` is
  edited.

## Scope

The finite-type branching process of the class counts and the readings of the finite-type
theorems at the quotient are not stated here: they are read at a quotient law on finitely many
classes through the transfers above. No law on infinite derivations is built: the tree total
and the height-truncated masses are read through the tree system. Statements naming rules rather
than classes (the fixed points of the tree system other than the least one, the local rate) are
not transferred; for the local rate only the inequality is proved.

## References

* F. Zucca, *Survival, extinction and approximation of discrete-time branching random walks*,
  J. Stat. Phys. 142 (2011), Def. 4.2.
* J. G. Kemeny, J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, §6.3.

## Tags

countable skeleton, law, lumpable, lumping, quotient, class counts, tree total, mean matrix,
global rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*}

open Classical in
/-- **`Q'` on `G'` is the lumping of `Q` along `π`**: at every rule `R` and for every class-count
vector `c`, the mass of the productions at `R` whose references have class counts `c` under `Q` is
the mass of the productions at `π R` with reference multiset `c` under `Q'`. -/
def IsLumpingOf (G : CountableSkeleton V) (G' : CountableSkeleton W) (π : V → W)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (Q' : ∀ a, G'.Production a → ℝ≥0∞) : Prop :=
  ∀ R (c : W →₀ ℕ), ∑' p, (if (G.mult R p).mapDomain π = c then Q R p else 0) =
    ∑' p', (if G'.mult (π R) p' = c then Q' (π R) p' else 0)

variable {G : CountableSkeleton V} {G' : CountableSkeleton W} {π : V → W}
  {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ a, G'.Production a → ℝ≥0∞}

/-- **A mean over the drawn production of a function of its class counts** is the mean over the
quotient row of the same function of the reference multiset. Here `Q'` on `G'` is the lumping of `Q`
along `π`. -/
theorem IsLumpingOf.tsum_mul_eq (h : G.IsLumpingOf G' π Q Q') (R : V)
    (g : (W →₀ ℕ) → ℝ≥0∞) :
    ∑' p, Q R p * g ((G.mult R p).mapDomain π) = ∑' p', Q' (π R) p' * g (G'.mult (π R) p') := by
  classical
  have h' := ENNReal.tsum_mul_comp_eq_tsum_fiber (Q' (π R))
    (fun p => (G'.mult (π R) p).mapDomain id) g
  simp only [Finsupp.mapDomain_id] at h'
  rw [ENNReal.tsum_mul_comp_eq_tsum_fiber (Q R) (fun p => (G.mult R p).mapDomain π) g, h']
  exact tsum_congr fun c => by rw [h R c]

/-- **A row function with a lumping is lumpable.** -/
theorem IsLumpingOf.isLumpable (h : G.IsLumpingOf G' π Q Q') : G.IsLumpable Q π :=
  fun R R' hRR' c => by rw [h R c, h R' c, hRR']

/-- **The tree system lumps**: `T_Q(s ∘ π) = T_{Q'}(s) ∘ π`. Here `Q'` on `G'` is the lumping of `Q`
along `π`. -/
theorem IsLumpingOf.generatingMap_comp (h : G.IsLumpingOf G' π Q Q') (s : W → ℝ≥0∞) :
    G.generatingMap Q (s ∘ π) = G'.generatingMap Q' s ∘ π := by
  funext R
  simp only [Function.comp_apply, generatingMap_apply]
  have hprod : ∀ p : G.Production R, ((G.mult R p).prod fun S k => s (π S) ^ k) =
      ((G.mult R p).mapDomain π).prod fun b k => s b ^ k := fun p =>
    Finsupp.prod_comp_pow_eq_prod_mapDomain (G.mult R p) π s
  simp_rw [hprod]
  exact h.tsum_mul_eq R fun c => c.prod fun b k => s b ^ k

/-- **Every iterate of the tree system lumps.** Here `Q'` on `G'` is the lumping of `Q` along `π`.
-/
theorem IsLumpingOf.iterate_generatingMap_comp (h : G.IsLumpingOf G' π Q Q') (n : ℕ)
    (s : W → ℝ≥0∞) :
    (G.generatingMap Q)^[n] (s ∘ π) = (G'.generatingMap Q')^[n] s ∘ π := by
  have hs : Function.Semiconj (fun t : W → ℝ≥0∞ => t ∘ π) (G'.generatingMap Q')
      (G.generatingMap Q) := fun t => (h.generatingMap_comp t).symm
  exact (hs.iterate_right n s).symm

/-- **The tree total is constant on the classes**: `q_Q = q_{Q'} ∘ π`. Here `Q'` on `G'` is the
lumping of `Q` along `π`. -/
theorem IsLumpingOf.extinctionVector_eq_comp (h : G.IsLumpingOf G' π Q Q') :
    G.extinctionVector Q = G'.extinctionVector Q' ∘ π :=
  OrderHom.lfp_eq_comp_of_semiconj π h.generatingMap_comp

/-- **A row function finishes exactly when its lumping finishes**, along a surjective partition
map. -/
theorem IsLumpingOf.isFinishing_iff (h : G.IsLumpingOf G' π Q Q') (hπ : Function.Surjective π) :
    G.IsFinishing Q ↔ G'.IsFinishing Q' := by
  rw [IsFinishing, IsFinishing, h.extinctionVector_eq_comp]
  refine ⟨fun hq => funext fun b => ?_, fun hq => by rw [hq]; rfl⟩
  obtain ⟨R, rfl⟩ := hπ b
  exact congrFun hq R

/-- **The height-truncated masses lump**: `Q_R(height ≤ n) = Q'_{π R}(height ≤ n)`. Here `Q'` on
`G'` is the lumping of `Q` along `π`. -/
theorem IsLumpingOf.heightMass_eq (h : G.IsLumpingOf G' π Q Q') (n : ℕ) (R : V) :
    G.heightMass Q n R = G'.heightMass Q' n (π R) := by
  rw [heightMass_eq_iterate, heightMass_eq_iterate]
  exact congrFun (h.iterate_generatingMap_comp n 0) R

open Classical in
/-- **The mean matrix lumps onto the mean matrix of the lumping.** -/
theorem IsLumpingOf.isLumpingOf_meanMatrix (h : G.IsLumpingOf G' π Q Q') :
    NonnegKernel.IsLumpingOf π (G.meanMatrix Q) (G'.meanMatrix Q') := fun R b => by
  simp only [meanMatrix_apply]
  have hswap : ∑' S, (if π S = b then ∑' p, Q R p * (G.mult R p S : ℝ≥0∞) else 0) =
      ∑' p, Q R p * ((G.mult R p).mapDomain π b : ℝ≥0∞) := by
    simp_rw [Finsupp.natCast_mapDomain_apply_eq_tsum, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun S => by split_ifs <;> simp
  rw [hswap]
  exact h.tsum_mul_eq R fun c => (c b : ℝ≥0∞)

/-- **The generation means lump**: `M_Q^n (f ∘ π) = (M_{Q'}^n f) ∘ π`. Here `Q'` on `G'` is the
lumping of `Q` along `π`. -/
theorem IsLumpingOf.pow_smul_comp (h : G.IsLumpingOf G' π Q Q') (n : ℕ) (f : W → ℝ≥0∞) :
    G.meanMatrix Q ^ n • (f ∘ π) = (G'.meanMatrix Q' ^ n • f) ∘ π :=
  h.isLumpingOf_meanMatrix.pow_smul_comp n f

/-- **The global rate at a rule is the global rate of the lumping at its class.** -/
theorem IsLumpingOf.globalRate_eq (h : G.IsLumpingOf G' π Q Q') (R : V) :
    G.globalRate Q R = G'.globalRate Q' (π R) :=
  h.isLumpingOf_meanMatrix.rowGrowthRate_eq R

/-- **The liminf rate at a rule is that of the lumping at its class.** -/
theorem IsLumpingOf.lowerGlobalRate_eq (h : G.IsLumpingOf G' π Q Q') (R : V) :
    G.lowerGlobalRate Q R = G'.lowerGlobalRate Q' (π R) :=
  h.isLumpingOf_meanMatrix.lowerRowGrowthRate_eq R

/-- **The global rate is attained at a rule exactly when that of the lumping is attained at its
class.** -/
theorem IsLumpingOf.isGlobalRateAttained_iff (h : G.IsLumpingOf G' π Q Q') (R : V) :
    G.IsGlobalRateAttained Q R ↔ G'.IsGlobalRateAttained Q' (π R) :=
  h.isLumpingOf_meanMatrix.isRowGrowthRateAttained_iff R

/-- **The expected size lumps**: the expected size from `R` is that of the lumping from `π R`. -/
theorem IsLumpingOf.expectedSize_eq_comp (h : G.IsLumpingOf G' π Q Q') :
    G.expectedSize Q = G'.expectedSize Q' ∘ π :=
  h.isLumpingOf_meanMatrix.potential_comp 1

/-- **Finite expected size transfers both ways** between a row function and its lumping along a
surjective partition map. -/
theorem IsLumpingOf.hasFiniteExpectedSize_iff (h : G.IsLumpingOf G' π Q Q')
    (hπ : Function.Surjective π) : G.HasFiniteExpectedSize Q ↔ G'.HasFiniteExpectedSize Q' := by
  simp only [HasFiniteExpectedSize, h.expectedSize_eq_comp, Function.comp_apply]
  exact ⟨fun hR b => by obtain ⟨R, rfl⟩ := hπ b; exact hR R, fun hb R => hb (π R)⟩

/-- **The local rate at a rule is at most the local rate of the lumping at its class.** -/
theorem IsLumpingOf.localRate_le (h : G.IsLumpingOf G' π Q Q') (R : V) :
    G.localRate Q R ≤ G'.localRate Q' (π R) :=
  h.isLumpingOf_meanMatrix.convergenceNorm_le R

/-- A class-constant vector gives conditioned rows that lump: the class-count masses of the rows
`Q(p|R)·Π_S x(π S)^{c_p(S)}/x(π R)` are those of `Q` times a function of the class counts. -/
theorem tsum_ite_mapDomain_mul_prod_div [DecidableEq W] (Q : ∀ R, G.Production R → ℝ≥0∞)
    (x : W → ℝ≥0∞) (R : V) (c : W →₀ ℕ) :
    ∑' p, (if (G.mult R p).mapDomain π = c then
        Q R p * ((G.mult R p).prod fun S k => x (π S) ^ k) / x (π R) else 0) =
      (∑' p, if (G.mult R p).mapDomain π = c then Q R p else 0) *
        ((c.prod fun b k => x b ^ k) / x (π R)) := by
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  split_ifs with hc
  · rw [Finsupp.prod_comp_pow_eq_prod_mapDomain, hc, mul_div_assoc]
  · rw [zero_mul]

open Classical in
/-- **The conditioned rows lump onto the conditioned rows of the lumping.** -/
theorem IsLumpingOf.extinctionDualRows (h : G.IsLumpingOf G' π Q Q') :
    G.IsLumpingOf G' π (G.extinctionDualRows Q) (G'.extinctionDualRows Q') := fun R c => by
  have hq := h.extinctionVector_eq_comp
  simp only [extinctionDualRows_apply, hq, Function.comp_apply]
  have h' := tsum_ite_mapDomain_mul_prod_div (G := G') (π := id) Q' (G'.extinctionVector Q')
    (π R) c
  simp only [Finsupp.mapDomain_id, id] at h'
  rw [tsum_ite_mapDomain_mul_prod_div (π := π) Q (G'.extinctionVector Q') R c, h', h R c]

/-! ### Lumpable row functions -/

/-- For a lumpable row function the tree system at a class-constant vector takes one value on each
class. -/
theorem IsLumpable.generatingMap_eq_of_map_eq (h : G.IsLumpable Q π) (s : W → ℝ≥0∞) {R R' : V}
    (hRR' : π R = π R') : G.generatingMap Q (s ∘ π) R = G.generatingMap Q (s ∘ π) R' := by
  classical
  simp only [generatingMap_apply, Function.comp_apply]
  have hprod : ∀ (R'' : V) (p : G.Production R''), ((G.mult R'' p).prod fun S k => s (π S) ^ k) =
      ((G.mult R'' p).mapDomain π).prod fun b k => s b ^ k := fun R'' p =>
    Finsupp.prod_comp_pow_eq_prod_mapDomain (G.mult R'' p) π s
  simp_rw [hprod]
  rw [ENNReal.tsum_mul_comp_eq_tsum_fiber (Q R) (fun p => (G.mult R p).mapDomain π)
      fun c => c.prod fun b k => s b ^ k,
    ENNReal.tsum_mul_comp_eq_tsum_fiber (Q R') (fun p => (G.mult R' p).mapDomain π)
      fun c => c.prod fun b k => s b ^ k]
  exact tsum_congr fun c => by rw [h R R' hRR' c]

/-- **The tree total of a lumpable row function is constant on the classes**: it is a vector
on the classes read through `π`. -/
theorem IsLumpable.exists_extinctionVector_eq_comp (h : G.IsLumpable Q π) :
    ∃ q' : W → ℝ≥0∞, G.extinctionVector Q = q' ∘ π := by
  let g : (W → ℝ≥0∞) →o (W → ℝ≥0∞) :=
    ⟨fun s a => ⨆ (R) (_ : π R = a), G.generatingMap Q (s ∘ π) R, fun s t hst a =>
      iSup₂_mono fun R _ => (G.generatingMap Q).monotone (fun S => hst (π S)) R⟩
  refine ⟨OrderHom.lfp g, OrderHom.lfp_eq_comp_of_semiconj π fun s => funext fun R => ?_⟩
  refine le_antisymm (le_iSup₂ (f := fun R' (_ : π R' = π R) => G.generatingMap Q (s ∘ π) R')
    R rfl) (iSup₂_le fun R' hR' => (h.generatingMap_eq_of_map_eq s hR').le)

/-- **The tree total of a lumpable row function takes one value on each class.** -/
theorem IsLumpable.extinctionVector_eq_of_map_eq (h : G.IsLumpable Q π) {R R' : V}
    (hRR' : π R = π R') : G.extinctionVector Q R = G.extinctionVector Q R' := by
  obtain ⟨q', hq'⟩ := h.exists_extinctionVector_eq_comp
  rw [hq', Function.comp_apply, Function.comp_apply, hRR']

open Classical in
/-- **The mean matrix of a lumpable row function lumps onto the mean matrix of the class counts**
`M_𝔓`. -/
theorem IsLumpable.isLumpingOf_meanMatrix (h : G.IsLumpable Q π) :
    NonnegKernel.IsLumpingOf π (G.meanMatrix Q) (G.lumpedMeanMatrix Q π) := fun R b => by
  rw [h.lumpedMeanMatrix_apply, classCountMean]
  simp only [meanMatrix_apply]
  simp_rw [Finsupp.natCast_mapDomain_apply_eq_tsum, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun S => by split_ifs <;> simp

/-- **The global rate of a lumpable row function is the row growth rate of `M_𝔓` at the class.** -/
theorem IsLumpable.globalRate_eq (h : G.IsLumpable Q π) (R : V) :
    G.globalRate Q R = (G.lumpedMeanMatrix Q π).rowGrowthRate (π R) :=
  h.isLumpingOf_meanMatrix.rowGrowthRate_eq R

/-- **The local rate of a lumpable row function is at most the convergence norm of `M_𝔓` at the
class.** -/
theorem IsLumpable.localRate_le (h : G.IsLumpable Q π) (R : V) :
    G.localRate Q R ≤ (G.lumpedMeanMatrix Q π).convergenceNorm (π R) :=
  h.isLumpingOf_meanMatrix.convergenceNorm_le R

/-- **The global rate is the spectral radius of the quotient**: for a lumpable row function, with
finitely many classes and `M_𝔓` irreducible with finite entries, `ρ_glob(R) = ρ(M_𝔓)` at every rule.
-/
theorem IsLumpable.globalRate_eq_realRadius [Fintype W] [DecidableEq W] (h : G.IsLumpable Q π)
    (hirr : (G.lumpedMeanMatrix Q π).IsIrreducible)
    (hfin : ∀ a b, G.lumpedMeanMatrix Q π a b ≠ ⊤) (R : V) :
    G.globalRate Q R = ENNReal.ofReal (G.lumpedMeanMatrix Q π).toMatrix.realRadius := by
  rw [h.globalRate_eq]
  exact (NonnegKernel.IsIrreducible.rowGrowthRate_eq_realRadius hirr hfin (π R)).1

/-- **At an infinite entry of an irreducible quotient the global rate is infinite**: for a lumpable
row function whose `M_𝔓` is irreducible and has an infinite entry, `ρ_glob(R) = ∞` at every rule,
with finitely or infinitely many classes. -/
theorem IsLumpable.globalRate_eq_top (h : G.IsLumpable Q π)
    (hirr : (G.lumpedMeanMatrix Q π).IsIrreducible) {a b : W}
    (hab : G.lumpedMeanMatrix Q π a b = ⊤) (R : V) : G.globalRate Q R = ⊤ := by
  rw [h.globalRate_eq]
  refine top_unique (le_trans (top_le_iff.2 ?_) (NonnegKernel.convergenceNorm_le_rowGrowthRate _ _))
  by_contra hR
  exact hirr.apply_ne_top_of_convergenceNorm_ne_top
    (fun i => by rwa [hirr.convergenceNorm_eq i (π R)]) a b hab

/-- **On a skeleton with finitely many productions at every rule the mean matrix of the class counts
of a law has finite entries.** -/
theorem lumpedMeanMatrix_ne_top (hG : G.HasFiniteProductions) (Q : G.ProperLaw) (π : V → W) (a b :
    W) :
    G.lumpedMeanMatrix Q.rows π a b ≠ ⊤ := by
  classical
  rw [lumpedMeanMatrix]
  split_ifs with ha
  · have := hG ha.choose
    have : Fintype (G.Production ha.choose) := Fintype.ofFinite _
    rw [classCountMean, tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) (ENNReal.natCast_ne_top _)
  · exact ENNReal.zero_ne_top

open Classical in
/-- **The conditioned rows of a lumpable row function are lumpable.** -/
theorem IsLumpable.isLumpable_extinctionDualRows (h : G.IsLumpable Q π) :
    G.IsLumpable (G.extinctionDualRows Q) π := fun R R' hRR' c => by
  obtain ⟨q', hq'⟩ := h.exists_extinctionVector_eq_comp
  simp only [extinctionDualRows_apply, hq', Function.comp_apply]
  rw [tsum_ite_mapDomain_mul_prod_div Q q' R c, tsum_ite_mapDomain_mul_prod_div Q q' R' c,
    h R R' hRR' c, hRR']

end CountableSkeleton

end PricedGrammars
