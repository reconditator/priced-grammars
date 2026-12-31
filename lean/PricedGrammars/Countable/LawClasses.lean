/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.Lumping

/-!
# Classes of laws on a countable skeleton

For a row function `Q` (the rows of a law) on a countable skeleton this module defines:
* the conditions of *class T*: a bounded Perron vector of the mean matrix (T1,
  `NonnegKernel.BoundedPerronVector`), boundedly many references per production or a bounded second
  moment of the number of references (T2), and a *finishing floor* (T3): `Q_R(height ≤ n) ≥ c > 0`
  at every rule, through the masses of the finite derivations of bounded height;
* *class D*: an irreducible mean matrix with T1, boundedly many references per production, T3 and a
  Doeblin condition (Dn), and a *hub*: the Doeblin condition at a point mass;
* *light-block* at a rule `o`: the taboo gap of the mean matrix at `o`;
* *lumpability* over a partition `π : V → W` of the rules: the law of the vector of class counts of
  the references of the drawn production depends only on the class of the rule, with the mean matrix
  of the class counts `M_𝔓`;
* the local extinction probability `q(R, A)`, local survival, strong local survival;
* a *hub floor*: a rule `o` and `c > 0` with the probability that a derivation contains an `o`-node
  at least `c` from every rule, the probability that no `o`-node appears being read as the
  decreasing limit, from `𝟙`, of the tree system with `o` killed (a reading, not proved here);
* the *cells* 1 to 6 and cell 7 by the rates and finishing.

## Main definitions

* `CountableSkeleton.HasBoundedRefCountSecondMoment` — `Σ_p Q(p|R)|p|²` bounded over the rules.
* `CountableSkeleton.heightMass`, `CountableSkeleton.HasFinishingFloor` — the mass of the
  derivations of height at most `n`; a finishing floor.
* `CountableSkeleton.IsClassT`, `CountableSkeleton.IsClassD`, `CountableSkeleton.IsHub` — class T,
  class D, a hub.
* `CountableSkeleton.IsLightBlock` — light-block at a rule.
* `CountableSkeleton.classCountMean`, `CountableSkeleton.lumpedMeanMatrix`,
  `CountableSkeleton.IsLumpable` — the mean class counts, `M_𝔓`, lumpability.
* `CountableSkeleton.localExtinctionProb`, `CountableSkeleton.HasLocalSurvival`,
  `CountableSkeleton.HasStrongLocalSurvival` — `q(R, A)`, LS, strong local survival.
* `CountableSkeleton.avoidanceMap`, `CountableSkeleton.avoidanceVector`,
  `CountableSkeleton.HasHubFloor` — the tree system with a set killed, its limit from `𝟙`, a hub
  floor.
* `CountableSkeleton.IsCell1` … `CountableSkeleton.IsCell6`, `CountableSkeleton.IsCell7`,
  `CountableSkeleton.IsCell7s`, `CountableSkeleton.IsCell7n` — the
  cells.

## Main results

* `CountableSkeleton.heightMass_eq_iterate` — the mass of the derivations of height at most `n` is
  the `n`-th iterate of the tree system from `0`; no hypothesis.
* `CountableSkeleton.IsLumpable.lumpedMeanMatrix_apply` — for a lumpable row function, `M_𝔓` at the
  class of `R` is the mean class count at `R`.
* `CountableSkeleton.avoidanceVector_le_one`, `CountableSkeleton.avoidanceVector_of_mem`,
  `CountableSkeleton.avoidanceVector_anti` — the avoidance vector is at most one, zero on the killed
  set, and antitone in the set.
* `CountableSkeleton.extinctionVector_le_localExtinctionProb`,
  `CountableSkeleton.localExtinctionProb_le_one` (for a law),
  `CountableSkeleton.localExtinctionProb_anti` — `q(R) ≤ q(R, A) ≤ 1`, and `q(R, ·)` antitone in
  the set.
* `CountableSkeleton.avoidanceVector_le_of_forall_generatingMap_le`,
  `CountableSkeleton.localExtinctionProb_le_of_forall_generatingMap_le` — if the tree system of a
  row function is at most that of a law on `[0, 1]`, so are the avoidance vector and the local
  extinction probability.
* `CountableSkeleton.isCell7_iff` — cell 7 is cell 7s or cell 7n.

## Modeling decisions

* **Row functions.** As the mean matrix, every class reads a row function; a law enters through
  `CountableSkeleton.ProperLaw.rows`; properness, strict positivity and irreducibility are
  carried by the statements that need them.
* **T1 is data.** A bounded Perron vector is a structure carrying `ρ_pf` and `v^pf`; class T and
  class D ask for one to exist, and statements naming `ρ_pf` take the structure.
* **The finishing floor reads finite derivations.** `Q_R(height ≤ n)` is the mass of the finite
  derivations of height at most `n` (a single node has height one); the floor quantifies over `n`,
  so the height convention does not matter.
* **The hub floor and local extinction through the tree system.** No law on infinite derivations
  is built. The `n`-th iterate from `𝟙` of the tree system with a set `A` killed is the generating
  recursion over the first `n` generations, `0` at a node of `A` and `1` at an open node of depth
  `n`: for a law, the probability that no node of `A` appears to depth `n` (a reading, not proved
  here); `avoidanceVector` is the infimum over `n`. `localExtinctionProb` runs the tree system `n`
  steps from that vector and takes the supremum over `n`: for a law, the probability that `A` is
  visited at finitely many depths (a reading). Neither reading as an event of an infinite
  derivation is a declaration here. The hub floor is written `c + avoidanceVector ≤ 1`, local
  survival as `q(R, {o}) < 1`, with no truncated subtraction.
* **Cells at every rule.** The rate conditions of a cell are asked at every rule; at an irreducible
  mean matrix the rates are the same at every rule. Fin is `CountableSkeleton.IsFinishing`.
* **A partition is a map** `π : V → W`; its finiteness is carried by the statements that need it.
  `M_𝔓` is read at a chosen rule of each class (`0` at a class with no rule); for a lumpable row
  function it does not depend on the choice.

## Scope

The equivalence of (Dn) and a hub, and the identification of `avoidanceVector` and
`localExtinctionProb` with probabilities on infinite derivations, are not proved (the second needs
the process on infinite derivations). Nothing relates local survival to the local rate.

## Tags

countable skeleton, law, class T, class D, Perron vector, Doeblin, lumpable, hub floor, cells,
local survival, strong local survival, local extinction
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-! ### Class T and class D -/

/-- **A bounded second moment of the number of references**: `Σ_p Q(p|R)|p|²` is bounded over the
rules (the second form of T2; the first is `CountableSkeleton.HasBoundedRefs`). -/
def HasBoundedRefCountSecondMoment (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  ∃ c : ℝ≥0, ∀ R, ∑' p, Q R p * (G.refCount p : ℝ≥0∞) ^ 2 ≤ c

/-- **The mass of the derivations of height at most `n`** from `R` under a row function: for a law,
`Q_R(height ≤ n)`. -/
def heightMass (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, if τ.height ≤ n then G.derivMass Q τ else 0

/-- **A finishing floor** (T3): a height `n` and `c > 0` with `Q_R(height ≤ n) ≥ c` at every
rule. -/
def HasFinishingFloor (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  ∃ n : ℕ, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ R, c ≤ G.heightMass Q n R

/-- **Class T**: a bounded Perron vector of the mean matrix (T1), boundedly many references per
production or a bounded second moment of the number of references (T2), and a finishing floor
(T3). -/
def IsClassT (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  Nonempty (G.meanMatrix Q).BoundedPerronVector ∧
    (G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q) ∧ G.HasFinishingFloor Q

/-- **Class D**: an irreducible mean matrix with a bounded Perron vector, boundedly many references
per production, a finishing floor and a Doeblin condition (Dn) `M_Q^n(R,S) ≥ c 𝔡(S)`. -/
def IsClassD (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  (G.meanMatrix Q).IsIrreducible ∧ Nonempty (G.meanMatrix Q).BoundedPerronVector ∧
    G.HasBoundedRefs ∧ G.HasFinishingFloor Q ∧
    ∃ (n : ℕ) (c : ℝ≥0∞) (𝔡 : PMF V), (G.meanMatrix Q).IsDoeblin n c 𝔡

/-- A **hub** `o`: `n ≥ 1`, `c > 0` and `M_Q^n(R, o) ≥ c` at every rule, the Doeblin condition at
the point mass at `o` (`NonnegKernel.isDoeblin_pure_iff`). -/
def IsHub (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (o : V) (c : ℝ≥0∞) : Prop :=
  (G.meanMatrix Q).IsDoeblin n c (PMF.pure o)

/-- **Light-block at `o`**: the block growth rate at `o` lies strictly below the local rate at
`o`, and the column of `o` of the mean matrix is bounded (the taboo gap of the mean matrix). -/
def IsLightBlock (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) : Prop :=
  (G.meanMatrix Q).HasTabooGap o

/-! ### Lumpable laws -/

/-- **The mean class count**: the mean number of references to rules of the class `b` in the
references of the production drawn at `R`, for a partition `π` of the rules. -/
def classCountMean {W : Type*} (Q : ∀ R, G.Production R → ℝ≥0∞) (π : V → W) (R : V) (b : W) :
    ℝ≥0∞ :=
  ∑' p, Q R p * ((G.mult R p).mapDomain π b : ℝ≥0∞)

open Classical in
/-- A row function is **lumpable** over a partition `π` of the rules when the law of the vector of
class counts of the references of the drawn production depends only on the class of the rule. -/
def IsLumpable {W : Type*} (Q : ∀ R, G.Production R → ℝ≥0∞) (π : V → W) : Prop :=
  ∀ R R', π R = π R' → ∀ c : W →₀ ℕ,
    ∑' p, (if (G.mult R p).mapDomain π = c then Q R p else 0) =
      ∑' p, (if (G.mult R' p).mapDomain π = c then Q R' p else 0)

open Classical in
/-- **The mean matrix of the class counts** `M_𝔓(a, b)`: the mean class count of `b` at a rule of
the class `a` (a chosen one; `0` at a class with no rule). -/
def lumpedMeanMatrix {W : Type*} (Q : ∀ R, G.Production R → ℝ≥0∞) (π : V → W) :
    NonnegKernel W :=
  fun a b => if h : ∃ R, π R = a then G.classCountMean Q π h.choose b else 0

/-! ### The hub floor and local extinction -/

open Classical in
/-- **The tree system with a set `A` of rules killed**: `0` at the rules of `A`, and the tree
system of `Q` at every other rule. -/
def avoidanceMap (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V) : (V → ℝ≥0∞) →o (V → ℝ≥0∞) where
  toFun s R := if R ∈ A then 0 else G.generatingMap Q s R
  monotone' := fun _ _ hst R => by
    by_cases h : R ∈ A
    · simp only [h, if_true, le_refl]
    · simp only [h, if_false]
      exact (G.generatingMap Q).monotone hst R

/-- **The avoidance vector** of a set `A` of rules: the infimum over `n` of the `n`-th iterate from
`𝟙` of the tree system with `A` killed (`0` at `A`, `1` at depth `n`). For a law the `n`-th iterate
reads as the probability that no node of `A` appears to depth `n`, and the infimum as the
probability that a derivation from `R` (finite or not) contains no node of `A`; neither reading is
a declaration here. -/
def avoidanceVector (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V) : V → ℝ≥0∞ :=
  ⨅ n : ℕ, (G.avoidanceMap Q A)^[n] 1

/-- **A hub floor**: a rule `o` and `c > 0` with `c + avoidanceVector Q {o} R ≤ 1` at every rule,
read as: from every rule a derivation contains an `o`-node with probability at least `c`. -/
def HasHubFloor (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  ∃ o : V, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ R, c + G.avoidanceVector Q {o} R ≤ 1

/-- **The local extinction probability** `q(R, A)`: the supremum over `n` of the `n`-th iterate of
the tree system started at the avoidance vector of `A`. For a law the `n`-th iterate reads as the
probability that no node of `A` appears at a generation `≥ n`, and the supremum as the probability
that `A` is visited at finitely many depths; neither reading is a declaration here. -/
def localExtinctionProb (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V) (R : V) : ℝ≥0∞ :=
  ⨆ n : ℕ, (G.generatingMap Q)^[n] (G.avoidanceVector Q A) R

/-- **Local survival at `o`** (LS): `q(R, {o}) < 1` at some rule `R`, read as: from `R` the rule
`o` labels nodes at infinitely many depths with positive probability. With finitely many
references per production every generation of a derivation has finitely many nodes, so "infinitely
many `o`-nodes" and "`o`-nodes at infinitely many depths" are one event; this is a remark, not
a declaration. -/
def HasLocalSurvival (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) : Prop :=
  ∃ R, G.localExtinctionProb Q {o} R < 1

/-- **Strong local survival**: for every finite nonempty set `A` of rules and every rule `R`,
`q(R, A) = q(R)`, read as: survival from `R` and visiting `A` at infinitely many depths agree
up to null events. -/
def HasStrongLocalSurvival (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  ∀ A : Set V, A.Finite → A.Nonempty → ∀ R, G.localExtinctionProb Q A R = G.extinctionVector Q R

/-! ### The cells -/

/-- **Cell 1**: the global rate is below one at every rule. -/
def IsCell1 (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop := ∀ R, G.globalRate Q R < 1

/-- **Cell 2**: the global rate is one and attained at every rule. -/
def IsCell2 (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  ∀ R, G.globalRate Q R = 1 ∧ G.IsGlobalRateAttained Q R

/-- **Cell 3**: the global rate is one and not attained at every rule, and the law finishes. -/
def IsCell3 (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  (∀ R, G.globalRate Q R = 1 ∧ ¬ G.IsGlobalRateAttained Q R) ∧ G.IsFinishing Q

/-- **Cell 4**: the global rate is one at every rule, and the law does not finish. -/
def IsCell4 (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  (∀ R, G.globalRate Q R = 1) ∧ ¬ G.IsFinishing Q

/-- **Cell 5**: the global rate exceeds one at every rule (`∞` included), and the law finishes. -/
def IsCell5 (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  (∀ R, 1 < G.globalRate Q R) ∧ G.IsFinishing Q

/-- **Cell 6**: the global rate exceeds one at every rule, the law does not finish, and the local
rate is at most one at every rule. -/
def IsCell6 (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  (∀ R, 1 < G.globalRate Q R) ∧ ¬ G.IsFinishing Q ∧ ∀ R, G.localRate Q R ≤ 1

/-- **Cell 7**: the local rate exceeds one at every rule. -/
def IsCell7 (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop := ∀ R, 1 < G.localRate Q R

/-- **Cell 7s**: cell 7 with strong local survival. -/
def IsCell7s (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop := G.IsCell7 Q ∧ G.HasStrongLocalSurvival Q

/-- **Cell 7n**: cell 7 without strong local survival. -/
def IsCell7n (Q : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  G.IsCell7 Q ∧ ¬ G.HasStrongLocalSurvival Q

variable {G}

/-! ### API -/

/-- **The height-truncated mass is the iterate of the tree system from zero.** -/
theorem heightMass_eq_iterate (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ) (R : V) :
    G.heightMass Q n R = (G.generatingMap Q)^[n] 0 R :=
  tsum_ite_height_le_derivMass Q n R

/-- **For a lumpable row function, `M_𝔓` at the class of `R` is the mean class count at `R`.** -/
theorem IsLumpable.lumpedMeanMatrix_apply {W : Type*} {Q : ∀ R, G.Production R → ℝ≥0∞}
    {π : V → W} (h : G.IsLumpable Q π) (R : V) (b : W) :
    G.lumpedMeanMatrix Q π (π R) b = G.classCountMean Q π R b := by
  classical
  have hex : ∃ R', π R' = π R := ⟨R, rfl⟩
  rw [lumpedMeanMatrix, dif_pos hex, classCountMean, classCountMean,
    ENNReal.tsum_mul_comp_eq_tsum_fiber (Q _) (fun p => (G.mult _ p).mapDomain π)
      fun c => (c b : ℝ≥0∞),
    ENNReal.tsum_mul_comp_eq_tsum_fiber (Q R) (fun p => (G.mult R p).mapDomain π)
      fun c => (c b : ℝ≥0∞)]
  exact tsum_congr fun c => by rw [h _ R hex.choose_spec c]

open Classical in
theorem avoidanceMap_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V) (s : V → ℝ≥0∞) (R : V) :
    G.avoidanceMap Q A s R = if R ∈ A then 0 else G.generatingMap Q s R := rfl

/-- The avoidance vector is at most one. -/
theorem avoidanceVector_le_one (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V) :
    G.avoidanceVector Q A ≤ 1 :=
  iInf_le (fun n : ℕ => (G.avoidanceMap Q A)^[n] 1) 0

/-- The avoidance vector vanishes on the killed set. -/
theorem avoidanceVector_of_mem (Q : ∀ R, G.Production R → ℝ≥0∞) {A : Set V} {R : V}
    (hR : R ∈ A) : G.avoidanceVector Q A R = 0 := by
  refine le_antisymm ?_ bot_le
  calc G.avoidanceVector Q A R ≤ (G.avoidanceMap Q A)^[1] 1 R :=
        (iInf_le (fun n : ℕ => (G.avoidanceMap Q A)^[n] 1) 1) R
    _ = 0 := by simp [avoidanceMap_apply, hR]

/-- **A larger killed set has a smaller avoidance vector.** -/
theorem avoidanceVector_anti (Q : ∀ R, G.Production R → ℝ≥0∞) {A B : Set V} (hAB : A ⊆ B) :
    G.avoidanceVector Q B ≤ G.avoidanceVector Q A := by
  have hmap : ∀ s, G.avoidanceMap Q B s ≤ G.avoidanceMap Q A s := fun s R => by
    simp only [avoidanceMap_apply]
    by_cases hB : R ∈ B
    · simp [hB]
    · simp [hB, show R ∉ A from fun h => hB (hAB h)]
  have hit : ∀ n : ℕ, (G.avoidanceMap Q B)^[n] 1 ≤ (G.avoidanceMap Q A)^[n] 1 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hmap _).trans ((G.avoidanceMap Q A).monotone ih)
  exact le_iInf fun n => (iInf_le _ n).trans (hit n)

/-- **The tree total is at most the local extinction probability.** -/
theorem extinctionVector_le_localExtinctionProb (Q : ∀ R, G.Production R → ℝ≥0∞) (A : Set V)
    (R : V) : G.extinctionVector Q R ≤ G.localExtinctionProb Q A R := by
  rw [extinctionVector_apply_eq_iSup]
  exact iSup_mono fun n => (Monotone.iterate (G.generatingMap Q).monotone n) bot_le R

/-- **For a law the local extinction probability is at most one.** -/
theorem localExtinctionProb_le_one (Q : G.ProperLaw) (A : Set V) (R : V) :
    G.localExtinctionProb Q.rows A R ≤ 1 := by
  refine iSup_le fun n => ?_
  calc (G.generatingMap Q.rows)^[n] (G.avoidanceVector Q.rows A) R
      ≤ (G.generatingMap Q.rows)^[n] 1 R :=
        (Monotone.iterate (G.generatingMap Q.rows).monotone n) (avoidanceVector_le_one _ _) R
    _ = 1 := by
        rw [Function.iterate_fixed (generatingMap_one Q)]
        rfl

/-- **A larger set has a smaller local extinction probability** (visiting it at finitely many
depths is the stronger event). -/
theorem localExtinctionProb_anti (Q : ∀ R, G.Production R → ℝ≥0∞) {A B : Set V} (hAB : A ⊆ B)
    (R : V) : G.localExtinctionProb Q B R ≤ G.localExtinctionProb Q A R :=
  iSup_mono fun n => (Monotone.iterate (G.generatingMap Q).monotone n)
    (avoidanceVector_anti Q hAB) R

/-- **The avoidance vector is ordered as the tree systems are**: if the tree system of `Q` is at
most that of a law `Q'` on `[0, 1]`, then so is its avoidance vector. -/
theorem avoidanceVector_le_of_forall_generatingMap_le {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : G.ProperLaw} (h : ∀ s ≤ 1, G.generatingMap Q s ≤ G.generatingMap Q'.rows s)
    (A : Set V) :
    G.avoidanceVector Q A ≤ G.avoidanceVector Q'.rows A := by
  have key : ∀ n, (G.avoidanceMap Q A)^[n] 1 ≤ (G.avoidanceMap Q'.rows A)^[n] 1 ∧
      (G.avoidanceMap Q'.rows A)^[n] 1 ≤ 1 := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      constructor <;> intro R <;> rw [avoidanceMap_apply] <;> split_ifs
      · exact zero_le
      · rw [avoidanceMap_apply, if_neg ‹_›]
        exact ((G.generatingMap Q).monotone ih.1 R).trans (h _ ih.2 R)
      · exact zero_le
      · exact ((G.generatingMap Q'.rows).monotone ih.2 R).trans_eq
          (congrFun (generatingMap_one Q') R)
  exact le_iInf fun n => (iInf_le _ n).trans (key n).1

/-- **The local extinction probability is ordered as the tree systems are**: if the tree system of
`Q` is at most that of a law `Q'` on `[0, 1]`, then `q_Q(R, A) ≤ q_{Q'}(R, A)`. -/
theorem localExtinctionProb_le_of_forall_generatingMap_le {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : G.ProperLaw} (h : ∀ s ≤ 1, G.generatingMap Q s ≤ G.generatingMap Q'.rows s)
    (A : Set V) (R : V) :
    G.localExtinctionProb Q A R ≤ G.localExtinctionProb Q'.rows A R := by
  have key : ∀ n,
      (G.generatingMap Q)^[n] (G.avoidanceVector Q A) ≤
          (G.generatingMap Q'.rows)^[n] (G.avoidanceVector Q'.rows A) ∧
        (G.generatingMap Q'.rows)^[n] (G.avoidanceVector Q'.rows A) ≤ 1 := by
    intro n
    induction n with
    | zero => exact ⟨avoidanceVector_le_of_forall_generatingMap_le h A, avoidanceVector_le_one _ _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨((G.generatingMap Q).monotone ih.1).trans (h _ ih.2),
        ((G.generatingMap Q'.rows).monotone ih.2).trans_eq (generatingMap_one Q')⟩
  exact iSup_mono fun n => (key n).1 R

/-- **Cell 7 splits into cells 7s and 7n.** -/
theorem isCell7_iff (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.IsCell7 Q ↔ G.IsCell7s Q ∨ G.IsCell7n Q := by
  unfold IsCell7s IsCell7n
  tauto

end CountableSkeleton

end PricedGrammars

end
