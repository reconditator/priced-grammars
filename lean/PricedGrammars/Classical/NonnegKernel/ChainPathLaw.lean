/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Martingale.Basic
public import PricedGrammars.Classical.NonnegKernel.DoobTransform
public import PricedGrammars.Classical.NonnegKernel.Potential
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# The chain's path law

A substochastic nonnegative kernel `K` on a type `ι` (every row sums to at most one) is the
transition kernel of a Markov chain killed at its missing row mass. This module builds the chain's
path law: the state space is `Option ι`, with `none` an absorbing cemetery that receives that
mass `1 - ∑' j, K i j`, and the law of the whole path `ℕ → Option ι` from an arbitrary initial
measure on `Option ι` is Ionescu-Tulcea's trajectory measure of the step kernel. It then reads
the chain's basic quantities through the kernel: the masses of finite paths, the Markov property
at a fixed time, the probability of surviving forever, the expected number of visits, and the
values of an excessive (harmonic) function along the path as a supermartingale (martingale).

## Main definitions

* `NonnegKernel.IsSubstochastic K` — every row of `K` sums to at most one.
* `NonnegKernel.stepKernel K hK` — the Markov kernel on `Option ι` of one step of the chain.
* `NonnegKernel.pathLaw K hK μ` — the law of the path started from the measure `μ`.

## Main results

* `NonnegKernel.pathLaw_setOf_forall_le_eq`, `NonnegKernel.pathLaw_setOf_forall_le_eq_some` —
  the mass of the paths following `p` up to time `m` is `μ {p 0}` times the product of the
  one-step probabilities (the entries `K (p i) (p (i + 1))` along a path of states), for every
  initial measure `μ`.
* `NonnegKernel.lintegral_pathLaw_shift`, `NonnegKernel.map_shift_restrict_pathLaw`,
  `NonnegKernel.pathLaw_inter_shift_of_measurableSet_piLE`,
  `NonnegKernel.pathLaw_eval_eq_inter_shift`, `NonnegKernel.condExp_indicator_shift_pathLaw` —
  the Markov property at a fixed time `n`: the path shifted by `n` has, given the path up to
  time `n`, the law of the chain started at the state at time `n`; in integral form for
  nonnegative functions of the past and the future, in measure form on cylinders, along the
  natural filtration, given the state alone, and as a conditional expectation (finite initial
  measure). All at countable `ι`.
* `NonnegKernel.lintegral_pathLaw_eval_elim` — the `n`-step law: a function `u` of the state at
  time `n` integrates as `K ^ n • u` against the initial measure (countable `ι`).
* `NonnegKernel.pathLaw_dirac_some_survives` — from `some x` the chain never reaches the cemetery
  with probability `harmonicPart K 1 x` (countable `ι`);
  `NonnegKernel.IsSubstochastic.isHarmonic_harmonicPart_one`, `NonnegKernel.harmonicPart_one_ne_top`
  — the survival function is harmonic for a substochastic kernel, and finite.
* `NonnegKernel.isPiSystem_setOf_forall_le_eq`, `NonnegKernel.generateFrom_setOf_forall_le_eq`,
  `NonnegKernel.measurable_measure_of_setOf_forall_le_eq`, `NonnegKernel.setOf_forall_le_eq_cases`
  — the cylinders of paths form a π-system generating the path σ-algebra (countable `ι`), so a
  family of finite path measures is measurable when its cylinder masses are; a cylinder passes
  through the cemetery or through states only.
* `NonnegKernel.lintegral_tsum_pathLaw_eval_elim`,
  `NonnegKernel.lintegral_visits_pathLaw_dirac_some` — expected sums over time are potentials;
  the expected number of visits from `x` to `y` is `green K x y` (countable `ι`).
* `NonnegKernel.supermartingale_pathLaw_eval_elim`, `NonnegKernel.martingale_pathLaw_eval_elim` —
  for `u` excessive (harmonic) and a finite initial measure integrating `u` to a finite value,
  the real process `n ↦ (u (X n)).toReal` (zero at the cemetery) is a supermartingale (a
  martingale) for Mathlib's natural filtration `MeasureTheory.Filtration.piLE` (countable `ι`).

## Modeling decisions

* Killing is a cemetery state: the chain of a substochastic kernel lives on `Option ι`, one minus
  the row sum is the probability of moving to `none`, and `none` is absorbing, so the step kernel is
  a Markov kernel and the path law is the trajectory measure Mathlib builds
  (`ProbabilityTheory.Kernel.trajMeasure`) from the step kernel used at every time.
* `Option ι` carries the discrete σ-algebra, as the scoped instance
  `NonnegKernel.instMeasurableSpaceOption` (`ι` carries no structure of its own); paths carry the
  product σ-algebra.
* The initial measure is any measure on `Option ι`, finite or not (a reference measure of
  infinite mass included); the path law is the mixture of the path laws from the points
  (`NonnegKernel.pathLaw_eq_bind`). Only the martingale statements and the conditional
  expectation take a finite initial measure, as Mathlib's martingale theory does.
* A function `u : ι → [0, ∞]` is read on `Option ι` as `o.elim 0 u`: zero at the cemetery. With
  this reading a harmonic function along the path is a martingale for every substochastic
  kernel, not only for a stochastic one.
* The Markov property is stated at fixed times: in the integral form `F ω η` depends on the past
  `ω` only through the coordinates up to time `n`, with no joint measurability asked.

## Scope

* The definitions hold for any `ι`; the Markov property and the statements built on it assume
  `[Countable ι]`, which their proofs use (finite path measures are determined by the masses of
  single paths; the past is split into countably many cylinders). Whether the countability can be
  dropped is not addressed.
* No strong Markov property at a random time is stated: hitting and last-exit decompositions are
  sums over fixed times of the forms given here.
* The chain is built for substochastic kernels only. A kernel with an excessive function `x` is
  carried to a substochastic kernel by the Doob transform
  (`NonnegKernel.IsExcessive.isSubstochastic_doobTransform`).

## References

C. Ionescu Tulcea, *Mesures dans les espaces produits*, Atti Accad. Naz. Lincei 7 (1949);
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 1 and 7;
J. G. Kemeny, J. L. Snell, A. W. Knapp, *Denumerable Markov Chains*, 2nd ed., Springer 1976.

## Tags

Markov chain, path law, cemetery, Markov property, survival probability, Green kernel,
supermartingale, excessive function
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory ProbabilityTheory Finset Preorder

namespace NonnegKernel

variable {ι : Type*}

/-! ### Substochastic kernels -/

/-- A nonnegative kernel is **substochastic** when every row sums to at most one. -/
def IsSubstochastic (K : NonnegKernel ι) : Prop := ∀ i, ∑' j, K i j ≤ 1

theorem isSubstochastic_iff_smul_one_le {K : NonnegKernel ι} :
    IsSubstochastic K ↔ K • (1 : ι → ℝ≥0∞) ≤ 1 := by
  simp [IsSubstochastic, Pi.le_def, smul_apply]

/-- The Doob transform by an excessive function is substochastic. -/
theorem IsExcessive.isSubstochastic_doobTransform {K : NonnegKernel ι} {x : ι → ℝ≥0∞}
    (hx : IsExcessive K x) : IsSubstochastic (K.doobTransform x) :=
  fun i => tsum_doobTransform_le_one hx i

/-! ### The state space with a cemetery -/

/-- The discrete σ-algebra on `Option ι`: every set of states, the cemetery `none` included, is
measurable. -/
scoped instance instMeasurableSpaceOption : MeasurableSpace (Option ι) := ⊤

/-- Every set of states is measurable in the discrete σ-algebra on `Option ι`. -/
scoped instance instDiscreteMeasurableSpaceOption : DiscreteMeasurableSpace (Option ι) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The **step kernel** of a substochastic kernel `K`, a Markov kernel on `Option ι`: from
`some i` the chain moves to `some j` with probability `K i j` and to the cemetery `none` with
probability `1 - ∑' j, K i j`; the cemetery is absorbing. -/
def stepKernel (K : NonnegKernel ι) (_hK : IsSubstochastic K) : Kernel (Option ι) (Option ι) where
  toFun o := Option.elim o (Measure.dirac none) fun i =>
    Measure.sum (fun j => K i j • Measure.dirac (some j)) + (1 - ∑' j, K i j) • Measure.dirac none
  measurable' := Measurable.of_discrete

variable {K : NonnegKernel ι} (hK : IsSubstochastic K)

@[simp]
theorem stepKernel_none : stepKernel K hK none = Measure.dirac none := rfl

theorem stepKernel_some (i : ι) : stepKernel K hK (some i) =
    Measure.sum (fun j => K i j • Measure.dirac (some j)) +
      (1 - ∑' j, K i j) • Measure.dirac none := rfl

/-- Integration against one step from `some i`: the action of `K` on the states plus one minus the
row sum times the value at the cemetery. Here `K` is substochastic. -/
theorem lintegral_stepKernel_some (i : ι) (f : Option ι → ℝ≥0∞) :
    ∫⁻ o, f o ∂stepKernel K hK (some i) =
      ∑' j, K i j * f (some j) + (1 - ∑' j, K i j) * f none := by
  rw [stepKernel_some, lintegral_add_measure, lintegral_sum_measure, lintegral_smul_measure]
  simp [lintegral_smul_measure, lintegral_dirac]

@[simp]
theorem stepKernel_some_apply_some (i j : ι) : stepKernel K hK (some i) {some j} = K i j := by
  rw [stepKernel_some, Measure.add_apply, Measure.sum_apply _ (MeasurableSet.of_discrete)]
  simp only [Set.mem_singleton_iff, Option.some.injEq, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator, Pi.one_apply, mul_ite,
    mul_one, mul_zero, reduceCtorEq, if_false, add_zero]
  rw [tsum_eq_single j (fun b hb => by simp [hb])]
  simp

@[simp]
theorem stepKernel_some_apply_none (i : ι) :
    stepKernel K hK (some i) {none} = 1 - ∑' j, K i j := by
  rw [stepKernel_some, Measure.add_apply, Measure.sum_apply _ (MeasurableSet.of_discrete)]
  simp

/-- The step kernel of a substochastic kernel is a Markov kernel: the mass sent to the cemetery
makes every row a probability measure. -/
instance isMarkovKernel_stepKernel : IsMarkovKernel (stepKernel K hK) := by
  refine ⟨fun o => ⟨?_⟩⟩
  cases o with
  | none => simp
  | some i =>
    have := lintegral_stepKernel_some hK i 1
    simp only [Pi.one_apply, mul_one, lintegral_one] at this
    rw [this, add_tsub_cancel_of_le (hK i)]

/-! ### The path law -/

variable (K) in
/-- **The chain's path law**: the law on paths `ℕ → Option ι` of the chain of the substochastic
kernel `K` started from the initial measure `μ` (Ionescu-Tulcea's trajectory measure of the step
kernel used at every time). The initial measure is any measure on `Option ι`; it need not be
finite. -/
def pathLaw (μ : Measure (Option ι)) : Measure (ℕ → Option ι) :=
  Kernel.trajMeasure (X := fun _ => Option ι) μ
    (fun n => (stepKernel K hK).comap (fun x => x ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _))

/-- The path law from an initial measure is the mixture of the path laws from its points. Here `K`
is substochastic. -/
theorem pathLaw_eq_bind (μ : Measure (Option ι)) :
    pathLaw K hK μ = μ.bind fun x => pathLaw K hK (Measure.dirac x) := by
  ext s hs
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  simp only [pathLaw, Kernel.trajMeasure]
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (MeasurableEquiv.measurable _)]
  refine lintegral_congr fun x => ?_
  rw [Measure.map_dirac' (MeasurableEquiv.measurable _), Measure.dirac_bind (Kernel.measurable _)]

theorem pathLaw_apply (μ : Measure (Option ι)) {s : Set (ℕ → Option ι)} (hs : MeasurableSet s) :
    pathLaw K hK μ s = ∫⁻ x, pathLaw K hK (Measure.dirac x) s ∂μ := by
  rw [pathLaw_eq_bind, Measure.bind_apply hs Measurable.of_discrete.aemeasurable]

theorem lintegral_pathLaw (μ : Measure (Option ι)) {f : (ℕ → Option ι) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, f ω ∂pathLaw K hK μ = ∫⁻ x, ∫⁻ ω, f ω ∂pathLaw K hK (Measure.dirac x) ∂μ := by
  rw [pathLaw_eq_bind, Measure.lintegral_bind Measurable.of_discrete.aemeasurable hf.aemeasurable]

/-- From a probability measure the path law is a probability measure. -/
instance isProbabilityMeasure_pathLaw (μ : Measure (Option ι)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (pathLaw K hK μ) := by
  unfold pathLaw; infer_instance

@[simp]
theorem pathLaw_univ (μ : Measure (Option ι)) : pathLaw K hK μ Set.univ = μ Set.univ := by
  rw [pathLaw_apply hK μ MeasurableSet.univ]
  simp

/-- From a finite measure the path law is finite. -/
instance isFiniteMeasure_pathLaw (μ : Measure (Option ι)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (pathLaw K hK μ) :=
  ⟨by rw [pathLaw_univ]; exact measure_lt_top μ _⟩

/-- The path law starts from its initial measure. Here `K` is substochastic. -/
@[simp]
theorem pathLaw_map_eval_zero (μ : Measure (Option ι)) :
    (pathLaw K hK μ).map (fun ω => ω 0) = μ := by
  have hx : ∀ x, (pathLaw K hK (Measure.dirac x)).map (fun ω => ω 0) = Measure.dirac x := by
    intro x
    simp only [pathLaw, Kernel.trajMeasure]
    rw [Measure.map_dirac' (MeasurableEquiv.measurable _), Measure.dirac_bind (Kernel.measurable _)]
    have hm : Measurable (fun y : (Π _ : Iic 0, Option ι) => y ⟨0, mem_Iic.2 le_rfl⟩) :=
      measurable_pi_apply _
    have h0 : (fun ω : ℕ → Option ι => ω 0) =
        (fun y : (Π _ : Iic 0, Option ι) => y ⟨0, mem_Iic.2 le_rfl⟩) ∘ frestrictLe 0 := rfl
    rw [h0, ← Measure.map_map hm (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
      Measure.map_dirac' hm]
    rfl
  have he : Measurable (fun ω : ℕ → Option ι => ω 0) := measurable_pi_apply 0
  ext s hs
  rw [Measure.map_apply he hs, pathLaw_apply hK μ (he hs)]
  simp_rw [← Measure.map_apply he hs, hx, Measure.dirac_apply' _ hs]
  exact lintegral_indicator_one hs

/-! ### Cylinders -/

/-- The paths agreeing with `p` up to time `m` form a measurable set. -/
theorem measurableSet_setOf_forall_le_eq (m : ℕ) (p : ℕ → Option ι) :
    MeasurableSet {ω : ℕ → Option ι | ∀ i ≤ m, ω i = p i} := by
  have : {ω : ℕ → Option ι | ∀ i ≤ m, ω i = p i} =
      ⋂ i ∈ Finset.range (m + 1), (fun ω : ℕ → Option ι => ω i) ⁻¹' {p i} := by
    ext ω; simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i (.of_discrete)

theorem pathLaw_setOf_forall_le_eq_of_isProbabilityMeasure (μ : Measure (Option ι))
    [IsProbabilityMeasure μ] (m : ℕ) (p : ℕ → Option ι) :
    pathLaw K hK μ {ω | ∀ i ≤ m, ω i = p i} =
      μ {p 0} * ∏ i ∈ range m, stepKernel K hK (p i) {p (i + 1)} := by
  induction m with
  | zero =>
    simp only [nonpos_iff_eq_zero, forall_eq, range_zero, prod_empty, mul_one]
    have he : Measurable (fun ω : ℕ → Option ι => ω 0) := measurable_pi_apply 0
    conv_rhs => rw [← pathLaw_map_eval_zero hK μ, Measure.map_apply he (.of_discrete)]
    rfl
  | succ m ih =>
    have hm : Measurable (fun x : ℕ → Option ι => (frestrictLe m x, x (m + 1))) := by fun_prop
    set S : Set (Π _ : Iic m, Option ι) := {y | ∀ i : Iic m, y i = p i} with hSdef
    have hS : MeasurableSet S := by
      rw [hSdef, Set.ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      have := measurable_pi_apply (X := fun _ : Iic m => Option ι) i
        (MeasurableSet.of_discrete (s := ({p i} : Set (Option ι))))
      exact this
    have hset : {ω : ℕ → Option ι | ∀ i ≤ m + 1, ω i = p i} =
        (fun x : ℕ → Option ι => (frestrictLe m x, x (m + 1))) ⁻¹'
          (S ×ˢ ({p (m + 1)} : Set (Option ι))) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, hSdef,
        frestrictLe_apply, Subtype.forall, mem_Iic]
      constructor
      · intro h; exact ⟨fun i hi => h i (hi.trans (Nat.le_succ m)), h _ le_rfl⟩
      · rintro ⟨h, h'⟩ i hi
        rcases Nat.lt_or_eq_of_le hi with hi | rfl
        · exact h i (Nat.lt_succ_iff.1 hi)
        · exact h'
    have hpre : (fun x : ℕ → Option ι => frestrictLe m x) ⁻¹' S =
        {ω : ℕ → Option ι | ∀ i ≤ m, ω i = p i} := by
      ext ω; simp [hSdef]
    rw [hset, ← Measure.map_apply hm (hS.prod (.of_discrete)), pathLaw,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply_prod hS (.of_discrete),
      setLIntegral_congr_fun hS (g := fun _ => stepKernel K hK (p m) {p (m + 1)}),
      setLIntegral_const, Measure.map_apply (measurable_frestrictLe m) hS, ← pathLaw, hpre, ih,
      prod_range_succ]
    · ring
    · intro y hy
      simp only [Kernel.comap_apply]
      rw [hy ⟨m, mem_Iic.2 le_rfl⟩]

/-- **The mass of a cylinder**: the paths agreeing with `p` up to time `m` have mass the initial
mass of `p 0` times the product of the one-step probabilities along `p`. The initial measure is
arbitrary (infinite masses included). Here `K` is substochastic. -/
theorem pathLaw_setOf_forall_le_eq (μ : Measure (Option ι)) (m : ℕ) (p : ℕ → Option ι) :
    pathLaw K hK μ {ω | ∀ i ≤ m, ω i = p i} =
      μ {p 0} * ∏ i ∈ range m, stepKernel K hK (p i) {p (i + 1)} := by
  rw [pathLaw_apply hK μ (measurableSet_setOf_forall_le_eq m p)]
  simp_rw [pathLaw_setOf_forall_le_eq_of_isProbabilityMeasure,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  rw [lintegral_mul_const _ (Measurable.of_discrete), lintegral_indicator_one (.of_discrete)]

/-- A path of states `p` in `ι` has mass `μ {p 0}` times the product of the entries
`K (p i) (p (i + 1))` along it. Here `K` is substochastic. -/
theorem pathLaw_setOf_forall_le_eq_some (μ : Measure (Option ι)) (m : ℕ) (p : ℕ → ι) :
    pathLaw K hK μ {ω | ∀ i ≤ m, ω i = some (p i)} =
      μ {some (p 0)} * ∏ i ∈ range m, K (p i) (p (i + 1)) := by
  rw [pathLaw_setOf_forall_le_eq hK μ m (fun i => some (p i))]
  simp

/-- Two measures on paths, the first finite, that agree on every cylinder are equal. -/
theorem ext_of_setOf_forall_le_eq [Countable ι] {ν ν' : Measure (ℕ → Option ι)}
    [IsFiniteMeasure ν]
    (h : ∀ m (p : ℕ → Option ι),
      ν {ω | ∀ i ≤ m, ω i = p i} = ν' {ω | ∀ i ≤ m, ω i = p i}) : ν = ν' := by
  have hP : IsProjectiveMeasureFamily (fun I : Finset ℕ => ν.map I.restrict) :=
    isProjectiveMeasureFamily_map_restrict (X := fun t (ω : ℕ → Option ι) => ω t)
      (fun t => (measurable_pi_apply t).aemeasurable)
  have hν : IsProjectiveLimit ν (fun I : Finset ℕ => ν.map I.restrict) := fun _ => rfl
  refine hν.unique ?_
  rw [isProjectiveLimit_nat_iff hP]
  intro n
  refine Measure.ext_of_singleton fun y => ?_
  have hy : frestrictLe (π := fun _ => Option ι) n ⁻¹' {y} = {ω : ℕ → Option ι | ∀ i ≤ n,
      ω i = (fun i => if hi : i ≤ n then y ⟨i, mem_Iic.2 hi⟩ else none) i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro rfl i hi; simp [hi]
    · intro hω; funext i
      have := hω i (mem_Iic.1 i.2)
      simpa [mem_Iic.1 i.2] using this
  change ν'.map (frestrictLe n) {y} = ν.map (frestrictLe n) {y}
  rw [Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton y),
    Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton y), hy, h]

/-- A cylinder either passes through the cemetery or is a cylinder through states of `ι`. -/
theorem setOf_forall_le_eq_cases (m : ℕ) (p : ℕ → Option ι) :
    (∃ j ≤ m, p j = none) ∨ ∃ q : ℕ → ι,
      {ω : ℕ → Option ι | ∀ i ≤ m, ω i = p i} = {ω | ∀ i ≤ m, ω i = some (q i)} := by
  by_cases hn : ∃ j ≤ m, p j = none
  · exact Or.inl hn
  · push Not at hn
    obtain ⟨x₀, -⟩ := Option.ne_none_iff_exists'.1 (hn 0 (Nat.zero_le _))
    refine Or.inr ⟨fun i => (p i).getD x₀, ?_⟩
    ext ω
    refine forall₂_congr fun i hi => ?_
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hn i hi)
    simp only [hy, Option.getD_some]

/-- The cylinders of paths form a π-system. -/
theorem isPiSystem_setOf_forall_le_eq :
    IsPiSystem {s : Set (ℕ → Option ι) |
      ∃ (m : ℕ) (p : ℕ → Option ι), s = {ω | ∀ i ≤ m, ω i = p i}} := by
  have key : ∀ m m' (p p' : ℕ → Option ι), m ≤ m' → ∀ ω : ℕ → Option ι,
      (∀ i ≤ m, ω i = p i) → (∀ i ≤ m', ω i = p' i) →
      {ω : ℕ → Option ι | ∀ i ≤ m, ω i = p i} ∩ {ω | ∀ i ≤ m', ω i = p' i} =
        {ω | ∀ i ≤ m', ω i = p' i} := by
    intro m m' p p' hle ω hω hω'
    refine Set.inter_eq_right.2 fun ω' h' i hi => ?_
    exact (h' i (hi.trans hle)).trans ((hω' i (hi.trans hle)).symm.trans (hω i hi))
  rintro _ ⟨m, p, rfl⟩ _ ⟨m', p', rfl⟩ ⟨ω, hω, hω'⟩
  rcases le_total m m' with hle | hle
  · exact ⟨m', p', key m m' p p' hle ω hω hω'⟩
  · exact ⟨m, p, by rw [Set.inter_comm]; exact key m' m p' p hle ω hω' hω⟩

/-- The cylinders of paths generate the σ-algebra of the path space. -/
theorem generateFrom_setOf_forall_le_eq [Countable ι] :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Option ι)) =
      MeasurableSpace.generateFrom
        {s : Set (ℕ → Option ι) |
          ∃ (m : ℕ) (p : ℕ → Option ι), s = {ω | ∀ i ≤ m, ω i = p i}} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [← generateFrom_measurableCylinders]
    refine MeasurableSpace.generateFrom_le fun t ht => ?_
    obtain ⟨s, S, -, rfl⟩ := (mem_measurableCylinders t).1 ht
    set n := s.sup id
    have hsn : ∀ i ∈ s, i ≤ n := fun i hi => Finset.le_sup (f := id) hi
    let ext : (Fin (n + 1) → Option ι) → ℕ → Option ι := fun z i =>
      if hi : i < n + 1 then z ⟨i, hi⟩ else none
    have hext : ∀ ω : ℕ → Option ι, ∀ i ≤ n, ext (fun j => ω j) i = ω i := fun ω i hi =>
      dif_pos (Nat.lt_succ_of_le hi)
    have hcyl : cylinder s S = ⋃ z : Fin (n + 1) → Option ι,
        {ω | s.restrict (ext z) ∈ S ∧ ∀ i ≤ n, ω i = ext z i} := by
      ext ω
      simp only [mem_cylinder, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hω
        refine ⟨fun j => ω j, ?_, fun i hi => (hext ω i hi).symm⟩
        convert hω using 1
        funext i
        exact hext ω i (hsn i i.2)
      · rintro ⟨z, hz, hω⟩
        convert hz using 1
        funext i
        exact hω i (hsn i i.2)
    rw [hcyl]
    refine MeasurableSet.iUnion fun z => ?_
    by_cases hz : s.restrict (ext z) ∈ S
    · simp only [hz, true_and]
      exact MeasurableSpace.measurableSet_generateFrom ⟨n, ext z, rfl⟩
    · simp only [hz, false_and, Set.ofPred_false]
      exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
  · rintro _ ⟨m, p, rfl⟩
    exact measurableSet_setOf_forall_le_eq m p

/-- **A family of finite path measures is measurable when its cylinder masses are**: a family of
finite measures on paths whose masses of every cylinder and of the whole space are measurable is
a measurable map into measures. -/
theorem measurable_measure_of_setOf_forall_le_eq [Countable ι] {X : Type*} [MeasurableSpace X]
    {μ : X → Measure (ℕ → Option ι)} [∀ x, IsFiniteMeasure (μ x)]
    (h : ∀ m (p : ℕ → Option ι), Measurable fun x => μ x {ω | ∀ i ≤ m, ω i = p i})
    (huniv : Measurable fun x => μ x Set.univ) : Measurable μ :=
  .measure_of_isPiSystem generateFrom_setOf_forall_le_eq isPiSystem_setOf_forall_le_eq
    (by rintro _ ⟨m, p, rfl⟩; exact h m p) huniv

/-! ### The Markov property at a fixed time -/

theorem measurable_shift (n : ℕ) : Measurable (fun (ω : ℕ → Option ι) (k : ℕ) => ω (n + k)) :=
  measurable_pi_lambda _ fun k => measurable_pi_apply (n + k)

/-- **The Markov property at a fixed time, from a point**: on the paths that follow `p` up to time
`n`, the path shifted by `n` has the law of the chain started at `p n`, with the mass of those paths
as total mass. Here `K` is substochastic. -/
theorem map_shift_restrict_pathLaw_dirac [Countable ι] (x : Option ι) (n : ℕ)
    (p : ℕ → Option ι) :
    ((pathLaw K hK (Measure.dirac x)).restrict {ω | ∀ i ≤ n, ω i = p i}).map
        (fun ω k => ω (n + k)) =
      pathLaw K hK (Measure.dirac x) {ω | ∀ i ≤ n, ω i = p i} •
        pathLaw K hK (Measure.dirac (p n)) := by
  refine ext_of_setOf_forall_le_eq fun m q => ?_
  rw [Measure.map_apply (measurable_shift n) (measurableSet_setOf_forall_le_eq m q),
    Measure.restrict_apply (measurableSet_setOf_forall_le_eq m q |> measurable_shift n),
    Measure.smul_apply, smul_eq_mul, pathLaw_setOf_forall_le_eq, pathLaw_setOf_forall_le_eq]
  by_cases hq : q 0 = p n
  · set r : ℕ → Option ι := fun i => if i ≤ n then p i else q (i - n) with hr
    have hset : (fun (ω : ℕ → Option ι) (k : ℕ) => ω (n + k)) ⁻¹'
        {ω | ∀ i ≤ m, ω i = q i} ∩ {ω | ∀ i ≤ n, ω i = p i} =
        {ω | ∀ i ≤ n + m, ω i = r i} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hr]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        by_cases hin : i ≤ n
        · simp [hin, h2 i hin]
        · simp only [hin, if_false]
          have := h1 (i - n) (by omega)
          rwa [Nat.add_sub_cancel' (by omega)] at this
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => by simpa [hi] using h i (by omega)⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simpa [hq] using h n (by omega)
        · have := h (n + i) (by omega)
          simpa [show ¬ n + i ≤ n by omega] using this
    rw [hset, pathLaw_setOf_forall_le_eq, prod_range_add,
      Measure.dirac_apply_of_mem (show p n ∈ ({q 0} : Set (Option ι)) by simp [hq]), one_mul]
    have h0 : r 0 = p 0 := by simp [hr]
    rw [h0, mul_assoc]
    congr 2
    · refine prod_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      simp [hr, show i ≤ n by omega, show i + 1 ≤ n by omega]
    · refine prod_congr rfl fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp [hr, hq]
      · simp [hr, show ¬ n + i ≤ n by omega, show ¬ n + i + 1 ≤ n by omega,
          show n + i + 1 - n = i + 1 by omega]
  · have hset : (fun (ω : ℕ → Option ι) (k : ℕ) => ω (n + k)) ⁻¹'
        {ω | ∀ i ≤ m, ω i = q i} ∩ {ω | ∀ i ≤ n, ω i = p i} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2
      exact hq (by simpa using (h1 0 (Nat.zero_le _)).symm.trans (h2 n le_rfl))
    rw [hset, measure_empty, Measure.dirac_apply' (p n) (.of_discrete),
      Set.indicator_of_notMem (by simpa [eq_comm] using hq)]
    simp

/-- **The Markov property at a fixed time**: on the paths that follow `p` up to time `n`, the path
shifted by `n` has the law of the chain started at `p n`, with the mass of those paths as total
mass. The initial measure is arbitrary. Here `K` is substochastic. -/
theorem map_shift_restrict_pathLaw [Countable ι] (μ : Measure (Option ι)) (n : ℕ)
    (p : ℕ → Option ι) :
    ((pathLaw K hK μ).restrict {ω | ∀ i ≤ n, ω i = p i}).map (fun ω k => ω (n + k)) =
      pathLaw K hK μ {ω | ∀ i ≤ n, ω i = p i} • pathLaw K hK (Measure.dirac (p n)) := by
  ext B hB
  have hC := measurableSet_setOf_forall_le_eq (ι := ι) n p
  rw [Measure.map_apply (measurable_shift n) hB, Measure.restrict_apply (measurable_shift n hB),
    Measure.smul_apply, smul_eq_mul, pathLaw_apply hK μ hC,
    pathLaw_apply hK μ ((measurable_shift n hB).inter hC), ← lintegral_mul_const _
      (Measurable.of_discrete)]
  refine lintegral_congr fun x => ?_
  rw [← Measure.restrict_apply (measurable_shift n hB),
    ← Measure.map_apply (measurable_shift n) hB, map_shift_restrict_pathLaw_dirac hK x n p,
    Measure.smul_apply, smul_eq_mul]

/-- The set form of the Markov property at a fixed time. Here `K` is substochastic. -/
theorem pathLaw_inter_shift [Countable ι] (μ : Measure (Option ι)) (n : ℕ) (p : ℕ → Option ι)
    {B : Set (ℕ → Option ι)} (hB : MeasurableSet B) :
    pathLaw K hK μ ({ω | ∀ i ≤ n, ω i = p i} ∩ (fun ω k => ω (n + k)) ⁻¹' B) =
      pathLaw K hK μ {ω | ∀ i ≤ n, ω i = p i} * pathLaw K hK (Measure.dirac (p n)) B := by
  rw [Set.inter_comm, ← Measure.restrict_apply (measurable_shift n hB),
    ← Measure.map_apply (measurable_shift n) hB, map_shift_restrict_pathLaw hK μ n p,
    Measure.smul_apply, smul_eq_mul]

/-- **The Markov property at a fixed time, integrated**: for `F ω η` depending on `ω` only through
its first `n + 1` coordinates and measurable in the future path `η`, integrating `F ω` at the path
shifted by `n` is integrating it against the chain started at `ω n`. Here `K` is substochastic. -/
theorem lintegral_pathLaw_shift [Countable ι] (μ : Measure (Option ι)) (n : ℕ)
    {F : (ℕ → Option ι) → (ℕ → Option ι) → ℝ≥0∞} (hF : ∀ ω, Measurable (F ω))
    (hdep : ∀ ω ω', (∀ i ≤ n, ω i = ω' i) → F ω = F ω') :
    ∫⁻ ω, F ω (fun k => ω (n + k)) ∂pathLaw K hK μ =
      ∫⁻ ω, ∫⁻ η, F ω η ∂pathLaw K hK (Measure.dirac (ω n)) ∂pathLaw K hK μ := by
  set e : (Π _ : Iic n, Option ι) → ℕ → Option ι :=
    fun y i => if hi : i ≤ n then y ⟨i, mem_Iic.2 hi⟩ else none with he
  set A : (Π _ : Iic n, Option ι) → Set (ℕ → Option ι) :=
    fun y => {ω | ∀ i ≤ n, ω i = e y i} with hA
  have hAm : ∀ y, MeasurableSet (A y) := fun y => measurableSet_setOf_forall_le_eq n (e y)
  have hmem : ∀ ω, ω ∈ A (frestrictLe n ω) := fun ω i hi => by simp [he, hi]
  have hAe : ∀ y, ∀ ω ∈ A y, ∀ i ≤ n, ω i = e y i := fun y ω hω => hω
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro y y' hyy'
    refine Set.disjoint_left.2 fun ω h h' => hyy' (funext fun i => ?_)
    have h1 := h i (mem_Iic.1 i.2)
    have h2 := h' i (mem_Iic.1 i.2)
    simp only [he, mem_Iic.1 i.2, dif_pos] at h1 h2
    exact h1.symm.trans h2
  have hunion : (⋃ y, A y) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun ω => ⟨_, hmem ω⟩
  rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hAm hdisj]
  conv_rhs => rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hAm hdisj]
  refine tsum_congr fun y => ?_
  have hFy : ∀ ω ∈ A y, F ω = F (e y) := fun ω hω => hdep _ _ fun i hi => hAe y ω hω i hi
  rw [setLIntegral_congr_fun (hAm y) (g := fun ω => F (e y) (fun k => ω (n + k)))
      (fun ω hω => by simp only [hFy ω hω]), ← lintegral_map (hF _) (measurable_shift n), hA,
    map_shift_restrict_pathLaw hK μ n (e y), lintegral_smul_measure, smul_eq_mul, ← hA]
  conv_rhs => rw [setLIntegral_congr_fun (hAm y)
      (g := fun _ => ∫⁻ η, F (e y) η ∂pathLaw K hK (Measure.dirac (e y n)))
      (fun ω hω => by simp only [hFy ω hω, hAe y ω hω n le_rfl]), setLIntegral_const]
  exact mul_comm _ _

/-! ### One step and `n` steps -/

/-- From a point, the state at time one has the law of one step. Here `K` is substochastic. -/
theorem map_eval_one_pathLaw_dirac (x : Option ι) :
    (pathLaw K hK (Measure.dirac x)).map (fun ω => ω 1) = stepKernel K hK x := by
  simp only [pathLaw, Kernel.trajMeasure]
  rw [Measure.map_dirac' (MeasurableEquiv.measurable _), Measure.dirac_bind (Kernel.measurable _),
    ← Kernel.map_apply _ (measurable_pi_apply 1), Kernel.map_traj_succ_self, Kernel.comap_apply]
  rfl

/-- **One step of the chain at a fixed time**: for `g` depending on the path only up to time `n`,
integrating `g` times a function of the state at time `n + 1` is integrating `g` times the one-step
integral from the state at time `n`. Here `K` is substochastic. -/
theorem lintegral_pathLaw_mul_eval_succ [Countable ι] (μ : Measure (Option ι)) (n : ℕ)
    {g : (ℕ → Option ι) → ℝ≥0∞} (hg : ∀ ω ω', (∀ i ≤ n, ω i = ω' i) → g ω = g ω')
    (f : Option ι → ℝ≥0∞) :
    ∫⁻ ω, g ω * f (ω (n + 1)) ∂pathLaw K hK μ =
      ∫⁻ ω, g ω * ∫⁻ b, f b ∂stepKernel K hK (ω n) ∂pathLaw K hK μ := by
  have hf : Measurable f := Measurable.of_discrete
  have key := lintegral_pathLaw_shift hK μ n (F := fun ω η => g ω * f (η 1))
    (fun ω => (hf.comp (measurable_pi_apply 1)).const_mul _)
    (fun ω ω' h => by funext η; rw [hg ω ω' h])
  refine key.trans (lintegral_congr fun ω => ?_)
  rw [lintegral_const_mul (g ω) (f := fun η : ℕ → Option ι => f (η 1))
    (hf.comp (measurable_pi_apply 1)), ← lintegral_map hf (measurable_pi_apply 1),
    map_eval_one_pathLaw_dirac]

/-- One step integrated against a function vanishing at the cemetery is the action of `K`. Here `K`
is substochastic. -/
theorem lintegral_stepKernel_elim (o : Option ι) (u : ι → ℝ≥0∞) :
    ∫⁻ b, b.elim 0 u ∂stepKernel K hK o = o.elim 0 (K • u) := by
  cases o with
  | none => simp [lintegral_dirac]
  | some i => simp [lintegral_stepKernel_some, smul_apply]

/-- **The `n`-step law**: integrating a function `u` of the state at time `n` (zero at the cemetery)
is integrating `K ^ n • u` against the initial measure. Here `K` is substochastic. -/
theorem lintegral_pathLaw_eval_elim [Countable ι] (μ : Measure (Option ι)) (n : ℕ)
    (u : ι → ℝ≥0∞) :
    ∫⁻ ω, (ω n).elim 0 u ∂pathLaw K hK μ = ∫⁻ o, o.elim 0 (K ^ n • u) ∂μ := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero, one_smul]
    conv_rhs => rw [← pathLaw_map_eval_zero hK μ]
    rw [lintegral_map (Measurable.of_discrete) (measurable_pi_apply 0)]
  | succ n ih =>
    have h := lintegral_pathLaw_mul_eval_succ hK μ n (g := fun _ => 1) (fun _ _ _ => rfl)
      (fun b => b.elim 0 u)
    simp only [one_mul] at h
    rw [h]
    simp_rw [lintegral_stepKernel_elim]
    rw [ih, (pow_succ_smul K n u).1]

/-- From the state `some x`, the state at time `n` is `some y` with probability `K ^ n x y`. Here
`K` is substochastic. -/
theorem pathLaw_dirac_some_eval_eq_some [Countable ι] (n : ℕ) (x y : ι) :
    pathLaw K hK (Measure.dirac (some x)) {ω | ω n = some y} = (K ^ n) x y := by
  classical
  have h := lintegral_pathLaw_eval_elim hK (Measure.dirac (some x)) n
    (fun j => if j = y then 1 else 0)
  rw [lintegral_dirac] at h
  simp only [Option.elim_some, smul_apply, mul_ite, mul_one, mul_zero, tsum_ite_eq] at h
  have hm : MeasurableSet {ω : ℕ → Option ι | ω n = some y} :=
    measurable_pi_apply n (measurableSet_singleton _)
  rw [← h, ← lintegral_indicator_one hm]
  refine lintegral_congr fun ω => ?_
  cases hω : ω n with
  | none => simp [Set.indicator, hω]
  | some j => by_cases hj : j = y <;> simp [Set.indicator, hω, hj]

/-! ### Absorption and survival -/

/-- The cemetery is absorbing along almost every path. Here `K` is substochastic. -/
theorem ae_pathLaw_eval_succ_eq_none [Countable ι] (μ : Measure (Option ι)) :
    ∀ᵐ ω ∂pathLaw K hK μ, ∀ n, ω n = none → ω (n + 1) = none := by
  classical
  rw [ae_all_iff]
  intro n
  have h := lintegral_pathLaw_mul_eval_succ hK μ n (g := fun ω => if ω n = none then 1 else 0)
    (fun ω ω' h => by simp only [h n le_rfl]) (fun b => if b = none then 0 else 1)
  have hz : ∫⁻ ω, (if ω n = none then 1 else 0) *
      ∫⁻ b, (if b = none then 0 else 1) ∂stepKernel K hK (ω n) ∂pathLaw K hK μ = 0 := by
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    cases ω n <;> simp [lintegral_dirac]
  rw [hz] at h
  rw [ae_iff, ← lintegral_indicator_one ?_]
  · refine (lintegral_congr fun ω => ?_).trans h
    by_cases h1 : ω n = none <;> by_cases h2 : ω (n + 1) = none <;>
      simp [Set.indicator, h1, h2]
  · exact ((measurable_pi_apply n (measurableSet_singleton none)).inter
      (measurable_pi_apply (n + 1) (measurableSet_singleton none)).compl).congr
      (by ext ω; simp)

/-- **The survival probability is the harmonic part of the constant one**: from `some x` the chain
stays out of the cemetery forever with probability `harmonicPart K 1 x`. Here `K` is substochastic.
-/
theorem pathLaw_dirac_some_survives [Countable ι] (x : ι) :
    pathLaw K hK (Measure.dirac (some x)) {ω | ∀ n, ω n ≠ none} = harmonicPart K 1 x := by
  have hmeas : ∀ n, MeasurableSet {ω : ℕ → Option ι | ω n ≠ none} := fun n =>
    MeasurableSet.compl (s := {ω : ℕ → Option ι | ω n = none})
      (measurable_pi_apply n (measurableSet_singleton _))
  have hn : ∀ n, pathLaw K hK (Measure.dirac (some x)) {ω | ω n ≠ none} =
      (K ^ n • (1 : ι → ℝ≥0∞)) x := by
    intro n
    have h := lintegral_pathLaw_eval_elim hK (Measure.dirac (some x)) n 1
    rw [lintegral_dirac, Option.elim_some] at h
    rw [← h, ← lintegral_indicator_one (hmeas n)]
    refine lintegral_congr fun ω => ?_
    cases hω : ω n <;> simp [Set.indicator, hω]
  have hset : {ω : ℕ → Option ι | ∀ n, ω n ≠ none} = ⋂ n, {ω | ω n ≠ none} := by
    ext ω; simp
  rw [hset, measure_iInter_of_ae_antitone _ (fun n => (hmeas n).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩, harmonicPart_apply]
  · simp_rw [hn]
  · filter_upwards [ae_pathLaw_eval_succ_eq_none hK (Measure.dirac (some x))] with ω hω
    refine antitone_nat_of_succ_le fun n h => ?_
    exact fun hn' => h (hω n hn')

/-- The survival function `harmonicPart K 1` of a substochastic kernel is harmonic. -/
theorem IsSubstochastic.isHarmonic_harmonicPart_one (hK : IsSubstochastic K) :
    IsHarmonic K (harmonicPart K 1) :=
  isHarmonic_harmonicPart (isSubstochastic_iff_smul_one_le.1 hK) fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (isSubstochastic_iff_smul_one_le.1 hK i)

/-- The survival function is finite. -/
theorem harmonicPart_one_ne_top (K : NonnegKernel ι) (i : ι) : harmonicPart K 1 i ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (harmonicPart_le K 1 i)

/-! ### Visits -/

/-- **Expected visits**: summing a function `u` of the state over all times and integrating gives
the potential of `u` integrated against the initial measure. Here `K` is substochastic. -/
theorem lintegral_tsum_pathLaw_eval_elim [Countable ι] (μ : Measure (Option ι))
    (u : ι → ℝ≥0∞) :
    ∫⁻ ω, ∑' n, (ω n).elim 0 u ∂pathLaw K hK μ = ∫⁻ o, o.elim 0 (potential K u) ∂μ := by
  rw [lintegral_tsum (f := fun n (ω : ℕ → Option ι) => (ω n).elim 0 u)
    fun n => ((Measurable.of_discrete (f := fun o : Option ι => o.elim 0 u)).comp
      (measurable_pi_apply n)).aemeasurable]
  simp_rw [lintegral_pathLaw_eval_elim]
  rw [← lintegral_tsum fun n => Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun o => ?_
  cases o <;> simp [potential]

/-- **The expected number of visits is the Green kernel**: from `some x`, the expected number of
times the chain is at `some y` is `green K x y`. Here `K` is substochastic. -/
theorem lintegral_visits_pathLaw_dirac_some [Countable ι] (x y : ι) :
    ∫⁻ ω, ∑' n, ({ω' | ω' n = some y} : Set (ℕ → Option ι)).indicator 1 ω
      ∂pathLaw K hK (Measure.dirac (some x)) = green K x y := by
  have h := lintegral_tsum_pathLaw_eval_elim hK (Measure.dirac (some x))
    (fun j => (1 : NonnegKernel ι) j y)
  rw [lintegral_dirac, Option.elim_some, ← green_apply_eq_potential] at h
  rw [← h]
  refine lintegral_congr fun ω => tsum_congr fun n => ?_
  cases hω : ω n with
  | none => simp [Set.indicator, hω]
  | some j =>
    by_cases hj : j = y
    · simp [Set.indicator, hω, hj, one_apply_self]
    · simp [Set.indicator, hω, hj, one_apply_of_ne hj]

/-! ### The natural filtration -/

/-- The state at time `n` is measurable for the natural filtration at time `n`. -/
theorem measurable_eval_piLE (n : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => Option ι) n]
      (fun ω : ℕ → Option ι => ω n) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply (X := fun _ : Iic n => Option ι) ⟨n, mem_Iic.2 le_rfl⟩).comp
    (Measurable.of_comap_le le_rfl)

/-- An event of the natural filtration at time `n` depends only on the path up to time `n`. -/
theorem mem_iff_of_measurableSet_piLE {n : ℕ} {s : Set (ℕ → Option ι)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => Option ι) n] s)
    {ω ω' : ℕ → Option ι} (h : ∀ i ≤ n, ω i = ω' i) : ω ∈ s ↔ ω' ∈ s := by
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  obtain ⟨S, -, rfl⟩ := hs
  have : frestrictLe n ω = frestrictLe n ω' := funext fun i => h i (mem_Iic.1 i.2)
  simp [this]

/-- **The Markov property along the natural filtration**: for an event `s` of the natural filtration
at time `n`, the paths in `s` whose shift by `n` lies in `B` have mass the integral over `s` of the
probability of `B` from the state at time `n`. Here `K` is substochastic. -/
theorem pathLaw_inter_shift_of_measurableSet_piLE [Countable ι] (μ : Measure (Option ι))
    {n : ℕ} {s : Set (ℕ → Option ι)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => Option ι) n] s)
    {B : Set (ℕ → Option ι)} (hB : MeasurableSet B) :
    pathLaw K hK μ (s ∩ (fun ω k => ω (n + k)) ⁻¹' B) =
      ∫⁻ ω in s, pathLaw K hK (Measure.dirac (ω n)) B ∂pathLaw K hK μ := by
  have hs' : MeasurableSet s := Filtration.piLE.le n s hs
  have key := lintegral_pathLaw_shift hK μ n
    (F := fun ω η => s.indicator 1 ω * B.indicator 1 η)
    (fun ω => (measurable_one.indicator hB).const_mul _)
    (fun ω ω' h => by
      have h2 := mem_iff_of_measurableSet_piLE hs h
      by_cases h1 : ω ∈ s
      · simp [Set.indicator, h1, h2.1 h1]
      · simp [Set.indicator, h1, mt h2.2 h1])
  rw [← lintegral_indicator_one (hs'.inter (measurable_shift n hB)), ← lintegral_indicator hs']
  refine (lintegral_congr fun ω => ?_).trans (key.trans (lintegral_congr fun ω => ?_))
  · by_cases h1 : ω ∈ s <;> by_cases h2 : (fun k => ω (n + k)) ∈ B <;>
      simp [Set.indicator, h1, h2]
  · rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB]
    by_cases h1 : ω ∈ s <;> simp [Set.indicator, h1]

/-- The Markov property at a fixed time given the state: the paths at `a` at time `n` whose shift
by `n` lies in `B` have mass the mass of being at `a` at time `n` times the probability of `B`
from `a`. -/
theorem pathLaw_eval_eq_inter_shift [Countable ι] (μ : Measure (Option ι)) (n : ℕ) (a : Option ι)
    {B : Set (ℕ → Option ι)} (hB : MeasurableSet B) :
    pathLaw K hK μ ({ω | ω n = a} ∩ (fun ω k => ω (n + k)) ⁻¹' B) =
      pathLaw K hK μ {ω | ω n = a} * pathLaw K hK (Measure.dirac a) B := by
  have hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => Option ι) n]
      {ω : ℕ → Option ι | ω n = a} :=
    measurable_eval_piLE n (MeasurableSet.of_discrete (s := ({a} : Set (Option ι))))
  rw [pathLaw_inter_shift_of_measurableSet_piLE hK μ hs hB,
    setLIntegral_congr_fun (Filtration.piLE.le n _ hs)
      (g := fun _ => pathLaw K hK (Measure.dirac a) B) (fun ω hω => by rw [hω]),
    setLIntegral_const, mul_comm]

/-- One step along the natural filtration: over an event `s` of the filtration at time `n`, a
function `u` of the state at time `n + 1` integrates as `K • u` at time `n`. Here `K` is
substochastic. -/
theorem setLIntegral_pathLaw_eval_succ_elim [Countable ι] (μ : Measure (Option ι)) {n : ℕ}
    {s : Set (ℕ → Option ι)} (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => Option ι) n] s)
    (u : ι → ℝ≥0∞) :
    ∫⁻ ω in s, (ω (n + 1)).elim 0 u ∂pathLaw K hK μ =
      ∫⁻ ω in s, (ω n).elim 0 (K • u) ∂pathLaw K hK μ := by
  have hs' : MeasurableSet s := Filtration.piLE.le n s hs
  have key := lintegral_pathLaw_mul_eval_succ hK μ n (g := s.indicator 1)
    (fun ω ω' h => by
      have h2 := mem_iff_of_measurableSet_piLE hs h
      by_cases h1 : ω ∈ s
      · simp [Set.indicator, h1, h2.1 h1]
      · simp [Set.indicator, h1, mt h2.2 h1])
    (fun b => b.elim 0 u)
  simp_rw [lintegral_stepKernel_elim] at key
  rw [← lintegral_indicator hs', ← lintegral_indicator hs']
  refine (lintegral_congr fun ω => ?_).trans (key.trans (lintegral_congr fun ω => ?_)) <;>
    by_cases h1 : ω ∈ s <;> simp [Set.indicator, h1]

/-- **The Markov property as a conditional expectation**: given the natural filtration at time `n`,
the conditional probability that the path shifted by `n` lies in `B` is the probability of `B` from
the state at time `n`. Here `K` is substochastic and the initial measure is finite. -/
theorem condExp_indicator_shift_pathLaw [Countable ι] (μ : Measure (Option ι)) [IsFiniteMeasure μ]
    (n : ℕ) {B : Set (ℕ → Option ι)} (hB : MeasurableSet B) :
    (fun ω => (pathLaw K hK (Measure.dirac (ω n)) B).toReal) =ᵐ[pathLaw K hK μ]
      (pathLaw K hK μ)[((fun (ω : ℕ → Option ι) k => ω (n + k)) ⁻¹' B).indicator
        (fun _ => (1 : ℝ)) | Filtration.piLE (X := fun _ : ℕ => Option ι) n] := by
  have hB' : MeasurableSet ((fun (ω : ℕ → Option ι) k => ω (n + k)) ⁻¹' B) :=
    measurable_shift n hB
  have hd : Measurable fun o : Option ι => pathLaw K hK (Measure.dirac o) B :=
    Measurable.of_discrete
  have hgm : Measurable fun ω : ℕ → Option ι => pathLaw K hK (Measure.dirac (ω n)) B :=
    hd.comp (measurable_pi_apply n)
  have hfin : ∀ ω : ℕ → Option ι, pathLaw K hK (Measure.dirac (ω n)) B ≠ ⊤ :=
    fun ω => measure_ne_top _ _
  refine ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le n)
    ((integrable_const (1 : ℝ)).indicator hB') (fun s _ _ => ?_) (fun s hs _ => ?_) ?_
  · refine Integrable.integrableOn ?_
    refine (integrable_const (1 : ℝ)).mono'
      (ENNReal.measurable_toReal.comp hgm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  · rw [integral_toReal hgm.aemeasurable (Filter.Eventually.of_forall fun ω => (hfin ω).lt_top),
      ← pathLaw_inter_shift_of_measurableSet_piLE hK μ hs hB, setIntegral_indicator hB',
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  · exact (ENNReal.measurable_toReal.comp (hd.comp
      (measurable_eval_piLE n))).aestronglyMeasurable

/-! ### Excessive functions along the chain -/

theorem integrable_toReal_pathLaw_eval_elim [Countable ι] {u : ι → ℝ≥0∞} (hu : IsExcessive K u)
    (μ : Measure (Option ι)) (hμu : ∫⁻ o, o.elim 0 u ∂μ ≠ ⊤) (n : ℕ) :
    Integrable (fun ω : ℕ → Option ι => ((ω n).elim 0 u).toReal) (pathLaw K hK μ) := by
  refine integrable_toReal_of_lintegral_ne_top
    ((Measurable.of_discrete (f := fun o : Option ι => o.elim 0 u)).comp
      (measurable_pi_apply n)).aemeasurable ?_
  rw [lintegral_pathLaw_eval_elim]
  refine ne_top_of_le_ne_top hμu (lintegral_mono fun o => ?_)
  cases o with
  | none => exact le_rfl
  | some i => exact hu.antitone_pow_smul (Nat.zero_le n) i |>.trans_eq (by simp)

/-- **An excessive function along the chain is a supermartingale**: for `u` excessive for `K`
(`K • u ≤ u`), read as zero at the cemetery, and a finite initial measure integrating `u` to a
finite value, the real values `n ↦ (u (X n)).toReal` form a supermartingale for the natural
filtration. Here `K` is substochastic. -/
theorem supermartingale_pathLaw_eval_elim [Countable ι] {u : ι → ℝ≥0∞} (hu : IsExcessive K u)
    (μ : Measure (Option ι)) [IsFiniteMeasure μ] (hμu : ∫⁻ o, o.elim 0 u ∂μ ≠ ⊤) :
    Supermartingale (fun n (ω : ℕ → Option ι) => ((ω n).elim 0 u).toReal) Filtration.piLE
      (pathLaw K hK μ) := by
  have hm : ∀ n, Measurable fun ω : ℕ → Option ι => (ω n).elim 0 u := fun n =>
    (Measurable.of_discrete (f := fun o : Option ι => o.elim 0 u)).comp (measurable_pi_apply n)
  have hfin : ∀ n, ∫⁻ ω, (ω n).elim 0 u ∂pathLaw K hK μ ≠ ⊤ := fun n => by
    rw [lintegral_pathLaw_eval_elim]
    refine ne_top_of_le_ne_top hμu (lintegral_mono fun o => ?_)
    cases o with
    | none => exact le_rfl
    | some i => exact hu.antitone_pow_smul (Nat.zero_le n) i |>.trans_eq (by simp)
  refine supermartingale_of_setIntegral_succ_le (fun n => ?_)
    (integrable_toReal_pathLaw_eval_elim hK hu μ hμu) fun n s hs => ?_
  · exact (ENNReal.measurable_toReal.comp
      ((Measurable.of_discrete (f := fun o : Option ι => o.elim 0 u)).comp
        (measurable_eval_piLE n))).stronglyMeasurable
  · have hs' : MeasurableSet s := Filtration.piLE.le n s hs
    rw [integral_toReal (hm _).aemeasurable (ae_restrict_of_ae (ae_lt_top (hm _) (hfin _))),
      integral_toReal (hm _).aemeasurable (ae_restrict_of_ae (ae_lt_top (hm _) (hfin _)))]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top (hfin n) (setLIntegral_le_lintegral s _)) ?_
    rw [setLIntegral_pathLaw_eval_succ_elim hK μ hs]
    refine setLIntegral_mono (hm n) fun ω _ => ?_
    cases ω n with
    | none => exact le_rfl
    | some i => exact hu i

/-- **A harmonic function along the chain is a martingale**: for `u` harmonic for `K`
(`K • u = u`), read as zero at the cemetery, and a finite initial measure integrating `u` to a
finite value, the real values `n ↦ (u (X n)).toReal` form a martingale for the natural
filtration. The kernel need only be substochastic: the mass lost to the cemetery carries the
value zero. -/
theorem martingale_pathLaw_eval_elim [Countable ι] {u : ι → ℝ≥0∞} (hu : IsHarmonic K u)
    (μ : Measure (Option ι)) [IsFiniteMeasure μ] (hμu : ∫⁻ o, o.elim 0 u ∂μ ≠ ⊤) :
    Martingale (fun n (ω : ℕ → Option ι) => ((ω n).elim 0 u).toReal) Filtration.piLE
      (pathLaw K hK μ) := by
  refine martingale_of_setIntegral_eq_succ (fun n => ?_)
    (integrable_toReal_pathLaw_eval_elim hK hu.isExcessive μ hμu) fun n s hs => ?_
  · exact (ENNReal.measurable_toReal.comp
      ((Measurable.of_discrete (f := fun o : Option ι => o.elim 0 u)).comp
        (measurable_eval_piLE n))).stronglyMeasurable
  · have hm : ∀ n, Measurable fun ω : ℕ → Option ι => (ω n).elim 0 u := fun n =>
      (Measurable.of_discrete (f := fun o : Option ι => o.elim 0 u)).comp (measurable_pi_apply n)
    have hfin : ∀ n, ∫⁻ ω, (ω n).elim 0 u ∂pathLaw K hK μ ≠ ⊤ := fun n => by
      rw [lintegral_pathLaw_eval_elim, hu.pow_smul]
      exact hμu
    rw [integral_toReal (hm _).aemeasurable (ae_restrict_of_ae (ae_lt_top (hm _) (hfin _))),
      integral_toReal (hm _).aemeasurable (ae_restrict_of_ae (ae_lt_top (hm _) (hfin _))),
      setLIntegral_pathLaw_eval_succ_elim hK μ hs, hu]

end NonnegKernel
