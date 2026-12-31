/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.ChargedOperator.ReferenceSelection
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.Skeleton.RefSetWithCost
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Pricing.ChargedDerivationClosedForm
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Skeleton.ProductiveDepthDecreasingProduction

/-!
# The charge ceiling at general shares, its non-uniformity on a cyclic skeleton, and where the
  depth-lowering productions of a least-depth rule lead

`PricedGrammars.ChargedOperator.ReferenceSelection` defines, at equal shares,
per-production reference
selections `σ` and the matrices
`E_σ[R,S] = #{p ∈ out(R) : σ(p) = S}/n_R`, and `Skeleton.refSet` is the set of productions
of `R` that reference `S`. This module names the share-weighted selection and reference matrices
at an arbitrary share family `m` (no positivity or normalisation assumed), where every production is
counted with weight `m_p/n_R` instead of `1/n_R`, together with the supremum of the mean-matrix
radius over positive charges, depth-lowering productions and the depth-lowering share. It then
proves three things about these objects:

* the selection bound `ρ_sel(G, m)` is not uniform in the shares as soon as a skeleton
  has a cyclic component: for every `ε > 0` some share vector has `ρ_sel(G, m) > 1 − ε`. The share
  vector puts almost all of the out-degree on one production of each rule of a cyclic component, a
  production that references the component again, and the selection sends that production to such a
  rule; the share-weighted selection matrix then keeps at least `1 − δ` of each row of the component
  inside the component, and the indicator of the component certifies `ρ ≥ 1 − δ`;
* on a productive skeleton every rule has a depth-lowering production, along which the
  structural bound unfolds;
* a depth-lowering production of a rule of least depth in its component references nothing in the
  component, so it is an exit (a component is the `Condensation.component G R`, the rules mutually
  reachable with
  `R` together with `R`; an exit production of `S` is the `Condensation.IsExit G S`, a
  production referencing no rule of the component of `S`).

## Main definitions

* `Skeleton.selMatrixAt` — `E_{σ,m}[R,S] = Σ_{p ∈ out(R) : σ(p) = S} m_p/n_R`, over the
  `ReferenceSelection.selSet` (references only).
* `Skeleton.selectionBound` — `ρ_sel(G, m) = max_σ ρ(E_{σ,m})` over the selections
  `ReferenceSelection.IsSel`.
* `Skeleton.ceilingMeanMatrix` — the mean matrix `M_{γ,m}` of the pricing output at the
  from-zero solve `Γ̄_{γ,m}`.
* `Skeleton.ceilingConst` — `κ(G, m) = sup_{γ > 0} ρ(M_{γ,m})`;
  `Skeleton.CeilingBoundedBy` — the junk-free reading of `κ(G, m) ≤ c`.
* `Skeleton.referenceMatrix` — `E^m_D[R,S] = Σ_{p ∈ out(R) : c_p(S) > 0} m_p/n_R`.
* `Skeleton.IsWitnessProduction`, `Skeleton.IsWitnessChoice` — a production all of whose
  references are productive rules of smaller productive depth, and a choice of one at every
  rule.
* `Skeleton.witnessShare` — `m^wit_m = max over witness choices of min_R m_{p^wit_R}/n_R`.

## Main results

Depth-lowering productions and depth:

* `Skeleton.prodStage_depth_witness` — on a skeleton a rule is productive iff it
  lies in some stage, a productive rule lies in the stage of its depth and no earlier one, and
  every productive rule has a depth-lowering production.
* `Skeleton.witnessProduction_isWitnessProduction` — on a productive skeleton the chosen
  production of a rule is a depth-lowering production: every rule it references is productive
  and of strictly smaller depth.
* `Skeleton.exists_isWitnessProduction_structuralBound_eq` — on a productive skeleton every
  rule has a depth-lowering production along which the structural bound unfolds at every
  charge and every share family `m`.
* `Condensation.isExit_of_isWitnessProduction_of_depth_le` — on every skeleton, if `S` lies in the
  component
  of `R` and has depth at most that of every rule of the component, then every depth-lowering
  production of `S` is an exit.

The share-weighted selection matrix and its bound:

* `Skeleton.sum_selMatrixAt_mul`, `Skeleton.selMatrixAt_nonneg` — the rows of the
  share-weighted selection matrix against a test vector, and its sign at nonnegative shares.
* `Skeleton.selMatrixAt_transport` — the share-weighted selection matrix carried along a
  bijection of the productions that preserves the referenced sets.
* `Skeleton.exists_isShareVector_le_selectionBound` — on a skeleton with a
  cyclic component, at every `δ ∈ (0, 1]` some share vector has `1 − δ ≤ ρ_sel(G, m)`.
* `Skeleton.exists_isShareVector_one_sub_lt_selectionBound` — under the same
  hypotheses, for every `ε > 0` some share vector has `1 − ε < ρ_sel(G, m)`.

Otherwise definitional lemmas: entry formulas and unfolding equations.

## Modeling decisions

* **The charge and the shares are separate arguments.** `γ` and `m` are functions on
  productions; the skeleton's `cost` field is never read. The shares are a general family: no
  positivity or normalisation is assumed by any definition.
* **Selections are the ones.** A selection is `σ : (R : V) → G.Production R → V` with
  `ReferenceSelection.IsSel`: `σ R p` is a reference of `p` whenever `p` has one. Productions
  whose selected rule is not a reference of theirs are counted nowhere (the
  `ReferenceSelection.selSet`), so terminal productions contribute to no column.
* **Suprema in `ℝ`.** `selectionBound` and `ceilingConst` are real suprema of `Matrix.realRadius`
  values. The selection index is finite, so `selectionBound` is a maximum whenever a selection
  exists; JUNK VALUE `0` if no selection exists (the `ReferenceSelection.exists_isSel` supplies
  one on a nonempty rule type). The charge index is infinite: JUNK VALUE `0` when the radii are
  unbounded above. Because of that junk, `ceilingConst G m ≤ c` does not by itself bound the
  radius at every charge; `CeilingBoundedBy G m c` states that per-charge bound directly.
* **The mean matrix is read at the from-zero solve.** `ceilingMeanMatrix γ m` is the `meanMatrix`
  of the output `chargedPAtShares γ m Γ̄` at `Γ̄ = chargedLfp γ m`;
  it inherits the junk value of `chargedLfp` at unbounded coordinates. The output is only
  read, never modified.
* **Depth-lowering productions.** `IsWitnessProduction G p` (for `p : G.Production R`) asks that
  every rule `p` references be productive with productive depth smaller than that of `R`
  (`Skeleton.depth`, the index of the first stage of the productivity iteration containing the
  rule). Throughout, "depth" is this productive depth, not the height of a derivation. A
  non-productive rule has none (its depth is `0` and it has no terminal production); on a productive
  skeleton every rule has one. A depth-lowering choice picks one at every rule. The
  identifiers `IsWitnessProduction`, `IsWitnessChoice` and `witnessShare` use "witness" for a
  production that certifies productivity; nothing here is a counterexample.
* **The depth-lowering share.** `witnessShare G m` is the real supremum over depth-lowering choices
  of the real infimum over the rules of `m_{p*_R}/n_R`. Both indices are finite. JUNK VALUES: `0`
  when no depth-lowering choice exists (a rule is non-productive), and the inner infimum is `0`
  when there is no rule (`V` is empty).
* **The cyclic component.** Every rule of a cyclic component lies on a cycle, so it has a production
  referencing the component (`Condensation.reach_self_of_not_isAcyclicComponent` and
  `Condensation.isOnCycle_of_reach_self`); nothing else about the component is used.
* **The concentrated shares.** At every rule `T` one production `b_T` receives `n_T(1 − δ) + δ`
  and every other production `δ`: positive, summing to `n_T`, with `m_{b_T}/n_T ≥ 1 − δ`. The
  lower bound on `ρ_sel` is the column Collatz–Wielandt bound read on the transpose, with the
  indicator of the component as a nonnegative test vector.
* **Components and exits are read as they are.** Components, exits, depth and depth-lowering
  productions are the `Condensation.component`, `Condensation.IsExit`, `Skeleton.depth` and
  `Skeleton.IsWitnessProduction`; nothing is redefined. The least-depth hypothesis is stated
  over
  the component of an arbitrary `R` containing `S`, not only over the component of `S`; the two
  components coincide (`Condensation.component_eq_of_mem`), so the statement covers both readings.
  The exit statement needs no productivity and no cyclicity of the component (on
  an acyclic component every production is already an exit).

## Scope

* Nothing here proves that `selectionBound` is attained or below one, that the radius of the mean
  matrix is bounded by the selection bound at any charge or share, that `ceilingConst` is finite,
  or any bound involving `witnessShare`.
* For the selection bound only the failure of uniformity in the shares is proved, on a skeleton
  with a cyclic component (productivity is not used there). Nothing here says that the radius of
  the pricing output itself tends to one along these shares, and no explicit rate is given.
* The exit statement records only the depth argument: no charge, solved charge or share vector
  appears in it. Nothing is said about exits that are not depth-lowering productions of a
  least-depth rule, nor about which exit production any later computation selects.
* No probability row is formed or modified.

## Tags

charge ceiling, selection bound, share vector, depth-lowering production, productive depth, exit
production, cyclic component, Collatz–Wielandt
-/

@[expose] public section
section CeilingObjects

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The mean matrix at the from-zero solve -/

/-- **The mean matrix at the from-zero solve** `M_{γ,m}[R,S] = Σ_p P_{γ,m}(p|R)·c_p(S)`, the
`meanMatrix` of the output `chargedPAtShares γ m Γ̄` at
`Γ̄ = chargedLfp γ m`. It
inherits the junk value of `chargedLfp` at coordinates whose orbit is unbounded. -/
noncomputable def ceilingMeanMatrix (γ m : ∀ R, G.Production R → ℝ) : Matrix V V ℝ :=
  G.meanMatrix fun _ p => G.chargedPAtShares γ m (G.chargedLfp γ m) p

/-- The entries of the mean matrix at the from-zero solve. -/
@[simp]
lemma ceilingMeanMatrix_apply (γ m : ∀ R, G.Production R → ℝ) (R S : V) :
    G.ceilingMeanMatrix γ m R S =
      ∑ p : G.Production R,
          G.chargedPAtShares γ m (G.chargedLfp γ m) p * (G.mult R p S : ℝ) := rfl

section Selection

variable [DecidableEq V]

/-! ### Selection matrices at shares -/

/-- **The selection matrix at shares** `E_{σ,m}[R,S] = Σ_{p ∈ out(R) : σ(p) = S} m_p/n_R`, the
sum running over the `ReferenceSelection.selSet G σ R S` (productions of `R` whose selected
rule `S` is a reference of theirs). -/
noncomputable def selMatrixAt (σ : (R : V) → G.Production R → V) (m : ∀ R, G.Production R → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun R S => ∑ p ∈ ReferenceSelection.selSet G σ R S, m R p / (G.n R : ℝ)

/-- The entries of the selection matrix at shares. -/
@[simp]
lemma selMatrixAt_apply (σ : (R : V) → G.Production R → V) (m : ∀ R, G.Production R → ℝ) (R S : V) :
    G.selMatrixAt σ m R S = ∑ p ∈ ReferenceSelection.selSet G σ R S, m R p / (G.n R : ℝ) := rfl

/-- **The selection bound** `ρ_sel(G, m) := max_σ ρ(E_{σ,m})`, the real supremum of
`realRadius (selMatrixAt G σ m)` over the selections `σ` (`ReferenceSelection.IsSel`). The
index is finite. JUNK VALUE: `0` when no selection exists. -/
noncomputable def selectionBound (m : ∀ R, G.Production R → ℝ) : ℝ :=
  ⨆ σ : {σ : (R : V) → G.Production R → V // ReferenceSelection.IsSel G σ}, Matrix.realRadius
      (G.selMatrixAt σ.1
      m)

/-- Unfolding the selection bound. -/
lemma selectionBound_eq (m : ∀ R, G.Production R → ℝ) :
    G.selectionBound m =
      ⨆ σ : {σ : (R : V) → G.Production R → V // ReferenceSelection.IsSel G σ},
        Matrix.realRadius (G.selMatrixAt σ.1 m) := rfl

/-! ### The ceiling constant -/

/-- **The ceiling constant** `κ(G, m) := sup_{γ > 0} ρ(M_{γ,m})`, the real supremum of
`realRadius (ceilingMeanMatrix γ m)` over the charges positive on every production
(`IsPositiveCharge`). JUNK VALUE: `0` when these radii are unbounded above (Lean's real
supremum); use `CeilingBoundedBy` for a bound that holds at every charge. -/
noncomputable def ceilingConst (m : ∀ R, G.Production R → ℝ) : ℝ :=
  ⨆ γ : {γ : ∀ R, G.Production R → ℝ // G.IsPositiveCharge γ}, Matrix.realRadius
      (G.ceilingMeanMatrix γ.1
      m)

/-- Unfolding the ceiling constant. -/
lemma ceilingConst_eq (m : ∀ R, G.Production R → ℝ) :
    G.ceilingConst m =
      ⨆ γ : {γ : ∀ R, G.Production R → ℝ // G.IsPositiveCharge γ},
        Matrix.realRadius (G.ceilingMeanMatrix γ.1 m) := rfl

/-- **The ceiling is bounded by `c` at shares `m`**: at every charge positive on every
production, the radius of the mean matrix at the from-zero solve is at most `c`. This is the
reading of `κ(G, m) ≤ c` that does not pass through the junk value of `ceilingConst`. -/
def CeilingBoundedBy (m : ∀ R, G.Production R → ℝ) (c : ℝ) : Prop :=
  ∀ γ : ∀ R, G.Production R → ℝ, G.IsPositiveCharge γ → Matrix.realRadius (G.ceilingMeanMatrix γ m)
      ≤ c

end Selection

/-! ### The reference matrix at shares -/

/-- **The reference matrix at shares** `E^m_D[R,S] := Σ_{p ∈ out(R) : c_p(S) > 0} m_p/n_R`,
over the `Skeleton.refSet G R S`. -/
noncomputable def referenceMatrix (m : ∀ R, G.Production R → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S =>
    ∑ p ∈ Skeleton.refSet G R S, m R p / (G.n R : ℝ)

/-- The entries of the reference matrix at shares. -/
lemma referenceMatrix_apply (m : ∀ R, G.Production R → ℝ) (R S : V) :
    G.referenceMatrix m R S = ∑ p ∈ Skeleton.refSet G R S, m R p / (G.n R : ℝ) := rfl

/-! ### Depth-lowering productions and the depth-lowering share -/

/-- **A depth-lowering production** of `R`: every rule that `p` references is productive and has
smaller productive depth than `R`. A terminal production of a depth-one rule is one. -/
def IsWitnessProduction {R : V} (p : G.Production R) : Prop :=
  ∀ S, G.mult R p S ≠ 0 → G.IsProductive S ∧ G.depth S < G.depth R

/-- On a productive skeleton, the production chosen at a rule is a depth-lowering production:
every rule it references is productive and of strictly smaller depth. -/
theorem witnessProduction_isWitnessProduction (hG : G.Productive) {R : V} :
    G.IsWitnessProduction (G.witnessProduction hG R) :=
  fun S hS => ⟨hG S, G.witnessProduction_spec hG S hS⟩

/-- **A depth-lowering choice**: a production at every rule, each a depth-lowering
production. -/
def IsWitnessChoice (c : (R : V) → G.Production R) : Prop :=
  ∀ R, G.IsWitnessProduction (c R)

/-- **The depth-lowering share** `m^wit_m := max over witness choices c of min_R m_{c(R)}/n_R`, a
real supremum over the (finite) depth-lowering choices of a real infimum over the (finite)
rules. JUNK VALUES: `0` when no depth-lowering choice exists; the infimum is `0` when there is no
rule (`V` is empty). -/
noncomputable def witnessShare (m : ∀ R, G.Production R → ℝ) : ℝ :=
  ⨆ c : {c : (R : V) → G.Production R // G.IsWitnessChoice c},
    ⨅ R : V, m R (c.1 R) / (G.n R : ℝ)

/-- Unfolding the depth-lowering share. -/
lemma witnessShare_eq (m : ∀ R, G.Production R → ℝ) :
    G.witnessShare m =
      ⨆ c : {c : (R : V) → G.Production R // G.IsWitnessChoice c},
        ⨅ R : V, m R (c.1 R) / (G.n R : ℝ) := rfl

/-! ### Stages, depth and depth-lowering productions -/

/-- **Stages, depth and depth-lowering productions** on a skeleton: a rule is productive
iff it lies in some stage; a productive rule lies in the stage of its depth and in no earlier stage;
every productive rule has a production all of whose references are productive rules of strictly
smaller depth. -/
theorem prodStage_depth_witness :
    (∀ R, G.IsProductive R ↔ ∃ k, R ∈ G.prodStage k) ∧
    (∀ R, G.IsProductive R → R ∈ G.prodStage (G.depth R) ∧ ∀ k < G.depth R, R ∉ G.prodStage k) ∧
    (∀ R, G.IsProductive R → ∃ p : G.Production R, G.IsWitnessProduction p) :=
  ⟨fun _ => ⟨G.exists_mem_prodStage, fun ⟨_, hk⟩ => G.isProductive_of_mem_prodStage hk⟩,
    fun _ hR => ⟨G.mem_prodStage_depth hR, fun _ hk => G.not_mem_prodStage_of_lt_depth hk⟩,
    fun _ hR => Skeleton.exists_witness_production_isProductive G hR⟩

/-- On a productive skeleton, every rule has a depth-lowering production along which the
structural bound unfolds at every charge and every share family `m`:
`B_{γ,m}(R) = (n_R / m_p) * (γ(p) + Σ_S c_p(S)·B_{γ,m}(S))`. -/
theorem exists_isWitnessProduction_structuralBound_eq (hG : G.Productive) :
    ∀ R, ∃ p : G.Production R, G.IsWitnessProduction p ∧
      ∀ γ m : G.ProdFun, G.structuralBound γ m R =
        ((G.n R : ℝ) / m R p) * (γ R p + ∑ S, (G.mult R p S : ℝ) * G.structuralBound γ m S) :=
  fun R => ⟨G.witnessProduction hG R, G.witnessProduction_isWitnessProduction hG,
    fun γ m => G.structuralBound_recursion γ m hG⟩

/-! ### The share-weighted selection matrix: rows, sign, and transport -/

section SelMatrixAt

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The share-weighted selection row against a test vector, resummed by production: each
production contributes its share `m_p/n_R` times the value of the test vector at its selected
reference, when that reference is a reference of the production, and nothing
otherwise. -/
theorem sum_selMatrixAt_mul (G : Skeleton V) (σ : (R : V) → G.Production R → V)
    (m : ∀ R, G.Production R → ℝ) (R : V) (v : V → ℝ) :
    ∑ S, G.selMatrixAt σ m R S * v S =
      ∑ p : G.Production R, m R p / (G.n R : ℝ) *
        (if G.mult R p (σ R p) ≠ 0 then v (σ R p) else 0) := by
  simp only [selMatrixAt_apply, Finset.sum_mul, ReferenceSelection.selSet, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (σ R p)]
  · by_cases h : G.mult R p (σ R p) ≠ 0
    · rw [if_pos ⟨rfl, h⟩, if_pos h]
    · rw [if_neg (fun hc => h hc.2), if_neg h, zero_mul, mul_zero]
  · intro S _ hS
    rw [if_neg (fun hc => hS hc.1.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The share-weighted selection matrix is nonnegative at nonnegative shares. -/
theorem selMatrixAt_nonneg (G : Skeleton V) (σ : (R : V) → G.Production R → V)
    {m : ∀ R, G.Production R → ℝ} (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (R S : V) :
    0 ≤ G.selMatrixAt σ m R S :=
  Finset.sum_nonneg fun p _ => div_nonneg (hm R p) (Nat.cast_nonneg _)

end SelMatrixAt

section Transport

variable {V : Type*} [Fintype V] {G G' : Skeleton V} (e : ∀ R, G.Production R ≃ G'.Production
    R)

variable [DecidableEq V]

/-- **The share-weighted selection matrix carried along `e`.** When `e` preserves the referenced
sets and `m'` carries the shares `m`, the selection matrix of `G'` at the carried selection is
that of `G`. -/
theorem selMatrixAt_transport
    (hmult : ∀ R (p : G.Production R) S, G.mult R p S ≠ 0 ↔ G'.mult R (e R p) S ≠ 0)
    {m : ∀ R, G.Production R → ℝ} {m' : ∀ R, G'.Production R → ℝ}
    (hmm : ∀ R (p : G.Production R), m' R (e R p) = m R p) (σ : (R : V) → G.Production R → V) :
    G'.selMatrixAt (fun R p' => σ R ((e R).symm p')) m' = G.selMatrixAt σ m := by
  have hn : ∀ S, G'.n S = G.n S := fun S => (Fintype.card_congr (e S)).symm
  ext R S
  rw [selMatrixAt_apply, selMatrixAt_apply]
  symm
  refine Finset.sum_equiv (e R) (fun p => ?_) (fun p _ => ?_)
  · rw [ReferenceSelection.mem_selSet, ReferenceSelection.mem_selSet, Equiv.symm_apply_apply, hmult
        R p S]
  · rw [hmm, hn]

end Transport

end Skeleton

open Filter Topology in
/-- **The diagonal similarity of the reference matrix by the reciprocal weights as a sum over the
productions that reference the column.** -/
theorem MaskChargeRadius.referenceMatrix_diagConj_eq_sum_refSet {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {m : G.ProdFun} (x : V → ℝ)
    (R S : V) : (G.referenceMatrix m).diagConj (fun T ↦ (x T)⁻¹) R S = ∑ p ∈
    PricedGrammars.Skeleton.refSet G R S, m R p * x R / ((↑(G.n R) : ℝ) * x S) := by
  rw [Matrix.diagConj_apply, Skeleton.referenceMatrix_apply,
    mul_div_assoc, inv_div_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

end PricedGrammars

end CeilingObjects

section CyclicNonUniformity

open scoped BigOperators Topology Matrix Matrix.Norms.Operator ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Shares concentrated on a cycle -/

/-- **Share vectors with `ρ_sel` near one.** On a skeleton with a cyclic component, at
every `δ ∈ (0, 1]` some share vector `m` has `1 − δ ≤ ρ_sel(G, m)`. -/
theorem exists_isShareVector_le_selectionBound (G : Skeleton V)
    (hcyc : (cycComponents G).Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ m : G.ProdFun, G.IsShareVector m ∧ 1 - δ ≤ G.selectionBound m := by
  classical
  obtain ⟨C₀, hC₀⟩ := hcyc
  obtain ⟨R₀, hR₀, -⟩ := (mem_cycComponents G C₀).mp hC₀
  let C : Finset V := component G R₀
  have hR₀C : R₀ ∈ C := mem_component_self G R₀
  -- a boosted production and its target at every rule
  have hbt : ∀ T : V, ∃ p : G.Production T, ∃ U : V, T ∈ C → U ∈ C ∧ G.mult T p U ≠ 0 := by
    intro T
    by_cases hT : T ∈ C
    · have hTcyc : ¬ Condensation.IsAcyclicComponent G T :=
        fun h => hR₀ ((isAcyclicComponent_congr_of_mem_component G hT).mp h)
      obtain ⟨p, U, hU, hp⟩ := isOnCycle_of_reach_self G (reach_self_of_not_isAcyclicComponent G
          hTcyc)
      rw [component_eq_of_mem G hT] at hU
      exact ⟨p, U, fun _ => ⟨hU, hp⟩⟩
    · obtain ⟨p⟩ : Nonempty (G.Production T) :=
        Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero T))
      exact ⟨p, T, fun h => absurd h hT⟩
  choose b t hbt using hbt
  -- the shares
  let m : G.ProdFun := fun T p => δ + if p = b T then (G.n T : ℝ) * (1 - δ) else 0
  have hm : G.IsShareVector m := by
    refine ⟨fun T p => ?_, fun T => ?_⟩
    · have hn : (0 : ℝ) ≤ (G.n T : ℝ) * (1 - δ) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      change 0 < δ + if p = b T then (G.n T : ℝ) * (1 - δ) else 0
      split_ifs <;> linarith
    · change ∑ p : G.Production T, (δ + if p = b T then (G.n T : ℝ) * (1 - δ) else 0) = (G.n T : ℝ)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (G.n T : ℝ) * δ + (G.n T : ℝ) * (1 - δ) = (G.n T : ℝ)
      ring
  -- the selection
  have hkey : ∀ (T : V) (p : G.Production T), ∃ U : V,
      ((∃ S, G.mult T p S ≠ 0) → G.mult T p U ≠ 0) ∧
      (T ∈ C → p = b T → U = t T) := by
    intro T p
    by_cases hTp : T ∈ C ∧ p = b T
    · obtain ⟨hT, rfl⟩ := hTp
      exact ⟨t T, fun _ => (hbt T hT).2, fun _ _ => rfl⟩
    · by_cases hex : ∃ S, G.mult T p S ≠ 0
      · obtain ⟨S, hS⟩ := hex
        exact ⟨S, fun _ => hS, fun hT hp => absurd ⟨hT, hp⟩ hTp⟩
      · exact ⟨T, fun h => absurd h hex, fun hT hp => absurd ⟨hT, hp⟩ hTp⟩
  choose σ hσsel hσb using hkey
  have hσ : ReferenceSelection.IsSel G σ := fun T p h => hσsel T p h
  -- the selection keeps `1 − δ` of every row of `C` inside `C`
  have hEnn : ∀ i j, 0 ≤ G.selMatrixAt σ m i j := fun i j =>
    Finset.sum_nonneg fun p _ => div_nonneg (hm.1 i p).le (Nat.cast_nonneg _)
  have hrow : ∀ T ∈ C, 1 - δ ≤ G.selMatrixAt σ m T (t T) := by
    intro T hT
    have hmem : b T ∈ ReferenceSelection.selSet G σ T (t T) :=
      ReferenceSelection.mem_selSet.mpr ⟨hσb T (b T) hT rfl, (hbt T hT).2⟩
    have hn : (0 : ℝ) < (G.n T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (G.n_ne_zero T))
    have hsingle : m T (b T) / (G.n T : ℝ) ≤ G.selMatrixAt σ m T (t T) := by
      rw [Skeleton.selMatrixAt_apply]
      exact Finset.single_le_sum (f := fun p => m T p / (G.n T : ℝ))
        (fun p _ => div_nonneg (hm.1 T p).le hn.le) hmem
    refine le_trans ?_ hsingle
    change 1 - δ ≤ (δ + if b T = b T then (G.n T : ℝ) * (1 - δ) else 0) / (G.n T : ℝ)
    rw [if_pos rfl, le_div_iff₀ hn]
    nlinarith
  -- the indicator of `C` certifies the radius
  let v : V → ℝ := fun T => if T ∈ C then 1 else 0
  have hv : ∀ T, 0 ≤ v T := fun T => by
    change 0 ≤ if T ∈ C then (1 : ℝ) else 0
    split_ifs <;> norm_num
  have hvR₀ : 0 < v R₀ := by
    change 0 < if R₀ ∈ C then (1 : ℝ) else 0
    rw [if_pos hR₀C]
    exact one_pos
  have hcert : ∀ T, (1 - δ) * v T ≤ Matrix.vecMul v (G.selMatrixAt σ m)ᵀ T := by
    intro T
    rw [Matrix.vecMul_transpose, Matrix.mulVec_apply_eq_sum]
    by_cases hT : T ∈ C
    · have hvt : v (t T) = 1 := if_pos (hbt T hT).1
      calc (1 - δ) * v T = 1 - δ := by
            change (1 - δ) * (if T ∈ C then (1 : ℝ) else 0) = 1 - δ
            rw [if_pos hT, mul_one]
        _ ≤ G.selMatrixAt σ m T (t T) * v (t T) := by rw [hvt, mul_one]; exact hrow T hT
        _ ≤ ∑ S, G.selMatrixAt σ m T S * v S :=
            Finset.single_le_sum (f := fun S => G.selMatrixAt σ m T S * v S)
              (fun S _ => mul_nonneg (hEnn T S) (hv S)) (Finset.mem_univ _)
    · have hvT : v T = 0 := if_neg hT
      rw [hvT, mul_zero]
      exact Finset.sum_nonneg fun S _ => mul_nonneg (hEnn T S) (hv S)
  have hnonempty : Nonempty V := ⟨R₀⟩
  have hle : ENNReal.ofReal (1 - δ) ≤
      spectralRadius ℂ ((G.selMatrixAt σ m).map Complex.ofReal) := by
    have h := Matrix.le_spectralRadius_of_le_vecMul (A := (G.selMatrixAt σ m)ᵀ)
      (fun i j => hEnn j i) hv hvR₀ (by linarith) hcert
    rwa [Matrix.transpose_map, Matrix.spectralRadius_transpose] at h
  have hne : spectralRadius ℂ ((G.selMatrixAt σ m).map Complex.ofReal) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (spectrum.spectralRadius_le_nnnorm _) ENNReal.coe_lt_top)
  refine ⟨m, hm, le_trans ((ENNReal.ofReal_le_iff_le_toReal hne).mp hle) ?_⟩
  exact le_ciSup (f := fun σ : {σ : (R : V) → G.Production R → V // ReferenceSelection.IsSel G σ} =>
    Matrix.realRadius (G.selMatrixAt σ.1 m)) (Finite.bddAbove_range _) ⟨σ, hσ⟩

/-- **The selection bound is not bounded away from one uniformly in the shares.** On a skeleton
with a cyclic component, for every `ε > 0` some share vector `m` has
`1 − ε < ρ_sel(G, m)`. -/
theorem exists_isShareVector_one_sub_lt_selectionBound (G : Skeleton V)
    (hcyc : (cycComponents G).Nonempty) :
    ∀ ε : ℝ, 0 < ε → ∃ m : G.ProdFun, G.IsShareVector m ∧ 1 - ε < G.selectionBound m := by
  intro ε hε
  obtain ⟨m, hm, hle⟩ := exists_isShareVector_le_selectionBound G hcyc
    (δ := min (ε / 2) 1) (lt_min (half_pos hε) one_pos) (min_le_right _ _)
  refine ⟨m, hm, lt_of_lt_of_le ?_ hle⟩
  have : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  linarith

end Skeleton

end PricedGrammars

end CyclicNonUniformity

section LeastDepthExit

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **A depth-lowering production of a least-depth rule of a component is an exit.** If `S` lies in
the component of `R` and no rule of that component has smaller depth than `S`, then a depth-lowering
production `p` of `S` references no rule of the component of `S`: each referenced rule has depth
strictly below that of `S`, while every rule of the component has depth at least that of `S`. -/
theorem isExit_of_isWitnessProduction_of_depth_le {R S : V} (hS : S ∈ component G R)
    (hmin : ∀ T ∈ component G R, G.depth S ≤ G.depth T) {p : G.Production S} (hw :
        G.IsWitnessProduction
        p) :
    IsExit G S p := by
  rintro ⟨T, hT, hne⟩
  rw [component_eq_of_mem G hS] at hT
  exact absurd (hmin T hT) (Nat.not_le_of_lt (hw T hne).2)

end Condensation

end PricedGrammars

end LeastDepthExit
