/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.GradedStrata

/-!
# The graded census: the size-`n` stratum is a finite type

`PricedGrammars.DerivationLaw.BranchingProcess.GradedStrata` defines the graded census of
a skeleton as a `tsum` over the whole derivation type,

    `gradedSum L β n R = ∑' w : G.Derivation R, if nodeCount w = n then (derivMass L w) ^ β else 0`,

which is meaningful in `ℝ≥0∞` for any skeleton but says nothing about the object
being a *finite* sum. Everything one does with a census — its logarithm, its
comparison with a generating function, its supermultiplicativity under grafting
— wants the size-`n` derivations to form a finite type. This file proves that
they do, for an arbitrary skeleton on a finite rule type, and rewrites
the census as a sum over it.

## Main definitions

* `Stratum` — the size-`n` stratum: the derivation trees rooted at `R` that
  apply exactly `n` productions.
* `stratumMax` — the peak mass of a grade: the largest mass any single
  derivation of exactly `n` productions carries.
* `censusCoeff` — the census coefficient `c_n(R)` at grade `β`.

## Main results

* `finite_nodeCount_le`, `finite_stratum` — the budget-`n` and grade-`n` derivation
  sets are finite, for every skeleton on a `Fintype` of rules.
* `instFiniteStratum` — the size-`n` stratum as a finite type.
* `gradedSum_eq_censusCoeff`, `censusCoeff_eq_sum` — the census coefficient
  agrees with the graded sum, and is a `Finset` sum under a `Fintype` instance.
* `le_stratumMax` — the peak mass bounds the mass of every derivation of its
  grade.
* `mgf_eq_tsum_censusCoeff` — **the generating identity**: the total-progeny
  generating function is `∑' n, c_n(R)·z^n` (at `β = 1`), for every
  `z : ℝ≥0∞`, with no hypothesis on the law.

## Modeling decisions

* **The grade is the node count.** `nodeCount` counts the nodes that expand —
  the applications of a production — and leaves cost nothing. That is the
  grading the generating function `mgf L z R = ∑' w, derivMass L w · z^{nodeCount w}`
  of `PricedGrammars.DerivationLaw.BranchingProcess.Tail` uses, so the generating identity
  says exactly that `mgf` is the ordinary generating function of the census
  coefficients.
* `derivMass L w` is the product of the production probabilities of the offspring law
  `L` along the derivation `w`; the census sums these masses (raised to `β`)
  over complete derivations only, so `mgf` and the census see only finite
  derivations, whatever the law.
* **Why finiteness is not automatic.** `Derivation` is an infinite type as
  soon as the skeleton has a cycle: `A → A A | ε` already has infinitely many
  derivation trees. What is finite is each *stratum*, because a `node` costs one
  unit of the budget and has finitely many children (`V` is a `Fintype`, every
  multiplicity is a natural number and each rule has finitely many productions).
* Values live in `ℝ≥0∞`, where every family is summable, so the regrouping by
  grade needs no convergence hypothesis.
* `censusCoeff_eq_sum` takes the `Fintype` instance as an argument: the
  structural fact is `Finite`, and a `Fintype` can be produced from it by
  `Fintype.ofFinite` where a `Finset` sum is wanted.

## Scope

* The census coefficient `censusCoeff` is not given a real form or a bound here;
  in particular nothing here shows it finite.
* That the peak mass `stratumMax` is attained on a nonempty stratum is not proved
  here; only the upper bound `le_stratumMax` is.

## Tags

skeleton, graded census, generating function, stratum, finiteness
-/

@[expose] public section

open scoped ENNReal
open PricedGrammars

namespace PricedGrammars.DerivationLaw

namespace GradedCensusStratum

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The stratum is finite -/

/-- Every child of a node carries at most the node's remaining budget. -/
theorem nodeCount_child_le {R : V} (p : G.Production R)
    (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U) (S : V) (i : Fin (G.mult R p S)) :
    nodeCount (ch S i) ≤ ∑ c : Σ U : V, Fin (G.mult R p U), nodeCount (ch c.1 c.2) :=
  Finset.single_le_sum (f := fun c : Σ U : V, Fin (G.mult R p U) => nodeCount (ch c.1 c.2))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨S, i⟩ : Σ U : V, Fin (G.mult R p U)))

/-- **The budget-`n` derivations form a finite set**, by induction on the budget: a
`node` spends one unit and distributes the rest among finitely many children. -/
theorem finite_nodeCount_le :
    ∀ (n : ℕ) (R : V), {w : G.Derivation R | nodeCount w ≤ n}.Finite := by
  intro n
  induction n with
  | zero =>
      intro R
      refine Set.Subsingleton.finite fun w hw => ?_
      cases w with
      | node p ch =>
          simp only [Set.mem_ofPred_eq, nodeCount_node] at hw
          omega
  | succ n ih =>
      intro R
      classical
      have : Fintype (G.Production R) := G.eFin R
      have hsub : ∀ S : V, Finite {w : G.Derivation S | nodeCount w ≤ n} :=
        fun S => (ih S).to_subtype
      have hdom : Finite ((p : G.Production R) ×
          (∀ S : V, Fin (G.mult R p S) → {w : G.Derivation S | nodeCount w ≤ n})) :=
        inferInstance
      have hrange : (Set.range (fun x : ((p : G.Production R) ×
          (∀ S : V, Fin (G.mult R p S) → {w : G.Derivation S | nodeCount w ≤ n})) =>
            (Skeleton.Derivation.node x.1
              (fun S i => (x.2 S i).1) : G.Derivation R))).Finite :=
        Set.finite_range _
      refine Set.Finite.subset hrange ?_
      rintro w hw
      match w with
      | .node p ch =>
          refine ⟨⟨p, fun S i => ⟨ch S i, ?_⟩⟩, rfl⟩
          have hb : nodeCount (Skeleton.Derivation.node p ch) ≤ n + 1 := hw
          rw [nodeCount_node] at hb
          exact le_trans (nodeCount_child_le p ch S i) (by omega)

/-- The grade-`n` derivations form a finite set. -/
theorem finite_stratum (n : ℕ) (R : V) :
    {w : G.Derivation R | nodeCount w = n}.Finite :=
  (finite_nodeCount_le n R).subset fun _ hw => le_of_eq hw

/-- **The size-`n` stratum**: the derivation trees rooted at `R` that apply
exactly `n` productions. -/
def Stratum (G : Skeleton V) (n : ℕ) (R : V) : Type _ :=
  {w : G.Derivation R // nodeCount w = n}

/-- The size-`n` stratum is a finite type. -/
instance instFiniteStratum (G : Skeleton V) (n : ℕ) (R : V) :
    Finite (Stratum G n R) :=
  (finite_stratum n R).to_subtype

/-- The derivation underlying a stratum element. -/
def Stratum.derivation {n : ℕ} {R : V} (w : Stratum G n R) : G.Derivation R := w.1

/-- The derivation underlying a stratum element applies exactly `n` productions. -/
theorem Stratum.nodeCount_derivation {n : ℕ} {R : V} (w : Stratum G n R) :
    nodeCount w.derivation = n := w.2

/-! ### The census coefficient -/

/-- The **census coefficient** `c_n(R)` at grade `β`: the `β`-weighted count of
the derivations rooted at `R` that apply exactly `n` productions. -/
noncomputable def censusCoeff (L : ProperLaw G) (β : ℝ) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' w : Stratum G n R, (derivMass L w.derivation) ^ β

/-- **Summing over the stratum is summing over the derivations with the grade cut
in.** Used for both the agreement with the graded sum and the generating
identity. -/
theorem tsum_stratum {R : V} (f : G.Derivation R → ℝ≥0∞) (n : ℕ) :
    ∑' w : Stratum G n R, f w.derivation
      = ∑' w : G.Derivation R, (if nodeCount w = n then f w else 0) := by
  classical
  have hinj : Function.Injective (fun w : Stratum G n R => w.derivation) :=
    fun a b hab => Subtype.ext hab
  have hsupp : Function.support (fun w : G.Derivation R =>
      if nodeCount w = n then f w else 0)
      ⊆ Set.range (fun w : Stratum G n R => w.derivation) := by
    intro w hw
    by_cases h : nodeCount w = n
    · exact ⟨⟨w, h⟩, rfl⟩
    · exact absurd (by simp [h] : (if nodeCount w = n then f w else 0) = 0) hw
  rw [← hinj.tsum_eq hsupp]
  exact tsum_congr fun w => by simp [w.nodeCount_derivation]

/-- The census coefficient is the graded sum. -/
theorem gradedSum_eq_censusCoeff (L : ProperLaw G) (β : ℝ) (n : ℕ) (R : V) :
    gradedSum L β n R = censusCoeff L β n R :=
  (tsum_stratum (fun w => (derivMass L w) ^ β) n).symm

/-- The census coefficient as a genuine finite sum. The `Fintype` instance is an
argument: the structural fact is `Finite`, and a `Fintype` is produced from it
by `Fintype.ofFinite` where a `Finset` sum is wanted. -/
theorem censusCoeff_eq_sum (L : ProperLaw G) (β : ℝ) (n : ℕ) (R : V)
    [Fintype (Stratum G n R)] :
    censusCoeff L β n R = ∑ w : Stratum G n R, (derivMass L w.derivation) ^ β :=
  tsum_fintype _

/-! ### The largest derivation of a grade -/

/-- The **peak mass of a grade**: the supremum of the masses of the derivations of exactly `n`
productions (attained when the stratum is nonempty). An empty grade has peak mass `0`. -/
noncomputable def stratumMax (L : ProperLaw G) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ⨆ w : Stratum G n R, derivMass L w.derivation

/-- **The peak mass bounds every mass of its grade**: a derivation from `R` applying exactly `n`
productions has mass at most the peak mass of that grade. -/
theorem le_stratumMax (L : ProperLaw G) {n : ℕ} {R : V} (w : Stratum G n R) :
    derivMass L w.derivation ≤ stratumMax L n R :=
  le_iSup (fun u : Stratum G n R => derivMass L u.derivation) w

/-! ### The generating identity -/

/-- **The generating identity.** The total-progeny generating function is the
ordinary generating function of the census coefficients (at `β = 1`). In `ℝ≥0∞`
every family is summable, so the regrouping by grade needs no hypothesis on the
law or on `z`. -/
theorem mgf_eq_tsum_censusCoeff (L : ProperLaw G) (z : ℝ≥0∞) (R : V) :
    mgf L z R = ∑' n : ℕ, censusCoeff L 1 n R * z ^ n := by
  classical
  have hswap : ∀ n : ℕ, censusCoeff L 1 n R * z ^ n
      = ∑' w : G.Derivation R, (if nodeCount w = n then derivMass L w * z ^ n else 0) := by
    intro n
    rw [← gradedSum_eq_censusCoeff, gradedSum, ← ENNReal.tsum_mul_right]
    congr 1
    funext w
    by_cases hw : nodeCount w = n <;> simp [hw]
  rw [tsum_congr hswap, ENNReal.tsum_comm]
  rw [mgf]
  congr 1
  funext w
  rw [tsum_eq_single (nodeCount w) (fun n hn => by simp [Ne.symm hn])]
  simp


end GradedCensusStratum

end PricedGrammars.DerivationLaw
