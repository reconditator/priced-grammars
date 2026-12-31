/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Reachability
public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
public import PricedGrammars.Pricing.Condensation
public import PricedGrammars.Skeleton.GrammarSkeleton
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.ChargedOperator.ChargedSubcritical
import PricedGrammars.ChargedOperator.SubcriticalCertificate
import PricedGrammars.Classical.NonnegMatrix.BlockClass
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Subcriticality of the charged base

`Condensation` builds the charged base and identifies it with the
charge-general equal-share solve of the cut skeleton. This module reads subcriticality off
that identification: the mean matrix of the base assignment is subcritical — on the cut, on
every component block, and globally — and any offspring law with the base assignment as its
production probabilities dies out, with complete derivations of total mass one.

## The objects

* `baseAssign G pool` — the base assignment `P_base` at the base solved charge
  vector, i.e. `baseP G pool (baseChargedLfp G pool)`.

## Main results

* `chargedBase_rho_lt_one_cut`, `chargedBase_rho_lt_one_component`,
  `chargedBase_rho_lt_one` — subcriticality of the cut mean matrix, of every
  component block of the ambient mean matrix, and of the ambient mean matrix
  itself.
* `chargedBase_proper` — any offspring law with the base assignment as its production
  probabilities is subcritical with complete derivations of total mass one.
* `CutDrawnComparison.reachable_meanMatrix_of_reach` — a reference path is a positive path
  of the mean matrix of any strictly positive production family.

The results about the base assignment take a strictly positive export vector and a
productive skeleton, and the spectral ones a nonempty rule set;
`CutDrawnComparison.reachable_meanMatrix_of_reach` takes only a strictly positive production
family.

## Modeling decisions

* **The mean matrix that decides subcriticality is `G.meanMatrix (baseAssign G pool)`, not
  the cut one.** The cut skeleton is the carrier of the *solve*; the matrix whose
  spectral radius decides subcriticality of the derivation process is the one
  built from `G`'s own multiplicities. The two agree inside a component
  (`blockOn_meanMatrix_component_eq`) and differ off it
  (`meanMatrix_cutGraph_eq`), which is exactly the block-triangular
  structure the global bound exploits.
* **The global bound goes through block classes, not through a condensation
  induction.** Every irreducible principal block of the base mean matrix is
  contained in one component of the dependency graph, because a positive entry of
  a matrix power is a reference path (`reach_of_reaches_le_meanMatrix`). The
  radius of that block is therefore at most the radius of the component block,
  which the cut certificate bounds.
* **The cut production charge reads only the component** (`prodCharge_cut_eq`): at a rule, the
  charged production charge of the cut skeleton is the charge plus the continuation over the rule's
  own component.

## Scope

The subcriticality results need a strictly positive export vector, a nonempty
rule set and productivity of every rule; `chargedBase_proper` also takes an offspring law `L`
whose production probabilities are the base assignment, and its existence is not proved here. No
start rule enters, and the bounds hold at every rule. They concern the charged base only: the flat
share vector at the charge read off `pool`. No comparison with another assignment and no
uniqueness statement is made here. Subcriticality is a strict bound `ρ < 1`; no quantitative
gap below `1` is given.
-/

@[expose] public section

open scoped BigOperators Topology ENNReal

open Matrix

namespace PricedGrammars

namespace Condensation



variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
variable (pool : V → ℝ)

/-! ### The base assignment -/

/-- **The base assignment**: the charged base's own pricing of the
productions, `P_base(p∣R)`. -/
noncomputable def baseAssign : ∀ R : V, G.Production R → ℝ :=
  fun R p => baseP G pool (baseChargedLfp G pool) R p

/-- The base assignment is the charged assignment of the cut skeleton. -/
lemma baseAssign_eq_chargedP (R : V) (p : G.Production R) :
    baseAssign G pool R p
      = (cutGraph G).chargedP (charge G pool) (baseChargedLfp G pool) p :=
  baseP_eq_chargedP G pool (baseChargedLfp G pool) R p

/-- The base assignment, as a function, is the cut skeleton's charged
assignment. This is the form in which the charged results are rewritten into the base's
notation. -/
lemma baseAssign_eq :
    (fun (R : V) (p : (cutGraph G).Production R) =>
        (cutGraph G).chargedP (charge G pool) (baseChargedLfp G pool) p)
      = baseAssign G pool := by
  funext R p
  exact (baseAssign_eq_chargedP G pool R p).symm

/-- The base assignment is strictly positive. Here the export vector `pool` is strictly positive and
the skeleton `G` is productive. -/
lemma baseAssign_pos (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) (R : V) (p : G.Production R) : 0 < baseAssign G pool R p := by
  have hpos := baseChargedLfp_pos G pool hpool hG
  have h : 0 < (cutGraph G).chargedP (charge G pool) (baseChargedLfp G pool) p :=
    Skeleton.chargedP_pos (G := cutGraph G) hpos
      (prodCharge_cut_pos G pool hpool fun S => (hpos S).le)
      p
  rw [baseAssign_eq_chargedP]
  exact h

/-- The base assignment is nonnegative. Here the export vector `pool` is strictly positive and the
skeleton `G` is productive. -/
lemma baseAssign_nonneg (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) (R : V) (p : G.Production R) : 0 ≤ baseAssign G pool R p :=
  (baseAssign_pos G pool hpool hG R p).le

/-- **The base assignment is a probability assignment** at every rule. Here `G` is productive and
`pool` is strictly positive. -/
lemma sum_baseAssign (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) (R : V) : ∑ p : G.Production R, baseAssign G pool R p = 1 := by
  have hpos := baseChargedLfp_pos G pool hpool hG
  have h := Skeleton.sum_chargedP (G := cutGraph G) (R := R)
    (isChargedFixedPoint_cut_baseChargedLfp G pool hpool hG)
    (prodCharge_cut_pos G pool hpool fun S => (hpos S).le)
  rw [← h]
  exact Finset.sum_congr rfl fun p _ => baseAssign_eq_chargedP G pool R p

/-! ### The cut skeleton's production charge and mean matrix, in component form -/

/-- **The cut production charge reads only the component.** The charged production charge of the cut
skeleton at an arbitrary charge is that charge plus the continuation over the
rule's own component. -/
lemma prodCharge_cut_eq (γ : ∀ R : V, G.Production R → ℝ) (x : V → ℝ) (R : V)
    (p : G.Production R) :
    (cutGraph G).prodCharge γ x p
      = γ R p + ∑ S ∈ component G R, (G.mult R p S : ℝ) * x S := by
  change γ R p + ∑ S, ((cutGraph G).mult R p S : ℝ) * x S
      = γ R p + ∑ S ∈ component G R, (G.mult R p S : ℝ) * x S
  congr 1
  rw [← Finset.filter_univ_mem (component G R), Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S ∈ component G R
  · rw [if_pos h, cutGraph_mult_of_mem G p h]
  · rw [if_neg h, cutGraph_mult_of_not_mem G p h, Nat.cast_zero, zero_mul]

/-- **The cut mean matrix is the ambient one, truncated to the component.** -/
lemma meanMatrix_cutGraph_eq (P : ∀ R : V, G.Production R → ℝ) (R S : V) :
    (cutGraph G).meanMatrix P R S
      = if S ∈ component G R then G.meanMatrix P R S else 0 := by
  by_cases h : S ∈ component G R
  · rw [if_pos h]
    change ∑ p : G.Production R, P R p * ((cutGraph G).mult R p S : ℝ)
        = ∑ p : G.Production R, P R p * (G.mult R p S : ℝ)
    exact Finset.sum_congr rfl fun p _ => by rw [cutGraph_mult_of_mem G p h]
  · rw [if_neg h]
    change ∑ p : G.Production R, P R p * ((cutGraph G).mult R p S : ℝ) = 0
    exact Finset.sum_eq_zero fun p _ => by
      rw [cutGraph_mult_of_not_mem G p h, Nat.cast_zero, mul_zero]

/-! ### Subcriticality: the cut, the component blocks, and the whole skeleton -/

/-- **The cut mean matrix is subcritical.** Here `G` is productive and `pool` is strictly positive.
-/
theorem chargedBase_rho_lt_one_cut [Nonempty V] (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) :
    spectralRadius ℂ
        (((cutGraph G).meanMatrix (baseAssign G pool)).map Complex.ofReal) < 1 := by
  have h := Skeleton.chargedSpectralRadius_lt_one (G := cutGraph G)
    (charge_nonneg G pool hpool) (noFreeDerivation_charge G pool hpool)
    (cutGraph_productive G hG) (baseChargedLfp_pos G pool hpool hG)
  rwa [baseAssign_eq G pool] at h

/-- **A component block does not see the cut.** Inside one component of the reference
digraph the ambient mean matrix and the cut mean matrix have the same
entries. -/
lemma blockOn_meanMatrix_component_eq (P : ∀ R : V, G.Production R → ℝ) (R : V) :
    blockOn (G.meanMatrix P) (↑(component G R) : Set V)
      = blockOn ((cutGraph G).meanMatrix P) (↑(component G R) : Set V) := by
  ext S T
  by_cases hS : S ∈ (↑(component G R) : Set V)
  · by_cases hT : T ∈ (↑(component G R) : Set V)
    · rw [blockOn_of_mem hS hT, blockOn_of_mem hS hT, meanMatrix_cutGraph_eq,
        if_pos ?_]
      rw [component_eq_of_mem G (Finset.mem_coe.mp hS)]
      exact Finset.mem_coe.mp hT
    · rw [blockOn_of_notMem_right hT, blockOn_of_notMem_right hT]
  · rw [blockOn_of_notMem_left hS, blockOn_of_notMem_left hS]

/-- **Every component block is subcritical.** The principal block of the base mean matrix on the
component of any rule has spectral radius below one. Here `G` is productive and `pool` is strictly
positive. -/
theorem chargedBase_rho_lt_one_component [Nonempty V] (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) (R : V) :
    spectralRadius ℂ
        ((blockOn (G.meanMatrix (baseAssign G pool))
          (↑(component G R) : Set V)).map Complex.ofReal) < 1 := by
  have hnn : ∀ i j, 0 ≤ (cutGraph G).meanMatrix (baseAssign G pool) i j :=
    (cutGraph G).meanMatrix_nonneg (baseAssign_nonneg G pool hpool hG)
  rw [blockOn_meanMatrix_component_eq]
  exact lt_of_le_of_lt (spectralRadius_blockOn_le hnn _)
    (chargedBase_rho_lt_one_cut G pool hpool hG)

/-- **A positive entry of a power of a nonnegative matrix dominated by the mean matrix is a
reference path.** No positivity of the assignment is used beyond nonnegativity: a nonzero entry of
the mean matrix already exhibits a production carrying the reference. -/
lemma reach_of_pow_pos {P : ∀ R : V, G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p) {N : Matrix V V ℝ}
    (hN : ∀ i j, 0 ≤ N i j) (hNM : ∀ i j, N i j ≤ G.meanMatrix P i j) :
    ∀ (k : ℕ) (R S : V), 0 < (N ^ (k + 1)) R S → ReachByStep G R S := by
  have hstep : ∀ R S : V, 0 < N R S → Refs G R S := by
    intro R S h
    obtain ⟨p, -, hp⟩ :=
      (Skeleton.meanMatrix_pos_iff G hP R S).mp (lt_of_lt_of_le h (hNM R S))
    exact ⟨p, hp⟩
  intro k
  induction k with
  | zero =>
      intro R S h
      rw [pow_one] at h
      exact Relation.TransGen.single (hstep R S h)
  | succ k ih =>
      intro R S h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨T, -, hT⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun T _ => mul_nonneg (Matrix.pow_apply_nonneg hN (k + 1) R T)
          (hN T S))).mp h
      have hA : 0 < ((N ^ (k + 1)) R T) := by
        rcases (Matrix.pow_apply_nonneg hN (k + 1) R T).lt_or_eq with hlt | heq
        · exact hlt
        · rw [← heq, zero_mul] at hT
          exact absurd hT (lt_irrefl 0)
      have hB : 0 < N T S := by
        rcases (hN T S).lt_or_eq with hlt | heq
        · exact hlt
        · rw [← heq, mul_zero] at hT
          exact absurd hT (lt_irrefl 0)
      exact (ih R T hA).tail (hstep T S hB)

/-- **Reachability in a dominated digraph implies reference reachability.** Here the assignment `P`
is nonnegative, and the matrix `N` of the digraph is nonnegative and at most the mean matrix of `P`
entry by entry. -/
lemma reach_of_reaches_le_meanMatrix {P : ∀ R : V, G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p) {N : Matrix V V ℝ}
    (hN : ∀ i j, 0 ≤ N i j) (hNM : ∀ i j, N i j ≤ G.meanMatrix P i j) {R S : V}
    (h : Matrix.Reachable N R S) : ReachByStep G R S := by
  obtain ⟨k, hk, hkp⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_pos hk).symm⟩
  exact reach_of_pow_pos G hP hN hNM m R S hkp

/-- **A positive entry of a power of the mean matrix is a reference path.** Here the assignment `P`
is nonnegative. -/
lemma reach_of_reaches_meanMatrix {P : ∀ R : V, G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), 0 ≤ P R p) {R S : V}
    (h : Matrix.Reachable (G.meanMatrix P) R S) : ReachByStep G R S :=
  reach_of_reaches_le_meanMatrix G hP (G.meanMatrix_nonneg hP)
    (fun _ _ => le_rfl) h

/-- **The charged base is subcritical.** The mean matrix of the base
assignment on the whole skeleton has spectral radius below one — with no side
hypothesis beyond positivity of the exports and
productivity.

Every irreducible principal block of the mean matrix lies inside a single component of the
dependency graph, so its radius is bounded by that component block's, and the component blocks are
bounded by the cut certificate. -/
theorem chargedBase_rho_lt_one [Nonempty V] (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) :
    spectralRadius ℂ
        ((G.meanMatrix (baseAssign G pool)).map Complex.ofReal) < 1 := by
  have hPnn := baseAssign_nonneg G pool hpool hG
  have hnn : ∀ i j, 0 ≤ G.meanMatrix (baseAssign G pool) i j :=
    G.meanMatrix_nonneg hPnn
  rcases eq_zero_or_pos (spectralRadius ℂ
      ((G.meanMatrix (baseAssign G pool)).map Complex.ofReal)) with h0 | h0
  · rw [h0]
    exact zero_lt_one
  · obtain ⟨C, hC, hCeq⟩ := Matrix.exists_isBlockClass_spectralRadius_eq hnn h0
    obtain ⟨R, hR⟩ := hC.nonempty
    have hbn : ∀ i j, 0 ≤ blockOn (G.meanMatrix (baseAssign G pool)) C i j :=
      blockOn_nonneg hnn C
    have hbl : ∀ i j,
        blockOn (G.meanMatrix (baseAssign G pool)) C i j
          ≤ G.meanMatrix (baseAssign G pool) i j :=
      blockOn_le hnn C
    have hsub : C ⊆ (↑(component G R) : Set V) := by
      intro S hS
      refine Finset.mem_coe.mpr ((mem_component_iff G R S).mpr (Or.inr ⟨?_, ?_⟩))
      · exact reach_of_reaches_le_meanMatrix G hPnn hbn hbl
          (hC.connected R hR S hS)
      · exact reach_of_reaches_le_meanMatrix G hPnn hbn hbl
          (hC.connected S hS R hR)
    have hmono := spectralRadius_le_of_entrywise_le hbn
      (blockOn_mono hnn hsub)
    rw [← hCeq]
    exact lt_of_le_of_lt hmono
      (chargedBase_rho_lt_one_component G pool hpool hG R)

/-! ### The base law is proper -/

/-- **The charged base is proper.** The branching process driven by the base assignment dies out
almost surely, so the complete derivations from every rule carry total probability one. Here `G` is
productive and `pool` is strictly positive. -/
theorem chargedBase_proper [Nonempty V] (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive)
    (L : PricedGrammars.DerivationLaw.ProperLaw G)
    (hL : ∀ (S : V) (p : G.Production S),
      PricedGrammars.DerivationLaw.prodProb L S p = baseAssign G pool S p) :
    PricedGrammars.DerivationLaw.IsSubcritical L ∧
      ∀ S : V, PricedGrammars.DerivationLaw.mass L S = 1 := by
  have hM : G.meanMatrix (PricedGrammars.DerivationLaw.prodProb L)
      = G.meanMatrix (baseAssign G pool) := by
    ext S T
    exact Finset.sum_congr rfl fun p _ => by rw [hL]
  have hsub := SubcriticalCertificate.isSubcritical_of_spectralRadius_lt_one L
    (by rw [hM]; exact chargedBase_rho_lt_one G pool hpool hG)
  exact ⟨hsub, fun S => PricedGrammars.DerivationLaw.mass_eq_one L hsub S⟩

end Condensation

open PricedGrammars.Skeleton in
/-- **A reference path is a positive path of the mean matrix.** If a rule reaches another in the
dependency graph then some power of the mean matrix of a strictly positive production family is
positive there. -/
lemma CutDrawnComparison.reachable_meanMatrix_of_reach {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) < Q R p) {R S : V}
    (h : PricedGrammars.Condensation.ReachByStep G R S) : (G.meanMatrix Q).Reachable R S := by
  have hstep : ∀ {A B : V}, Condensation.Refs G A B → 0 < G.meanMatrix Q A B := by
    rintro A B ⟨p, hp⟩
    refine Finset.sum_pos' (fun q _ => mul_nonneg (hQ A q).le (Nat.cast_nonneg _))
      ⟨p, Finset.mem_univ p, mul_pos (hQ A p) ?_⟩
    exact_mod_cast Nat.pos_of_ne_zero hp
  induction h with
  | single hb => exact Matrix.reachable_of_apply_pos (hstep hb)
  | tail _ hb ih =>
      exact ih.trans (G.meanMatrix_nonneg fun R p => (hQ R p).le)
        (Matrix.reachable_of_apply_pos (hstep hb))

end PricedGrammars
