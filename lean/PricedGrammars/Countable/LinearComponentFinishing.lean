/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.NonnegKernel.FirstEntranceRadius
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.ComponentFirstReturnFinishing

/-!
# The first-entrance kernel at a core rule set, and linear components

Two readings of the finishing criterion through the mean matrix. At an irreducible mean matrix, the
first-entrance mean matrix `M^{V₀}` at any set of rules has convergence norm at most one at a rule
of `V₀` exactly when the local rate is at most one. And a finite linear component (every
production of its rules references the component at most once) of a strictly positive law on a
productive skeleton has local rate below one: its restricted mean matrix is substochastic, with a
deficient row at a rule of least productive depth.

## Main results

* `CountableSkeleton.convergenceNorm_firstEntranceKernel_le_one_iff` — `M_Q` irreducible, any rows,
  any set `V₀`: the convergence norm of `M^{V₀}` at a rule of `V₀` is at most one iff
  `ρ_loc(o) ≤ 1` (at any rule `o`).
* `CountableSkeleton.localRate_lt_one_of_linear` — `G` productive, `Q` strictly positive, the
  component `C(o)` finite and linear: `ρ_loc(o) < 1`.

## Modeling decisions

* **Linear** is read as `Σ_{S ∈ C(o)} c_p(S) ≤ 1` for every production `p` of every rule of `C(o)`
  (a series over the component's rules, so no finiteness is needed to state it).
* **The radius of a component** is the convergence norm at `o` of the mean matrix restricted to
  `C(o)`, which is the local rate at `o`
  (`CountableSkeleton.convergenceNorm_restrict_component`). An acyclic component has the zero
  restricted kernel and local rate `0`.
* The strict bound is the argmax argument on a positive eigenvector of the irreducible restricted
  kernel (`NonnegKernel.IsIrreducible.exists_perron`): at eigenvalue at least one the maximal
  entries are closed under the kernel's edges and every row of the component would sum to one.

## Scope

* The component is assumed finite; an infinite linear component is not treated here (the bound
  below one is not claimed for it).

## Tags

countable skeleton, first-entrance kernel, local rate, linear component, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The first-entrance kernel at a core rule set reads the local rate**: for any rows with `M_Q`
irreducible, every set `V₀`, a rule `R` of `V₀` and any rule `o`, the convergence norm of `M^{V₀}`
at `R` is at most one iff `ρ_loc(o) ≤ 1`. -/
theorem convergenceNorm_firstEntranceKernel_le_one_iff {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hirr : (G.meanMatrix Q).IsIrreducible) (V₀ : Set V) (R : V₀) (o : V) :
    ((G.meanMatrix Q).firstEntranceKernel V₀).convergenceNorm R ≤ 1 ↔ G.localRate Q o ≤ 1 := by
  rw [localRate_eq]
  exact hirr.convergenceNorm_firstEntranceKernel_le_one_iff R o

/-- **A finite linear component has local rate below one**: on a productive skeleton, for a
strictly positive law, if the component `C(o)` is finite and every production of every rule of
`C(o)` references `C(o)` at most once, then `ρ_loc(o) < 1`. -/
theorem localRate_lt_one_of_linear (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    {o : V} (hfin : (G.component o).Finite)
    (hlin : ∀ R ∈ G.component o, ∀ p : G.Production R,
      ∑' S : G.component o, (G.mult R p S : ℝ≥0∞) ≤ 1) :
    G.localRate Q.rows o < 1 := by
  classical
  set C := G.component o with hCdef
  have : Fintype C := hfin.fintype
  have hoC : o ∈ C := self_mem_component o
  have : Nonempty C := ⟨⟨o, hoC⟩⟩
  set K := (G.meanMatrix Q.rows).restrict C with hKdef
  rw [localRate_eq, ← convergenceNorm_restrict_component]
  -- row sums at most one
  have hrow : ∀ a : C, ∑ b, K a b = ∑' p, Q.rows a p * ∑' b : C, (G.mult a p b : ℝ≥0∞) := by
    intro a
    simp only [hKdef, NonnegKernel.restrict_apply, meanMatrix_apply]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact tsum_congr fun p => by rw [tsum_fintype, Finset.mul_sum]
  have hrow1 : ∀ a : C, ∑ b, K a b ≤ 1 := fun a => by
    rw [hrow a, ← Q.tsum_rows a]
    exact ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right' (hlin a a.2 p)
  have hfinK : ∀ a b : C, K a b ≠ ⊤ := fun a b =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ b)).trans (hrow1 a))
  -- a deficient row at a rule of least productive depth
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_min_image Finset.univ (fun a : C => G.depth a)
    ⟨⟨o, hoC⟩, Finset.mem_univ _⟩
  have hdef : ∑ b, K a₀ b < 1 := by
    set w := G.witnessProduction (hG a₀)
    have hw0 : ∑' b : C, (G.mult a₀ w b : ℝ≥0∞) = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun b => ?_
      by_contra hb
      have hb' : G.mult a₀ w b ≠ 0 := fun h => hb (by rw [h, Nat.cast_zero])
      have := (G.witnessProduction_spec (hG a₀) hb').2
      exact absurd (ha₀ b (Finset.mem_univ b)) (not_le.2 this)
    rw [hrow a₀, ← Q.tsum_rows a₀]
    refine ENNReal.tsum_lt_tsum (i := w) ?_ (fun p => mul_le_of_le_one_right' (hlin a₀ a₀.2 p)) ?_
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top
        ((ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right' (hlin a₀ a₀.2 p)).trans
          (Q.tsum_rows a₀).le)
    · rw [hw0, mul_zero]
      exact hQ a₀ w
  by_cases hcyc : Relation.TransGen G.Refs o o
  · have hirr : K.IsIrreducible := isIrreducible_restrict_component hQ hcyc
    obtain ⟨v, hv0, hvtop, hKv⟩ := hirr.exists_perron hfinK
    set r := ENNReal.ofReal K.toMatrix.realRadius with hr
    refine lt_of_le_of_lt (NonnegKernel.convergenceNorm_le_of_smul_le hKv.le (hv0 _) (hvtop _))
      ?_
    by_contra hr1
    push Not at hr1
    obtain ⟨am, hm⟩ := Finite.exists_max v
    set M := v am with hM
    have hMtop : M ≠ ⊤ := hvtop am
    have hM0 : M ≠ 0 := hv0 am
    -- at a maximal entry the row sums to one and every successor is maximal
    have hkey : ∀ a, v a = M → (∑ b, K a b = 1) ∧ ∀ b, K a b ≠ 0 → v b = M := by
      intro a ha
      have hKva : (K • v) a = ∑ b, K a b * v b := by rw [NonnegKernel.smul_apply, tsum_fintype]
      have hge : M ≤ ∑ b, K a b * v b := by
        rw [← hKva, hKv, Pi.smul_apply, smul_eq_mul, ha]
        exact le_mul_of_one_le_left zero_le hr1
      have hle : ∑ b, K a b * v b ≤ (∑ b, K a b) * M := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun b _ => mul_le_mul' le_rfl (hm b)
      have hrowM : (∑ b, K a b) * M ≤ M := mul_le_of_le_one_left zero_le (hrow1 a)
      refine ⟨le_antisymm (hrow1 a) ?_, fun b hb => ?_⟩
      · by_contra hlt
        push Not at hlt
        have h2 : (∑ b, K a b) * M < 1 * M := ENNReal.mul_lt_mul_left hM0 hMtop hlt
        rw [one_mul] at h2
        exact lt_irrefl _ ((hge.trans hle).trans_lt h2)
      · by_contra hbM
        have hlt : K a b * v b < K a b * M :=
          ENNReal.mul_lt_mul_right hb (hfinK a b) (lt_of_le_of_ne (hm b) hbM)
        have hsum : ∑ c, K a c * v c < (∑ c, K a c) * M := by
          rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ b),
            ← Finset.add_sum_erase _ (fun c => K a c * M) (Finset.mem_univ b)]
          exact ENNReal.add_lt_add_of_lt_of_le
            (ENNReal.sum_ne_top.2 fun x _ => ENNReal.mul_ne_top (hfinK a x) (hvtop x)) hlt
            (Finset.sum_le_sum fun c _ => mul_le_mul' le_rfl (hm c))
        exact lt_irrefl _ ((hge.trans_lt hsum).trans_le hrowM)
    -- every rule of the component is maximal, so no row is deficient
    have hall : ∀ c, v c = M := by
      intro c
      have hp := hirr am c
      induction hp with
      | single h => exact (hkey am rfl).2 _ h
      | tail _ hbc ih => exact (hkey _ ih).2 _ hbc
    exact absurd (hkey a₀ (hall a₀)).1 hdef.ne
  · have hzero : ∀ a b : C, K a b = 0 := by
      intro a b
      by_contra h
      rw [hKdef, NonnegKernel.restrict_apply] at h
      obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q.rows a b).1 h
      exact hcyc (Relation.TransGen.trans_left (Relation.TransGen.trans_right
        (mem_component_iff.1 a.2).1 (Relation.TransGen.single ⟨p, hp⟩))
        (mem_component_iff.1 b.2).2)
    have hK0 : K • (1 : C → ℝ≥0∞) ≤ (0 : ℝ≥0∞) • 1 := fun a => by
      rw [NonnegKernel.smul_apply]
      simp [hzero]
    exact lt_of_le_of_lt (NonnegKernel.convergenceNorm_le_of_smul_le hK0 one_ne_zero
      ENNReal.one_ne_top) zero_lt_one

end CountableSkeleton

end PricedGrammars

end
